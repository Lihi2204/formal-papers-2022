module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Edward Yu, "Turán problems for
   mixed graphs", arXiv:2210.12888, https://arxiv.org/abs/2210.12888, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12888.ESSAnalogue

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Sharpness Examples for the Mixed-Graph ESS Analogue

Formalizes the concrete examples from Section 3 of Mani and Yu, *Turán Problems for Mixed Graphs*
(`arXiv:2210.12888`), under standard Lean axioms:
- Example 3.9: two single-directed-edge mixed graphs `exOneDirF1`
  ($F_1$, bipartite with $\theta(F_1) = \infty$) and `exOneDirF2` ($F_2$, chromatic number $4$ with
  $\theta(F_2) = 3/2$).
- Example 3.11: a $9$-vertex collapsible mixed graph
  `exLowerBoundF` with $\chi(F) = 3$ and a $4$-vertex tournament `exLowerBoundG` whose blowups are
  all `exLowerBoundF`-free, proving tightness of the Theorem 1.6(iv) lower bound
  $\theta(F) = 1 + 1/\chi(F) = 4/3$.
- Counterexample to the Proposition 3.5 inductive-step
  remark `C = ∅` when `|B| > 0`: `singleArcClique_three_nonempty_dir_and_undir_parts`.

## Main declarations

- `Papers.arxiv_2210_12888.exOneDirF1`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_exOneDirF1`
- `Papers.arxiv_2210_12888.exOneDirF2`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_exOneDirF2`
- `Papers.arxiv_2210_12888.exLowerBoundF`,
  `Papers.arxiv_2210_12888.exLowerBoundG`
- `Papers.arxiv_2210_12888.isCollapsible_exLowerBoundF`,
  `Papers.arxiv_2210_12888.chromaticNumber_exLowerBoundF`,
  `Papers.arxiv_2210_12888.not_exists_isWeakHom_exLowerBoundF`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_exLowerBoundF`
- `Papers.arxiv_2210_12888.singleArcClique_three_nonempty_dir_and_undir_parts`

## Source correspondence

- `arxiv_submission.tex`:
  - `\label{ex.onedir-examples}`: `exOneDirF1`, `turanDensityCoeff_exOneDirF1`, `exOneDirF2`,
    `turanDensityCoeff_exOneDirF2`.
  - `\label{mixedgraph-general-lowerbound}`: `exLowerBoundF`, `exLowerBoundG`,
    `isCollapsible_exLowerBoundF`, `chromaticNumber_exLowerBoundF`,
    `not_exists_isWeakHom_exLowerBoundF`, `turanDensityCoeff_exLowerBoundF`.
  - `\label{prop.complete-one-edge-turan}` (proof-remark erratum counterexample):
    `singleArcClique_three_nonempty_dir_and_undir_parts`.

## Formalization Notes

- In `\label{prop.complete-one-edge-turan}` of `arxiv_submission.tex`, the inductive
  step for `singleArcClique (r + 1)`-free graphs satisfying Zykov neighborhood equivalence with
  maximum independent set `A` asserts in case `|B| > 0` that *"Note that $C$ must be empty."*
  While true for `r = 2`, this remark fails for `r ≥ 3`: `singleArcClique 3` on `Fin 3` is
  `singleArcClique 4`-free, maximizes the Turán-weighted edge count for `n = r = 3`, satisfies
  Zykov neighborhood equivalence on all non-adjacent pairs, and has maximum independent set
  `A = {0}` with both `B = {1}` (directed arc `0 → 1`) and `C = {2}` (undirected edge `{0, 2}`)
  nonempty (`singleArcClique_three_nonempty_dir_and_undir_parts`). The proposition itself remains
  true and is proved directly in `Papers.arxiv_2210_12888.ESSAnalogue`.
-/

public section

namespace Papers.arxiv_2210_12888

open Combinatorics Combinatorics.MixedGraph Finset
open scoped Combinatorics.MixedGraph ENNReal NNReal SimpleGraph

/-- Bipartite single-directed-edge mixed graph on `Fin 6` with undirected edges
`{4, 1}, {1, 0}, {1, 2}, {2, 5}, {4, 3}` and single directed arc `4 → 5`. -/
def exOneDirF1 : MixedGraph (Fin 6) where
  undir :=
    { Adj := fun u v ↦
        ((u, v) ∈ ([(4, 1), (1, 0), (1, 2), (2, 5), (4, 3)] : List (Fin 6 × Fin 6)) ∨
         (v, u) ∈ ([(4, 1), (1, 0), (1, 2), (2, 5), (4, 3)] : List (Fin 6 × Fin 6)))
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩ }
  dir := ⟨fun u v ↦ u = 4 ∧ v = 5⟩
  isOriented_dir := by rintro _ _ ⟨rfl, rfl⟩ ⟨h, _⟩; simp at h
  disjoint_undir_dir := by rintro _ _ hu ⟨rfl, rfl⟩; exact absurd hu (by decide)

/-- The bipartite single-arc mixed graph `exOneDirF1` satisfies
`turanDensityCoeff exOneDirF1 = ⊤`. -/
theorem turanDensityCoeff_exOneDirF1 : turanDensityCoeff exOneDirF1 = ⊤ := by
  rw [turanDensityCoeff_eq_top_iff_coloring_eq_one]
  let c : exOneDirF1.underlying.Coloring (Fin 2) :=
    SimpleGraph.Coloring.mk ![0, 1, 0, 1, 0, 1] fun {u v} huv ↦ by
      fin_cases u <;> fin_cases v <;> simp [exOneDirF1, underlying_adj] at huv ⊢
  exact ⟨c, fun _ ⟨_, _, hv⟩ ↦ hv ▸ rfl⟩

/-- Four-chromatic single-directed-edge mixed graph on `Fin 5`: an undirected `K_4` on
`{0, 1, 3, 4}`, undirected edge `{2, 0}`, and single directed arc `3 → 2`. -/
def exOneDirF2 : MixedGraph (Fin 5) where
  undir :=
    { Adj := fun u v ↦
        ((u, v) ∈ ([(2, 0), (0, 1), (1, 3), (3, 4), (4, 0), (0, 3), (4, 1)] :
            List (Fin 5 × Fin 5)) ∨
         (v, u) ∈ ([(2, 0), (0, 1), (1, 3), (3, 4), (4, 0), (0, 3), (4, 1)] :
            List (Fin 5 × Fin 5)))
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩ }
  dir := ⟨fun u v ↦ u = 3 ∧ v = 2⟩
  isOriented_dir := by rintro _ _ ⟨rfl, rfl⟩ ⟨h, _⟩; simp at h
  disjoint_undir_dir := by rintro _ _ hu ⟨rfl, rfl⟩; exact absurd hu (by decide)

/-- The four-chromatic single-arc mixed graph `exOneDirF2` has `dirEdgeCount = 1` and
`chromaticNumber = 4`, hence `turanDensityCoeff exOneDirF2 = ENNReal.ofReal (3 / 2)`. -/
theorem turanDensityCoeff_exOneDirF2 :
    turanDensityCoeff exOneDirF2 = ENNReal.ofReal (3 / 2) := by
  have hdir : exOneDirF2.dirEdgeCount = 1 := by
    let : DecidableRel exOneDirF2.dir.Adj := fun u v ↦ inferInstanceAs (Decidable (u = 3 ∧ v = 2))
    rw [dirEdgeCount_eq_card_filter]; decide
  have hchi : exOneDirF2.chromaticNumber = 4 := by
    apply le_antisymm
    · let c : exOneDirF2.underlying.Coloring (Fin 4) :=
        SimpleGraph.Coloring.mk ![0, 1, 1, 2, 3] fun {u v} huv ↦ by
          fin_cases u <;> fin_cases v <;> simp [exOneDirF2, underlying_adj] at huv ⊢
      simpa [chromaticNumber_def, Fintype.card_fin] using c.colorable.chromaticNumber_le
    · let f : (⊤ : SimpleGraph (Fin 4)) →g exOneDirF2.underlying :=
        ⟨![0, 1, 3, 4], fun {a b} hab ↦ by
          fin_cases a <;> fin_cases b <;> simp [exOneDirF2, underlying_adj] at hab ⊢⟩
      simpa [chromaticNumber_def, SimpleGraph.chromaticNumber_top] using
        SimpleGraph.chromaticNumber_mono_of_hom f
  rw [turanDensityCoeff_of_dirEdgeCount_eq_one hdir (by decide) hchi]; congr 1; norm_num

/-- The `9`-vertex collapsible mixed graph achieving `θ(F) = 1 + 1 / χ(F) = 4 / 3`: vertices
`a_i = i`, `b_i = i + 3`, `c_i = i + 6` (`i ∈ {0, 1, 2}`), with undirected edges `(c_i, c_j)`,
`(a_i, c_j)`, `(b_i, c_j)` and directed arcs `a_i → b_j` for all `i ≠ j`. -/
def exLowerBoundF : MixedGraph (Fin 9) where
  undir :=
    { Adj := fun u v ↦ u.val % 3 ≠ v.val % 3 ∧ (6 ≤ u.val ∨ 6 ≤ v.val)
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  dir := ⟨fun u v ↦ u.val % 3 ≠ v.val % 3 ∧ u.val < 3 ∧ 3 ≤ v.val ∧ v.val < 6⟩
  isOriented_dir := fun _ _ ⟨_, _, _, hv⟩ ⟨_, hv', _, _⟩ ↦ by omega
  disjoint_undir_dir := fun _ _ ⟨_, hu⟩ ⟨_, _, _, hv⟩ ↦ by omega

/-- The `4`-vertex tournament forbidding `exLowerBoundF` in every blowup, with directed arcs
`0 → 1`, `3 → 0`, `2 → 3`, `1 → 2`, `3 → 1`, and `0 → 2`. -/
def exLowerBoundG : MixedGraph (Fin 4) where
  undir := ⊥
  dir := ⟨fun u v ↦
    ((u == 0 && v == 1) || (u == 3 && v == 0) || (u == 2 && v == 3) ||
     (u == 1 && v == 2) || (u == 3 && v == 1) || (u == 0 && v == 2)) = true⟩
  isOriented_dir := fun u v h1 h2 ↦ by fin_cases u <;> fin_cases v <;> simp_all
  disjoint_undir_dir := fun _ _ h ↦ h.elim

/-- `exLowerBoundF` is collapsible. -/
theorem isCollapsible_exLowerBoundF : IsCollapsible exLowerBoundF := by
  rw [isCollapsible_iff]
  refine ⟨fun u v ⟨_, _, _, hu1, hu2⟩ ⟨_, _, _, hv1, hv2⟩ hadj ↦ ?_,
    fun u v ⟨_, _, hu, _, _⟩ ⟨_, _, hv, _, _⟩ hadj ↦ ?_⟩
  · rcases (exLowerBoundF.adj_iff u v).mp hadj with ⟨_, h⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ <;> omega
  · rcases (exLowerBoundF.adj_iff u v).mp hadj with ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> omega

/-- `exLowerBoundF` has chromatic number `3`. -/
theorem chromaticNumber_exLowerBoundF : exLowerBoundF.chromaticNumber = 3 := by
  apply le_antisymm
  · let c : exLowerBoundF.underlying.Coloring (Fin 3) :=
      SimpleGraph.Coloring.mk (fun v : Fin 9 ↦ ⟨v.val % 3, Nat.mod_lt _ (by omega)⟩)
        fun {u v} huv hEq ↦ by
          have hmod : u.val % 3 = v.val % 3 := congrArg Fin.val hEq
          rcases (exLowerBoundF.underlying_adj u v).mp huv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          exacts [h hmod, h hmod, h hmod.symm]
    simpa [chromaticNumber_def, Fintype.card_fin] using c.colorable.chromaticNumber_le
  · let f : (⊤ : SimpleGraph (Fin 3)) →g exLowerBoundF.underlying :=
      ⟨![6, 7, 8], fun {a b} hab ↦ by
        fin_cases a <;> fin_cases b <;> simp [exLowerBoundF, underlying_adj] at hab ⊢⟩
    simpa [chromaticNumber_def, SimpleGraph.chromaticNumber_top] using
      SimpleGraph.chromaticNumber_mono_of_hom f

/-- There is no weak homomorphism from `exLowerBoundF` to `exLowerBoundG`. -/
theorem not_exists_isWeakHom_exLowerBoundF :
    ¬ ∃ f : Fin 9 → Fin 4, exLowerBoundF.IsWeakHom exLowerBoundG f := by
  rintro ⟨f, hf⟩
  have hne : ∀ u v : Fin 9, u.val % 3 ≠ v.val % 3 → 6 ≤ u.val ∨ 6 ≤ v.val → f u ≠ f v :=
    fun u v h1 h2 ↦ exLowerBoundG.ne_of_adj (hf.map_undir ⟨h1, h2⟩)
  have hdir : ∀ u v : Fin 9, u.val % 3 ≠ v.val % 3 → u.val < 3 → 3 ≤ v.val → v.val < 6 →
      exLowerBoundG.dir.Adj (f u) (f v) := fun u v h1 h2 h3 h4 ↦ hf.map_dir ⟨h1, h2, h3, h4⟩
  have h01 : f 6 ≠ f 7 := hne 6 7 (by decide) (by decide)
  have h02 : f 6 ≠ f 8 := hne 6 8 (by decide) (by decide)
  have h12 : f 7 ≠ f 8 := hne 7 8 (by decide) (by decide)
  obtain ⟨d, hd0, hd1, hd2⟩ :=
    (show ∀ c₀ c₁ c₂ : Fin 4, c₀ ≠ c₁ → c₀ ≠ c₂ → c₁ ≠ c₂ →
      ∃ d : Fin 4, d ≠ c₀ ∧ d ≠ c₁ ∧ d ≠ c₂ by decide) (f 6) (f 7) (f 8) h01 h02 h12
  have h4_elim : ∀ c₀ c₁ c₂ d w : Fin 4, c₀ ≠ c₁ → c₀ ≠ c₂ → c₁ ≠ c₂ →
      d ≠ c₀ → d ≠ c₁ → d ≠ c₂ → w ≠ c₁ → w ≠ c₂ → w = c₀ ∨ w = d := by
    intro c₀ c₁ c₂ d w h1 h2 h3 h4 h5 h6 h7 h8
    have hcard : ({c₀, c₁, c₂, d} : Finset (Fin 4)) = univ :=
      Finset.eq_univ_of_card _ (by simp [h1, h2, h3, h4.symm, h5.symm, h6.symm])
    have hmem : w ∈ ({c₀, c₁, c₂, d} : Finset (Fin 4)) := hcard.symm ▸ mem_univ w
    simpa [h7, h8] using hmem
  have ha0 := h4_elim (f 6) (f 7) (f 8) d (f 0) h01 h02 h12 hd0 hd1 hd2
    (hne 0 7 (by decide) (by decide)) (hne 0 8 (by decide) (by decide))
  have ha1 := h4_elim (f 7) (f 6) (f 8) d (f 1) h01.symm h12 h02 hd1 hd0 hd2
    (hne 1 6 (by decide) (by decide)) (hne 1 8 (by decide) (by decide))
  have ha2 := h4_elim (f 8) (f 6) (f 7) d (f 2) h02.symm h12.symm h01 hd2 hd0 hd1
    (hne 2 6 (by decide) (by decide)) (hne 2 7 (by decide) (by decide))
  have hb0 := h4_elim (f 6) (f 7) (f 8) d (f 3) h01 h02 h12 hd0 hd1 hd2
    (hne 3 7 (by decide) (by decide)) (hne 3 8 (by decide) (by decide))
  have hb1 := h4_elim (f 7) (f 6) (f 8) d (f 4) h01.symm h12 h02 hd1 hd0 hd2
    (hne 4 6 (by decide) (by decide)) (hne 4 8 (by decide) (by decide))
  have hb2 := h4_elim (f 8) (f 6) (f 7) d (f 5) h02.symm h12.symm h01 hd2 hd0 hd1
    (hne 5 6 (by decide) (by decide)) (hne 5 7 (by decide) (by decide))
  let adj (u v : Fin 4) : Bool :=
    (u == 0 && v == 1) || (u == 3 && v == 0) || (u == 2 && v == 3) ||
    (u == 1 && v == 2) || (u == 3 && v == 1) || (u == 0 && v == 2)
  have hno_src : ∀ w x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z →
      ¬ (adj w x = true ∧ adj w y = true ∧ adj w z = true) := by decide
  have hno_sink : ∀ w x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z →
      ¬ (adj x w = true ∧ adj y w = true ∧ adj z w = true) := by decide
  have hasymm : ∀ {p q : Fin 4}, adj p q = true → adj q p = true → False :=
    fun {p q} h1 h2 ↦ exLowerBoundG.dir_asymm (u := p) (v := q) h1 h2
  have hloop : ∀ {p : Fin 4}, adj p p = true → False := fun {p} h ↦ exLowerBoundG.dir_loopless p h
  have hcases : ∀ (a b c d : Fin 4), a ≠ b → a ≠ c → b ≠ c →
      ∀ p₀ q₀ p₁ q₁ p₂ q₂ : Fin 4,
      (p₀ = a ∨ p₀ = d) → (q₀ = a ∨ q₀ = d) → (p₁ = b ∨ p₁ = d) → (q₁ = b ∨ q₁ = d) →
      (p₂ = c ∨ p₂ = d) → (q₂ = c ∨ q₂ = d) →
      adj p₀ q₁ = true → adj p₀ q₂ = true → adj p₁ q₀ = true →
      adj p₁ q₂ = true → adj p₂ q₀ = true → adj p₂ q₁ = true →
      (p₀ = d → False) ∧ (q₀ = d → False) := by
    intro a b c d hab hac hbc p₀ q₀ p₁ q₁ p₂ q₂ hp₀ hq₀ hp₁ hq₁ hp₂ hq₂ f01 f02 f10 f12 f20 f21
    refine ⟨fun hpd ↦ ?_, fun hqd ↦ ?_⟩
    · rw [hpd] at f01 f02
      have hq1 := hq₁.resolve_right fun h ↦ hloop (h ▸ f01)
      have hq2 := hq₂.resolve_right fun h ↦ hloop (h ▸ f02)
      rw [hq1] at f01 f21; rw [hq2] at f02 f12
      rcases hp₁ with hp1 | hp1 <;> rcases hp₂ with hp2 | hp2
      · rw [hp1] at f12; rw [hp2] at f21; exact hasymm f12 f21
      · rw [hp2] at f20; rw [hq₀.resolve_right fun h ↦ hloop (h ▸ f20)] at f20
        exact hno_src d a b c hab hac hbc ⟨f20, f01, f02⟩
      · rw [hp1] at f10; rw [hq₀.resolve_right fun h ↦ hloop (h ▸ f10)] at f10
        exact hno_src d a b c hab hac hbc ⟨f10, f01, f02⟩
      · rw [hp1] at f10; rw [hq₀.resolve_right fun h ↦ hloop (h ▸ f10)] at f10
        exact hno_src d a b c hab hac hbc ⟨f10, f01, f02⟩
    · rw [hqd] at f10 f20
      have hp1 := hp₁.resolve_right fun h ↦ hloop (h ▸ f10)
      have hp2 := hp₂.resolve_right fun h ↦ hloop (h ▸ f20)
      rw [hp1] at f10 f12; rw [hp2] at f20 f21
      rcases hq₁ with hq1 | hq1 <;> rcases hq₂ with hq2 | hq2
      · rw [hq1] at f21; rw [hq2] at f12; exact hasymm f12 f21
      · rw [hq2] at f02; rw [hp₀.resolve_right fun h ↦ hloop (h ▸ f02)] at f02
        exact hno_sink d a b c hab hac hbc ⟨f02, f10, f20⟩
      · rw [hq1] at f01; rw [hp₀.resolve_right fun h ↦ hloop (h ▸ f01)] at f01
        exact hno_sink d a b c hab hac hbc ⟨f01, f10, f20⟩
      · rw [hq1] at f01; rw [hp₀.resolve_right fun h ↦ hloop (h ▸ f01)] at f01
        exact hno_sink d a b c hab hac hbc ⟨f01, f10, f20⟩
  have r01 : adj (f 0) (f 4) = true := hdir 0 4 (by decide) (by decide) (by decide) (by decide)
  have r02 : adj (f 0) (f 5) = true := hdir 0 5 (by decide) (by decide) (by decide) (by decide)
  have r10 : adj (f 1) (f 3) = true := hdir 1 3 (by decide) (by decide) (by decide) (by decide)
  have r12 : adj (f 1) (f 5) = true := hdir 1 5 (by decide) (by decide) (by decide) (by decide)
  have r20 : adj (f 2) (f 3) = true := hdir 2 3 (by decide) (by decide) (by decide) (by decide)
  have r21 : adj (f 2) (f 4) = true := hdir 2 4 (by decide) (by decide) (by decide) (by decide)
  have h0 := hcases (f 6) (f 7) (f 8) d h01 h02 h12 (f 0) (f 3) (f 1) (f 4) (f 2) (f 5)
    ha0 hb0 ha1 hb1 ha2 hb2 r01 r02 r10 r12 r20 r21
  have h1 := hcases (f 7) (f 6) (f 8) d h01.symm h12 h02 (f 1) (f 4) (f 0) (f 3) (f 2) (f 5)
    ha1 hb1 ha0 hb0 ha2 hb2 r10 r12 r01 r02 r21 r20
  rw [ha0.resolve_right h0.1, hb1.resolve_right h1.2] at r01
  rw [ha1.resolve_right h1.1, hb0.resolve_right h0.2] at r10
  exact hasymm r01 r10

/-- **Tightness of the collapsible lower bound**: the `3`-chromatic collapsible mixed graph
`exLowerBoundF` achieves `turanDensityCoeff exLowerBoundF = ENNReal.ofReal (4 / 3)`. -/
theorem turanDensityCoeff_exLowerBoundF :
    turanDensityCoeff exLowerBoundF = ENNReal.ofReal (4 / 3) := by
  have hfree : ∀ t ≥ 1, exLowerBoundF.Free (exLowerBoundG.blowup t) := fun t _ hsub ↦
    not_exists_isWeakHom_exLowerBoundF (exists_isWeakHom_of_isContained_blowup hsub)
  have hG_undir : exLowerBoundG.undirEdgeCount = 0 := undirEdgeCount_eq_zero_iff.mpr rfl
  have hG_dir : exLowerBoundG.dirEdgeCount = 6 := by
    let : DecidableRel exLowerBoundG.dir.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ = true))
    rw [dirEdgeCount_eq_card_filter]; decide
  have hupper : turanDensityCoeff exLowerBoundF ≤ ENNReal.ofReal (4 / 3) := by
    rw [turanDensityCoeff_def]; refine iSup₂_le fun ρ hρ ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
    by_contra hgt; push Not at hgt
    let ε : ℝ := ((ρ : ℝ) * (3 / 4) - 1) / 2
    obtain ⟨N, hN⟩ := hρ.eventually_fintype (ε := ε) (by dsimp only [ε]; linarith)
    let t : ℕ := max N 1
    have hcard : Fintype.card (Fin 4 × Fin t) = 4 * t := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hbound := hN (Fin 4 × Fin t) (by rw [hcard]; have := le_max_left N 1; omega)
      (exLowerBoundG.blowup t) (hfree t (le_max_right N 1))
    have hα : undirDensity (exLowerBoundG.blowup t) = 0 := by
      rw [undirDensity_def, undirEdgeCount_blowup, hG_undir, mul_zero, Nat.cast_zero, zero_div]
    have hβ : (3 / 4 : ℝ) ≤ dirDensity (exLowerBoundG.blowup t) := by
      rw [dirDensity_def, dirEdgeCount_blowup, hG_dir, hcard]
      have ht1 : 1 ≤ t := le_max_right N 1
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))]
      have hchoose_le : ((4 * t).choose 2 : ℝ) ≤ 8 * (t : ℝ) ^ 2 := by
        have hnat : 2 * (4 * t).choose 2 ≤ 16 * t ^ 2 := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
          linarith [Nat.mul_le_mul_left (4 * t) (Nat.sub_le (4 * t) 1),
            show 4 * t * (4 * t) = 16 * t ^ 2 by ring]
        linarith [show (2 : ℝ) * ((4 * t).choose 2 : ℝ) ≤ 16 * (t : ℝ) ^ 2 by exact_mod_cast hnat]
      push_cast; linarith
    rw [hα, zero_add] at hbound; dsimp only [ε] at hbound
    linarith [mul_le_mul_of_nonneg_left hβ ρ.coe_nonneg]
  have hfin : turanDensityCoeff exLowerBoundF ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  obtain ⟨hlb, _⟩ := turanDensityCoeff_bounds_of_isCollapsible isCollapsible_exLowerBoundF hfin
  have hlb' : ENNReal.ofReal (4 / 3) ≤ turanDensityCoeff exLowerBoundF := by
    rw [chromaticNumber_exLowerBoundF, show (3 : ℕ∞).toNat = 3 by rfl] at hlb
    have heq : (1 : ℝ≥0∞) + ((3 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (4 / 3) := by
      rw [show (4 / 3 : ℝ) = 1 + 1 / (3 : ℝ) by norm_num,
        ENNReal.ofReal_add zero_le_one (by norm_num), ENNReal.ofReal_one, one_div,
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      norm_cast
    exact heq ▸ hlb
  exact le_antisymm hupper hlb'

/-- Counterexample showing that for `r = 3`, a `singleArcClique 4`-free mixed graph on `Fin 3`
maximizing the Turán-weighted edge count and satisfying Zykov neighborhood equivalence on all
non-adjacent pairs can admit a maximum independent set `A = {0}` whose directed-neighbor set `B`
and undirected-neighbor set `C` are both nonempty. Specifically, `singleArcClique 3` is
`singleArcClique 4`-free, maximizes `weightedEdgeCount ((Nat.choose 3 2) / turanNumber 3 3)` over
all mixed graphs on `Fin 3`, satisfies Zykov neighborhood equivalence vacuously on all non-adjacent
pairs, has maximum independent set `A = {0}` of size `1`, and has directed-neighbor set `B = {1}`
(`0 → 1`) and undirected-neighbor set `C = {2}` (`{0, 2}` undirected), both nonempty. -/
theorem singleArcClique_three_nonempty_dir_and_undir_parts :
    (singleArcClique 4).Free (singleArcClique 3) ∧
      (∀ H : MixedGraph (Fin 3),
        weightedEdgeCount ((Nat.choose 3 2 : ℝ) / (SimpleGraph.turanNumber 3 3 : ℝ)) H ≤
          weightedEdgeCount
            ((Nat.choose 3 2 : ℝ) / (SimpleGraph.turanNumber 3 3 : ℝ)) (singleArcClique 3)) ∧
      (∀ a b : Fin 3, ¬ (singleArcClique 3).Adj a b → ∀ v : Fin 3,
        ((singleArcClique 3).undir.Adj a v ↔ (singleArcClique 3).undir.Adj b v) ∧
        ((singleArcClique 3).dir.Adj a v ↔ (singleArcClique 3).dir.Adj b v) ∧
        ((singleArcClique 3).dir.Adj v a ↔ (singleArcClique 3).dir.Adj v b)) ∧
      ((singleArcClique 3).underlying.IsIndepSet ({0} : Set (Fin 3)) ∧
        ∀ I : Finset (Fin 3), (singleArcClique 3).underlying.IsIndepSet (I : Set (Fin 3)) →
          #I ≤ 1) ∧
      ({v : Fin 3 | v ∉ ({0} : Set (Fin 3)) ∧
          ∀ a ∈ ({0} : Set (Fin 3)),
            (singleArcClique 3).dir.Adj a v ∨ (singleArcClique 3).dir.Adj v a} = {1}) ∧
      ({v : Fin 3 | v ∉ ({0} : Set (Fin 3)) ∧
          ∀ a ∈ ({0} : Set (Fin 3)),
            (singleArcClique 3).undir.Adj a v} = {2}) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨φ⟩
    have hcard := Fintype.card_le_of_injective φ φ.injective
    simp at hcard
  · intro H
    have hratio : ((Nat.choose 3 2 : ℝ) / (SimpleGraph.turanNumber 3 3 : ℝ)) = 1 := by
      rw [SimpleGraph.turanNumber_three]; norm_num
    rw [hratio, weightedEdgeCount_def, weightedEdgeCount_def, one_mul, one_mul]
    have hH : H.undirEdgeCount + H.dirEdgeCount ≤ 3 := by
      simpa using H.undirEdgeCount_add_dirEdgeCount_le_choose_two
    have hG : (singleArcClique 3).undirEdgeCount + (singleArcClique 3).dirEdgeCount = 3 := by
      rw [← edgeCount_def, edgeCount_singleArcClique]; decide
    exact_mod_cast hH.trans_eq hG.symm
  · intro a b hnot v
    have hab : a = b := not_ne_iff.mp ((singleArcClique_adj 3 a b).not.mp hnot)
    subst hab; exact ⟨.rfl, .rfl, .rfl⟩
  · simp [SimpleGraph.isIndepSet_iff]
  · intro I hI
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    by_contra hxy
    exact hI hx hy hxy (by simp [hxy])
  · ext v
    fin_cases v <;> simp
  · ext v
    fin_cases v <;> simp

end Papers.arxiv_2210_12888
