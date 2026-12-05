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

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Papers.arxiv_2210_12888.Collapsibility

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An Erdős–Stone–Simonovits Analogue for Mixed Graphs

Formalizes Sections 3.2–3.3 and Theorem 1.6 of Mani and Yu, *Turán Problems for Mixed Graphs*
(`arXiv:2210.12888`), under standard Lean axioms: Zykov symmetrization and the exact finite Turán
tradeoff for $\overrightarrow{K_{r+1}}$-free mixed graphs, exact evaluation of `θ(F)` for mixed
graphs with at most one directed arc, head-tail collapsing bounds, the characterization of
`θ(F) = 1` via uncollapsibility, and the full Erdős–Stone–Simonovits analogue
(`turanDensityCoeff_ess_analogue`). Collapsibility, head-tail collapsing, and the extremal family
`M(x, n)` live in `Papers.arxiv_2210_12888.Collapsibility`; concrete sharpness examples
(Examples 3.6 and 3.9) live in `Papers.arxiv_2210_12888.ESSExamples`.

## Main declarations

- `Papers.arxiv_2210_12888.cloneVertex`,
  `Papers.arxiv_2210_12888.claim_zykov_symmetrization`,
  `Papers.arxiv_2210_12888.weightedEdgeCount_le_choose_two_of_free_singleArcClique`,
  `Papers.arxiv_2210_12888.weightedDensity_le_one_of_free_singleArcClique`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_singleArcClique`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_of_dirEdgeCount_eq_one`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_of_dirEdgeCount_le_one`
- `Papers.arxiv_2210_12888.turanDensityCoeff_bounds_headTailCollapse`,
  `Papers.arxiv_2210_12888.turanDensityCoeffReal_bounds_headTailCollapse`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_bounds_of_isCollapsible`,
  `Papers.arxiv_2210_12888.turanDensityCoeffReal_bounds_of_isCollapsible`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_eq_one_iff_isUncollapsible`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_ess_analogue`

## Source correspondence

- `arxiv_submission.tex`:
  - `\label{claim.zykovsymm}`, `\label{prop.complete-one-edge-turan}`:
    `claim_zykov_symmetrization`, `weightedEdgeCount_le_choose_two_of_free_singleArcClique`,
    `weightedDensity_le_one_of_free_singleArcClique`.
  - `\label{cor.complete-one-edge-theta}`, `\label{lem:onedirectededge}`:
    `turanDensityCoeff_singleArcClique`, `turanDensityCoeff_of_dirEdgeCount_eq_one`.
  - `\label{lem.chi-collapsion-ineq}`, `\label{mixedgraph-general}`:
    `turanDensityCoeff_bounds_headTailCollapse`,
    `turanDensityCoeffReal_bounds_headTailCollapse`, `turanDensityCoeff_eq_one_iff_isUncollapsible`,
    `turanDensityCoeff_of_dirEdgeCount_le_one`, `turanDensityCoeff_bounds_of_isCollapsible`,
    `turanDensityCoeffReal_bounds_of_isCollapsible`, `turanDensityCoeff_ess_analogue`.

## Formalization Notes

Two minor boundary/proof issues are handled cleanly without weakening any theorem:
1. In `\label{prop.complete-one-edge-turan}`, the remark that `C = ∅` when `|B| > 0` fails for
   `r ≥ 3` (refuted in `ESSExamples.lean` by `singleArcClique_three_nonempty_dir_and_undir_parts`);
   the proposition itself holds and is proved directly via non-adjacency transitivity.
2. In `\label{lem.chi-collapsion-ineq}` and `\label{mixedgraph-general}`(iii)–(iv), collapsible
   graphs with `χ(F) ≤ 2` divide by `0` in `ℝ`; using `ℝ≥0∞` preserves the exact bound
   unconditionally, with real-valued forms stated under `3 ≤ χ(F)`.
-/

public section

namespace Papers.arxiv_2210_12888

open Combinatorics Combinatorics.MixedGraph Filter Finset Function
open scoped Combinatorics.MixedGraph ENNReal NNReal SimpleGraph

section SingleDirectedEdge

/-- Replaces vertex `a` in a mixed graph `G` by a non-adjacent clone of vertex `b`: all edges and
arcs not incident to `a` are unchanged, `a` is non-adjacent to `b`, and for `v ∉ {a, b}`, the edge
relation between `a` and `v` matches that between `b` and `v`. -/
def cloneVertex {V : Type*} [DecidableEq V] (G : MixedGraph V) (a b : V) : MixedGraph V where
  undir :=
    { Adj := fun u v ↦
        if u = a then (if v = a ∨ v = b then False else G.undir.Adj b v)
        else if v = a then (if u = b then False else G.undir.Adj u b)
        else G.undir.Adj u v
      symm := ⟨fun u v h ↦ by
        by_cases hua : u = a <;> by_cases hva : v = a <;> by_cases hub : u = b <;>
          by_cases hvb : v = b <;> simp_all [SimpleGraph.adj_comm]⟩
      loopless := ⟨fun u h ↦ by by_cases hua : u = a <;> simp_all⟩ }
  dir :=
    ⟨fun u v ↦
      if u = a then (if v = a ∨ v = b then False else G.dir.Adj b v)
      else if v = a then (if u = b then False else G.dir.Adj u b)
      else G.dir.Adj u v⟩
  isOriented_dir := fun u v h₁ h₂ ↦ by
    by_cases hua : u = a <;> by_cases hva : v = a <;> by_cases hub : u = b <;>
      by_cases hvb : v = b <;> simp_all [G.dir_asymm]
  disjoint_undir_dir := fun u v hu hd ↦ by
    by_cases hua : u = a <;> by_cases hva : v = a <;> by_cases hub : u = b <;>
      by_cases hvb : v = b <;> simp_all [G.not_dir_adj_of_undir_adj]

private lemma cloneVertex_self {V : Type*} [DecidableEq V] (G : MixedGraph V) (a : V) :
    cloneVertex G a a = G := by
  ext u v <;> (by_cases hua : u = a <;> by_cases hva : v = a <;> simp [cloneVertex, hua, hva])

private lemma cloneVertex_not_adj_self {V : Type*} [DecidableEq V] (G : MixedGraph V) (a b : V) :
    ¬ (cloneVertex G a b).Adj a b := by simp [cloneVertex, adj_iff]

private lemma cloneVertex_same_neighborhood {V : Type*} [DecidableEq V] (G : MixedGraph V)
    {a b : V} (hnot : ¬ G.Adj a b) (v : V) :
    ((cloneVertex G a b).undir.Adj a v ↔ (cloneVertex G a b).undir.Adj b v) ∧
      ((cloneVertex G a b).dir.Adj a v ↔ (cloneVertex G a b).dir.Adj b v) ∧
      ((cloneVertex G a b).dir.Adj v a ↔ (cloneVertex G a b).dir.Adj v b) := by
  have hba_u : ¬ G.undir.Adj b a := fun h ↦ hnot (.of_undir h.symm)
  have hab_d2 : ¬ G.dir.Adj b a := fun h ↦ hnot (.of_dir_symm h)
  by_cases hva : v = a <;> by_cases hvb : v = b <;>
    simp [cloneVertex, hva, hvb, hba_u, hab_d2]

private lemma cloneVertex_free_singleArcClique {V : Type*} [DecidableEq V] {G : MixedGraph V}
    {r : ℕ} (hfree : (singleArcClique r).Free G) (a b : V) :
    (singleArcClique r).Free (cloneVertex G a b) := by
  by_cases hab : a = b
  · rwa [hab, cloneVertex_self]
  · rintro ⟨φ⟩; apply hfree
    have hcv_adj : ∀ u v : V, u ≠ a → v ≠ a → (cloneVertex G a b).Adj u v → G.Adj u v :=
      fun _ _ hua hva h ↦ by simpa [cloneVertex, adj_iff, hua, hva] using h
    have hcv_adj_a : ∀ v : V, v ≠ a → v ≠ b → (cloneVertex G a b).Adj a v → G.Adj b v :=
      fun _ hva hvb h ↦ by simpa [cloneVertex, adj_iff, hva, hvb] using h
    have hcv_dir : ∀ u v : V, u ≠ a → v ≠ a → (cloneVertex G a b).dir.Adj u v → G.dir.Adj u v :=
      fun _ _ hua hva h ↦ by simpa [cloneVertex, hua, hva] using h
    have hcv_dir_a : ∀ v : V, v ≠ a → v ≠ b → (cloneVertex G a b).dir.Adj a v → G.dir.Adj b v :=
      fun _ hva hvb h ↦ by simpa [cloneVertex, hva, hvb] using h
    have hcv_dir_a' : ∀ u : V, u ≠ a → u ≠ b → (cloneVertex G a b).dir.Adj u a → G.dir.Adj u b :=
      fun _ hua hub h ↦ by simpa [cloneVertex, hua, hub] using h
    by_cases ha : ∃ x, φ x = a
    · obtain ⟨x₀, hx₀⟩ := ha
      have hnb : ∀ y, φ y ≠ b := fun y hy ↦ by
        by_cases hxy : x₀ = y
        · subst hxy; exact hab (hx₀.symm.trans hy)
        · have hadj := φ.map_adj ((singleArcClique_adj r x₀ y).mpr hxy)
          rw [hx₀, hy] at hadj; exact cloneVertex_not_adj_self G a b hadj
      let f : Fin r → V := fun x ↦ if x = x₀ then b else φ x
      have hf_inj : Injective f := fun x y hxy ↦ by
        dsimp only [f] at hxy; split_ifs at hxy with hx hy hy
        · exact hx.trans hy.symm
        · exact absurd hxy.symm (hnb y)
        · exact absurd hxy (hnb x)
        · exact φ.injective hxy
      have hne_a : ∀ x, x ≠ x₀ → φ x ≠ a := fun x hx h ↦ hx (φ.injective (h.trans hx₀.symm))
      refine isContained_iff_exists_injective.mpr ⟨f, hf_inj, fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
      · have hadj := φ.map_undir hxy; have hne := (singleArcClique r).ne_of_undir_adj hxy
        dsimp only [f]; split_ifs with hx hy hy
        · exact absurd (hx.trans hy.symm) hne
        · subst hx; rw [hx₀] at hadj; exact hcv_adj_a (φ y) (hne_a y hne.symm) (hnb y) hadj
        · subst hy; rw [hx₀] at hadj
          exact G.adj_symm (hcv_adj_a (φ x) (hne_a x hne) (hnb x) (adj_symm _ hadj))
        · exact hcv_adj (φ x) (φ y) (hne_a x hx) (hne_a y hy) hadj
      · have hadj := φ.map_dir hxy; have hne := (singleArcClique r).ne_of_dir_adj hxy
        dsimp only [f]; split_ifs with hx hy hy
        · exact absurd (hx.trans hy.symm) hne
        · subst hx; rw [hx₀] at hadj; exact hcv_dir_a (φ y) (hne_a y hne.symm) (hnb y) hadj
        · subst hy; rw [hx₀] at hadj; exact hcv_dir_a' (φ x) (hne_a x hne) (hnb x) hadj
        · exact hcv_dir (φ x) (φ y) (hne_a x hx) (hne_a y hy) hadj
    · push Not at ha
      exact isContained_iff_exists_injective.mpr ⟨φ, φ.injective,
        fun x y hxy ↦ hcv_adj (φ x) (φ y) (ha x) (ha y) (φ.map_undir hxy),
        fun x y hxy ↦ hcv_dir (φ x) (φ y) (ha x) (ha y) (φ.map_dir hxy)⟩

private noncomputable def edgeWeight {V : Type*} (ρ : ℝ) (G : MixedGraph V) (u v : V) : ℝ := by
  classical
  exact if G.undir.Adj u v then 1 else if G.dir.Adj u v ∨ G.dir.Adj v u then ρ else 0

private lemma edgeWeight_symm {V : Type*} (ρ : ℝ) (G : MixedGraph V) (u v : V) :
    edgeWeight ρ G u v = edgeWeight ρ G v u := by
  classical simp only [edgeWeight, SimpleGraph.adj_comm, or_comm]

private lemma edgeWeight_eq_zero_of_not_adj {V : Type*} (ρ : ℝ) (G : MixedGraph V) {u v : V}
    (hnot : ¬ G.Adj u v) : edgeWeight ρ G u v = 0 := by
  classical
  simp [edgeWeight, show ¬ G.undir.Adj u v from fun h ↦ hnot (.of_undir h),
    show ¬ G.dir.Adj u v from fun h ↦ hnot (.of_dir h),
    show ¬ G.dir.Adj v u from fun h ↦ hnot (.of_dir_symm h)]

private lemma sum_edgeWeight_eq_weightedDegree {V : Type*} [Fintype V] (ρ : ℝ) (G : MixedGraph V)
    (u : V) : ∑ v : V, edgeWeight ρ G u v = weightedDegree ρ G u := by
  classical
  have hterm : ∀ v : V, edgeWeight ρ G u v =
      (if G.undir.Adj u v then (1 : ℝ) else 0) +
        ρ * (if G.dir.Adj u v ∨ G.dir.Adj v u then (1 : ℝ) else 0) := fun v ↦ by
    by_cases hu : G.undir.Adj u v
    · have hd : ¬ (G.dir.Adj u v ∨ G.dir.Adj v u) := fun h ↦
        h.elim (G.not_dir_adj_of_undir_adj hu) (G.not_dir_adj_symm_of_undir_adj hu)
      simp [edgeWeight, hu, hd]
    · by_cases hd : G.dir.Adj u v ∨ G.dir.Adj v u <;> simp [edgeWeight, hu, hd]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hu : (∑ v : V, if G.undir.Adj u v then (1 : ℝ) else 0) = (G.undirDegree u : ℝ) := by
    rw [← undirDegreeOn_univ G u, undirDegreeOn_eq_card_filter, card_filter, Nat.cast_sum]; simp
  have hd : (∑ v : V, if G.dir.Adj u v ∨ G.dir.Adj v u then (1 : ℝ) else 0) =
      (G.dirDegree u : ℝ) := by
    rw [← dirDegreeOn_univ G u, dirDegreeOn_eq_card_filter, card_filter, Nat.cast_sum]; simp
  rw [hu, hd, weightedDegree_def]

private lemma weightedEdgeCount_cloneVertex_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : ℝ) (G : MixedGraph V) {a b : V} (hnot : ¬ G.Adj a b) :
    weightedEdgeCount ρ (cloneVertex G a b) =
      weightedEdgeCount ρ G + weightedDegree ρ G b - weightedDegree ρ G a := by
  classical
  by_cases hab : a = b
  · rw [hab, cloneVertex_self]; ring
  · have h_ev : ∀ v : V, edgeWeight ρ (cloneVertex G a b) a v = edgeWeight ρ G b v := fun v ↦ by
      by_cases hva : v = a
      · rw [hva, edgeWeight_eq_zero_of_not_adj ρ _ (adj_loopless _ a),
          edgeWeight_eq_zero_of_not_adj ρ G (fun h ↦ hnot (G.adj_symm h))]
      · by_cases hvb : v = b
        · rw [hvb, edgeWeight_eq_zero_of_not_adj ρ _ (cloneVertex_not_adj_self G a b),
            edgeWeight_eq_zero_of_not_adj ρ G (G.adj_loopless b)]
        · simp [edgeWeight, cloneVertex, hva, hvb]
    have h_ev' : ∀ u v : V, u ≠ a → v ≠ a →
        edgeWeight ρ (cloneVertex G a b) u v = edgeWeight ρ G u v :=
      fun _ _ hu hv ↦ by simp [edgeWeight, cloneVertex, hu, hv]
    have h2 : 2 * weightedEdgeCount ρ (cloneVertex G a b) =
        2 * weightedEdgeCount ρ G + 2 * weightedDegree ρ G b - 2 * weightedDegree ρ G a := by
      rw [← sum_weightedDegree, ← sum_weightedDegree]
      simp_rw [← sum_edgeWeight_eq_weightedDegree]
      have hsplit1 := (Finset.add_sum_erase univ
        (fun x ↦ ∑ v : V, edgeWeight ρ (cloneVertex G a b) x v) (mem_univ a)).symm
      have hsplit2 := (Finset.add_sum_erase univ
        (fun x ↦ ∑ v : V, edgeWeight ρ G x v) (mem_univ a)).symm
      have hrow_a : ∑ v : V, edgeWeight ρ (cloneVertex G a b) a v =
          ∑ v : V, edgeWeight ρ G b v := Finset.sum_congr rfl fun v _ ↦ h_ev v
      have hrest : ∑ u ∈ univ.erase a, ∑ v : V, edgeWeight ρ (cloneVertex G a b) u v =
          (∑ u ∈ univ.erase a, ∑ v : V, edgeWeight ρ G u v) +
            (∑ u ∈ univ.erase a, edgeWeight ρ G b u) -
            (∑ u ∈ univ.erase a, edgeWeight ρ G a u) := by
        have hterm : ∀ u ∈ univ.erase a,
            (∑ v : V, edgeWeight ρ (cloneVertex G a b) u v) =
              (∑ v : V, edgeWeight ρ G u v) + edgeWeight ρ G b u - edgeWeight ρ G a u := by
          intro u hu; have hua : u ≠ a := (mem_erase.mp hu).1
          have hs1 := (Finset.add_sum_erase univ
            (fun v ↦ edgeWeight ρ (cloneVertex G a b) u v) (mem_univ a)).symm
          have hs2 := (Finset.add_sum_erase univ (fun v ↦ edgeWeight ρ G u v) (mem_univ a)).symm
          have hsum_eq : ∑ v ∈ univ.erase a, edgeWeight ρ (cloneVertex G a b) u v =
              ∑ v ∈ univ.erase a, edgeWeight ρ G u v :=
            Finset.sum_congr rfl fun v hv ↦ h_ev' u v hua (mem_erase.mp hv).1
          have hua_eq : edgeWeight ρ (cloneVertex G a b) u a = edgeWeight ρ G b u := by
            rw [edgeWeight_symm, h_ev u]
          linarith [edgeWeight_symm ρ G u a]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hb_sum : ∑ u ∈ univ.erase a, edgeWeight ρ G b u = ∑ v : V, edgeWeight ρ G b v := by
        rw [← Finset.add_sum_erase univ (fun v ↦ edgeWeight ρ G b v) (mem_univ a),
          edgeWeight_eq_zero_of_not_adj ρ G (fun h ↦ hnot (G.adj_symm h)), zero_add]
      have ha_sum : ∑ u ∈ univ.erase a, edgeWeight ρ G a u = ∑ v : V, edgeWeight ρ G a v := by
        rw [← Finset.add_sum_erase univ (fun v ↦ edgeWeight ρ G a v) (mem_univ a),
          edgeWeight_eq_zero_of_not_adj ρ G (G.adj_loopless a), zero_add]
      linarith
    linarith

/-- **Zykov symmetrization for mixed graphs**: if `a` and `b` are non-adjacent in a finite
`singleArcClique (r + 1)`-free mixed graph `G`, then for any `ρ : ℝ` there exists a
`singleArcClique (r + 1)`-free mixed graph `G'` on the same vertex set in which `a` and `b` have
identical mixed neighborhoods and `weightedEdgeCount ρ G' ≥ weightedEdgeCount ρ G`. -/
theorem claim_zykov_symmetrization {V : Type*} [Fintype V] {r : ℕ} (ρ : ℝ)
    (G : MixedGraph V) (hfree : (singleArcClique (r + 1)).Free G)
    {a b : V} (hnot : ¬ G.Adj a b) :
    ∃ G' : MixedGraph V,
      (singleArcClique (r + 1)).Free G' ∧
      (∀ v, (G'.undir.Adj a v ↔ G'.undir.Adj b v) ∧
        (G'.dir.Adj a v ↔ G'.dir.Adj b v) ∧ (G'.dir.Adj v a ↔ G'.dir.Adj v b)) ∧
      weightedEdgeCount ρ G ≤ weightedEdgeCount ρ G' := by
  classical
  rcases le_total (weightedDegree ρ G a) (weightedDegree ρ G b) with hle | hle
  · exact ⟨cloneVertex G a b, cloneVertex_free_singleArcClique hfree a b,
      cloneVertex_same_neighborhood G hnot, by
      rw [weightedEdgeCount_cloneVertex_of_not_adj ρ G hnot]; linarith⟩
  · have hnot' : ¬ G.Adj b a := fun h ↦ hnot (G.adj_symm h)
    exact ⟨cloneVertex G b a, cloneVertex_free_singleArcClique hfree b a, fun v ↦
      let ⟨h1, h2, h3⟩ := cloneVertex_same_neighborhood G hnot' v; ⟨h1.symm, h2.symm, h3.symm⟩,
      by rw [weightedEdgeCount_cloneVertex_of_not_adj ρ G hnot']; linarith⟩

private lemma weightedDegree_cloneVertex_of_not_adj_pair {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : ℝ) (G : MixedGraph V) {s t : V} (hst : ¬ G.Adj s t) :
    weightedDegree ρ (cloneVertex G t s) s = weightedDegree ρ G s := by
  classical
  simp_rw [← sum_edgeWeight_eq_weightedDegree]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hvt : v = t
  · rw [hvt, edgeWeight_eq_zero_of_not_adj ρ _
        (fun h ↦ cloneVertex_not_adj_self G t s (adj_symm _ h)),
      edgeWeight_eq_zero_of_not_adj ρ G hst]
  · by_cases hst_eq : s = t
    · rw [hst_eq, cloneVertex_self]
    · simp [edgeWeight, cloneVertex, hvt, hst_eq]

private lemma weightedDegree_cloneVertex_of_adj_third {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : ℝ) (G : MixedGraph V) {s t u : V} (hsu : ¬ G.Adj s u) (htu : G.Adj t u) :
    weightedDegree ρ (cloneVertex G t s) u = weightedDegree ρ G u - edgeWeight ρ G u t := by
  classical
  have hut_ne : u ≠ t := (G.ne_of_adj htu).symm
  simp_rw [← sum_edgeWeight_eq_weightedDegree]
  have hs1 := (Finset.add_sum_erase univ
    (fun v ↦ edgeWeight ρ (cloneVertex G t s) u v) (mem_univ t)).symm
  have hs2 := (Finset.add_sum_erase univ (fun v ↦ edgeWeight ρ G u v) (mem_univ t)).symm
  have hrest : ∑ v ∈ univ.erase t, edgeWeight ρ (cloneVertex G t s) u v =
      ∑ v ∈ univ.erase t, edgeWeight ρ G u v :=
    Finset.sum_congr rfl fun v hv ↦ by simp [edgeWeight, cloneVertex, hut_ne, (mem_erase.mp hv).1]
  have hut_zero : edgeWeight ρ (cloneVertex G t s) u t = 0 := by
    have hus : ¬ G.Adj u s := fun h ↦ hsu (G.adj_symm h)
    refine edgeWeight_eq_zero_of_not_adj ρ _ ?_
    by_cases hus_eq : u = s
    · subst hus_eq; exact fun h ↦ cloneVertex_not_adj_self G t u (adj_symm _ h)
    · simp [cloneVertex, adj_iff, hut_ne, hus_eq,
        show ¬ G.undir.Adj u s from fun h ↦ hus (.of_undir h),
        show ¬ G.dir.Adj u s from fun h ↦ hus (.of_dir h),
        show ¬ G.dir.Adj s u from fun h ↦ hus (.of_dir_symm h)]
  linarith

private lemma turanNumber_pos_of_two_le {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) :
    0 < SimpleGraph.turanNumber n r := by
  have h01 : (SimpleGraph.turanGraph n r).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [SimpleGraph.turanGraph_adj]
    simp [Nat.mod_eq_of_lt (by omega : 0 < r), Nat.mod_eq_of_lt (by omega : 1 < r)]
  exact Finset.card_pos.mpr ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), SimpleGraph.mem_edgeFinset.mpr h01⟩

/-- **Exact finite Turán tradeoff for `singleArcClique (r + 1)` (weighted edge-count form)**:
for `2 ≤ r ≤ n` and every `singleArcClique (r + 1)`-free mixed graph `G` on `Fin n`,
`weightedEdgeCount ((n.choose 2 : ℝ) / (SimpleGraph.turanNumber n r : ℝ)) G ≤ n.choose 2`. -/
theorem weightedEdgeCount_le_choose_two_of_free_singleArcClique {n r : ℕ} (hr : 2 ≤ r)
    (hrn : r ≤ n) (G : MixedGraph (Fin n)) (hfree : (singleArcClique (r + 1)).Free G) :
    weightedEdgeCount ((n.choose 2 : ℝ) / (SimpleGraph.turanNumber n r : ℝ)) G ≤
      (n.choose 2 : ℝ) := by
  classical
  let ρ : ℝ := (n.choose 2 : ℝ) / (SimpleGraph.turanNumber n r : ℝ)
  have ht_pos : (0 : ℝ) < (SimpleGraph.turanNumber n r : ℝ) :=
    Nat.cast_pos.mpr (turanNumber_pos_of_two_le hr hrn)
  have ht_le : (SimpleGraph.turanNumber n r : ℝ) ≤ (n.choose 2 : ℝ) := by
    exact_mod_cast (by simpa [Fintype.card_fin] using
      (SimpleGraph.turanGraph n r).card_edgeFinset_le_card_choose_two :
      SimpleGraph.turanNumber n r ≤ n.choose 2)
  have hρ1 : 1 ≤ ρ := (one_le_div ht_pos).mpr ht_le
  let FreeSet : Finset (MixedGraph (Fin n)) := univ.filter fun H ↦ (singleArcClique (r + 1)).Free H
  have hG_mem : G ∈ FreeSet := mem_filter.mpr ⟨mem_univ G, hfree⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image FreeSet (fun H ↦ weightedEdgeCount ρ H)
    ⟨G, hG_mem⟩
  have hM_free : (singleArcClique (r + 1)).Free M := (mem_filter.mp hM_mem).2
  suffices hM_bound : weightedEdgeCount ρ M ≤ (n.choose 2 : ℝ) from
    (hM_max G hG_mem).trans hM_bound
  have hdeg_eq : ∀ {a b : Fin n}, ¬ M.Adj a b → weightedDegree ρ M a = weightedDegree ρ M b := by
    intro a b hnot
    have hle1 := hM_max (cloneVertex M a b)
      (mem_filter.mpr ⟨mem_univ _, cloneVertex_free_singleArcClique hM_free a b⟩)
    rw [weightedEdgeCount_cloneVertex_of_not_adj ρ M hnot] at hle1
    have hnot' : ¬ M.Adj b a := fun h ↦ hnot (M.adj_symm h)
    have hle2 := hM_max (cloneVertex M b a)
      (mem_filter.mpr ⟨mem_univ _, cloneVertex_free_singleArcClique hM_free b a⟩)
    rw [weightedEdgeCount_cloneVertex_of_not_adj ρ M hnot'] at hle2
    linarith
  have hnot_trans : ∀ {t s u : Fin n}, ¬ M.Adj t s → ¬ M.Adj s u → ¬ M.Adj t u := by
    intro t s u hts hsu htu
    have hst : ¬ M.Adj s t := fun h ↦ hts (M.adj_symm h)
    let M₁ := cloneVertex M t s
    have hM₁_free : (singleArcClique (r + 1)).Free M₁ :=
      cloneVertex_free_singleArcClique hM_free t s
    have hM₁_w : weightedEdgeCount ρ M₁ = weightedEdgeCount ρ M := by
      rw [weightedEdgeCount_cloneVertex_of_not_adj ρ M hts, hdeg_eq hts]; ring
    have hM₁_not_us : ¬ M₁.Adj u s := by
      have hut : u ≠ t := (M.ne_of_adj htu).symm
      have hst_ne : s ≠ t := fun h ↦ hsu (h ▸ htu)
      simpa [M₁, cloneVertex, adj_iff, hut, hst_ne] using fun h ↦ hsu (M.adj_symm h)
    let M₂ := cloneVertex M₁ u s
    have hM₂_free : (singleArcClique (r + 1)).Free M₂ :=
      cloneVertex_free_singleArcClique hM₁_free u s
    have hM₂_w : weightedEdgeCount ρ M₂ = weightedEdgeCount ρ M + edgeWeight ρ M u t := by
      rw [weightedEdgeCount_cloneVertex_of_not_adj ρ M₁ hM₁_not_us, hM₁_w,
        weightedDegree_cloneVertex_of_not_adj_pair ρ M hst,
        weightedDegree_cloneVertex_of_adj_third ρ M hsu htu, hdeg_eq hsu]; ring
    have hw_pos : 0 < edgeWeight ρ M u t := by
      rcases (M.adj_iff u t).mp (M.adj_symm htu) with hu | hd | hd
      · simp [edgeWeight, hu]
      · simp [edgeWeight, M.not_undir_adj_of_dir_adj hd, hd]; linarith
      · simp [edgeWeight, M.not_undir_adj_of_dir_adj_symm hd, hd]; linarith
    linarith [hM_max M₂ (mem_filter.mpr ⟨mem_univ _, hM₂_free⟩)]
  by_cases hdir : ∃ u v : Fin n, M.dir.Adj u v
  · obtain ⟨u₀, v₀, huv₀⟩ := hdir
    have hcf : M.underlying.CliqueFree (r + 1) := by
      intro S hS
      have hclq_contains : ∀ T : Finset (Fin n), #T = r + 1 →
          (∀ x ∈ T, ∀ y ∈ T, x ≠ y → M.Adj x y) →
          (∃ x ∈ T, ∃ y ∈ T, M.dir.Adj x y) → False := by
        intro T hTcard hTclq ⟨x₁, hx₁, y₁, hy₁, hxy₁⟩
        have hne₁ : x₁ ≠ y₁ := M.ne_of_dir_adj hxy₁
        let T' := (T.erase x₁).erase y₁
        have hT'_card : #T' = r - 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hne₁.symm, hy₁⟩), card_erase_of_mem hx₁, hTcard]
          omega
        let eT' : Fin (r - 1) ≃ T' := (Fintype.equivFinOfCardEq (by simpa using hT'_card)).symm
        let f : Fin (r + 1) → Fin n := fun i ↦
          if h0 : i.val = 0 then x₁ else if h1 : i.val = 1 then y₁
          else (eT' ⟨i.val - 2, by omega⟩).1
        have hf_mem : ∀ i : Fin (r + 1), f i ∈ T := fun i ↦ by
          dsimp only [f]; split_ifs
          exacts [hx₁, hy₁, mem_of_mem_erase (mem_of_mem_erase (eT' ⟨i.val - 2, by omega⟩).2)]
        have hf_inj : Injective f := fun i j hij ↦ by
          dsimp only [f] at hij; split_ifs at hij with hi0 hj0 hj1 hi1 hj0' hj1' hj0'' hj1''
          · exact Fin.ext (hi0.trans hj0.symm)
          · exact (hne₁ hij).elim
          · exact absurd hij.symm (mem_erase.mp (mem_of_mem_erase (eT' _).2)).1
          · exact (hne₁ hij.symm).elim
          · exact Fin.ext (hi1.trans hj1'.symm)
          · exact absurd hij.symm (mem_erase.mp (eT' _).2).1
          · exact absurd hij (mem_erase.mp (mem_of_mem_erase (eT' _).2)).1
          · exact absurd hij (mem_erase.mp (eT' _).2).1
          · have hval := congrArg Fin.val (eT'.injective (Subtype.ext hij))
            dsimp only at hval; exact Fin.ext (by omega)
        refine hM_free (isContained_iff_exists_injective.mpr ⟨f, hf_inj,
          fun i j hij ↦ hTclq (f i) (hf_mem i) (f j) (hf_mem j) (hf_inj.ne hij.1),
          fun i j hij ↦ ?_⟩)
        rw [singleArcClique_dir_adj] at hij
        rw [show f i = x₁ by dsimp only [f]; split_ifs <;> omega,
          show f j = y₁ by dsimp only [f]; split_ifs <;> omega]; exact hxy₁
      have hreplace : ∀ (A : Finset (Fin n)) (z : Fin n), #A = r + 1 →
          (∀ x ∈ A, ∀ y ∈ A, x ≠ y → M.Adj x y) →
          ∀ (p : Option (Fin n)), (∀ u, p = some u → u ∈ A ∧ M.Adj u z) →
          ∃ A' : Finset (Fin n), z ∈ A' ∧ #A' = r + 1 ∧
            (∀ x ∈ A', ∀ y ∈ A', x ≠ y → M.Adj x y) ∧
            (∀ u, p = some u → u ∈ A') := by
        intro A z hAcard hAclq p hp
        by_cases hnad : ∃ w ∈ A, ¬ M.Adj w z
        · obtain ⟨w, hwA, hnot_wz⟩ := hnad
          refine ⟨insert z (A.erase w), mem_insert_self _ _, ?_, ?_, fun u hu ↦
            mem_insert_of_mem (mem_erase.mpr ⟨fun h ↦ hnot_wz (h ▸ (hp u hu).2), (hp u hu).1⟩)⟩
          · have hz_not : z ∉ A.erase w := fun hz ↦ by
              rcases mem_erase.mp hz with ⟨hzw, hzA⟩
              exact hnot_wz (hAclq w hwA z hzA hzw.symm)
            rw [card_insert_of_notMem hz_not, card_erase_of_mem hwA, hAcard]; omega
          · intro x hx y hy hxy
            rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
            · exact (hxy rfl).elim
            · rcases mem_erase.mp hy' with ⟨hyw, hyA⟩
              by_contra hnot_zy; exact hnot_trans hnot_wz hnot_zy (hAclq w hwA y hyA hyw.symm)
            · rcases mem_erase.mp hx' with ⟨hxw, hxA⟩
              by_contra hnot_xz
              exact hnot_trans hnot_xz (fun h ↦ hnot_wz (M.adj_symm h)) (hAclq x hxA w hwA hxw)
            · exact hAclq x (mem_of_mem_erase hx') y (mem_of_mem_erase hy') hxy
        · push Not at hnad
          have hex_w : ∃ w ∈ A, ∀ u, p = some u → w ≠ u := by
            cases p with
            | none =>
              obtain ⟨w, hwA⟩ := Finset.card_pos.mp (by omega : 0 < #A)
              exact ⟨w, hwA, fun _ h ↦ by cases h⟩
            | some u =>
              obtain ⟨w, hw⟩ := Finset.card_pos.mp
                (by rw [card_erase_of_mem (hp u rfl).1, hAcard]; omega : 0 < #(A.erase u))
              rcases mem_erase.mp hw with ⟨hwu, hwA⟩
              exact ⟨w, hwA, fun _ h ↦ by cases h; exact hwu⟩
          obtain ⟨w, hwA, hwp⟩ := hex_w
          have hz_not : z ∉ A := fun hzA ↦ M.adj_loopless z (hnad z hzA)
          refine ⟨insert z (A.erase w), mem_insert_self _ _, ?_, ?_,
            fun u hu ↦ mem_insert_of_mem (mem_erase.mpr ⟨(hwp u hu).symm, (hp u hu).1⟩)⟩
          · rw [card_insert_of_notMem (fun h ↦ hz_not (mem_of_mem_erase h)),
              card_erase_of_mem hwA, hAcard]; omega
          · intro x hx y hy hxy
            rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
            · exact (hxy rfl).elim
            · exact M.adj_symm (hnad y (mem_of_mem_erase hy'))
            · exact hnad x (mem_of_mem_erase hx')
            · exact hAclq x (mem_of_mem_erase hx') y (mem_of_mem_erase hy') hxy
      obtain ⟨S₁, hu₀S₁, hS₁card, hS₁clq, _⟩ :=
        hreplace S u₀ hS.2 (fun x hx y hy hxy ↦ hS.1 hx hy hxy) none (fun _ h ↦ by cases h)
      obtain ⟨S₂, hv₀S₂, hS₂card, hS₂clq, hkeep⟩ :=
        hreplace S₁ v₀ hS₁card hS₁clq (some u₀) (fun _ h ↦ by cases h; exact ⟨hu₀S₁, .of_dir huv₀⟩)
      exact hclq_contains S₂ hS₂card hS₂clq ⟨u₀, hkeep u₀ rfl, v₀, hv₀S₂, huv₀⟩
    have hcard_le : M.edgeCount ≤ SimpleGraph.turanNumber n r := by
      rw [← M.card_edgeFinset_underlying_eq_edgeCount]
      simpa [Fintype.card_fin] using hcf.card_edgeFinset_le
    have hmul_le : weightedEdgeCount ρ M ≤ ρ * (M.edgeCount : ℝ) := by
      rw [weightedEdgeCount_def, edgeCount_def, Nat.cast_add]
      nlinarith [Nat.cast_nonneg (α := ℝ) M.undirEdgeCount]
    have hbound : ρ * (M.edgeCount : ℝ) ≤ (n.choose 2 : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left
        (show (M.edgeCount : ℝ) ≤ (SimpleGraph.turanNumber n r : ℝ) by exact_mod_cast hcard_le)
        (show 0 ≤ ρ by linarith)
      rwa [show ρ * (SimpleGraph.turanNumber n r : ℝ) = (n.choose 2 : ℝ) by
        dsimp only [ρ]; exact div_mul_cancel₀ _ ht_pos.ne'] at h2
    exact hmul_le.trans hbound
  · have hdir0 : M.dirEdgeCount = 0 := by
      by_contra hne; exact hdir (dirEdgeCount_pos_iff.mp (Nat.pos_of_ne_zero hne))
    rw [weightedEdgeCount_def, hdir0, Nat.cast_zero, mul_zero, add_zero]
    have hle : M.undirEdgeCount ≤ n.choose 2 := by
      have := M.undirEdgeCount_add_dirEdgeCount_le_choose_two
      rw [Fintype.card_fin] at this; omega
    exact_mod_cast hle

/-- **Exact finite Turán density tradeoff for `singleArcClique (r + 1)`**: for `2 ≤ r ≤ n` and
every `singleArcClique (r + 1)`-free mixed graph `G` on `Fin n`,
`undirDensity G + ((n.choose 2 : ℝ) / (SimpleGraph.turanNumber n r : ℝ)) * dirDensity G ≤ 1`. -/
theorem weightedDensity_le_one_of_free_singleArcClique {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n)
    (G : MixedGraph (Fin n)) (hfree : (singleArcClique (r + 1)).Free G) :
    undirDensity G +
        ((n.choose 2 : ℝ) / (SimpleGraph.turanNumber n r : ℝ)) * dirDensity G ≤ 1 := by
  have hpos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [← weightedDensity_eq, weightedDensity_def, Fintype.card_fin, div_le_one hpos]
  exact weightedEdgeCount_le_choose_two_of_free_singleArcClique hr hrn G hfree

/-- **Turán density coefficient of `singleArcClique r`**: for every `r ≥ 3`,
`turanDensityCoeff (singleArcClique r) = ENNReal.ofReal (1 + 1 / (r - 2))`. -/
theorem turanDensityCoeff_singleArcClique {r : ℕ} (hr : 3 ≤ r) :
    turanDensityCoeff (singleArcClique r) = ENNReal.ofReal (1 + 1 / ((r : ℝ) - 2)) := by
  have hr2 : (0 : ℝ) < (r : ℝ) - 2 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hupper :
      turanDensityCoeff (singleArcClique r) ≤ ENNReal.ofReal (1 + 1 / ((r : ℝ) - 2)) := by
    refine (turanDensityCoeff_le_ofSimpleGraph_underlying (singleArcClique r)).trans_eq ?_
    rw [underlying_singleArcClique]
    exact turanDensityCoeff_ofSimpleGraph_of_three_le_chromaticNumber
      (⊤ : SimpleGraph (Fin r)) hr (by simp)
  apply le_antisymm hupper
  refine ofReal_le_turanDensityCoeff fun ε hε ↦ ?_
  let ρ : ℝ := 1 + 1 / ((r : ℝ) - 2)
  have hρ_eq : ρ = ((r : ℝ) - 1) / ((r : ℝ) - 2) := by
    dsimp only [ρ]; field_simp [hr2.ne']; ring
  let N₀ : ℕ := max r (⌈1 / ε⌉₊ + 2)
  filter_upwards [eventually_ge_atTop N₀] with n hn G hfree
  have hr_le_n : r ≤ n := (le_max_left r (⌈1 / ε⌉₊ + 2)).trans hn
  have hfree' : (singleArcClique ((r - 1) + 1)).Free G := by rwa [Nat.sub_add_cancel (by omega)]
  have hfin := weightedDensity_le_one_of_free_singleArcClique (by omega) (by omega) G hfree'
  have ht_pos : (0 : ℝ) < (SimpleGraph.turanNumber n (r - 1) : ℝ) :=
    Nat.cast_pos.mpr (turanNumber_pos_of_two_le (by omega) (by omega))
  have hchoose_eq : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hreal : (2 : ℝ) * (n.choose 2 : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hreal
  have htur_ub : (2 : ℝ) * ((r : ℝ) - 1) * (SimpleGraph.turanNumber n (r - 1) : ℝ) ≤
      ((r : ℝ) - 2) * (n : ℝ) ^ 2 := by
    have hreal : ((2 * (r - 1) * SimpleGraph.turanNumber n (r - 1) : ℕ) : ℝ) ≤
        (((r - 1 - 1) * n ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast SimpleGraph.mul_turanNumber_le (n := n) (r := r - 1)
    have hsub2 : ((r - 1 - 1 : ℕ) : ℝ) = (r : ℝ) - 2 := by
      rw [show r - 1 - 1 = r - 2 by omega, Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_ofNat]
    simpa [Nat.cast_sub (by omega : 1 ≤ r), hsub2] using hreal
  have hnsq_le : (n : ℝ) ^ 2 ≤ (1 + ε) * (2 * (n.choose 2 : ℝ)) := by
    have h2 : ((⌈1 / ε⌉₊ + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right r (⌈1 / ε⌉₊ + 2)).trans hn
    push_cast at h2
    have h1_le : 1 ≤ ε * ((n : ℝ) - 1) := by
      linarith [(div_le_iff₀ hε).mp (show 1 / ε ≤ (n : ℝ) - 1 by linarith [Nat.le_ceil (1 / ε)])]
    rw [hchoose_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hratio_le : ρ ≤ (1 + ε) * ((n.choose 2 : ℝ) / (SimpleGraph.turanNumber n (r - 1) : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ ht_pos, hρ_eq, div_mul_eq_mul_div, div_le_iff₀ hr2]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hratio_le (dirDensity_nonneg G), undirDensity_nonneg G]

/-- **Mixed graphs with one directed arc**: if `F` is a finite mixed graph with
`F.dirEdgeCount = 1` and `F.chromaticNumber = r` for `3 ≤ r`, then
`turanDensityCoeff F = ENNReal.ofReal (1 + 1 / (r - 2))`. -/
theorem turanDensityCoeff_of_dirEdgeCount_eq_one {W : Type*} [Fintype W] {F : MixedGraph W}
    (hdir : F.dirEdgeCount = 1) {r : ℕ} (hr : 3 ≤ r) (hchi : F.chromaticNumber = r) :
    turanDensityCoeff F = ENNReal.ofReal (1 + 1 / ((r : ℝ) - 2)) := by
  have hupper : turanDensityCoeff F ≤ ENNReal.ofReal (1 + 1 / ((r : ℝ) - 2)) :=
    (turanDensityCoeff_le_ofSimpleGraph_underlying F).trans_eq
      (turanDensityCoeff_ofSimpleGraph_of_three_le_chromaticNumber F.underlying hr
        (by simpa [chromaticNumber_def] using hchi))
  obtain ⟨_, hf⟩ := exists_isWeakHom_singleArcClique_of_dirEdgeCount_le_one hdir.le hchi.le
  have hlower : ENNReal.ofReal (1 + 1 / ((r : ℝ) - 2)) ≤ turanDensityCoeff F := by
    rw [← turanDensityCoeff_singleArcClique hr,
      ← turanDensityCoeff_blowup_unconditional (singleArcClique r)
        (le_max_right (Fintype.card W) 1)]
    exact IsContained.turanDensityCoeff_le (hf.isContained_blowup (le_max_left _ _))
  exact le_antisymm hupper hlower

/-- **Mixed graphs with at most one directed arc**: for every finite mixed graph `F` with
`F.dirEdgeCount ≤ 1`,
`turanDensityCoeff F = 1 + ((F.chromaticNumber.toNat - 2 : ℕ) : ℝ≥0∞)⁻¹`. -/
theorem turanDensityCoeff_of_dirEdgeCount_le_one {W : Type*} [Fintype W] {F : MixedGraph W}
    (hdir : F.dirEdgeCount ≤ 1) :
    turanDensityCoeff F = 1 + ((F.chromaticNumber.toNat - 2 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hfin_chi : F.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card W))
      F.underlying.chromaticNumber_le_card
  set r : ℕ := F.chromaticNumber.toNat
  have hchi : F.chromaticNumber = r := (ENat.natCast_toNat hfin_chi).symm
  by_cases hr3 : 3 ≤ r
  · have hcast : (1 : ℝ≥0∞) + ((r - 2 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 + 1 / ((r : ℝ) - 2)) := by
      have hr2 : (0 : ℝ) < (r : ℝ) - 2 := by
        have : (3 : ℝ) ≤ r := by exact_mod_cast hr3
        linarith
      have hsub : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_ofNat]
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, one_div,
        ENNReal.ofReal_inv_of_pos hr2, ← hsub, ENNReal.ofReal_natCast]
    rw [hcast]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdir with h0 | h1
    · have hF_eq : F = ofSimpleGraph F.underlying := by
        have hd0 : F.dir = ⊥ := dirEdgeCount_eq_zero_iff.mp h0
        ext u v <;> simp [underlying_adj, hd0]
      rw [hF_eq]
      exact turanDensityCoeff_ofSimpleGraph_of_three_le_chromaticNumber F.underlying hr3
        (by simpa [chromaticNumber_def] using hchi)
    · exact turanDensityCoeff_of_dirEdgeCount_eq_one h1 hr3 hchi
  · rw [show r - 2 = 0 by omega, Nat.cast_zero, ENNReal.inv_zero, add_top,
      turanDensityCoeff_eq_top_iff_coloring]
    obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp
      (show F.underlying.chromaticNumber ≤ ((2 : ℕ) : ℕ∞) by
        rw [← chromaticNumber_def, hchi]; exact_mod_cast (by omega : r ≤ 2))
    by_cases hhead : ∃ v, F.IsHead v
    · obtain ⟨v₀, ⟨u₀, hu₀v₀⟩⟩ := hhead
      refine ⟨c, c v₀, fun v ⟨u, huv⟩ ↦ ?_⟩
      classical
      rw [dirEdgeCount_eq_card_filter] at hdir
      rw [(Prod.mk.inj (Finset.card_le_one.mp hdir (u, v) (mem_filter.mpr ⟨mem_univ (u, v), huv⟩)
        (u₀, v₀) (mem_filter.mpr ⟨mem_univ (u₀, v₀), hu₀v₀⟩))).2]
    · exact ⟨c, 0, fun v hv ↦ (hhead ⟨v, hv⟩).elim⟩

end SingleDirectedEdge

section GeneralCollapsibleAndMain

private lemma ennreal_one_add_inv_eq_ofReal {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ≥0∞) + (m : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 + 1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, one_div,
    ENNReal.ofReal_inv_of_pos hm_pos, ENNReal.ofReal_natCast]

/-- **Collapsing density bounds (`ℝ≥0∞` form)**: if `F` is a finite collapsible mixed graph with at
least one directed arc and `2 < (headTailCollapse F).chromaticNumber`, then with
`r = F.chromaticNumber.toNat` and `r' = (headTailCollapse F).chromaticNumber.toNat`,
`1 + (r : ℝ≥0∞)⁻¹ ≤ 1 + ((r' - 2 : ℕ) : ℝ≥0∞)⁻¹ ≤ turanDensityCoeff F` and
`turanDensityCoeff F ≤ 1 + ((r - 2 : ℕ) : ℝ≥0∞)⁻¹`. -/
theorem turanDensityCoeff_bounds_headTailCollapse {W : Type*} [Fintype W] {F : MixedGraph W}
    (hF : IsCollapsible F) (hdir : 1 ≤ F.dirEdgeCount)
    (hchi' : 2 < (headTailCollapse F).chromaticNumber) :
    (1 : ℝ≥0∞) + (F.chromaticNumber.toNat : ℝ≥0∞)⁻¹ ≤
        1 + (((headTailCollapse F).chromaticNumber.toNat - 2 : ℕ) : ℝ≥0∞)⁻¹ ∧
      (1 : ℝ≥0∞) + (((headTailCollapse F).chromaticNumber.toNat - 2 : ℕ) : ℝ≥0∞)⁻¹ ≤
        turanDensityCoeff F ∧
      turanDensityCoeff F ≤ 1 + ((F.chromaticNumber.toNat - 2 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hfin : F.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card W)) F.underlying.chromaticNumber_le_card
  have hfin' : (headTailCollapse F).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card (CollapseVert F)))
      (headTailCollapse F).underlying.chromaticNumber_le_card
  set r : ℕ := F.chromaticNumber.toNat
  set r' : ℕ := (headTailCollapse F).chromaticNumber.toNat
  have hr_eq : F.chromaticNumber = r := (ENat.natCast_toNat hfin).symm
  have hr'_eq : (headTailCollapse F).chromaticNumber = r' := (ENat.natCast_toNat hfin').symm
  have hr'_ge3 : 3 ≤ r' := by
    have : 2 < r' := by exact_mod_cast (hr'_eq ▸ hchi' : (2 : ℕ∞) < (r' : ℕ∞))
    omega
  have hr'_le : r' ≤ r + 2 := by
    have hle := chromaticNumber_headTailCollapse_le F; rw [hr'_eq, hr_eq] at hle; exact_mod_cast hle
  refine ⟨by gcongr; exact_mod_cast (by omega : r' - 2 ≤ r), ?_, ?_⟩
  · have hdir_c := dirEdgeCount_headTailCollapse_eq_one F (dirEdgeCount_pos_iff.mp hdir)
    rw [← turanDensityCoeff_of_dirEdgeCount_le_one hdir_c.le,
      ← turanDensityCoeff_blowup_unconditional (headTailCollapse F)
        (le_max_right (Fintype.card W) 1)]
    exact IsContained.turanDensityCoeff_le
      (isContained_blowup_headTailCollapse hF (le_max_left _ _))
  · refine (turanDensityCoeff_le_ofSimpleGraph_underlying F).trans_eq ?_
    simpa [chromaticNumber_def, r] using
      turanDensityCoeff_of_dirEdgeCount_le_one (F := ofSimpleGraph F.underlying) (by simp)

/-- **Collapsing density bounds (real-valued form)**: for a finite collapsible mixed graph `F` with
`1 ≤ F.dirEdgeCount`, `3 ≤ F.chromaticNumber`, and `2 < (headTailCollapse F).chromaticNumber`,
`1 + 1 / χ(F) ≤ 1 + 1 / (χ(F^▷) - 2) ≤ turanDensityCoeffReal F ≤ 1 + 1 / (χ(F) - 2)`. -/
theorem turanDensityCoeffReal_bounds_headTailCollapse {W : Type*} [Fintype W] {F : MixedGraph W}
    (hF : IsCollapsible F) (hdir : 1 ≤ F.dirEdgeCount)
    (hchi : 3 ≤ F.chromaticNumber) (hchi' : 2 < (headTailCollapse F).chromaticNumber) :
    1 + 1 / (F.chromaticNumber.toNat : ℝ) ≤
        1 + 1 / (((headTailCollapse F).chromaticNumber.toNat : ℝ) - 2) ∧
      1 + 1 / (((headTailCollapse F).chromaticNumber.toNat : ℝ) - 2) ≤
        turanDensityCoeffReal F ∧
      turanDensityCoeffReal F ≤ 1 + 1 / ((F.chromaticNumber.toNat : ℝ) - 2) := by
  have hfin : F.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card W)) F.underlying.chromaticNumber_le_card
  have hfin' : (headTailCollapse F).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card (CollapseVert F)))
      (headTailCollapse F).underlying.chromaticNumber_le_card
  set r : ℕ := F.chromaticNumber.toNat
  set r' : ℕ := (headTailCollapse F).chromaticNumber.toNat
  have hr3 : 3 ≤ r := by exact_mod_cast ((ENat.natCast_toNat hfin).symm ▸ hchi : (3 : ℕ∞) ≤ r)
  have hr'3 : 3 ≤ r' := by
    have : 2 < r' := by exact_mod_cast ((ENat.natCast_toNat hfin').symm ▸ hchi' : (2 : ℕ∞) < r')
    omega
  obtain ⟨hb1, hb2, hb3⟩ := turanDensityCoeff_bounds_headTailCollapse hF hdir hchi'
  have hθ_ne_top : turanDensityCoeff F ≠ ⊤ := fun htop ↦
    not_le_of_gt hchi' ((chromaticNumber_headTailCollapse_le_two_iff hF).mpr
      (turanDensityCoeff_eq_top_iff_coloring_eq_one.mp htop))
  have h1_eq := ennreal_one_add_inv_eq_ofReal (m := r) (by omega)
  have h2_eq : (1 : ℝ≥0∞) + ((r' - 2 : ℕ) : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (1 + 1 / ((r' : ℝ) - 2)) := by
    rw [ennreal_one_add_inv_eq_ofReal (by omega), Nat.cast_sub (by omega : 2 ≤ r'), Nat.cast_ofNat]
  have h3_eq : (1 : ℝ≥0∞) + ((r - 2 : ℕ) : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (1 + 1 / ((r : ℝ) - 2)) := by
    rw [ennreal_one_add_inv_eq_ofReal (by omega), Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_ofNat]
  rw [h1_eq, h2_eq] at hb1; rw [h2_eq, ← ofReal_turanDensityCoeffReal hθ_ne_top] at hb2
  rw [← ofReal_turanDensityCoeffReal hθ_ne_top, h3_eq] at hb3
  have hr'2_pos : (0 : ℝ) < (r' : ℝ) - 2 := by
    have : (3 : ℝ) ≤ r' := by exact_mod_cast hr'3
    linarith
  have hr2_pos : (0 : ℝ) < (r : ℝ) - 2 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr3
    linarith
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb1,
    (ENNReal.ofReal_le_ofReal_iff (by linarith [one_le_turanDensityCoeffReal hθ_ne_top])).mp hb2,
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb3⟩

/-- **Collapsible finite-regime bounds (`ℝ≥0∞` form)**: if `F` is a finite collapsible mixed graph
with `turanDensityCoeff F ≠ ⊤`, then
`1 + (F.chromaticNumber.toNat : ℝ≥0∞)⁻¹ ≤ turanDensityCoeff F` and
`turanDensityCoeff F ≤ 1 + ((F.chromaticNumber.toNat - 2 : ℕ) : ℝ≥0∞)⁻¹`. -/
theorem turanDensityCoeff_bounds_of_isCollapsible {W : Type*} [Finite W] {F : MixedGraph W}
    (hF : IsCollapsible F) (hfin : turanDensityCoeff F ≠ ⊤) :
    (1 : ℝ≥0∞) + (F.chromaticNumber.toNat : ℝ≥0∞)⁻¹ ≤ turanDensityCoeff F ∧
      turanDensityCoeff F ≤ 1 + ((F.chromaticNumber.toNat - 2 : ℕ) : ℝ≥0∞)⁻¹ := by
  cases nonempty_fintype W
  by_cases hdir : 1 ≤ F.dirEdgeCount
  · have hchi' : 2 < (headTailCollapse F).chromaticNumber := by
      by_contra hle; push Not at hle
      exact hfin (turanDensityCoeff_eq_top_iff_coloring_eq_one.mpr
        ((chromaticNumber_headTailCollapse_le_two_iff hF).mp hle))
    obtain ⟨hb1, hb2, hb3⟩ := turanDensityCoeff_bounds_headTailCollapse hF hdir hchi'
    exact ⟨hb1.trans hb2, hb3⟩
  · rw [turanDensityCoeff_of_dirEdgeCount_le_one (by omega)]
    exact ⟨by gcongr; exact_mod_cast Nat.sub_le F.chromaticNumber.toNat 2, le_rfl⟩

/-- **Collapsible finite-regime bounds (real-valued form)**: if `F` is a finite collapsible mixed
graph with `turanDensityCoeff F ≠ ⊤` and `3 ≤ F.chromaticNumber`, then
`1 + 1 / χ(F) ≤ turanDensityCoeffReal F ≤ 1 + 1 / (χ(F) - 2)`. -/
theorem turanDensityCoeffReal_bounds_of_isCollapsible {W : Type*} [Finite W] {F : MixedGraph W}
    (hF : IsCollapsible F) (hfin : turanDensityCoeff F ≠ ⊤) (hchi : 3 ≤ F.chromaticNumber) :
    1 + 1 / (F.chromaticNumber.toNat : ℝ) ≤ turanDensityCoeffReal F ∧
      turanDensityCoeffReal F ≤ 1 + 1 / ((F.chromaticNumber.toNat : ℝ) - 2) := by
  cases nonempty_fintype W
  have hfin_chi : F.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card W)) F.underlying.chromaticNumber_le_card
  set r : ℕ := F.chromaticNumber.toNat
  have hr3 : 3 ≤ r := by exact_mod_cast ((ENat.natCast_toNat hfin_chi).symm ▸ hchi : (3 : ℕ∞) ≤ r)
  obtain ⟨hlb, hub⟩ := turanDensityCoeff_bounds_of_isCollapsible hF hfin
  have h1_eq := ennreal_one_add_inv_eq_ofReal (m := r) (by omega)
  have h3_eq : (1 : ℝ≥0∞) + ((r - 2 : ℕ) : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (1 + 1 / ((r : ℝ) - 2)) := by
    rw [ennreal_one_add_inv_eq_ofReal (by omega), Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_ofNat]
  rw [h1_eq, ← ofReal_turanDensityCoeffReal hfin] at hlb
  rw [← ofReal_turanDensityCoeffReal hfin, h3_eq] at hub
  have hr2_pos : (0 : ℝ) < (r : ℝ) - 2 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr3
    linarith
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (by linarith [one_le_turanDensityCoeffReal hfin])).mp hlb,
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hub⟩

/-- **Characterization of `θ(F) = 1`**: a finite mixed graph `F` satisfies
`turanDensityCoeff F = 1` if and only if `F` is uncollapsible. -/
theorem turanDensityCoeff_eq_one_iff_isUncollapsible {W : Type*} [Finite W] {F : MixedGraph W} :
    turanDensityCoeff F = 1 ↔ IsUncollapsible F := by
  cases nonempty_fintype W
  refine ⟨fun h1 ↦ ?_, turanDensityCoeff_eq_one_of_isUncollapsible⟩
  by_contra hcol
  have hfin : turanDensityCoeff F ≠ ⊤ := by rw [h1]; exact ENNReal.one_ne_top
  obtain ⟨hlb, _⟩ := turanDensityCoeff_bounds_of_isCollapsible hcol hfin
  rw [h1] at hlb
  have hinv_pos : (0 : ℝ≥0∞) < (F.chromaticNumber.toNat : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  exact not_le_of_gt (ENNReal.lt_add_right ENNReal.one_ne_top hinv_pos.ne') hlb

/-- **Erdős–Stone–Simonovits Analogue for Mixed Graphs**: full four-part characterization of
`turanDensityCoeff F` for any finite mixed graph `F`. -/
theorem turanDensityCoeff_ess_analogue {W : Type*} [Fintype W] (F : MixedGraph W) :
    (turanDensityCoeff F = 1 ↔ IsUncollapsible F) ∧
    ((turanDensityCoeff F = ⊤ ↔
        ∃ (c : F.underlying.Coloring (Fin 2)) (col : Fin 2), ∀ v, F.IsHead v → c v = col) ∧
      (turanDensityCoeff F ≠ ⊤ → turanDensityCoeff F ≤ 2)) ∧
    (F.dirEdgeCount ≤ 1 →
      turanDensityCoeff F = 1 + ((F.chromaticNumber.toNat - 2 : ℕ) : ℝ≥0∞)⁻¹) ∧
    (IsCollapsible F → turanDensityCoeff F ≠ ⊤ →
      (1 : ℝ≥0∞) + (F.chromaticNumber.toNat : ℝ≥0∞)⁻¹ ≤ turanDensityCoeff F ∧
        turanDensityCoeff F ≤ 1 + ((F.chromaticNumber.toNat - 2 : ℕ) : ℝ≥0∞)⁻¹) :=
  ⟨turanDensityCoeff_eq_one_iff_isUncollapsible,
    ⟨turanDensityCoeff_eq_top_iff_coloring, turanDensityCoeff_le_two_of_ne_top⟩,
    turanDensityCoeff_of_dirEdgeCount_le_one,
    turanDensityCoeff_bounds_of_isCollapsible⟩

end GeneralCollapsibleAndMain

end Papers.arxiv_2210_12888
