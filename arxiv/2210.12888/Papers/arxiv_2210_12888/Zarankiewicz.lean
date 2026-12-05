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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2210_12888.Augmentation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zarankiewicz Minimum Degree, Asymptotically Extremal Sequences, and Peeling

This module formalizes Zarankiewicz weighted minimum-degree extremal invariants, asymptotically
extremal mixed-graph sequences, and the minimum-degree vertex-peeling lemma from Appendices A.3–A.4
of Mani and Yu, *Turán Problems for Mixed Graphs* (`arXiv:2210.12888`), under standard Lean axioms:

1. **Zarankiewicz weighted minimum-degree invariants**: `minWeightedDegree`,
   `maxMinWeightedDegree`, `extremalMinDegGraph`, `maxMinWeightedDegreeLimsup` (and single-graph
   specializations `maxMinWeightedDegreeGraph`, `extremalMinDegGraphOf`,
   `maxMinWeightedDegreeLimsupGraph`), `isFamilyFree_empty_of_familyTuranDensityCoeff_ne_top`, and
   `exists_strictMono_tendsto_maxMinWeightedDegreeLimsup`.
2. **Asymptotically extremal sequences and minimum-degree peeling**: `IsAsymptoticallyExtremal`,
   `IsAsymptoticallyExtremalGraph`, `weightedDegree_induce_eq_weightedDegreeOn`,
   `weightedEdgeCount_induce_erase`, and `exists_induce_minWeightedDegree_gt`.

## Main declarations

All declarations reside in `Papers.arxiv_2210_12888`:

- `minWeightedDegree`, `Iso.minWeightedDegree_eq`
- `maxMinWeightedDegree`, `extremalMinDegGraph`, `maxMinWeightedDegreeLimsup`,
  `isFamilyFree_empty_of_familyTuranDensityCoeff_ne_top`,
  `exists_strictMono_tendsto_maxMinWeightedDegreeLimsup`
- `maxMinWeightedDegreeGraph`, `extremalMinDegGraphOf`, `maxMinWeightedDegreeLimsupGraph`
- `IsAsymptoticallyExtremal`, `IsAsymptoticallyExtremalGraph`,
  `weightedDegree_induce_eq_weightedDegreeOn`, `weightedEdgeCount_induce_erase`,
  `exists_induce_minWeightedDegree_gt`

## Source correspondence

- `arxiv_submission.tex`:
  - `\label{def.mat-max-min-deg}`: `minWeightedDegree`, `maxMinWeightedDegree`,
    `extremalMinDegGraph`, `maxMinWeightedDegreeLimsup`,
    `exists_strictMono_tendsto_maxMinWeightedDegreeLimsup`.
  - `\label{def.extremal}`, `\label{claim.g-n-finite-seq}`: `IsAsymptoticallyExtremal`,
    `IsAsymptoticallyExtremalGraph`, `exists_induce_minWeightedDegree_gt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12888

open Combinatorics Combinatorics.MixedGraph Filter Finset Function Set
open scoped Combinatorics.MixedGraph Topology

section ZarankiewiczMinDegree
variable {V W : Type*}

/-- Minimum `ρ`-weighted vertex degree of a finite mixed graph `G` (`0` when `V` is empty). -/
noncomputable def minWeightedDegree (ρ : ℝ) [Fintype V] (G : MixedGraph V) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then Finset.univ.inf' h (fun v ↦ weightedDegree ρ G v)
  else 0

lemma minWeightedDegree_def (ρ : ℝ) [Fintype V] (G : MixedGraph V) :
    minWeightedDegree ρ G =
      if h : (Finset.univ : Finset V).Nonempty then
        Finset.univ.inf' h (fun v ↦ weightedDegree ρ G v)
      else 0 := rfl

@[simp] theorem minWeightedDegree_of_isEmpty [Fintype V] [IsEmpty V] (ρ : ℝ) (G : MixedGraph V) :
    minWeightedDegree ρ G = 0 := by
  rw [minWeightedDegree_def, dite_eq_right_iff]; intro h; simp at h

/-- On a nonempty vertex type, `minWeightedDegree ρ G ≤ weightedDegree ρ G v`. -/
theorem minWeightedDegree_le [Fintype V] [Nonempty V] (ρ : ℝ) (G : MixedGraph V) (v : V) :
    minWeightedDegree ρ G ≤ weightedDegree ρ G v := by
  rw [minWeightedDegree_def]; split_ifs with h
  · exact Finset.inf'_le _ (Finset.mem_univ v)
  · exact absurd Finset.univ_nonempty h

/-- Lower-bound characterization of `minWeightedDegree ρ G` on a nonempty vertex type. -/
theorem le_minWeightedDegree_iff [Fintype V] [Nonempty V] {ρ d : ℝ} {G : MixedGraph V} :
    d ≤ minWeightedDegree ρ G ↔ ∀ v : V, d ≤ weightedDegree ρ G v := by
  rw [minWeightedDegree_def]; split_ifs with h
  · simp [Finset.le_inf'_iff]
  · exact absurd Finset.univ_nonempty h

/-- Strict lower-bound characterization of `minWeightedDegree ρ G` on a nonempty vertex type. -/
theorem lt_minWeightedDegree_iff [Fintype V] [Nonempty V] {ρ d : ℝ} {G : MixedGraph V} :
    d < minWeightedDegree ρ G ↔ ∀ v : V, d < weightedDegree ρ G v := by
  rw [minWeightedDegree_def]; split_ifs with h
  · simp [Finset.lt_inf'_iff]
  · exact absurd Finset.univ_nonempty h

/-- On a nonempty vertex type, some vertex attains `minWeightedDegree ρ G`. -/
theorem exists_weightedDegree_eq_minWeightedDegree [Fintype V] [Nonempty V] (ρ : ℝ)
    (G : MixedGraph V) : ∃ v : V, weightedDegree ρ G v = minWeightedDegree ρ G := by
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image (Finset.univ : Finset V)
    (fun v ↦ weightedDegree ρ G v) Finset.univ_nonempty
  exact ⟨v, le_antisymm (le_minWeightedDegree_iff.mpr fun w ↦ hv w (Finset.mem_univ w))
    (minWeightedDegree_le ρ G v)⟩

/-- For `0 ≤ ρ`, `minWeightedDegree ρ G` is nonnegative. -/
theorem minWeightedDegree_nonneg [Fintype V] {ρ : ℝ} (hρ : 0 ≤ ρ) (G : MixedGraph V) :
    0 ≤ minWeightedDegree ρ G := by
  by_cases hne : Nonempty V
  · rw [le_minWeightedDegree_iff]; intro v; rw [weightedDegree_def]; positivity
  · have : IsEmpty V := not_nonempty_iff.mp hne; rw [minWeightedDegree_of_isEmpty]

/-- For `1 ≤ ρ`, `minWeightedDegree ρ G ≤ ρ * Fintype.card V`. -/
theorem minWeightedDegree_le_mul_card [Fintype V] {ρ : ℝ} (hρ : 1 ≤ ρ) (G : MixedGraph V) :
    minWeightedDegree ρ G ≤ ρ * (Fintype.card V : ℝ) := by
  by_cases hne : Nonempty V
  · have : Nonempty V := hne; obtain ⟨v⟩ := hne
    calc minWeightedDegree ρ G ≤ weightedDegree ρ G v := minWeightedDegree_le ρ G v
      _ = weightedDegreeOn ρ G v Finset.univ := (weightedDegreeOn_univ ρ G v).symm
      _ ≤ ρ * (Fintype.card V : ℝ) := by
        simpa [Finset.card_univ] using weightedDegreeOn_le_mul_card hρ G v Finset.univ
  · have : IsEmpty V := not_nonempty_iff.mp hne; rw [minWeightedDegree_of_isEmpty]; positivity

/-- Mixed-graph isomorphisms preserve minimum `ρ`-weighted degree. -/
theorem Iso.minWeightedDegree_eq [Fintype V] [Fintype W] {G : MixedGraph V} {H : MixedGraph W}
    (e : G ≃ₘ H) (ρ : ℝ) : minWeightedDegree ρ G = minWeightedDegree ρ H := by
  by_cases hne : Nonempty V
  · have : Nonempty W := ⟨e (Classical.arbitrary V)⟩
    refine le_antisymm (le_minWeightedDegree_iff.mpr fun w ↦ ?_)
      (le_minWeightedDegree_iff.mpr fun v ↦ by
        rw [← Iso.weightedDegree_eq e ρ v]; exact minWeightedDegree_le ρ H (e v))
    have hdeg := Iso.weightedDegree_eq e ρ (e.symm w)
    rw [e.apply_symm_apply] at hdeg
    rw [hdeg]; exact minWeightedDegree_le ρ G (e.symm w)
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [minWeightedDegree_of_isEmpty, minWeightedDegree_of_isEmpty]

section FamilyZarankiewicz
variable {ι : Type*} {U : ι → Type*}

/-- The **Zarankiewicz maximum minimum `ρ`-weighted degree** `d^{(n)}_{ρ, ℱ}` across all `n`-vertex
`ℱ`-free mixed graphs (`0` when no `n`-vertex `ℱ`-free mixed graph exists). -/
noncomputable def maxMinWeightedDegree (ρ : ℝ) (ℱ : (i : ι) → MixedGraph (U i)) (n : ℕ) : ℝ := by
  classical
  let S : Finset (MixedGraph (Fin n)) := Finset.univ.filter (IsFamilyFree ℱ)
  exact if h : S.Nonempty then S.sup' h (fun G ↦ minWeightedDegree ρ G) else 0

lemma maxMinWeightedDegree_def (ρ : ℝ) (ℱ : (i : ι) → MixedGraph (U i)) (n : ℕ) :
    maxMinWeightedDegree ρ ℱ n =
      sSup ((fun G : MixedGraph (Fin n) ↦ minWeightedDegree ρ G) ''
        {G : MixedGraph (Fin n) | IsFamilyFree ℱ G}) := by
  classical
  let S : Finset (MixedGraph (Fin n)) := Finset.univ.filter (IsFamilyFree ℱ)
  change (if h : S.Nonempty then S.sup' h (fun G ↦ minWeightedDegree ρ G) else 0) = _
  split_ifs with hS
  · obtain ⟨G₀, hG₀S, hG₀max⟩ := Finset.exists_max_image S (fun G ↦ minWeightedDegree ρ G) hS
    rw [le_antisymm (Finset.sup'_le hS _ fun G hG ↦ hG₀max G hG)
      (Finset.le_sup' (fun G ↦ minWeightedDegree ρ G) hG₀S)]
    have hG₀free : IsFamilyFree ℱ G₀ := (Finset.mem_filter.mp hG₀S).2
    refine le_antisymm ?_ ?_
    · refine le_csSup ⟨minWeightedDegree ρ G₀, ?_⟩ ⟨G₀, hG₀free, rfl⟩
      rintro _ ⟨G, hG, rfl⟩; exact hG₀max G (Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩)
    · refine csSup_le ⟨minWeightedDegree ρ G₀, ⟨G₀, hG₀free, rfl⟩⟩ ?_
      rintro _ ⟨G, hG, rfl⟩; exact hG₀max G (Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩)
  · have hemp : ((fun G : MixedGraph (Fin n) ↦ minWeightedDegree ρ G) ''
        {G : MixedGraph (Fin n) | IsFamilyFree ℱ G}) = ∅ := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨G, hG, -⟩; exact hS ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩⟩
    rw [hemp, Real.sSup_empty]

/-- Every `ℱ`-free `G : MixedGraph (Fin n)` satisfies `minWeightedDegree ρ G ≤ d^{(n)}_{ρ, ℱ}`. -/
theorem minWeightedDegree_le_maxMinWeightedDegree (ρ : ℝ) {ℱ : (i : ι) → MixedGraph (U i)} {n : ℕ}
    {G : MixedGraph (Fin n)} (hG : IsFamilyFree ℱ G) :
    minWeightedDegree ρ G ≤ maxMinWeightedDegree ρ ℱ n := by
  classical
  let S : Finset (MixedGraph (Fin n)) := Finset.univ.filter (IsFamilyFree ℱ)
  have hmem : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩
  change minWeightedDegree ρ G ≤
    if h : S.Nonempty then S.sup' h (fun H ↦ minWeightedDegree ρ H) else 0
  split_ifs with hS
  · exact Finset.le_sup' (fun H ↦ minWeightedDegree ρ H) hmem
  · exact absurd ⟨G, hmem⟩ hS

/-- Polymorphic lower bound on `maxMinWeightedDegree ρ ℱ n` from any `ℱ`-free `n`-vertex mixed
graph with minimum `ρ`-weighted degree at least `d`. -/
theorem maxMinWeightedDegree_ge_of_isFamilyFree {ρ d : ℝ} {ℱ : (i : ι) → MixedGraph (U i)} {n : ℕ}
    (hn : 0 < n) [Fintype V] (hcard : Fintype.card V = n) {G : MixedGraph V}
    (hfree : IsFamilyFree ℱ G) (hd : ∀ v : V, d ≤ weightedDegree ρ G v) :
    d ≤ maxMinWeightedDegree ρ ℱ n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (hcard.symm ▸ hn)
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G' : MixedGraph (Fin n) :=
    { undir := G.undir.comap e.symm
      dir := ⟨fun x y ↦ G.dir.Adj (e.symm x) (e.symm y)⟩
      isOriented_dir := fun _ _ h₁ h₂ ↦ G.dir_asymm h₁ h₂
      disjoint_undir_dir := fun _ _ h₁ h₂ ↦ G.not_dir_adj_of_undir_adj h₁ h₂ }
  let isoG : G ≃ₘ G' :=
    { toEquiv := e
      map_undir_iff' := by simp [G']
      map_dir_iff' := by simp [G'] }
  have hd_min : d ≤ minWeightedDegree ρ G := le_minWeightedDegree_iff.mpr hd
  rw [Iso.minWeightedDegree_eq isoG ρ] at hd_min
  exact hd_min.trans
    (minWeightedDegree_le_maxMinWeightedDegree ρ ((Iso.isFamilyFree_iff isoG).mp hfree))

/-- Whenever an `n`-vertex `ℱ`-free mixed graph exists, some graph on `Fin n` attains
`maxMinWeightedDegree ρ ℱ n`. -/
theorem exists_extremalMinDegGraph (ρ : ℝ) {ℱ : (i : ι) → MixedGraph (U i)} {n : ℕ}
    (hex : ∃ G : MixedGraph (Fin n), IsFamilyFree ℱ G) :
    ∃ G : MixedGraph (Fin n),
      IsFamilyFree ℱ G ∧ minWeightedDegree ρ G = maxMinWeightedDegree ρ ℱ n := by
  classical
  let S : Finset (MixedGraph (Fin n)) := Finset.univ.filter (IsFamilyFree ℱ)
  obtain ⟨G₁, hG₁⟩ := hex
  have hS : S.Nonempty := ⟨G₁, Finset.mem_filter.mpr ⟨Finset.mem_univ G₁, hG₁⟩⟩
  obtain ⟨G, hGS, hGmax⟩ := Finset.exists_max_image S (fun H ↦ minWeightedDegree ρ H) hS
  refine ⟨G, (Finset.mem_filter.mp hGS).2, ?_⟩
  change minWeightedDegree ρ G =
    if h : S.Nonempty then S.sup' h (fun H ↦ minWeightedDegree ρ H) else 0
  split_ifs
  exact le_antisymm (Finset.le_sup' (fun H ↦ minWeightedDegree ρ H) hGS)
    (Finset.sup'_le hS _ fun H hH ↦ hGmax H hH)

/-- For `0 ≤ ρ`, `maxMinWeightedDegree ρ ℱ n` is nonnegative. -/
theorem maxMinWeightedDegree_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (ℱ : (i : ι) → MixedGraph (U i))
    (n : ℕ) : 0 ≤ maxMinWeightedDegree ρ ℱ n := by
  classical
  let S : Finset (MixedGraph (Fin n)) := Finset.univ.filter (IsFamilyFree ℱ)
  change 0 ≤ if h : S.Nonempty then S.sup' h (fun G ↦ minWeightedDegree ρ G) else 0
  split_ifs with hS
  · obtain ⟨G, hG⟩ := hS
    exact (minWeightedDegree_nonneg hρ G).trans
      (Finset.le_sup' (fun H ↦ minWeightedDegree ρ H) hG)
  · exact le_rfl

/-- For `1 ≤ ρ`, `maxMinWeightedDegree ρ ℱ n ≤ ρ * n`. -/
theorem maxMinWeightedDegree_le_mul_card {ρ : ℝ} (hρ : 1 ≤ ρ) (ℱ : (i : ι) → MixedGraph (U i))
    (n : ℕ) : maxMinWeightedDegree ρ ℱ n ≤ ρ * (n : ℝ) := by
  classical
  let S : Finset (MixedGraph (Fin n)) := Finset.univ.filter (IsFamilyFree ℱ)
  change (if h : S.Nonempty then S.sup' h (fun G ↦ minWeightedDegree ρ G) else 0) ≤ ρ * (n : ℝ)
  split_ifs with hS
  · exact Finset.sup'_le hS _ fun G _ ↦ by simpa using minWeightedDegree_le_mul_card hρ G
  · positivity

/-- Whenever `familyTuranDensityCoeff ℱ ≠ ⊤`, every empty mixed graph `empty (Fin n)` is `ℱ`-free.
-/
theorem isFamilyFree_empty_of_familyTuranDensityCoeff_ne_top {ℱ : (i : ι) → MixedGraph (U i)}
    (hfin : familyTuranDensityCoeff ℱ ≠ ⊤) (n : ℕ) : IsFamilyFree ℱ (empty (Fin n)) := by
  by_contra hnot
  rw [isFamilyFree_iff] at hnot; push Not at hnot
  obtain ⟨i, hi⟩ := hnot; rw [free_iff, not_not] at hi; obtain ⟨f⟩ := hi
  apply hfin; rw [familyTuranDensityCoeff_eq_top_iff_forall]
  intro ρ ε _
  refine eventually_atTop.mpr ⟨n, fun m hm G hG ↦ ?_⟩
  exfalso; apply hG i; rw [isContained_iff_exists_injective]
  exact ⟨fun u ↦ Fin.castLE hm (f u), (Fin.castLE_injective hm).comp f.injective,
    fun u₁ u₂ huv ↦ (not_adj_empty (f u₁) (f u₂) (f.map_undir huv)).elim,
    fun u₁ u₂ huv ↦ (f.map_dir huv).elim⟩

/-- Whenever `familyTuranDensityCoeff ℱ ≠ ⊤`, an `n`-vertex `ℱ`-free mixed graph exists. -/
theorem exists_isFamilyFree_of_familyTuranDensityCoeff_ne_top {ℱ : (i : ι) → MixedGraph (U i)}
    (hfin : familyTuranDensityCoeff ℱ ≠ ⊤) (n : ℕ) :
    ∃ G : MixedGraph (Fin n), IsFamilyFree ℱ G :=
  ⟨empty (Fin n), isFamilyFree_empty_of_familyTuranDensityCoeff_ne_top hfin n⟩

/-- Chosen `n`-vertex `ℱ`-free mixed graph `Z^{(n)}_{ρ, ℱ}` attaining `maxMinWeightedDegree ρ ℱ n`
(defaulting to `empty (Fin n)` when no `n`-vertex `ℱ`-free mixed graph exists). -/
noncomputable def extremalMinDegGraph (ρ : ℝ) (ℱ : (i : ι) → MixedGraph (U i)) (n : ℕ) :
    MixedGraph (Fin n) := by
  classical
  exact if h : ∃ G : MixedGraph (Fin n),
      IsFamilyFree ℱ G ∧ minWeightedDegree ρ G = maxMinWeightedDegree ρ ℱ n
    then Classical.choose h else empty (Fin n)

private lemma extremalMinDegGraph_spec (ρ : ℝ) {ℱ : (i : ι) → MixedGraph (U i)} {n : ℕ}
    (hex : ∃ G : MixedGraph (Fin n), IsFamilyFree ℱ G) :
    IsFamilyFree ℱ (extremalMinDegGraph ρ ℱ n) ∧
      minWeightedDegree ρ (extremalMinDegGraph ρ ℱ n) = maxMinWeightedDegree ρ ℱ n := by
  classical
  have h := exists_extremalMinDegGraph ρ hex
  simpa [extremalMinDegGraph, h] using Classical.choose_spec h

/-- Whenever an `n`-vertex `ℱ`-free mixed graph exists, `extremalMinDegGraph ρ ℱ n` is `ℱ`-free. -/
theorem isFamilyFree_extremalMinDegGraph (ρ : ℝ) {ℱ : (i : ι) → MixedGraph (U i)} {n : ℕ}
    (hex : ∃ G : MixedGraph (Fin n), IsFamilyFree ℱ G) :
    IsFamilyFree ℱ (extremalMinDegGraph ρ ℱ n) := (extremalMinDegGraph_spec ρ hex).1

/-- Whenever an `n`-vertex `ℱ`-free mixed graph exists, `extremalMinDegGraph ρ ℱ n` attains
`maxMinWeightedDegree ρ ℱ n`. -/
theorem minWeightedDegree_extremalMinDegGraph (ρ : ℝ) {ℱ : (i : ι) → MixedGraph (U i)} {n : ℕ}
    (hex : ∃ G : MixedGraph (Fin n), IsFamilyFree ℱ G) :
    minWeightedDegree ρ (extremalMinDegGraph ρ ℱ n) = maxMinWeightedDegree ρ ℱ n :=
  (extremalMinDegGraph_spec ρ hex).2

/-- Whenever `familyTuranDensityCoeff ℱ ≠ ⊤`, `extremalMinDegGraph ρ ℱ n` is `ℱ`-free. -/
theorem isFamilyFree_extremalMinDegGraph_of_ne_top (ρ : ℝ) {ℱ : (i : ι) → MixedGraph (U i)}
    (hfin : familyTuranDensityCoeff ℱ ≠ ⊤) (n : ℕ) :
    IsFamilyFree ℱ (extremalMinDegGraph ρ ℱ n) :=
  isFamilyFree_extremalMinDegGraph ρ (exists_isFamilyFree_of_familyTuranDensityCoeff_ne_top hfin n)

/-- Whenever `familyTuranDensityCoeff ℱ ≠ ⊤`, `extremalMinDegGraph ρ ℱ n` attains
`maxMinWeightedDegree ρ ℱ n`. -/
theorem minWeightedDegree_extremalMinDegGraph_of_ne_top (ρ : ℝ) {ℱ : (i : ι) → MixedGraph (U i)}
    (hfin : familyTuranDensityCoeff ℱ ≠ ⊤) (n : ℕ) :
    minWeightedDegree ρ (extremalMinDegGraph ρ ℱ n) = maxMinWeightedDegree ρ ℱ n :=
  minWeightedDegree_extremalMinDegGraph ρ
    (exists_isFamilyFree_of_familyTuranDensityCoeff_ne_top hfin n)

/-- The asymptotic maximum normalized minimum `ρ`-weighted degree
`a*_{ρ, ℱ} := limsup_{n → ∞} d^{(n)}_{ρ, ℱ} / n`. -/
noncomputable def maxMinWeightedDegreeLimsup (ρ : ℝ) (ℱ : (i : ι) → MixedGraph (U i)) : ℝ :=
  limsup (fun n : ℕ ↦ maxMinWeightedDegree ρ ℱ n / (n : ℝ)) atTop

lemma maxMinWeightedDegreeLimsup_def (ρ : ℝ) (ℱ : (i : ι) → MixedGraph (U i)) :
    maxMinWeightedDegreeLimsup ρ ℱ =
      limsup (fun n : ℕ ↦ maxMinWeightedDegree ρ ℱ n / (n : ℝ)) atTop := rfl

/-- For `1 ≤ ρ`, `maxMinWeightedDegree ρ ℱ n / n` is bounded above by `ρ`. -/
theorem isBoundedUnder_maxMinWeightedDegree_div {ρ : ℝ} (hρ : 1 ≤ ρ)
    (ℱ : (i : ι) → MixedGraph (U i)) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ maxMinWeightedDegree ρ ℱ n / (n : ℝ)) := by
  refine isBoundedUnder_of ⟨ρ, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; linarith
  · exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (maxMinWeightedDegree_le_mul_card hρ ℱ n)

/-- For `0 ≤ ρ`, `maxMinWeightedDegree ρ ℱ n / n` is cobounded below by `0`. -/
theorem isCoboundedUnder_maxMinWeightedDegree_div {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ℱ : (i : ι) → MixedGraph (U i)) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ maxMinWeightedDegree ρ ℱ n / (n : ℝ)) :=
  isCoboundedUnder_le_of_le atTop (x := 0) fun n ↦
    div_nonneg (maxMinWeightedDegree_nonneg hρ ℱ n) (Nat.cast_nonneg n)

/-- For `1 ≤ ρ`, `0 ≤ maxMinWeightedDegreeLimsup ρ ℱ`. -/
theorem maxMinWeightedDegreeLimsup_nonneg {ρ : ℝ} (hρ : 1 ≤ ρ) (ℱ : (i : ι) → MixedGraph (U i)) :
    0 ≤ maxMinWeightedDegreeLimsup ρ ℱ := by
  rw [maxMinWeightedDegreeLimsup_def]
  exact le_limsup_of_frequently_le (Filter.Eventually.of_forall fun n ↦
    div_nonneg (maxMinWeightedDegree_nonneg (by linarith) ℱ n) (Nat.cast_nonneg n)).frequently
    (isBoundedUnder_maxMinWeightedDegree_div hρ ℱ)

/-- For `1 ≤ ρ`, `maxMinWeightedDegreeLimsup ρ ℱ ≤ ρ`. -/
theorem maxMinWeightedDegreeLimsup_le {ρ : ℝ} (hρ : 1 ≤ ρ) (ℱ : (i : ι) → MixedGraph (U i)) :
    maxMinWeightedDegreeLimsup ρ ℱ ≤ ρ := by
  rw [maxMinWeightedDegreeLimsup_def]
  refine limsup_le_of_le (isCoboundedUnder_maxMinWeightedDegree_div (by linarith) ℱ)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; linarith
  · exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (maxMinWeightedDegree_le_mul_card hρ ℱ n)

private noncomputable def limsupSubseq {f : ℕ → ℝ} {a : ℝ}
    (hstep : ∀ k m : ℕ, ∃ n > m, |f n - a| < 1 / ((k : ℝ) + 1)) : ℕ → ℕ
  | 0 => Classical.choose (hstep 0 0)
  | k + 1 => Classical.choose (hstep (k + 1) (limsupSubseq hstep k))

/-- For `1 ≤ ρ`, there exists a strictly increasing sequence of positive integers `N : ℕ → ℕ`
along which `maxMinWeightedDegree ρ ℱ (N j) / N j` converges to `maxMinWeightedDegreeLimsup ρ ℱ`. -/
theorem exists_strictMono_tendsto_maxMinWeightedDegreeLimsup {ρ : ℝ} (hρ : 1 ≤ ρ)
    (ℱ : (i : ι) → MixedGraph (U i)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ j : ℕ, 1 ≤ N j) ∧
      Tendsto (fun j : ℕ ↦ maxMinWeightedDegree ρ ℱ (N j) / (N j : ℝ))
        atTop (𝓝 (maxMinWeightedDegreeLimsup ρ ℱ)) := by
  let f : ℕ → ℝ := fun n ↦ maxMinWeightedDegree ρ ℱ n / (n : ℝ)
  let a : ℝ := maxMinWeightedDegreeLimsup ρ ℱ
  have ha_eq : limsup f atTop = a := rfl
  have hbdd := isBoundedUnder_maxMinWeightedDegree_div hρ ℱ
  have hcobdd := isCoboundedUnder_maxMinWeightedDegree_div (by linarith : (0 : ℝ) ≤ ρ) ℱ
  have hstep : ∀ k m : ℕ, ∃ n > m, |f n - a| < 1 / ((k : ℝ) + 1) := fun k m ↦ by
    have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hev : ∀ᶠ n : ℕ in atTop, f n < a + 1 / ((k : ℝ) + 1) :=
      eventually_lt_of_limsup_lt (by rw [ha_eq]; linarith) hbdd
    have hfreq : ∃ᶠ n : ℕ in atTop, a - 1 / ((k : ℝ) + 1) < f n :=
      frequently_lt_of_lt_limsup hcobdd (by rw [ha_eq]; linarith)
    obtain ⟨n, hlo, hhi, hgt⟩ := (hfreq.and_eventually (hev.and (eventually_gt_atTop m))).exists
    exact ⟨n, hgt, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  let N : ℕ → ℕ := limsupSubseq hstep
  have hmono : StrictMono N :=
    strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hstep (k + 1) (N k))).1
  have hpos : ∀ j : ℕ, 1 ≤ N j := fun j ↦
    lt_of_lt_of_le (Classical.choose_spec (hstep 0 0)).1 (hmono.monotone (Nat.zero_le j))
  have hclose : ∀ j : ℕ, |f (N j) - a| < 1 / ((j : ℝ) + 1) := fun j ↦ by
    cases j with
    | zero => simpa [N, limsupSubseq] using (Classical.choose_spec (hstep 0 0)).2
    | succ k => exact (Classical.choose_spec (hstep (k + 1) (N k))).2
  refine ⟨N, hmono, hpos, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun j hj ↦ ?_⟩
  rw [Real.dist_eq]
  have hjK : 1 / ((j : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
  exact (hclose j).trans (hjK.trans_lt hK)

end FamilyZarankiewicz

section SingleGraphZarankiewicz

/-- Single-graph specialization of `maxMinWeightedDegree` for a forbidden mixed graph `F`. -/
noncomputable def maxMinWeightedDegreeGraph (ρ : ℝ) (F : MixedGraph W) (n : ℕ) : ℝ :=
  maxMinWeightedDegree ρ (fun _ : Unit ↦ F) n

lemma maxMinWeightedDegreeGraph_def (ρ : ℝ) (F : MixedGraph W) (n : ℕ) :
    maxMinWeightedDegreeGraph ρ F n = maxMinWeightedDegree ρ (fun _ : Unit ↦ F) n := rfl

@[simp] theorem maxMinWeightedDegree_unit (ρ : ℝ) (F : MixedGraph W) (n : ℕ) :
    maxMinWeightedDegree ρ (fun _ : Unit ↦ F) n = maxMinWeightedDegreeGraph ρ F n := rfl

/-- Single-graph specialization of `extremalMinDegGraph` for a forbidden mixed graph `F`. -/
noncomputable def extremalMinDegGraphOf (ρ : ℝ) (F : MixedGraph W) (n : ℕ) : MixedGraph (Fin n) :=
  extremalMinDegGraph ρ (fun _ : Unit ↦ F) n

lemma extremalMinDegGraphOf_def (ρ : ℝ) (F : MixedGraph W) (n : ℕ) :
    extremalMinDegGraphOf ρ F n = extremalMinDegGraph ρ (fun _ : Unit ↦ F) n := rfl

@[simp] theorem extremalMinDegGraph_unit (ρ : ℝ) (F : MixedGraph W) (n : ℕ) :
    extremalMinDegGraph ρ (fun _ : Unit ↦ F) n = extremalMinDegGraphOf ρ F n := rfl

/-- Single-graph specialization of `maxMinWeightedDegreeLimsup` for a forbidden mixed graph `F`. -/
noncomputable def maxMinWeightedDegreeLimsupGraph (ρ : ℝ) (F : MixedGraph W) : ℝ :=
  maxMinWeightedDegreeLimsup ρ (fun _ : Unit ↦ F)

lemma maxMinWeightedDegreeLimsupGraph_def (ρ : ℝ) (F : MixedGraph W) :
    maxMinWeightedDegreeLimsupGraph ρ F = maxMinWeightedDegreeLimsup ρ (fun _ : Unit ↦ F) := rfl

@[simp] theorem maxMinWeightedDegreeLimsup_unit (ρ : ℝ) (F : MixedGraph W) :
    maxMinWeightedDegreeLimsup ρ (fun _ : Unit ↦ F) = maxMinWeightedDegreeLimsupGraph ρ F := rfl

/-- Whenever `turanDensityCoeff F ≠ ⊤`, `empty (Fin n)` is `F`-free. -/
theorem free_empty_of_turanDensityCoeff_ne_top {F : MixedGraph W}
    (hfin : turanDensityCoeff F ≠ ⊤) (n : ℕ) : F.Free (empty (Fin n)) :=
  (isFamilyFree_unit (F := F)).mp
    (isFamilyFree_empty_of_familyTuranDensityCoeff_ne_top (by simpa using hfin) n)

/-- Whenever `turanDensityCoeff F ≠ ⊤`, `extremalMinDegGraphOf ρ F n` is `F`-free. -/
theorem free_extremalMinDegGraphOf_of_ne_top (ρ : ℝ) {F : MixedGraph W}
    (hfin : turanDensityCoeff F ≠ ⊤) (n : ℕ) : F.Free (extremalMinDegGraphOf ρ F n) :=
  (isFamilyFree_unit (F := F)).mp
    (isFamilyFree_extremalMinDegGraph_of_ne_top ρ (by simpa using hfin) n)

/-- Polymorphic lower bound on `maxMinWeightedDegreeGraph ρ F n` from any `F`-free mixed graph. -/
theorem maxMinWeightedDegreeGraph_ge_of_free {ρ d : ℝ} {F : MixedGraph W} {n : ℕ} (hn : 0 < n)
    [Fintype V] (hcard : Fintype.card V = n) {G : MixedGraph V} (hfree : F.Free G)
    (hd : ∀ v : V, d ≤ weightedDegree ρ G v) : d ≤ maxMinWeightedDegreeGraph ρ F n :=
  maxMinWeightedDegree_ge_of_isFamilyFree hn hcard (isFamilyFree_unit.mpr hfree) hd

end SingleGraphZarankiewicz

end ZarankiewiczMinDegree

section ExtremalSequenceAndPeeling
variable {ι : Type*} {U : ι → Type*} {V W : Type*}

/-- A sequence `Gseq` of `n`-vertex mixed graphs is **asymptotically extremal** for `ℱ` with respect
to `ρ` if every `Gseq n` (`n ≥ 1`) is `ℱ`-free and, for every `ε > 0`, eventually no `ℱ`-free
`n`-vertex mixed graph has `ρ`-weighted edge count exceeding
`weightedEdgeCount ρ (Gseq n) + ε * n ^ 2`. -/
def IsAsymptoticallyExtremal (ρ : ℝ) (ℱ : (i : ι) → MixedGraph (U i))
    (Gseq : (n : ℕ) → MixedGraph (Fin n)) : Prop :=
  (∀ n : ℕ, 1 ≤ n → IsFamilyFree ℱ (Gseq n)) ∧
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ G : MixedGraph (Fin n),
      weightedEdgeCount ρ (Gseq n) + ε * (n : ℝ) ^ 2 < weightedEdgeCount ρ G →
        ¬ IsFamilyFree ℱ G

lemma isAsymptoticallyExtremal_def (ρ : ℝ) (ℱ : (i : ι) → MixedGraph (U i))
    (Gseq : (n : ℕ) → MixedGraph (Fin n)) :
    IsAsymptoticallyExtremal ρ ℱ Gseq =
      ((∀ n : ℕ, 1 ≤ n → IsFamilyFree ℱ (Gseq n)) ∧
        ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ G : MixedGraph (Fin n),
          weightedEdgeCount ρ (Gseq n) + ε * (n : ℝ) ^ 2 < weightedEdgeCount ρ G →
            ¬ IsFamilyFree ℱ G) := rfl

@[grind =] theorem isAsymptoticallyExtremal_iff {ρ : ℝ} {ℱ : (i : ι) → MixedGraph (U i)}
    {Gseq : (n : ℕ) → MixedGraph (Fin n)} :
    IsAsymptoticallyExtremal ρ ℱ Gseq ↔
      (∀ n : ℕ, 1 ≤ n → IsFamilyFree ℱ (Gseq n)) ∧
        ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ G : MixedGraph (Fin n),
          weightedEdgeCount ρ (Gseq n) + ε * (n : ℝ) ^ 2 < weightedEdgeCount ρ G →
            ¬ IsFamilyFree ℱ G := .rfl

/-- Single-graph specialization of `IsAsymptoticallyExtremal` for a forbidden mixed graph `F`. -/
def IsAsymptoticallyExtremalGraph (ρ : ℝ) (F : MixedGraph W)
    (Gseq : (n : ℕ) → MixedGraph (Fin n)) : Prop :=
  IsAsymptoticallyExtremal ρ (fun _ : Unit ↦ F) Gseq

lemma isAsymptoticallyExtremalGraph_def (ρ : ℝ) (F : MixedGraph W)
    (Gseq : (n : ℕ) → MixedGraph (Fin n)) :
    IsAsymptoticallyExtremalGraph ρ F Gseq =
      IsAsymptoticallyExtremal ρ (fun _ : Unit ↦ F) Gseq := rfl

@[simp] theorem isAsymptoticallyExtremal_unit (ρ : ℝ) (F : MixedGraph W)
    (Gseq : (n : ℕ) → MixedGraph (Fin n)) :
    IsAsymptoticallyExtremal ρ (fun _ : Unit ↦ F) Gseq ↔
      IsAsymptoticallyExtremalGraph ρ F Gseq := .rfl

private lemma edgeCount_complete_fin_two :
    (ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).edgeCount = 1 := by
  rw [edgeCount_ofSimpleGraph, undirEdgeCount_ofSimpleGraph,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; norm_num

/-- Non-vacuity witness: `fun n ↦ empty (Fin n)` is asymptotically extremal for forbidding `K_2`. -/
theorem isAsymptoticallyExtremalGraph_empty_K2 (ρ : ℝ) :
    IsAsymptoticallyExtremalGraph ρ (ofSimpleGraph (⊤ : SimpleGraph (Fin 2)))
      (fun n ↦ empty (Fin n)) := by
  refine ⟨fun n _ ↦ isFamilyFree_unit.mpr fun h ↦ ?_, fun ε hε ↦ ?_⟩
  · have hle := h.edgeCount_le
    rw [edgeCount_complete_fin_two, edgeCount_empty] at hle; omega
  · refine eventually_atTop.mpr ⟨1, fun n hn G hlt hfree ↦ ?_⟩
    have hK2_free : (ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).Free G := isFamilyFree_unit.mp hfree
    have hno_adj : ∀ u v : Fin n, ¬ G.Adj u v := fun u v huv ↦ hK2_free <|
      isContained_iff_exists_injective.mpr
        ⟨fun i ↦ if i = 0 then u else v, fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;> simp_all [G.ne_of_adj huv],
         fun a b hab ↦ by
          fin_cases a <;> fin_cases b
          · exact absurd rfl hab
          · simpa using huv
          · simpa using G.adj_symm huv
          · exact absurd rfl hab,
         fun _ _ h ↦ h.elim⟩
    have hG_empty : G = empty (Fin n) := by
      ext u v
      · simp only [empty_undir, SimpleGraph.bot_adj, iff_false]
        exact fun h ↦ hno_adj u v (.of_undir h)
      · simp only [empty_dir, Digraph.bot_adj, iff_false]
        exact fun h ↦ hno_adj u v (.of_dir h)
    rw [hG_empty, weightedEdgeCount_empty] at hlt
    nlinarith [mul_pos hε (sq_pos_of_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < (n : ℝ)))]

/-- Non-tautology witness: `fun n ↦ empty (Fin n)` is not asymptotically extremal for forbidding a
single directed arc (`singleArcClique 2`). -/
theorem not_isAsymptoticallyExtremalGraph_empty_singleArc (ρ : ℝ) :
    ¬ IsAsymptoticallyExtremalGraph ρ (singleArcClique 2) (fun n ↦ empty (Fin n)) := by
  intro ⟨_, hlim⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim (1 / 8) (by norm_num))
  let n : ℕ := max N 4
  let K : MixedGraph (Fin n) := ofSimpleGraph (⊤ : SimpleGraph (Fin n))
  have hK_free : IsFamilyFree (fun _ : Unit ↦ singleArcClique 2) K := by
    rw [isFamilyFree_unit]; intro h; have hdir := h.dirEdgeCount_le
    rw [dirEdgeCount_singleArcClique (by norm_num), dirEdgeCount_ofSimpleGraph] at hdir; omega
  have hK_wt : weightedEdgeCount ρ (empty (Fin n)) + (1 / 8 : ℝ) * (n : ℝ) ^ 2 <
      weightedEdgeCount ρ K := by
    rw [weightedEdgeCount_empty, zero_add, weightedEdgeCount_def, undirEdgeCount_ofSimpleGraph,
      dirEdgeCount_ofSimpleGraph, Nat.cast_zero, mul_zero, add_zero,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hn4 : 4 ≤ n := le_max_right N 4
    have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hcast : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast; linarith
    have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    rw [hch]; nlinarith
  exact hN n (le_max_left N 4) K hK_wt hK_free

/-- Vertex `ρ`-weighted degree in `G.induce (S : Set V)` equals `weightedDegreeOn ρ G v.1 S`. -/
theorem weightedDegree_induce_eq_weightedDegreeOn (ρ : ℝ) (G : MixedGraph V) (S : Finset V)
    (v : S) : weightedDegree ρ (G.induce (S : Set V)) v = weightedDegreeOn ρ G v.1 S := by
  classical
  have hu : (G.induce (S : Set V)).undirDegree v = undirDegreeOn G v.1 S := by
    rw [← undirDegreeOn_univ (G.induce (S : Set V)) v,
      undirDegreeOn_eq_card_filter (G.induce (S : Set V)) v Finset.univ,
      undirDegreeOn_eq_card_filter G v.1 S]
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ Finset.mem_filter.mpr ⟨w.2,
      (G.induce_undir_adj (S : Set V) v w).mp (Finset.mem_filter.mp hw).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ?_)
    rcases Finset.mem_filter.mp hu with ⟨huS, hadj⟩
    exact ⟨⟨u, huS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (G.induce_undir_adj (S : Set V) v ⟨u, huS⟩).mpr hadj⟩, rfl⟩
  have hd : (G.induce (S : Set V)).dirDegree v = dirDegreeOn G v.1 S := by
    rw [← dirDegreeOn_univ (G.induce (S : Set V)) v,
      dirDegreeOn_eq_card_filter (G.induce (S : Set V)) v Finset.univ,
      dirDegreeOn_eq_card_filter G v.1 S]
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ?_)
    · have hdir := (Finset.mem_filter.mp hw).2
      rw [G.induce_dir_adj, G.induce_dir_adj] at hdir
      exact Finset.mem_filter.mpr ⟨w.2, hdir⟩
    · rcases Finset.mem_filter.mp hu with ⟨huS, hadj⟩
      refine ⟨⟨u, huS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [G.induce_dir_adj, G.induce_dir_adj]; exact hadj
  rw [weightedDegree_def, weightedDegreeOn_def, hu, hd]

private lemma weightedDegreeOn_singleton_self (ρ : ℝ) (G : MixedGraph V) (v : V) :
    weightedDegreeOn ρ G v {v} = 0 := by
  classical
  have hu : undirDegreeOn G v {v} = 0 := by rw [undirDegreeOn_eq_card_filter]; simp
  have hd : dirDegreeOn G v {v} = 0 := by rw [dirDegreeOn_eq_card_filter]; simp
  simp [weightedDegreeOn_def, hu, hd]

/-- Deleting `v ∈ S` from `G.induce (S : Set V)` decreases `weightedEdgeCount ρ` by
`weightedDegreeOn ρ G v S`. -/
theorem weightedEdgeCount_induce_erase [DecidableEq V] (ρ : ℝ) (G : MixedGraph V) {S : Finset V}
    {v : V} (hv : v ∈ S) :
    weightedEdgeCount ρ (G.induce ((S.erase v : Finset V) : Set V)) =
      weightedEdgeCount ρ (G.induce (S : Set V)) - weightedDegreeOn ρ G v S := by
  have hS_sum : 2 * weightedEdgeCount ρ (G.induce (S : Set V)) =
      ∑ u ∈ S, weightedDegreeOn ρ G u S := by
    rw [← sum_weightedDegree ρ (G.induce (S : Set V))]
    simp_rw [weightedDegree_induce_eq_weightedDegreeOn]
    exact Finset.sum_coe_sort S fun u ↦ weightedDegreeOn ρ G u S
  have hE_sum : 2 * weightedEdgeCount ρ (G.induce ((S.erase v : Finset V) : Set V)) =
      ∑ u ∈ S.erase v, weightedDegreeOn ρ G u (S.erase v) := by
    rw [← sum_weightedDegree ρ (G.induce ((S.erase v : Finset V) : Set V))]
    simp_rw [weightedDegree_induce_eq_weightedDegreeOn]
    exact Finset.sum_coe_sort (S.erase v) fun u ↦ weightedDegreeOn ρ G u (S.erase v)
  have hsplit : S = {v} ∪ S.erase v := by
    ext u; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    by_cases huv : u = v <;> simp [huv, hv]
  have hdisj : Disjoint ({v} : Finset V) (S.erase v) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v S)
  have hdeg_split : ∀ u : V,
      weightedDegreeOn ρ G u S =
        weightedDegreeOn ρ G u {v} + weightedDegreeOn ρ G u (S.erase v) := fun u ↦ by
    conv_lhs => rw [hsplit]
    exact weightedDegreeOn_union_disjoint ρ G u hdisj
  have hsum_expand : ∑ u ∈ S, weightedDegreeOn ρ G u S =
      weightedDegreeOn ρ G v S + (∑ u ∈ S.erase v, weightedDegreeOn ρ G u {v}) +
        ∑ u ∈ S.erase v, weightedDegreeOn ρ G u (S.erase v) := by
    rw [← Finset.add_sum_erase S (fun u ↦ weightedDegreeOn ρ G u S) hv]
    simp_rw [hdeg_split]; rw [Finset.sum_add_distrib]; ring
  have hcomm : ∑ u ∈ S.erase v, weightedDegreeOn ρ G u {v} = weightedDegreeOn ρ G v S := by
    rw [sum_weightedDegreeOn_comm ρ G {v} (S.erase v), Finset.sum_singleton]
    linarith [hdeg_split v, weightedDegreeOn_singleton_self ρ G v]
  linarith

/-- **Minimum-degree peeling lemma**: for `1 < ρ`, `c ≥ 0`, and `ε > 0`, there exists `n₀` such
that every finite mixed graph `G` on `n ≥ n₀` vertices with `ρ`-weighted edge count exceeding
`(c + 3 * ε / 2) * (n ^ 2 / 2)` contains a nonempty induced subgraph `G.induce S` with
`√(ε / (2 * ρ)) * n ≤ #S` and minimum `ρ`-weighted degree strictly exceeding `(c + ε / 2) * #S`. -/
theorem exists_induce_minWeightedDegree_gt {ρ c ε : ℝ} (hρ : 1 < ρ) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (V : Type*) [Fintype V], n₀ ≤ Fintype.card V → ∀ G : MixedGraph V,
      (c + 3 * ε / 2) * ((Fintype.card V : ℝ) ^ 2 / 2) < weightedEdgeCount ρ G →
      ∃ S : Finset V, S.Nonempty ∧
        Real.sqrt (ε / (2 * ρ)) * (Fintype.card V : ℝ) ≤ (S.card : ℝ) ∧
        ∀ v : S, (c + ε / 2) * (S.card : ℝ) < weightedDegree ρ (G.induce (S : Set V)) v := by
  classical
  let n₀ : ℕ := max 1 ⌈2 * (c + ε / 2) / ε⌉₊
  refine ⟨n₀, fun V _ hcard G hdense ↦ ?_⟩
  let n : ℕ := Fintype.card V
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hcard
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_big : 2 * (c + ε / 2) / ε ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hcard)
  let Φ : Finset V → ℝ := fun S ↦
    weightedEdgeCount ρ (G.induce (S : Set V)) -
      (c + ε / 2) * ((S.card : ℝ) * ((S.card : ℝ) + 1) / 2)
  have huniv_wt : weightedEdgeCount ρ (G.induce ((Finset.univ : Finset V) : Set V)) =
      weightedEdgeCount ρ G := by
    have h1 := sum_weightedDegree ρ (G.induce ((Finset.univ : Finset V) : Set V))
    have h2 := sum_weightedDegree ρ G
    simp_rw [weightedDegree_induce_eq_weightedDegreeOn, weightedDegreeOn_univ] at h1
    have h3 : ∑ v : ((Finset.univ : Finset V) : Set V), weightedDegree ρ G v.1 =
        ∑ v : V, weightedDegree ρ G v :=
      Finset.sum_coe_sort Finset.univ fun v ↦ weightedDegree ρ G v
    linarith
  have hΦ_univ : ε * (n : ℝ) ^ 2 / 4 < Φ Finset.univ := by
    dsimp only [Φ]; rw [huniv_wt, Finset.card_univ]
    have hmul : 2 * (c + ε / 2) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn_big
    nlinarith
  let 𝒜 : Finset (Finset V) := Finset.univ.filter fun S ↦ ε * (n : ℝ) ^ 2 / 4 < Φ S
  obtain ⟨S, hS𝒜, hSmin⟩ := Finset.exists_min_image 𝒜 Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦ_univ⟩⟩
  have hΦS : ε * (n : ℝ) ^ 2 / 4 < Φ S := (Finset.mem_filter.mp hS𝒜).2
  have hwt_gt : ε * (n : ℝ) ^ 2 / 4 < weightedEdgeCount ρ (G.induce (S : Set V)) := by
    dsimp only [Φ] at hΦS
    linarith [show 0 ≤ (c + ε / 2) * ((S.card : ℝ) * ((S.card : ℝ) + 1) / 2) by positivity]
  have hwt_le : weightedEdgeCount ρ (G.induce (S : Set V)) ≤ ρ * ((S.card : ℝ) ^ 2 / 2) := by
    have h1 := weightedEdgeCount_le_mul_choose_two hρ.le (G.induce (S : Set V))
    have hcardS : Fintype.card ((S : Set V)) = S.card := Fintype.card_coe S
    rw [hcardS] at h1
    have hch : (S.card.choose 2 : ℝ) ≤ (S.card : ℝ) ^ 2 / 2 := by
      have hnat : 2 * S.card.choose 2 ≤ S.card * S.card := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self S.card).two_dvd]
        exact Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1)
      have hreal : (2 : ℝ) * (S.card.choose 2 : ℝ) ≤ (S.card : ℝ) ^ 2 := by
        simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hnat
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hch (by linarith))
  have hsq_lt : (Real.sqrt (ε / (2 * ρ)) * (n : ℝ)) ^ 2 < (S.card : ℝ) ^ 2 := by
    have hρ_pos : 0 < ρ := by linarith
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h2ρ : (0 : ℝ) < 2 * ρ := by positivity
    rw [show ε / (2 * ρ) * (n : ℝ) ^ 2 = (ε * (n : ℝ) ^ 2) / (2 * ρ) by ring]
    exact (div_lt_iff₀ h2ρ).mpr (by linarith)
  have hcard_lt : Real.sqrt (ε / (2 * ρ)) * (n : ℝ) < (S.card : ℝ) := by
    nlinarith [Real.sqrt_nonneg (ε / (2 * ρ)), Nat.cast_nonneg (α := ℝ) S.card]
  have hSne : S.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg _) hn_pos.le) hcard_lt)
  refine ⟨S, hSne, hcard_lt.le, fun v ↦ ?_⟩
  by_contra hle; push Not at hle; rw [weightedDegree_induce_eq_weightedDegreeOn] at hle
  let S' : Finset V := S.erase v.1
  have hS'_card : (S'.card : ℝ) = (S.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem v.2, Nat.cast_sub (Finset.card_pos.mpr hSne), Nat.cast_one]
  have hΦS' : Φ S ≤ Φ S' := by
    dsimp only [Φ]; rw [weightedEdgeCount_induce_erase ρ G v.2, hS'_card]; linarith
  exact not_lt_of_ge (hSmin S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦS.trans_le hΦS'⟩))
    (Finset.card_erase_lt_of_mem v.2)

end ExtremalSequenceAndPeeling

end Papers.arxiv_2210_12888
