module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Zahra Rahimi,
   "On the restricted size Ramsey number for a pair of cycles", arXiv:2208.08350,
   https://arxiv.org/abs/2208.08350, DOI: https://doi.org/10.1016/j.disc.2024.113891. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Regularity.TwoColorSzemeredi
public import Papers.arxiv_2208_08350.Defs

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Papers.arxiv_2208_08350.RegularityCounterexamples

/-!
# Regularity Facts and Almost-Complete Graph Properties

This module formalizes the foundational regularity-pair facts, two-color Szemerédi regularity
wrapper, almost-complete graph degree/Hamiltonicity facts, trimmed odd-path embedding lemma, and
statement-bound counterexamples from Section 4 of Tomasz Łuczak, Joanna Polcyn, and Zahra Rahimi,
*On the restricted size Ramsey number for a pair of cycles* (`arXiv:2208.08350v1`):

- **Fact 4.1**: extraction of strongly
  `(2 * ε)`-uniform subsets (`fact_stronglyUniform_subset`) together with the full quantified
  counterexample (`not_fact_stronglyUniform_subset_unrepaired`, proved in
  `Papers.arxiv_2208_08350.RegularityCounterexamples`) showing that for `ε = 1 / 256` and every
  size bound `n'`, `(1 - 2 * ε)`-sized subsets of an `ε`-uniform pair need not admit any
  strongly `ε`-uniform subset pair, and odd-length path embedding
  (`fact_odd_path_of_stronglyUniform` and `exists_odd_path_in_trimmed_uniform_pair`).
- **Lemma 4.2**: two-color Szemerédi regularity (`lemma_two_color_regularity`)
  with vertex-count lower bound `⌈1 / ε⌉₊ ≤ Fintype.card V`, accompanied by the full quantified
  `Fin 1` counterexample (`not_lemma_two_color_regularity_fin1`).
- **Fact 4.4 & Fact 4.5**: degree concentration
  (`fact_almostComplete_degree`, plus `not_fact_almostComplete_degree_fin2`) and Hamiltonian
  triangle-containing induced subgraphs (`fact_almostComplete_hamiltonian`,
  `hasNonBipartiteMatching_of_almostComplete_monochromatic`).

## Main declarations

- `Papers.arxiv_2208_08350.fact_stronglyUniform_subset`
- `Papers.arxiv_2208_08350.exists_stronglyUniform_highDeg_subset`
- `Papers.arxiv_2208_08350.not_fact_stronglyUniform_subset_unrepaired`
- `Papers.arxiv_2208_08350.fact_odd_path_of_stronglyUniform`
- `Papers.arxiv_2208_08350.exists_odd_path_in_trimmed_uniform_pair`
- `Papers.arxiv_2208_08350.lemma_two_color_regularity`
- `Papers.arxiv_2208_08350.not_lemma_two_color_regularity_fin1`
- `Papers.arxiv_2208_08350.fact_almostComplete_degree`
- `Papers.arxiv_2208_08350.not_fact_almostComplete_degree_fin2`
- `Papers.arxiv_2208_08350.fact_almostComplete_hamiltonian`
- `Papers.arxiv_2208_08350.hasNonBipartiteMatching_of_almostComplete_monochromatic`

## Source correspondence

- `main.tex` (`arXiv:2208.08350v1`):
  - Section 4, Fact 4.1 (i), (ii) (lines 422–440):
    `fact_stronglyUniform_subset`, `fact_odd_path_of_stronglyUniform`.
  - Section 4, Lemma 4.2 (lines 451–454): `lemma_two_color_regularity`.
  - Section 4, Fact 4.4 (lines 503–512): `fact_almostComplete_degree`.
  - Section 4, Fact 4.5 (lines 514–528): `fact_almostComplete_hamiltonian`,
    `hasNonBipartiteMatching_of_almostComplete_monochromatic`.

## Formalization Notes

Statement discrepancies logged in `README.md#formalization-notes` with compiling
counterexamples:
- In Fact 4.1(i) (`main.tex` lines 422–428), passing from an `ε`-uniform
  pair `(V₁, V₂)` to subsets `(W₁, W₂)` of size `≥ (1 - 2 * ε) * |V_i|` guarantees
  `(2 * ε)`-strong uniformity (`fact_stronglyUniform_subset`) rather than `ε`-strong uniformity
  (`not_fact_stronglyUniform_subset_unrepaired`).
- In Lemma 4.2 (`main.tex` lines 451–454), `1 / ε ≤ s` requires
  `⌈1 / ε⌉₊ ≤ Fintype.card V` since every part of a partition is nonempty
  (`not_lemma_two_color_regularity_fin1` on `Fin 1` at `ε = 1 / 2`).
- In Fact 4.4 (`main.tex` lines 503–512), bounding the low-degree set by
  `√ε * s` requires `1 ≤ 2 * √ε * s` (`not_fact_almostComplete_degree_fin2` on `Fin 2` at
  `ε = 1 / 100`).
-/

public section

namespace Papers.arxiv_2208_08350

open Finset SimpleGraph

/-! ### 1. Fact 4.1(i): Strongly Uniform Subsets and Parameter-2 Sharpness -/

section FactRGPart1

/-- **Fact 4.1(i)** (`main.tex` lines 426–428): for
`0 < ε < d / 100` and any disjoint `ε`-uniform pair `(V₁, V₂)` of edge density `d`, there exist
subsets `W₁ ⊆ V₁` and `W₂ ⊆ V₂` with `#W₁ ≥ (1 - 2 * ε) * #V₁`, `#W₂ ≥ (1 - 2 * ε) * #V₂`,
`|d(W₁, W₂) - d| < ε`, and `G.IsStronglyUniform (2 * ε) W₁ W₂`. -/
theorem fact_stronglyUniform_subset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite]
    {ε d : ℝ} {V₁ V₂ : Finset V}
    (hε : 0 < ε) (hεd : ε < d / 100) (hdisj : Disjoint V₁ V₂)
    (hu : G.IsUniform ε V₁ V₂) (hd : (G.edgeDensity V₁ V₂ : ℝ) = d) :
    ∃ W₁ ⊆ V₁, ∃ W₂ ⊆ V₂,
      (1 - 2 * ε) * #V₁ ≤ #W₁ ∧ (1 - 2 * ε) * #V₂ ≤ #W₂ ∧
      |(G.edgeDensity W₁ W₂ : ℝ) - d| < ε ∧ G.IsStronglyUniform (2 * ε) W₁ W₂ :=
  G.exists_isStronglyUniform_subset hε hεd hdisj hu hd

private lemma card_mul_card_mul_edgeDensity_local {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hpos : (0 : ℝ) < (#A : ℝ) * #B) :
    (#A : ℝ) * #B * (G.edgeDensity A B : ℝ) = #(G.interedges A B) := by
  rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_natCast, mul_div_cancel₀ _ hpos.ne']

private lemma card_interedges_eq_sum_deg_local {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite] (A B : Finset V) :
    #(G.interedges A B) = ∑ v ∈ A, #(G.neighborFinset v ∩ B) := by
  let f : V → V ↪ V × V := fun v ↦ ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have heq : G.interedges A B = A.biUnion fun v ↦ (G.neighborFinset v ∩ B).map (f v) := by
    ext ⟨v, w⟩
    simp only [f, mem_interedges_iff, mem_biUnion, mem_map, mem_inter, mem_neighborFinset]
    exact ⟨fun ⟨hv, hw, hvw⟩ ↦ ⟨v, hv, w, ⟨hvw, hw⟩, rfl⟩,
      fun ⟨_, hu, _, ⟨huw, hw'⟩, h⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨hu, hw', huw⟩⟩
  rw [heq, card_biUnion]
  · exact sum_congr rfl fun v _ ↦ card_map _
  · intro u _ v _ huv; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb; simp only [f, mem_map] at ha hb
    obtain ⟨_, _, ha_eq⟩ := ha; obtain ⟨_, _, hb_eq⟩ := hb
    exact huv ((Prod.mk.inj ha_eq).1.trans (Prod.mk.inj hb_eq).1.symm)

private lemma bad_deg_card_lt_mul_eps {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
    {ε d : ℝ} {s t : Finset V}
    (hε : 0 < ε) (hεd : ε < d / 100) (hu : G.IsUniform ε s t)
    (hd : (G.edgeDensity s t : ℝ) = d) :
    (#(s.filter fun v ↦ (#(G.neighborFinset v ∩ t) : ℝ) < (d - ε) * #t) : ℝ) < #s * ε := by
  set B := s.filter fun v ↦ (#(G.neighborFinset v ∩ t) : ℝ) < (d - ε) * #t
  have hd_le1 : d ≤ 1 := hd ▸ mod_cast G.edgeDensity_le_one s t
  have hε1 : ε ≤ 1 := by linarith
  have ht_pos : 0 < #t := Nat.pos_of_ne_zero fun h ↦ by
    rw [card_eq_zero.mp h, edgeDensity_empty_right] at hd; norm_num at hd; linarith
  by_contra! hB
  have hs_pos : 0 < #s := Nat.pos_of_ne_zero fun h ↦ by
    rw [card_eq_zero.mp h, edgeDensity_empty_left] at hd; norm_num at hd; linarith
  have hB_pos : 0 < #B := Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr hs_pos) hε).trans_le hB)
  have habs := hu (filter_subset _ _) Subset.rfl hB
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hε1)
  have hsum : (#(G.interedges B t) : ℝ) < #B * #t * (d - ε) := by
    rw [card_interedges_eq_sum_deg_local, Nat.cast_sum]
    have hlt := sum_lt_sum_of_nonempty (card_pos.mp hB_pos) fun v hv ↦ (mem_filter.mp hv).2
    have hconst : ∑ _v ∈ B, (d - ε) * #t = #B * #t * (d - ε) := by
      rw [sum_const, nsmul_eq_mul]; ring
    linarith
  have hBt_pos : (0 : ℝ) < (#B : ℝ) * #t :=
    mul_pos (Nat.cast_pos.mpr hB_pos) (Nat.cast_pos.mpr ht_pos)
  rw [← card_mul_card_mul_edgeDensity_local G B t hBt_pos] at hsum
  have hdens : (G.edgeDensity B t : ℝ) < d - ε := by nlinarith
  rw [hd, abs_sub_lt_iff] at habs; linarith

/-- Strengthened degree-trimmed extraction for an `ε`-uniform pair `(V₁, V₂)` of density `d`:
removing only vertices of degree `< (d - ε) * #V_j` retains strictly more than `(1 - ε) * #V_i`
vertices on each side, preserves minimum cross-degree `≥ (d - ε) * #V_j` into the opposite full
part, and yields `G.IsStronglyUniform (2 * ε) W₁ W₂`. -/
theorem exists_stronglyUniform_highDeg_subset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite]
    {ε d : ℝ} {V₁ V₂ : Finset V}
    (hε : 0 < ε) (hεd : ε < d / 100) (hdisj : Disjoint V₁ V₂)
    (hu : G.IsUniform ε V₁ V₂) (hd : (G.edgeDensity V₁ V₂ : ℝ) = d) :
    ∃ W₁ ⊆ V₁, ∃ W₂ ⊆ V₂,
      (1 - ε) * #V₁ < #W₁ ∧ (1 - ε) * #V₂ < #W₂ ∧
      (∀ v ∈ W₁, (d - ε) * #V₂ ≤ #(G.neighborFinset v ∩ V₂)) ∧
      (∀ w ∈ W₂, (d - ε) * #V₁ ≤ #(G.neighborFinset w ∩ V₁)) ∧
      |(G.edgeDensity W₁ W₂ : ℝ) - d| < ε ∧ G.IsStronglyUniform (2 * ε) W₁ W₂ := by
  have hd_le1 : d ≤ 1 := hd ▸ mod_cast G.edgeDensity_le_one V₁ V₂
  let W₁ : Finset V := V₁.filter fun v ↦ (d - ε) * #V₂ ≤ #(G.neighborFinset v ∩ V₂)
  let W₂ : Finset V := V₂.filter fun w ↦ (d - ε) * #V₁ ≤ #(G.neighborFinset w ∩ V₁)
  let B₁ : Finset V := V₁.filter fun v ↦ (#(G.neighborFinset v ∩ V₂) : ℝ) < (d - ε) * #V₂
  let B₂ : Finset V := V₂.filter fun w ↦ (#(G.neighborFinset w ∩ V₁) : ℝ) < (d - ε) * #V₁
  have hB₁_lt : (#B₁ : ℝ) < #V₁ * ε := bad_deg_card_lt_mul_eps hε hεd hu hd
  have hB₂_lt : (#B₂ : ℝ) < #V₂ * ε :=
    bad_deg_card_lt_mul_eps hε hεd hu.symm (by rw [G.edgeDensity_comm]; exact hd)
  have hW₁_gt : (1 - ε) * #V₁ < #W₁ := by
    have hsp : #W₁ + #B₁ = #V₁ := by
      simpa only [B₁, not_le] using card_filter_add_card_filter_not (s := V₁)
        (fun v ↦ (d - ε) * #V₂ ≤ (#(G.neighborFinset v ∩ V₂) : ℝ))
    have : (#W₁ : ℝ) + #B₁ = #V₁ := by exact_mod_cast hsp
    linarith
  have hW₂_gt : (1 - ε) * #V₂ < #W₂ := by
    have hsp : #W₂ + #B₂ = #V₂ := by
      simpa only [B₂, not_le] using card_filter_add_card_filter_not (s := V₂)
        (fun w ↦ (d - ε) * #V₁ ≤ (#(G.neighborFinset w ∩ V₁) : ℝ))
    have : (#W₂ : ℝ) + #B₂ = #V₂ := by exact_mod_cast hsp
    linarith
  have hW₁_eps : (#V₁ : ℝ) * ε ≤ #W₁ := by nlinarith [Nat.cast_nonneg (α := ℝ) #V₁]
  have hW₂_eps : (#V₂ : ℝ) * ε ≤ #W₂ := by nlinarith [Nat.cast_nonneg (α := ℝ) #V₂]
  have hdens : |(G.edgeDensity W₁ W₂ : ℝ) - d| < ε := by
    simpa [hd] using hu (filter_subset _ _) (filter_subset _ _) hW₁_eps hW₂_eps
  have hdens_ub : (G.edgeDensity W₁ W₂ : ℝ) ≤ d + ε := by linarith [(abs_sub_lt_iff.mp hdens).1]
  have hu2 : G.IsUniform (2 * ε) W₁ W₂ := by
    intro A hA B hB hAc hBc
    have hA_eps : (#V₁ : ℝ) * ε ≤ #A := by
      have : ε ≤ (1 - ε) * (2 * ε) := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) #V₁]
    have hB_eps : (#V₂ : ℝ) * ε ≤ #B := by
      have : ε ≤ (1 - ε) * (2 * ε) := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) #V₂]
    have h1 := hu (hA.trans (filter_subset _ _)) (hB.trans (filter_subset _ _)) hA_eps hB_eps
    have h2 := hu (filter_subset _ _) (filter_subset _ _) hW₁_eps hW₂_eps
    calc |(G.edgeDensity A B : ℝ) - G.edgeDensity W₁ W₂|
        = |((G.edgeDensity A B : ℝ) - G.edgeDensity V₁ V₂) -
            ((G.edgeDensity W₁ W₂ : ℝ) - G.edgeDensity V₁ V₂)| := by ring_nf
      _ ≤ |(G.edgeDensity A B : ℝ) - G.edgeDensity V₁ V₂| +
            |(G.edgeDensity W₁ W₂ : ℝ) - G.edgeDensity V₁ V₂| := abs_sub _ _
      _ < ε + ε := add_lt_add h1 h2
      _ = 2 * ε := by ring
  have hdeg_side : ∀ {A B A' B' : Finset V} {x : V},
      B' ⊆ B → (#(B.filter fun w ↦ (#(G.neighborFinset w ∩ A) : ℝ) < (d - ε) * #A) : ℝ) < #B * ε →
      (∀ w ∈ B, w ∈ B' ↔ (d - ε) * #A ≤ (#(G.neighborFinset w ∩ A) : ℝ)) →
      (G.edgeDensity A' B' : ℝ) ≤ d + ε →
      (d - ε) * #B ≤ (#(G.neighborFinset x ∩ B) : ℝ) →
      (G.edgeDensity A' B' : ℝ) * #B' / 10 ≤ #(G.neighborFinset x ∩ B') := by
    intro A B A' B' x hB'_sub hbad hB'_iff hd_ub hx_deg
    let Bb := B.filter fun w ↦ (#(G.neighborFinset w ∩ A) : ℝ) < (d - ε) * #A
    have hcov : G.neighborFinset x ∩ B ⊆ (G.neighborFinset x ∩ B') ∪ Bb := fun w hw ↦ by
      rw [mem_inter] at hw; rw [mem_union, mem_inter, mem_filter]
      by_cases hw_d : (d - ε) * #A ≤ (#(G.neighborFinset w ∩ A) : ℝ)
      · exact .inl ⟨hw.1, (hB'_iff w hw.2).mpr hw_d⟩
      · exact .inr ⟨hw.2, lt_of_not_ge hw_d⟩
    have hle_r : (#(G.neighborFinset x ∩ B) : ℝ) ≤ #(G.neighborFinset x ∩ B') + #Bb := by
      exact_mod_cast (card_le_card hcov).trans (card_union_le _ _)
    have hB'_le : (#B' : ℝ) ≤ #B := Nat.cast_le.mpr (card_le_card hB'_sub)
    have hdens_nn : (0 : ℝ) ≤ G.edgeDensity A' B' := mod_cast G.edgeDensity_nonneg A' B'
    have hd_nn : 0 ≤ d + ε := by linarith
    have h1 : (G.edgeDensity A' B' : ℝ) * #B' / 10 ≤ (d + ε) * #B / 10 := by gcongr
    have h2 : (d + ε) * #B / 10 ≤ (d - 2 * ε) * #B := by
      have : (d + ε) / 10 ≤ d - 2 * ε := by linarith
      calc (d + ε) * #B / 10 = ((d + ε) / 10) * #B := by ring
        _ ≤ (d - 2 * ε) * #B := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    linarith
  refine ⟨W₁, filter_subset _ _, W₂, filter_subset _ _, hW₁_gt, hW₂_gt,
    fun v hv ↦ (mem_filter.mp hv).2, fun w hw ↦ (mem_filter.mp hw).2, hdens,
    (G.isStronglyUniform_iff (2 * ε) W₁ W₂).mpr
      ⟨hdisj.mono (filter_subset _ _) (filter_subset _ _), hu2, ?_, ?_⟩⟩
  · exact fun v hv ↦ hdeg_side (filter_subset _ _) hB₂_lt
      (fun w hw ↦ by simp [W₂, hw]) hdens_ub (mem_filter.mp hv).2
  · intro w hw; rw [G.edgeDensity_comm]
    exact hdeg_side (filter_subset _ _) hB₁_lt (fun v hv ↦ by simp [W₁, hv])
      (by rw [G.edgeDensity_comm]; exact hdens_ub) (mem_filter.mp hw).2

/-- Full quantified refutation of unrepaired **Fact 4.1(i)** (`main.tex` lines 422–428):
exhibits `0 < ε < d / 100` (`ε = 1 / 256`, `d = 6291459 / 8388736`)
such that for every threshold `n' : ℕ`, there exist a finite graph `G` and disjoint subsets
`V₁, V₂` with `#V₁, #V₂ ≥ n'`, `G.IsUniform ε V₁ V₂`, and `(G.edgeDensity V₁ V₂ : ℝ) = d`,
for which **every** pair `W₁ ⊆ V₁, W₂ ⊆ V₂` with `#Wᵢ ≥ (1 - 2 * ε) * #Vᵢ` fails
`G.IsStronglyUniform ε W₁ W₂`. -/
theorem not_fact_stronglyUniform_subset_unrepaired :
    ∃ (ε d : ℝ), 0 < ε ∧ ε < d / 100 ∧ ∀ n' : ℕ,
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (G : SimpleGraph V) (_ : DecidableRel G.Adj) (V₁ V₂ : Finset V),
        n' ≤ #V₁ ∧ n' ≤ #V₂ ∧ Disjoint V₁ V₂ ∧
        G.IsUniform ε V₁ V₂ ∧ (G.edgeDensity V₁ V₂ : ℝ) = d ∧
        ∀ W₁ ⊆ V₁, ∀ W₂ ⊆ V₂,
          (1 - 2 * ε) * #V₁ ≤ #W₁ → (1 - 2 * ε) * #V₂ ≤ #W₂ →
          ¬G.IsStronglyUniform ε W₁ W₂ :=
  fact_stronglyUniform_unrepaired_counterexample

end FactRGPart1

/-! ### 2. Fact 4.1(ii): Odd-Path Embedding in Strongly Uniform and Trimmed Pairs -/

section FactRGPart2

/-- **Fact 4.1(ii)** (`main.tex` lines 429–432): for every
`0 < ε < d₀ / 100` there exists `n' : ℕ` (depending only on `ε, d₀`) such that in any locally
finite simple graph `G`, any strongly `ε`-uniform pair `(V₁, V₂)` with edge density `≥ d₀` and
`#V₁, #V₂ ≥ n'`, any `v₁ ∈ V₁` and `v₂ ∈ V₂`, and any odd `k` with
`3 ≤ k ≤ 2 * (1 - 2 * ε / d₀) * min #V₁ #V₂`, there is a simple path `p` from `v₁` to `v₂` of
length `k` supported in `V₁ ∪ V₂`. -/
theorem fact_odd_path_of_stronglyUniform {ε d₀ : ℝ} (hε : 0 < ε) (hεd₀ : ε < d₀ / 100) :
    ∃ n' : ℕ, ∀ {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      [G.LocallyFinite] {V₁ V₂ : Finset V},
      G.IsStronglyUniform ε V₁ V₂ → d₀ ≤ (G.edgeDensity V₁ V₂ : ℝ) →
      n' ≤ #V₁ → n' ≤ #V₂ → ∀ {v₁ v₂ : V}, v₁ ∈ V₁ → v₂ ∈ V₂ →
      ∀ {k : ℕ}, Odd k → 3 ≤ k → (k : ℝ) ≤ 2 * (1 - 2 * ε / d₀) * min #V₁ #V₂ →
      ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = k ∧ ∀ z ∈ p.support, z ∈ V₁ ∪ V₂ :=
  exists_walk_isPath_of_isStronglyUniform_le hε hεd₀

private lemma card_le_erase_add_one_local {V : Type*} [DecidableEq V] (S : Finset V) (x : V) :
    #S ≤ #(S.erase x) + 1 := by
  by_cases hx : x ∈ S
  · rw [card_erase_of_mem hx]; omega
  · rw [erase_eq_of_notMem hx]; omega

private lemma exists_good_neighbor_local {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
    {ε : ℝ} {s t A B : Finset V}
    (hu : G.IsUniform ε s t) (hA : A ⊆ t) (hB : B ⊆ s)
    (hA_card : (#t : ℝ) * ε ≤ #A) (hB_card : (#s : ℝ) * ε ≤ #B)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) :
    ∃ y ∈ A, ((G.edgeDensity s t : ℝ) - ε) * #B ≤ #(G.neighborFinset y ∩ B) := by
  by_contra! hbad
  have hcomm : #(G.interedges B A) = #(G.interedges A B) :=
    card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by simp only [mem_interedges_iff] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ by
        simp only [mem_interedges_iff] at hp
        exact ⟨(p.2, p.1), by simp only [mem_interedges_iff]; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩,
          rfl⟩)
  have hsum : (#(G.interedges B A) : ℝ) < (#B : ℝ) * #A * ((G.edgeDensity s t : ℝ) - ε) := by
    rw [hcomm, card_interedges_eq_sum_deg_local, Nat.cast_sum]
    have hlt := sum_lt_sum_of_nonempty hA_ne fun y hy ↦ hbad y hy
    have hconst : ∑ _y ∈ A, ((G.edgeDensity s t : ℝ) - ε) * #B =
        (#B : ℝ) * #A * ((G.edgeDensity s t : ℝ) - ε) := by rw [sum_const, nsmul_eq_mul]; ring
    linarith
  have hBA_pos : (0 : ℝ) < (#B : ℝ) * #A :=
    mul_pos (Nat.cast_pos.mpr hB_ne.card_pos) (Nat.cast_pos.mpr hA_ne.card_pos)
  rw [← card_mul_card_mul_edgeDensity_local G B A hBA_pos] at hsum
  have hdens : (G.edgeDensity B A : ℝ) < (G.edgeDensity s t : ℝ) - ε := by nlinarith
  have habs := hu hB hA hB_card hA_card; rw [abs_sub_lt_iff] at habs; linarith

private lemma exists_adj_local {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℝ} {s t B A : Finset V} (hu : G.IsUniform ε s t) (hB : B ⊆ s) (hA : A ⊆ t)
    (hB_card : (#s : ℝ) * ε ≤ #B) (hA_card : (#t : ℝ) * ε ≤ #A)
    (hd : ε < (G.edgeDensity s t : ℝ)) : ∃ x ∈ B, ∃ y ∈ A, G.Adj x y := by
  have habs := hu hB hA hB_card hA_card; rw [abs_sub_lt_iff] at habs
  have hpos : (0 : ℝ) < G.edgeDensity B A := by linarith
  have hne : (G.interedges B A).Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [edgeDensity_def, hem, card_empty] at hpos; simp at hpos
  obtain ⟨⟨x, y⟩, hxy⟩ := hne; rw [mem_interedges_iff] at hxy; exact ⟨x, hxy.1, y, hxy.2.1, hxy.2.2⟩

/-- Odd-length path embedding inside trimmed subsets `U'' ⊆ U` and `V'' ⊆ V` of an `ε`-uniform
pair `(U, V)` of density `≥ 1 / 5` (`0 < ε < 10⁻¹ ^ 5`): whenever `#U'' ≥ (1 - 2 * ε) * #U`,
`#V'' ≥ (1 - 2 * ε) * #V`, `2 / ε ≤ #U, #V`, and endpoints `v₁ ∈ U''`, `v₂ ∈ V''` have at least
`2 * ε * #V` and `2 * ε * #U` neighbors in `V''` and `U''`, there is a simple path from `v₁` to
`v₂` in `U'' ∪ V''` of every odd length `3 ≤ k ≤ 2 * (1 - 10 * ε) * min #U #V`. -/
theorem exists_odd_path_in_trimmed_uniform_pair {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite]
    {ε : ℝ} {U W U'' W'' : Finset V}
    (hε : 0 < ε) (hε_ub : ε < 10⁻¹ ^ 5) (hdisj : Disjoint U W)
    (hu : G.IsUniform ε U W) (hd : (1 / 5 : ℝ) ≤ (G.edgeDensity U W : ℝ))
    (hU_sub : U'' ⊆ U) (hW_sub : W'' ⊆ W)
    (hU''_card : (1 - 2 * ε) * #U ≤ #U'') (hW''_card : (1 - 2 * ε) * #W ≤ #W'')
    (hU_big : 2 / ε ≤ #U) (hW_big : 2 / ε ≤ #W)
    {v₁ v₂ : V} (hv₁ : v₁ ∈ U'') (hv₂ : v₂ ∈ W'')
    (hv₁_deg : 2 * ε * #W ≤ #(G.neighborFinset v₁ ∩ W''))
    (hv₂_deg : 2 * ε * #U ≤ #(G.neighborFinset v₂ ∩ U''))
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (hk_ub : (k : ℝ) ≤ 2 * (1 - 10 * ε) * min #U #W) :
    ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = k ∧ ∀ z ∈ p.support, z ∈ U'' ∪ W'' := by
  have hU_eps2 : 2 ≤ ε * #U := (div_le_iff₀' hε).mp hU_big
  have hW_eps2 : 2 ≤ ε * #W := (div_le_iff₀' hε).mp hW_big
  have hU_pos : 0 < #U := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hU_eps2; linarith
  have hW_pos : 0 < #W := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hW_eps2; linarith
  obtain ⟨m, rfl⟩ := hk_odd
  have hm1 : 1 ≤ m := by omega
  have hm_U : (m : ℝ) + 1 / 2 ≤ (1 - 10 * ε) * #U := by
    have h1 := hk_ub.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (min_le_left #U #W)) (by linarith))
    push_cast at h1; linarith
  have hm_W : (m : ℝ) + 1 / 2 ≤ (1 - 10 * ε) * #W := by
    have h1 := hk_ub.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (min_le_right #U #W)) (by linarith))
    push_cast at h1; linarith
  set Rcand := (G.neighborFinset v₂ ∩ U'').erase v₁
  have hRcand_ge : (⌈ε * #U⌉₊ : ℝ) ≤ #Rcand := by
    have her : (#(G.neighborFinset v₂ ∩ U'') : ℝ) ≤ #Rcand + 1 := by
      exact_mod_cast card_le_erase_add_one_local _ v₁
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ε * #U by positivity)]
  obtain ⟨R_U, hR_sub, hR_card⟩ := exists_subset_card_eq (Nat.cast_le (α := ℝ).mp hRcand_ge)
  have hR_U'' : R_U ⊆ U'' := hR_sub.trans ((erase_subset _ _).trans inter_subset_right)
  have hv₁_not_R : v₁ ∉ R_U := fun h ↦ notMem_erase v₁ _ (hR_sub h)
  have hR_adj : ∀ x ∈ R_U, G.Adj x v₂ := fun x hx ↦
    ((mem_neighborFinset G v₂ x).mp (mem_inter.mp (mem_of_mem_erase (hR_sub hx))).1).symm
  have hR_eps : (#U : ℝ) * ε ≤ #R_U := by rw [hR_card, mul_comm]; exact Nat.le_ceil _
  have hR_ub : (#R_U : ℝ) < ε * #U + 1 := hR_card ▸ Nat.ceil_lt_add_one (by positivity)
  have hdisj'' : Disjoint U'' W'' := hdisj.mono hU_sub hW_sub
  have hprefix : ∀ r ≤ m - 1, ∃ (u : V) (X Y : Finset V) (p : G.Walk v₁ u),
      u ∈ X ∧ X ⊆ U'' \ R_U ∧ Y ⊆ W''.erase v₂ ∧ #X = r + 1 ∧ #Y = r ∧
      p.IsPath ∧ p.length = 2 * r ∧ (∀ z ∈ p.support, z ∈ X ∨ z ∈ Y) ∧
      ε * #W ≤ #(G.neighborFinset u ∩ (W'' \ insert v₂ Y)) := by
    intro r hr; induction r with
    | zero =>
      refine ⟨v₁, {v₁}, ∅, .nil, mem_singleton_self v₁,
        singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hv₁, hv₁_not_R⟩), empty_subset _,
        card_singleton v₁, card_empty, Walk.IsPath.nil, rfl,
        fun z hz ↦ .inl (by simpa using hz), ?_⟩
      rw [show W'' \ insert v₂ ∅ = W''.erase v₂ by ext w; simp [and_comm]]
      have h1 := card_le_erase_add_one_local (G.neighborFinset v₁ ∩ W'') v₂
      rw [show (G.neighborFinset v₁ ∩ W'').erase v₂ = G.neighborFinset v₁ ∩ W''.erase v₂ by
        ext w; simp [and_left_comm]] at h1
      linarith [show (#(G.neighborFinset v₁ ∩ W'') : ℝ) ≤
        #(G.neighborFinset v₁ ∩ W''.erase v₂) + 1 by exact_mod_cast h1]
    | succ r ih =>
      obtain ⟨u, X, Y, p, _, hXU, hYW, hXc, hYc, hp_path, hp_len, hp_sup, hu_deg⟩ :=
        ih (Nat.le_of_succ_le hr)
      set A_W := G.neighborFinset u ∩ (W'' \ insert v₂ Y)
      set S_av := U'' \ (R_U ∪ X)
      have hAW_sub : A_W ⊆ W := (inter_subset_right.trans sdiff_subset).trans hW_sub
      have hSav_sub : S_av ⊆ U := sdiff_subset.trans hU_sub
      have hAW_eps : (#W : ℝ) * ε ≤ #A_W := by linarith
      have hSav_6 : 6 * ε * #U ≤ #S_av := by
        have h1 : #(U'' \ (R_U ∪ X)) + #(R_U ∪ X) ≥ #U'' := by
          have := card_sdiff_add_card_inter U'' (R_U ∪ X)
          have := card_le_card (inter_subset_right (s₁ := U'') (s₂ := R_U ∪ X)); omega
        have h2 : #(R_U ∪ X) ≤ #R_U + #X := card_union_le _ _
        have h3 : (r : ℝ) + 1 ≤ (m : ℝ) - 1 := by exact_mod_cast hr
        have h1r : (#U'' : ℝ) ≤ #S_av + (#R_U + #X) := by
          exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
        rw [hXc] at h1r; push_cast at h1r; linarith
      have hSav_eps : (#U : ℝ) * ε ≤ #S_av := by linarith
      have hAW_ne : A_W.Nonempty :=
        card_pos.mp (Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr hW_pos) hε).trans_le hAW_eps))
      have hSav_ne : S_av.Nonempty :=
        card_pos.mp (Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr hU_pos) hε).trans_le hSav_eps))
      obtain ⟨y, hyA, hy_deg⟩ :=
        exists_good_neighbor_local hu hAW_sub hSav_sub hAW_eps hSav_eps hAW_ne hSav_ne
      set B_U := G.neighborFinset y ∩ S_av
      set T_nx := W'' \ insert v₂ (insert y Y)
      have hBU_eps : (#U : ℝ) * ε ≤ #B_U := by
        have hcoef : 1 ≤ ((G.edgeDensity U W : ℝ) - ε) * 6 := by linarith
        have : ε * #U ≤ ((G.edgeDensity U W : ℝ) - ε) * (6 * ε * #U) := by
          calc ε * #U ≤ (((G.edgeDensity U W : ℝ) - ε) * 6) * (ε * #U) :=
                le_mul_of_one_le_left (by positivity) hcoef
            _ = ((G.edgeDensity U W : ℝ) - ε) * (6 * ε * #U) := by ring
        have hmul := mul_le_mul_of_nonneg_left hSav_6 (show 0 ≤ (G.edgeDensity U W : ℝ) - ε by
          linarith)
        linarith
      have hTnx_6 : 6 * ε * #W ≤ #T_nx := by
        have h1 : #(W'' \ insert v₂ (insert y Y)) + #(insert v₂ (insert y Y)) ≥ #W'' := by
          have := card_sdiff_add_card_inter W'' (insert v₂ (insert y Y))
          have := card_le_card (inter_subset_right (s₁ := W'') (s₂ := insert v₂ (insert y Y)))
          omega
        have h2 : #(insert v₂ (insert y Y)) ≤ #Y + 2 := by
          have := card_insert_le v₂ (insert y Y); have := card_insert_le y Y; omega
        have h3 : (r : ℝ) + 1 ≤ (m : ℝ) - 1 := by exact_mod_cast hr
        have h1r : (#W'' : ℝ) ≤ #T_nx + (#Y + 2) := by
          exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
        rw [hYc] at h1r; linarith
      have hTnx_eps : (#W : ℝ) * ε ≤ #T_nx := by linarith
      have hBU_ne : B_U.Nonempty :=
        card_pos.mp (Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr hU_pos) hε).trans_le hBU_eps))
      have hTnx_ne : T_nx.Nonempty :=
        card_pos.mp (Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr hW_pos) hε).trans_le hTnx_eps))
      obtain ⟨x', hx'B, hx'_deg⟩ := exists_good_neighbor_local hu.symm
        (inter_subset_right.trans hSav_sub) (sdiff_subset.trans hW_sub)
        hBU_eps hTnx_eps hBU_ne hTnx_ne
      rw [G.edgeDensity_comm] at hx'_deg
      have hx'_eps : ε * #W ≤ #(G.neighborFinset x' ∩ T_nx) := by
        have hcoef : 1 ≤ ((G.edgeDensity U W : ℝ) - ε) * 6 := by linarith
        have : ε * #W ≤ ((G.edgeDensity U W : ℝ) - ε) * (6 * ε * #W) := by
          calc ε * #W ≤ (((G.edgeDensity U W : ℝ) - ε) * 6) * (ε * #W) :=
                le_mul_of_one_le_left (by positivity) hcoef
            _ = ((G.edgeDensity U W : ℝ) - ε) * (6 * ε * #W) := by ring
        have hmul := mul_le_mul_of_nonneg_left hTnx_6 (show 0 ≤ (G.edgeDensity U W : ℝ) - ε by
          linarith)
        linarith
      have hy_adj : G.Adj u y := (mem_neighborFinset G u y).mp (mem_inter.mp hyA).1
      have hy_W'' : y ∈ W'' := sdiff_subset (mem_inter.mp hyA).2
      have hy_not : y ∉ insert v₂ Y := (mem_sdiff.mp (mem_inter.mp hyA).2).2
      have hy_not_Y : y ∉ Y := fun h ↦ hy_not (mem_insert_of_mem h)
      have hy_ne_v₂ : y ≠ v₂ := fun h ↦ hy_not (mem_insert.mpr (.inl h))
      have hx'_adj : G.Adj y x' := (mem_neighborFinset G y x').mp (mem_inter.mp hx'B).1
      have hx'_Sav : x' ∈ S_av := (mem_inter.mp hx'B).2
      have hx'_U'' : x' ∈ U'' := (mem_sdiff.mp hx'_Sav).1
      have hx'_not_RX : x' ∉ R_U ∪ X := (mem_sdiff.mp hx'_Sav).2
      have hx'_not_R : x' ∉ R_U := fun h ↦ hx'_not_RX (mem_union_left _ h)
      have hx'_not_X : x' ∉ X := fun h ↦ hx'_not_RX (mem_union_right _ h)
      have hy_not_p : y ∉ p.support := fun h ↦ (hp_sup y h).elim
        (fun hX ↦ (Finset.disjoint_left.mp hdisj'') (mem_sdiff.mp (hXU hX)).1 hy_W'') hy_not_Y
      have hp1 : (p.concat hy_adj).IsPath := hp_path.concat hy_not_p hy_adj
      have hx'_not_p1 : x' ∉ (p.concat hy_adj).support := fun h ↦ by
        simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at h
        rcases h with hxp | rfl
        · exact (hp_sup x' hxp).elim hx'_not_X
            (fun hY ↦ (Finset.disjoint_left.mp hdisj'') hx'_U'' (erase_subset _ _ (hYW hY)))
        · exact (Finset.disjoint_left.mp hdisj'') hx'_U'' hy_W''
      refine ⟨x', insert x' X, insert y Y, (p.concat hy_adj).concat hx'_adj,
        mem_insert_self x' X, insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨hx'_U'', hx'_not_R⟩, hXU⟩,
        insert_subset_iff.mpr ⟨mem_erase.mpr ⟨hy_ne_v₂, hy_W''⟩, hYW⟩,
        by rw [card_insert_of_notMem hx'_not_X, hXc],
        by rw [card_insert_of_notMem hy_not_Y, hYc],
        hp1.concat hx'_not_p1 hx'_adj, by simp [hp_len]; ring, ?_, hx'_eps⟩
      intro z hz
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with (hzp | rfl) | rfl
      · exact (hp_sup z hzp).elim (fun hX ↦ .inl (mem_insert_of_mem hX))
          (fun hY ↦ .inr (mem_insert_of_mem hY))
      · exact .inr (mem_insert_self z Y)
      · exact .inl (mem_insert_self z X)
  obtain ⟨u, X, Y, p, _, hXU, hYW, _, _, hp_path, hp_len, hp_sup, hu_deg⟩ :=
    hprefix (m - 1) le_rfl
  obtain ⟨x_m, hx_m_R, y, hy_mem, hxy⟩ := exists_adj_local hu (hR_U''.trans hU_sub)
    ((inter_subset_right.trans sdiff_subset).trans hW_sub) hR_eps
    (mul_comm ε (#W : ℝ) ▸ hu_deg) (by linarith)
  have hy_adj_u : G.Adj u y := (mem_neighborFinset G u y).mp (mem_inter.mp hy_mem).1
  have hy_T : y ∈ W'' \ insert v₂ Y := (mem_inter.mp hy_mem).2
  have hy_W'' : y ∈ W'' := sdiff_subset hy_T
  have hy_not_v₂Y : y ∉ insert v₂ Y := (mem_sdiff.mp hy_T).2
  have hy_not_Y : y ∉ Y := fun h ↦ hy_not_v₂Y (mem_insert_of_mem h)
  have hy_ne_v₂ : y ≠ v₂ := fun h ↦ hy_not_v₂Y (mem_insert.mpr (.inl h))
  have hy_not_p : y ∉ p.support := fun h ↦ (hp_sup y h).elim
    (fun hyX ↦ (Finset.disjoint_left.mp hdisj'') (mem_sdiff.mp (hXU hyX)).1 hy_W'') hy_not_Y
  have hp1 : (p.concat hy_adj_u).IsPath := hp_path.concat hy_not_p hy_adj_u
  have hx_m_U'' : x_m ∈ U'' := hR_U'' hx_m_R
  have hx_m_not_p1 : x_m ∉ (p.concat hy_adj_u).support := fun h ↦ by
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at h
    rcases h with hx_p | rfl
    · exact (hp_sup x_m hx_p).elim (fun hX ↦ (mem_sdiff.mp (hXU hX)).2 hx_m_R)
        (fun hY ↦ (Finset.disjoint_left.mp hdisj'') hx_m_U'' (erase_subset _ _ (hYW hY)))
    · exact (Finset.disjoint_left.mp hdisj'') hx_m_U'' hy_W''
  have hp2 : ((p.concat hy_adj_u).concat hxy.symm).IsPath := hp1.concat hx_m_not_p1 hxy.symm
  have hv₂_not_p2 : v₂ ∉ ((p.concat hy_adj_u).concat hxy.symm).support := fun h ↦ by
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at h
    rcases h with (hv₂_p | rfl) | rfl
    · exact (hp_sup v₂ hv₂_p).elim
        (fun hX ↦ (Finset.disjoint_left.mp hdisj'') (mem_sdiff.mp (hXU hX)).1 hv₂)
        (fun hY ↦ notMem_erase v₂ W'' (hYW hY))
    · exact hy_ne_v₂.symm rfl
    · exact (Finset.disjoint_left.mp hdisj'') hx_m_U'' hv₂
  refine ⟨((p.concat hy_adj_u).concat hxy.symm).concat (hR_adj x_m hx_m_R),
    hp2.concat hv₂_not_p2 (hR_adj x_m hx_m_R), by simp only [Walk.length_concat, hp_len]; omega,
    fun z hz ↦ ?_⟩
  simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with ((hzp | rfl) | rfl) | rfl
  · exact (hp_sup z hzp).elim (fun hX ↦ mem_union_left _ (sdiff_subset (hXU hX)))
      (fun hY ↦ mem_union_right _ (erase_subset _ _ (hYW hY)))
  · exact mem_union_right _ hy_W''
  · exact mem_union_left _ hx_m_U''
  · exact mem_union_right _ hv₂

end FactRGPart2

/-! ### 3. Lemma 4.2: Simultaneous Two-Color Szemerédi Regularity & `Fin 1` Sharpness -/

section LemmaSRL

/-- **Lemma 4.2** (`main.tex` lines 451–454): for every `ε > 0` there exists
`S : ℕ` (`SimpleGraph.twoColorRegularityBound ε ⌈1 / ε⌉₊`) such that every finite graph `G` on `V`
with `⌈1 / ε⌉₊ ≤ Fintype.card V` and every two-coloring `C : G.EdgeLabeling (Fin 2)` admit an
equipartition `P` of `V` into `s = #P.parts` parts with `1 / ε ≤ s ≤ S` that is simultaneously
`ε`-uniform for both `C.labelGraph 0` and `C.labelGraph 1`. -/
theorem lemma_two_color_regularity {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2)),
      ⌈1 / ε⌉₊ ≤ Fintype.card V →
      ∃ P : Finpartition (univ : Finset V),
        P.IsEquipartition ∧ 1 / ε ≤ (#P.parts : ℝ) ∧ #P.parts ≤ S ∧
        P.IsUniform (C.labelGraph 0) ε ∧ P.IsUniform (C.labelGraph 1) ε := by
  refine ⟨twoColorRegularityBound ε ⌈1 / ε⌉₊, fun {V} _ _ G _ C hV ↦ ?_⟩
  classical
  obtain ⟨P, hPeq, hl, hS, hU0, hU1⟩ :=
    szemeredi_regularity_two_color_le_bound (C.labelGraph 0) (C.labelGraph 1) hε hV
  exact ⟨P, hPeq, (Nat.le_ceil (1 / ε)).trans (Nat.cast_le.mpr hl), hS, hU0, hU1⟩

/-- Full quantified refutation of unrepaired **Lemma 4.2** (`main.tex`
lines 451–454) when `⌈1 / ε⌉₊ ≤ Fintype.card V` is omitted: at `ε = 1 / 2`, for every
`S : ℕ`, the empty graph on `Fin 1` with the constant two-coloring admits no equipartition
`P : Finpartition univ` with `1 / ε ≤ #P.parts`, since `#P.parts ≤ #(univ : Finset (Fin 1)) = 1`.
-/
theorem not_lemma_two_color_regularity_fin1 :
    ∃ ε : ℝ, 0 < ε ∧ ∀ S : ℕ,
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (G : SimpleGraph V) (_ : DecidableRel G.Adj) (C : G.EdgeLabeling (Fin 2)),
        ¬∃ P : Finpartition (univ : Finset V),
          P.IsEquipartition ∧ 1 / ε ≤ (#P.parts : ℝ) ∧ #P.parts ≤ S ∧
          P.IsUniform (C.labelGraph 0) ε ∧ P.IsUniform (C.labelGraph 1) ε := by
  refine ⟨1 / 2, by norm_num, fun _S ↦ ?_⟩
  let instAdj : DecidableRel (⊥ : SimpleGraph (Fin 1)).Adj := fun _ _ ↦ isFalse id
  let C : (⊥ : SimpleGraph (Fin 1)).EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun _ _ _ ↦ 0) (fun _ _ _ ↦ rfl)
  refine ⟨Fin 1, inferInstance, inferInstance, ⊥, instAdj, C, ?_⟩
  rintro ⟨P, _, hP, _, _, _⟩
  have hle : #P.parts ≤ #(univ : Finset (Fin 1)) := by
    calc #P.parts = ∑ _u ∈ P.parts, 1 := by simp
      _ ≤ ∑ u ∈ P.parts, #u := sum_le_sum fun u hu ↦ (P.nonempty_of_mem_parts hu).card_pos
      _ = #(univ : Finset (Fin 1)) := P.sum_card_parts
  rw [card_univ, Fintype.card_fin] at hle
  have hr : (#P.parts : ℝ) ≤ 1 := by exact_mod_cast hle
  norm_num at hP; linarith

end LemmaSRL

/-! ### 4. Facts 4.4 & 4.5: Almost-Complete Graphs `K_s^ε` -/

section AlmostCompleteFacts

/-- **Fact 4.4** (`main.tex` lines 503–506): in an `ε`-almost-complete graph
`K` on `W` (`0 ≤ ε`, `1 ≤ 2 * √ε * Fintype.card W`), at most `√ε * Fintype.card W` vertices have
degree strictly less than `(1 - 2 * √ε) * Fintype.card W`. -/
theorem fact_almostComplete_degree {W : Type*} [Fintype W] [DecidableEq W]
    {ε : ℝ} {K : SimpleGraph W} [DecidableRel K.Adj]
    (hε : 0 ≤ ε) (hs : 1 ≤ 2 * √ε * Fintype.card W) (hK : IsAlmostComplete ε K) :
    (#(univ.filter fun v : W ↦ (K.degree v : ℝ) < (1 - 2 * √ε) * Fintype.card W) : ℝ) ≤
      √ε * Fintype.card W :=
  almostComplete_minDegree_subset K hε hs (isAlmostComplete_iff.mp hK)

/-- Sharpness witness for Fact 4.4 on `Fin 2` at `ε = 1 / 100`: `⊤` on `Fin 2`
satisfies `IsAlmostComplete (1 / 100) ⊤`, yet both vertices have degree `1 < 8 / 5`, exceeding
`√(1 / 100) * 2 = 1 / 5` when `1 ≤ 2 * √ε * Fintype.card W` is omitted. -/
theorem not_fact_almostComplete_degree_fin2 :
    IsAlmostComplete (1 / 100 : ℝ) (⊤ : SimpleGraph (Fin 2)) ∧
      √(1 / 100 : ℝ) * Fintype.card (Fin 2) <
        #(univ.filter fun v : Fin 2 ↦
          ((⊤ : SimpleGraph (Fin 2)).degree v : ℝ) <
            (1 - 2 * √(1 / 100 : ℝ)) * Fintype.card (Fin 2)) := by
  obtain ⟨hmiss, hlt⟩ := almostComplete_small_s_counterexample_fin2
  exact ⟨isAlmostComplete_iff.mpr hmiss, hlt⟩

/-- **Fact 4.5** (`main.tex` lines 514–517): if `0 < ε`,
`1 / √ε ≤ Fintype.card W`, `IsAlmostComplete ε K`, and `S : Finset W` satisfies
`11 * √ε * Fintype.card W ≤ #S`, then there exists an even-sized subset `S' ⊆ S` with
`(#S : ℝ) - 2 * √ε * Fintype.card W ≤ #S'` whose induced subgraph `K.induce (S' : Set W)` is
Hamiltonian, contains a triangle, is connected, and admits a perfect matching. -/
theorem fact_almostComplete_hamiltonian {W : Type*} [Fintype W] [DecidableEq W]
    {ε : ℝ} {K : SimpleGraph W} [DecidableRel K.Adj]
    (hε : 0 < ε) (hs : 1 / √ε ≤ Fintype.card W) (hK : IsAlmostComplete ε K)
    {S : Finset W} (hS : 11 * √ε * Fintype.card W ≤ #S) :
    ∃ S' ⊆ S, (#S : ℝ) - 2 * √ε * Fintype.card W ≤ #S' ∧ Even #S' ∧
      (K.induce (S' : Set W)).IsHamiltonian ∧
      ¬(K.induce (S' : Set W)).CliqueFree 3 ∧
      (K.induce (S' : Set W)).Connected ∧
      ∃ M : (K.induce (S' : Set W)).Subgraph, M.IsPerfectMatching :=
  exists_clique_three_and_hamiltonian_of_almostComplete K hε hs (isAlmostComplete_iff.mp hK) hS

private lemma not_isBipartite_of_not_cliqueFree_three {α : Type*} {H : SimpleGraph α}
    (h : ¬H.CliqueFree 3) : ¬H.IsBipartite := by
  classical
  intro hbip
  obtain ⟨c⟩ := hbip
  apply h
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp ht
  have h1 : (c x).val ≠ (c y).val := fun he ↦ c.valid hxy (Fin.ext he)
  have h2 : (c x).val ≠ (c z).val := fun he ↦ c.valid hxz (Fin.ext he)
  have h3 : (c y).val ≠ (c z).val := fun he ↦ c.valid hyz (Fin.ext he)
  have := (c x).isLt; have := (c y).isLt; have := (c z).isLt
  omega

/-- Corollary of Fact 4.5: if `0 < ε`, `1 / √ε ≤ Fintype.card W`,
`IsAlmostComplete ε K`, `11 * √ε * Fintype.card W ≤ #S`, and every `K`-edge inside `S` belongs to
`H : SimpleGraph W`, then `H` satisfies `HasNonBipartiteMatching ((#S : ℝ) - 2 * √ε * s) H`. -/
theorem hasNonBipartiteMatching_of_almostComplete_monochromatic {W : Type*} [Fintype W]
    [DecidableEq W] {ε : ℝ} {K : SimpleGraph W} [DecidableRel K.Adj] {H : SimpleGraph W}
    (hε : 0 < ε) (hs : 1 / √ε ≤ Fintype.card W) (hK : IsAlmostComplete ε K)
    {S : Finset W} (hS : 11 * √ε * Fintype.card W ≤ #S)
    (hmono : ∀ ⦃u v : W⦄, u ∈ S → v ∈ S → K.Adj u v → H.Adj u v) :
    HasNonBipartiteMatching ((#S : ℝ) - 2 * √ε * Fintype.card W) H := by
  obtain ⟨S', hS'_sub, hS'_lb, _, _, hTri, hConn, M₀, hPM⟩ :=
    fact_almostComplete_hamiltonian hε hs hK hS
  let f : K.induce (S' : Set W) →g H :=
    ⟨Subtype.val, fun {u v} huv ↦ hmono (hS'_sub u.2) (hS'_sub v.2) huv⟩
  have hf_inj : Function.Injective f := Subtype.val_injective
  obtain ⟨x₀⟩ := hConn.nonempty
  let c : H.ConnectedComponent := H.connectedComponentMk (f x₀)
  have hsupp : ∀ x : (S' : Set W), f x ∈ c.supp := fun x ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact (hConn x x₀).map f
  have hnb : ¬(H.induce c.supp).IsBipartite := by
    intro hbip
    obtain ⟨col⟩ := hbip
    exact not_isBipartite_of_not_cliqueFree_three hTri
      ⟨col.comp ⟨fun x ↦ ⟨f x, hsupp x⟩, fun hxy ↦ f.map_adj hxy⟩⟩
  let M : H.Subgraph := M₀.map f
  have hM_match : M.IsMatching := hPM.1.map f hf_inj
  have hM_verts : M.verts = (S' : Set W) := by
    ext w; simp only [M, Subgraph.map_verts, hPM.2.verts_eq_univ, Set.image_univ]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hw ↦ ⟨⟨w, hw⟩, rfl⟩⟩
  refine hasNonBipartiteMatching_iff.mpr ⟨c, M, hnb, hM_match, ?_, ?_⟩
  · rw [hM_verts]; intro w hw; exact hsupp ⟨w, hw⟩
  · rw [hM_verts, Set.ncard_coe_finset]
    exact Nat.ceil_le.mpr hS'_lb

end AlmostCompleteFacts

end Papers.arxiv_2208_08350
