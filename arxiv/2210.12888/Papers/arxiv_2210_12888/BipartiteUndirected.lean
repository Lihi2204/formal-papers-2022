module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Edward Yu, "Turán problems for
   mixed graphs", arXiv:2210.12888v4, https://arxiv.org/abs/2210.12888v4, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12888.Supersaturation

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Characterization and Undirected Mixed-Graph Turán Density Coefficients

This module formalizes Section 2.2 (and the monochromatic-head `2`-coloring criterion of
Theorem 1.6(ii) plus unconditional blowup invariance) of Mani and Yu, *Turán Problems for Mixed
Graphs* (`arXiv:2210.12888v4`), under standard Lean axioms:

1. **Bipartite characterization (Proposition 2.6 & Theorem 1.6(ii))**:
   `θ(K_{\overrightarrow{t, t}}) = ∞`, the dichotomy
   `θ(F) = ∞ ↔ ∃ t ≥ 1, F ⊑ₘ K_{\overrightarrow{t, t}}`,
   the universal finite bound `θ(F) ≤ 2`, the monochromatic-head proper `2`-coloring criterion,
   and unconditional blowup invariance `turanDensityCoeff_blowup_unconditional`.
2. **Undirected mixed graphs (Observation 2.7)**:
   exact evaluation of `θ(ofSimpleGraph H)` for `χ(H) ≤ 2` and `χ(H) = r ≥ 3`, together with the
   underlying-graph upper bound `turanDensityCoeff_le_ofSimpleGraph_underlying`.

## Main declarations

- `Papers.arxiv_2210_12888.turanDensityCoeff_dirCompleteBipartite_eq_top`,
  `Papers.arxiv_2210_12888.familyTuranDensityCoeff_le_two_of_free_dirCompleteBipartite`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_le_two_of_free_dirCompleteBipartite`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_eq_top_iff_exists_isContained_dirCompleteBipartite`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_le_two_of_ne_top`,
  `Papers.arxiv_2210_12888.turanDensityCoeffReal_le_two_of_ne_top`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_eq_top_iff_coloring`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_eq_top_iff_coloring_eq_one`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_blowup_unconditional`
- `Papers.arxiv_2210_12888.turanDensityCoeff_ofSimpleGraph_of_chromaticNumber_le_two`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_ofSimpleGraph_of_three_le_chromaticNumber`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_ofSimpleGraph_of_three_le_chromaticNumber_div`,
  `Papers.arxiv_2210_12888.turanDensityCoeffReal_ofSimpleGraph_of_three_le_chromaticNumber`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_le_ofSimpleGraph_underlying`

## Source correspondence

- `arxiv_submission.tex`:
  - Proposition 2.6 & Theorem 1.6(ii):
    `turanDensityCoeff_dirCompleteBipartite_eq_top`,
    `familyTuranDensityCoeff_le_two_of_free_dirCompleteBipartite`,
    `turanDensityCoeff_le_two_of_free_dirCompleteBipartite`,
    `turanDensityCoeff_eq_top_iff_exists_isContained_dirCompleteBipartite`,
    `turanDensityCoeff_le_two_of_ne_top`, `turanDensityCoeffReal_le_two_of_ne_top`,
    `turanDensityCoeff_eq_top_iff_coloring`, `turanDensityCoeff_eq_top_iff_coloring_eq_one`.
  - Lemma 2.5 (unconditional extension):
    `turanDensityCoeff_blowup_unconditional`.
  - Observation 2.7:
    `turanDensityCoeff_ofSimpleGraph_of_chromaticNumber_le_two`,
    `turanDensityCoeff_ofSimpleGraph_of_three_le_chromaticNumber`,
    `turanDensityCoeff_ofSimpleGraph_of_three_le_chromaticNumber_div`,
    `turanDensityCoeffReal_ofSimpleGraph_of_three_le_chromaticNumber`,
    `turanDensityCoeff_le_ofSimpleGraph_underlying`.
-/

public section

namespace Papers.arxiv_2210_12888

open Combinatorics Combinatorics.MixedGraph Filter Finset Function
open scoped Combinatorics.MixedGraph ENNReal NNReal SimpleGraph

section ChooseTwoHelpers

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma choose_two_le_sq_div_two (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have hnat : 2 * n.choose 2 ≤ n ^ 2 := by
    rw [two_mul_choose_two, sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have hreal : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
  linarith

private lemma sq_div_four_le_choose_two {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
  have hnat : n ^ 2 ≤ 4 * n.choose 2 := by
    have h1 := two_mul_choose_two n
    have h2 : n * n ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n (by omega)
    rw [sq]; linarith
  have hreal : (n : ℝ) ^ 2 ≤ 4 * (n.choose 2 : ℝ) := by exact_mod_cast hnat
  linarith

end ChooseTwoHelpers

section BipartiteCharacterization

/-- `dirCompleteBipartite a b` has undirected edge density `0`. -/
@[simp] theorem undirDensity_dirCompleteBipartite (a b : ℕ) :
    undirDensity (dirCompleteBipartite a b) = 0 := by
  rw [undirDensity_def, undirEdgeCount_dirCompleteBipartite, Nat.cast_zero, zero_div]

/-- For every `t ≥ 1`, `dirCompleteBipartite t t` has directed edge density at least `1 / 2`. -/
theorem half_le_dirDensity_dirCompleteBipartite {t : ℕ} (ht : 1 ≤ t) :
    (1 / 2 : ℝ) ≤ dirDensity (dirCompleteBipartite t t) := by
  rw [dirDensity_def, dirEdgeCount_dirCompleteBipartite]
  have hcard : Fintype.card (Fin t ⊕ Fin t) = 2 * t := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  rw [hcard, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2)
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))]
  have hle := choose_two_le_sq_div_two (2 * t); push_cast at hle ⊢; linarith

private lemma sum_swap_injective {α β : Type*} :
    Injective (Sum.swap : α ⊕ β → β ⊕ α) := fun x y h ↦ by cases x <;> cases y <;> simp_all

private lemma dirCompleteBipartite_isContained_of_bipartite_arcs {n n₀ t m₁ : ℕ}
    (ht : 1 ≤ t) (hm₁_le : m₁ ≤ 2 * n₀)
    (hm₁ : ∀ (H : SimpleGraph (Fin n₀ ⊕ Fin n₀)) [DecidableRel H.Adj],
      m₁ ≤ Fintype.card (Fin n₀ ⊕ Fin n₀) →
      (1 / 8 : ℝ) * (Fintype.card (Fin n₀ ⊕ Fin n₀) : ℝ) ^ 2 ≤ (#H.edgeFinset : ℝ) →
      completeBipartiteGraph (Fin t) (Fin t) ⊑ H)
    (G : MixedGraph (Fin n)) [DecidableRel G.dir.Adj]
    (φ : Fin n₀ ⊕ Fin n₀ → Fin n) (hφ_inj : Injective φ)
    (hcnt : n₀ ^ 2 ≤ 2 * #{p : Fin n₀ × Fin n₀ | G.dir.Adj (φ (.inl p.1)) (φ (.inr p.2))}) :
    dirCompleteBipartite t t ⊑ₘ G := by
  let B : SimpleGraph (Fin n₀ ⊕ Fin n₀) :=
    { Adj := fun x y ↦ match x, y with
        | .inl a, .inr b => G.dir.Adj (φ (.inl a)) (φ (.inr b))
        | .inr b, .inl a => G.dir.Adj (φ (.inl a)) (φ (.inr b))
        | _, _ => False
      symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
      loopless := ⟨fun x h ↦ by cases x <;> exact h⟩ }
  let : DecidableRel B.Adj := fun x y ↦ by
    cases x <;> cases y <;> dsimp only [B] <;> infer_instance
  let Fwd : Finset (Fin n₀ × Fin n₀) :=
    univ.filter fun p ↦ G.dir.Adj (φ (.inl p.1)) (φ (.inr p.2))
  have hFwd_le : #Fwd ≤ #B.edgeFinset :=
    Finset.card_le_card_of_injOn (fun p : Fin n₀ × Fin n₀ ↦ s(Sum.inl p.1, Sum.inr p.2))
      (fun p hp ↦ by
        rw [mem_coe, SimpleGraph.mem_edgeFinset]; exact (mem_filter.mp (mem_coe.mp hp)).2)
      (fun _ _ _ _ hEq ↦ by
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
        · exact (Sum.inl_ne_inr h1).elim)
  have hB_card : Fintype.card (Fin n₀ ⊕ Fin n₀) = 2 * n₀ := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have hB_edges : (1 / 8 : ℝ) * (Fintype.card (Fin n₀ ⊕ Fin n₀) : ℝ) ^ 2 ≤ (#B.edgeFinset : ℝ) := by
    have h1 : (n₀ : ℝ) ^ 2 ≤ 2 * (#Fwd : ℝ) := by exact_mod_cast hcnt
    have h2 : (#Fwd : ℝ) ≤ (#B.edgeFinset : ℝ) := by exact_mod_cast hFwd_le
    rw [hB_card]; push_cast; linarith
  obtain ⟨ψ⟩ := hm₁ B (hB_card ▸ hm₁_le) hB_edges
  have hB_lr : ∀ {x y : Fin n₀ ⊕ Fin n₀}, B.Adj x y →
      (x.isLeft ∧ y.isRight ∧ G.dir.Adj (φ x) (φ y)) ∨
        (x.isRight ∧ y.isLeft ∧ G.dir.Adj (φ y) (φ x)) := by
    rintro (a | b) (c | d) h <;> first | exact h.elim | exact .inl ⟨rfl, rfl, h⟩ |
      exact .inr ⟨rfl, rfl, h⟩
  have hψ_adj : ∀ a b : Fin t, B.Adj (ψ (.inl a)) (ψ (.inr b)) := fun a b ↦
    ψ.toHom.map_adj (show (completeBipartiteGraph (Fin t) (Fin t)).Adj (.inl a) (.inr b) by simp)
  let z₀ : Fin t := ⟨0, ht⟩
  rcases h0 : ψ (.inl z₀) with a₀ | b₀
  · have hinr : ∀ b : Fin t, (ψ (.inr b)).isRight := fun b ↦ by
      have hadj := hψ_adj z₀ b; rw [h0] at hadj
      rcases hB_lr hadj with ⟨_, hr, _⟩ | ⟨hr, _, _⟩; exacts [hr, by simp at hr]
    have hinl : ∀ a : Fin t, (ψ (.inl a)).isLeft := fun a ↦ by
      rcases hB_lr (hψ_adj a z₀) with ⟨hl, _, _⟩ | ⟨_, hl, _⟩
      exacts [hl, absurd (hinr z₀) (by simp [hl])]
    refine isContained_iff_exists_injective.mpr
      ⟨φ ∘ ψ, hφ_inj.comp ψ.injective, fun _ _ h ↦ h.elim, fun x y hxy ↦ ?_⟩
    rcases (dirCompleteBipartite_dir_adj t t x y).mp hxy with ⟨a, b, rfl, rfl⟩
    rcases hB_lr (hψ_adj a b) with ⟨_, _, hdir⟩ | ⟨hr, _, _⟩
    exacts [hdir, absurd (hinl a) (by simp [hr])]
  · have hinr : ∀ b : Fin t, (ψ (.inr b)).isLeft := fun b ↦ by
      have hadj := hψ_adj z₀ b; rw [h0] at hadj
      rcases hB_lr hadj with ⟨hl, _, _⟩ | ⟨_, hl, _⟩; exacts [by simp at hl, hl]
    have hinl : ∀ a : Fin t, (ψ (.inl a)).isRight := fun a ↦ by
      rcases hB_lr (hψ_adj a z₀) with ⟨_, hr, _⟩ | ⟨hr, _, _⟩
      exacts [absurd (hinr z₀) (by simp [hr]), hr]
    refine isContained_iff_exists_injective.mpr
      ⟨φ ∘ ψ ∘ Sum.swap, hφ_inj.comp (ψ.injective.comp sum_swap_injective),
        fun _ _ h ↦ h.elim, fun x y hxy ↦ ?_⟩
    rcases (dirCompleteBipartite_dir_adj t t x y).mp hxy with ⟨a, b, rfl, rfl⟩
    rcases hB_lr (hψ_adj b a) with ⟨hl, _, _⟩ | ⟨_, _, hdir⟩
    exacts [absurd (hinl b) (by simp [hl]), hdir]

/-- Every directed complete bipartite mixed graph `dirCompleteBipartite t t` has
`turanDensityCoeff = ⊤`. -/
theorem turanDensityCoeff_dirCompleteBipartite_eq_top (t : ℕ) :
    turanDensityCoeff (dirCompleteBipartite t t) = ⊤ := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [turanDensityCoeff_eq_top_iff_dirDensity]
    exact fun _ _ ↦ Filter.Eventually.of_forall fun _ _ hfree ↦ (hfree IsContained.of_isEmpty).elim
  · rw [turanDensityCoeff_eq_top_iff_dirDensity]
    intro δ hδ
    obtain ⟨m₁, hm₁⟩ := SimpleGraph.erdos_stone_completeBipartiteGraph t (η := 1 / 8) (by norm_num)
    let n₀ : ℕ := max m₁ 1
    obtain ⟨N₁, hN₁⟩ :=
      SimpleGraph.erdos_stone_completeBipartiteGraph n₀ (η := δ / 4) (by positivity)
    filter_upwards [eventually_ge_atTop (max N₁ 2)] with n hn G hfree
    by_contra hgt; push Not at hgt; apply hfree
    classical
    have hN₁_le : N₁ ≤ n := (le_max_left N₁ 2).trans hn
    have h2_le : 2 ≤ n := (le_max_right N₁ 2).trans hn
    let Hd : SimpleGraph (Fin n) := G.dir.toSimpleGraphInclusive
    have hHd_edges : (δ / 4) * (Fintype.card (Fin n) : ℝ) ^ 2 ≤ (#Hd.edgeFinset : ℝ) := by
      have hcard : #Hd.edgeFinset = G.dirEdgeCount := by
        rw [dirEdgeCount_def, G.isOrientationOf_dir.arcCount_eq_card_edgeFinset]
      have hmul : (G.dirEdgeCount : ℝ) = dirDensity G * (n.choose 2 : ℝ) := by
        simpa [Fintype.card_fin] using (dirDensity_mul_choose_two G (by simpa using h2_le)).symm
      rw [hcard, Fintype.card_fin, hmul]
      have hchoose_lb := sq_div_four_le_choose_two h2_le
      nlinarith [Nat.cast_nonneg (α := ℝ) (n.choose 2)]
    obtain ⟨φ⟩ := hN₁ Hd (by simpa [Fintype.card_fin] using hN₁_le) hHd_edges
    let Fwd : Finset (Fin n₀ × Fin n₀) :=
      univ.filter fun p ↦ G.dir.Adj (φ (.inl p.1)) (φ (.inr p.2))
    let Bwd : Finset (Fin n₀ × Fin n₀) :=
      univ.filter fun p ↦ G.dir.Adj (φ (.inr p.2)) (φ (.inl p.1))
    have hsum_ge : n₀ ^ 2 ≤ #Fwd + #Bwd := by
      have hcover : (univ : Finset (Fin n₀ × Fin n₀)) ⊆ Fwd ∪ Bwd := fun p _ ↦ by
        have hadj : Hd.Adj (φ (.inl p.1)) (φ (.inr p.2)) :=
          φ.toHom.map_adj (by simp [completeBipartiteGraph_adj])
        rcases G.isOrientationOf_dir.adj_or_adj_of_adj hadj with hf | hb
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hf⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hb⟩)
      have hcard_u : #(univ : Finset (Fin n₀ × Fin n₀)) = n₀ ^ 2 := by simp [sq]
      rw [← hcard_u]
      exact (Finset.card_le_card hcover).trans (Finset.card_union_le Fwd Bwd)
    have hm₁_le : m₁ ≤ 2 * n₀ := by have := le_max_left m₁ 1; omega
    by_cases hfwd : n₀ ^ 2 ≤ 2 * #Fwd
    · exact dirCompleteBipartite_isContained_of_bipartite_arcs ht hm₁_le hm₁ G φ φ.injective hfwd
    · have hbwd : n₀ ^ 2 ≤ 2 * #Bwd := by omega
      have hswap_cnt :
          #{p : Fin n₀ × Fin n₀ |
              G.dir.Adj ((φ ∘ Sum.swap) (.inl p.1)) ((φ ∘ Sum.swap) (.inr p.2))} = #Bwd :=
        Finset.card_nbij Prod.swap
          (fun p hp ↦ by rw [mem_coe, mem_filter] at hp ⊢; exact ⟨mem_univ _, hp.2⟩)
          (fun _ _ _ _ h ↦ Prod.swap_injective h)
          (fun q hq ↦ by
            rw [mem_coe, mem_filter] at hq
            exact ⟨q.swap, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hq.2⟩), Prod.swap_swap q⟩)
      exact dirCompleteBipartite_isContained_of_bipartite_arcs ht hm₁_le hm₁ G
        (φ ∘ Sum.swap) (φ.injective.comp sum_swap_injective) (hswap_cnt.symm ▸ hbwd)

/-- If every `dirCompleteBipartite t t` (`t ≥ 1`) is `ℱ`-free, then
`familyTuranDensityCoeff ℱ ≤ 2`. -/
theorem familyTuranDensityCoeff_le_two_of_free_dirCompleteBipartite {ι : Type*} {U : ι → Type*}
    {ℱ : (i : ι) → MixedGraph (U i)}
    (h : ∀ t ≥ 1, IsFamilyFree ℱ (dirCompleteBipartite t t)) :
    familyTuranDensityCoeff ℱ ≤ 2 := by
  rw [familyTuranDensityCoeff_def]
  refine iSup₂_le fun ρ hρ ↦ ?_
  by_contra hgt; push Not at hgt
  have hρ_gt : (2 : ℝ) < (ρ : ℝ) := by exact_mod_cast hgt
  obtain ⟨N, hN⟩ := hρ.eventually_fintype (ε := ((ρ : ℝ) - 2) / 4) (by linarith)
  let t : ℕ := max N 1
  have ht1 : 1 ≤ t := le_max_right N 1
  have hcard : N ≤ Fintype.card (Fin t ⊕ Fin t) := by
    rw [Fintype.card_sum, Fintype.card_fin]; have := le_max_left N 1; omega
  have hbound := hN (Fin t ⊕ Fin t) hcard (dirCompleteBipartite t t) (h t ht1)
  rw [undirDensity_dirCompleteBipartite, zero_add] at hbound
  have := mul_le_mul_of_nonneg_left (half_le_dirDensity_dirCompleteBipartite ht1) ρ.coe_nonneg
  linarith

/-- If every `dirCompleteBipartite t t` (`t ≥ 1`) is `F`-free, then
`turanDensityCoeff F ≤ 2`. -/
theorem turanDensityCoeff_le_two_of_free_dirCompleteBipartite {W : Type*} {F : MixedGraph W}
    (h : ∀ t ≥ 1, F.Free (dirCompleteBipartite t t)) :
    turanDensityCoeff F ≤ 2 := by
  simpa using familyTuranDensityCoeff_le_two_of_free_dirCompleteBipartite
    (ℱ := fun _ : Unit ↦ F) (fun t ht ↦ isFamilyFree_unit.mpr (h t ht))

/-- **Bipartite characterization of `θ(F) = ∞`**: `turanDensityCoeff F = ⊤` holds if and only if
`F` embeds into `dirCompleteBipartite t t` for some `t ≥ 1`. -/
theorem turanDensityCoeff_eq_top_iff_exists_isContained_dirCompleteBipartite {W : Type*}
    {F : MixedGraph W} :
    turanDensityCoeff F = ⊤ ↔ ∃ t ≥ 1, F ⊑ₘ dirCompleteBipartite t t := by
  refine ⟨fun htop ↦ ?_, fun ⟨t, _, hsub⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno
    have hle := turanDensityCoeff_le_two_of_free_dirCompleteBipartite hno
    rw [htop] at hle; exact not_le_of_gt (by norm_num : (2 : ℝ≥0∞) < ⊤) hle
  · have hge := IsContained.turanDensityCoeff_le hsub
    rw [turanDensityCoeff_dirCompleteBipartite_eq_top t] at hge; exact top_unique hge

/-- **Universal finite upper bound**: whenever `turanDensityCoeff F ≠ ⊤`,
`turanDensityCoeff F ≤ 2`. -/
theorem turanDensityCoeff_le_two_of_ne_top {W : Type*} {F : MixedGraph W}
    (hfin : turanDensityCoeff F ≠ ⊤) : turanDensityCoeff F ≤ 2 :=
  turanDensityCoeff_le_two_of_free_dirCompleteBipartite fun t ht hsub ↦
    hfin (turanDensityCoeff_eq_top_iff_exists_isContained_dirCompleteBipartite.mpr ⟨t, ht, hsub⟩)

/-- Real-valued universal finite upper bound: whenever `turanDensityCoeff F ≠ ⊤`,
`turanDensityCoeffReal F ≤ 2`. -/
theorem turanDensityCoeffReal_le_two_of_ne_top {W : Type*} {F : MixedGraph W}
    (hfin : turanDensityCoeff F ≠ ⊤) : turanDensityCoeffReal F ≤ 2 := by
  rw [turanDensityCoeffReal_def]
  exact ((ENNReal.toReal_le_toReal hfin (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mpr
    (turanDensityCoeff_le_two_of_ne_top hfin)).trans_eq (by norm_num)

/-- **Monochromatic-head `2`-coloring characterization of `θ(F) = ∞`**: a finite mixed graph `F`
satisfies `turanDensityCoeff F = ⊤` if and only if `F.underlying` admits a proper `2`-coloring in
which all head vertices of `F` receive the same color. -/
theorem turanDensityCoeff_eq_top_iff_coloring {W : Type*} [Finite W] {F : MixedGraph W} :
    turanDensityCoeff F = ⊤ ↔
      ∃ (c : F.underlying.Coloring (Fin 2)) (col : Fin 2), ∀ v, F.IsHead v → c v = col := by
  rw [turanDensityCoeff_eq_top_iff_exists_isContained_dirCompleteBipartite,
    exists_isContained_dirCompleteBipartite_iff_coloring]

/-- Normalized monochromatic-head `2`-coloring characterization of `θ(F) = ∞` (all heads colored
`1`). -/
theorem turanDensityCoeff_eq_top_iff_coloring_eq_one {W : Type*} [Finite W] {F : MixedGraph W} :
    turanDensityCoeff F = ⊤ ↔
      ∃ c : F.underlying.Coloring (Fin 2), ∀ v, F.IsHead v → c v = 1 := by
  rw [turanDensityCoeff_eq_top_iff_exists_isContained_dirCompleteBipartite,
    exists_isContained_dirCompleteBipartite_iff_coloring_eq_one]

/-- **Unconditional blowup invariance**: for every finite mixed graph `F` and every `t ≥ 1`,
`turanDensityCoeff (F.blowup t) = turanDensityCoeff F`. -/
theorem turanDensityCoeff_blowup_unconditional {W : Type*} [Finite W] (F : MixedGraph W)
    {t : ℕ} (ht : 1 ≤ t) :
    turanDensityCoeff (F.blowup t) = turanDensityCoeff F := by
  by_cases hfin : turanDensityCoeff F = ⊤
  · rw [hfin]
    obtain ⟨c, col, hc⟩ := turanDensityCoeff_eq_top_iff_coloring.mp hfin
    exact turanDensityCoeff_eq_top_iff_coloring.mpr
      ⟨SimpleGraph.Coloring.mk (fun p : W × Fin t ↦ c p.1) fun {p q} hpq ↦ by
        rw [underlying_blowup] at hpq; exact c.valid hpq,
      col, fun p hp ↦ hc p.1 ((F.isHead_blowup t p).mp hp)⟩
  · exact turanDensityCoeff_blowup F hfin ht

end BipartiteCharacterization

section UndirectedMixedGraphs

/-- Every purely undirected finite mixed graph `ofSimpleGraph H` with `H.chromaticNumber ≤ 2` has
`turanDensityCoeff = ⊤`. -/
theorem turanDensityCoeff_ofSimpleGraph_of_chromaticNumber_le_two {W : Type*} [Finite W]
    (H : SimpleGraph W) (hchi : H.chromaticNumber ≤ 2) :
    turanDensityCoeff (ofSimpleGraph H) = ⊤ := by
  rw [turanDensityCoeff_eq_top_iff_coloring, underlying_ofSimpleGraph]
  have hchi' : H.chromaticNumber ≤ ((2 : ℕ) : ℕ∞) := by simpa using hchi
  obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hchi'
  exact ⟨c, 0, fun v hv ↦ (not_isHead_ofSimpleGraph H v hv).elim⟩

private lemma turanGraph_chromaticNumber_le {n k : ℕ} (hk : 0 < k) :
    (SimpleGraph.turanGraph n k).chromaticNumber ≤ k :=
  SimpleGraph.chromaticNumber_le_iff_colorable.mpr ⟨SimpleGraph.Coloring.mk
    (fun i : Fin n ↦ (⟨i.val % k, Nat.mod_lt i.val hk⟩ : Fin k)) fun {_ _} huv hEq ↦
      (SimpleGraph.turanGraph_adj.mp huv) (congrArg Fin.val hEq)⟩

private lemma isValidDensityCoeff_ofSimpleGraph_of_three_le_chromaticNumber {W : Type*} [Finite W]
    (H : SimpleGraph W) {r : ℕ} (hr : 3 ≤ r) (hchi : H.chromaticNumber = r) :
    IsValidDensityCoeff (ofSimpleGraph H) (((r : ℝ) - 1) / ((r : ℝ) - 2)) := by
  cases nonempty_fintype W
  let ρ : ℝ := ((r : ℝ) - 1) / ((r : ℝ) - 2)
  have hr2 : (0 : ℝ) < (r : ℝ) - 2 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hρ1 : 1 ≤ ρ := by dsimp only [ρ]; rw [one_le_div hr2]; linarith
  have hρpos : 0 < ρ := by linarith
  obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hchi.le
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  have hH_sub : H ⊑ SimpleGraph.completeEquipartiteGraph r (Fintype.card W) :=
    ⟨⟨⟨fun w ↦ (c w, eW w), fun {_ _} h ↦ by
        simpa [SimpleGraph.completeEquipartiteGraph_adj] using c.valid h⟩,
      fun _ _ h ↦ eW.injective (congrArg Prod.snd h)⟩⟩
  intro ε hε
  let η : ℝ := ε / (2 * ρ)
  obtain ⟨N₁, hN₁⟩ := SimpleGraph.erdos_stone_of_density (r := r - 1) (by omega)
    (Fintype.card W) (η := η) (by positivity)
  let N₂ : ℕ := ⌈(2 + ε) / ε⌉₊ + 2
  filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn G hfree
  classical
  have hN₁_le : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hN₂_le : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  have h2_le : 2 ≤ n := by dsimp only [N₂] at hN₂_le; omega
  have hedge_lt : (#G.underlying.edgeFinset : ℝ) <
      (1 - 1 / ((r - 1 : ℕ) : ℝ) + η) * ((n : ℝ) ^ 2 / 2) := by
    by_contra hge; push Not at hge
    have hsub := hN₁ G.underlying (by simpa [Fintype.card_fin] using hN₁_le)
      (by simpa [Fintype.card_fin] using hge)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hsub
    exact (ofSimpleGraph_free_iff_underlying.mp hfree) (hH_sub.trans hsub)
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h2_le)
  have hdens_le : undirDensity G + ρ * dirDensity G ≤
      ρ * ((#G.underlying.edgeFinset : ℝ) / (n.choose 2 : ℝ)) := by
    rw [G.card_edgeFinset_underlying, undirDensity_def, dirDensity_def, Fintype.card_fin,
      Nat.cast_add, add_div, mul_add]
    nlinarith [show (0 : ℝ) ≤ (G.undirEdgeCount : ℝ) / (n.choose 2 : ℝ) by positivity]
  have hchoose_eq : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hreal : (2 : ℝ) * (n.choose 2 : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_two n
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hreal; linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2_le
    linarith
  have hcoeff : ρ * (1 - 1 / ((r - 1 : ℕ) : ℝ) + η) = 1 + ε / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    dsimp only [ρ, η]; field_simp [hr2.ne', hr1.ne', hρpos.ne']; ring
  have hratio : ((n : ℝ) ^ 2 / 2) / (n.choose 2 : ℝ) = 1 + 1 / ((n : ℝ) - 1) := by
    rw [hchoose_eq]; field_simp [hn1_pos.ne']; ring
  have htail : (1 + ε / 2) * (1 / ((n : ℝ) - 1)) ≤ ε / 2 := by
    have hdiv : (2 + ε) / ε ≤ (n : ℝ) - 1 := by
      have h1 : (2 + ε) / ε ≤ (⌈(2 + ε) / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN₂_le
      dsimp only [N₂] at h2; push_cast at h2; linarith
    have := (div_le_iff₀ hε).mp hdiv
    rw [mul_one_div, div_le_iff₀ hn1_pos]; linarith
  calc
    undirDensity G + ρ * dirDensity G
        ≤ ρ * ((#G.underlying.edgeFinset : ℝ) / (n.choose 2 : ℝ)) := hdens_le
    _ ≤ ρ * (((1 - 1 / ((r - 1 : ℕ) : ℝ) + η) * ((n : ℝ) ^ 2 / 2)) / (n.choose 2 : ℝ)) := by gcongr
    _ = (ρ * (1 - 1 / ((r - 1 : ℕ) : ℝ) + η)) * (((n : ℝ) ^ 2 / 2) / (n.choose 2 : ℝ)) := by ring
    _ = (1 + ε / 2) * (1 + 1 / ((n : ℝ) - 1)) := by rw [hcoeff, hratio]
    _ ≤ 1 + ε := by linarith

private lemma turanDensityCoeff_ofSimpleGraph_le_of_three_le_chromaticNumber {W : Type*}
    (H : SimpleGraph W) {r : ℕ} (hr : 3 ≤ r) (hchi : H.chromaticNumber = r) :
    turanDensityCoeff (ofSimpleGraph H) ≤ ENNReal.ofReal (((r : ℝ) - 1) / ((r : ℝ) - 2)) := by
  have hr2 : (0 : ℝ) < (r : ℝ) - 2 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  rw [turanDensityCoeff_def]
  refine iSup₂_le fun ρ hρ ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
  by_contra hgt; push Not at hgt
  let γ : ℝ := ((r : ℝ) - 2) / ((r : ℝ) - 1)
  have hγpos : 0 < γ := by positivity
  have hργ : 1 < (ρ : ℝ) * γ := by
    have := mul_lt_mul_of_pos_right hgt hγpos
    have hcancel : (((r : ℝ) - 1) / ((r : ℝ) - 2)) * γ = 1 := by
      dsimp only [γ]; field_simp [hr2.ne', hr1.ne']
    linarith
  let ε : ℝ := ((ρ : ℝ) * γ - 1) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hρ ε hε)
  let N₂ : ℕ := ⌈(ρ : ℝ) * ((r : ℝ) - 1) / (2 * ε)⌉₊ + 2
  let n : ℕ := max N₁ N₂
  have hN₂_le : N₂ ≤ n := le_max_right N₁ N₂
  have h2_le : 2 ≤ n := le_trans (by dsimp only [N₂]; omega) hN₂_le
  let Tn : SimpleGraph (Fin n) := SimpleGraph.turanGraph n (r - 1)
  obtain ⟨Dn, hDn⟩ := SimpleGraph.exists_isOrientationOf Tn
  let Gn : MixedGraph (Fin n) := ofDigraph Dn hDn.isOriented
  have hGn_free : (ofSimpleGraph H).Free Gn := by
    rw [ofSimpleGraph_free_iff_underlying, underlying_ofDigraph, hDn.toSimpleGraphInclusive_eq]
    rintro ⟨f⟩
    have hle : (r : ℕ∞) ≤ ((r - 1 : ℕ) : ℕ∞) :=
      hchi ▸ (SimpleGraph.chromaticNumber_mono_of_hom f.toHom).trans
        (turanGraph_chromaticNumber_le (by omega))
    have hnat : r ≤ r - 1 := by exact_mod_cast hle
    omega
  have hbound := hN₁ n (le_max_left N₁ N₂) Gn hGn_free
  have hα : undirDensity Gn = 0 := by
    rw [undirDensity_def, undirEdgeCount_ofDigraph, Nat.cast_zero, zero_div]
  rw [hα, zero_add] at hbound
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h2_le)
  have hdir_lb : γ - ((r : ℝ) - 1) / (8 * (n.choose 2 : ℝ)) ≤ dirDensity Gn := by
    rw [dirDensity_def, dirEdgeCount_ofDigraph, hDn.arcCount_eq_card_edgeFinset, Fintype.card_fin]
    have hturan := SimpleGraph.sub_le_card_edgeFinset_turanGraph_real n (r - 1) (by omega)
    have hgamma_eq : 1 - 1 / ((r - 1 : ℕ) : ℝ) = γ := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; dsimp only [γ]; field_simp [hr1.ne']; ring
    rw [hgamma_eq, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hturan
    have h1 := mul_le_mul_of_nonneg_left (choose_two_le_sq_div_two n) hγpos.le
    have hdiv := div_le_div_of_nonneg_right (show γ * (n.choose 2 : ℝ) - ((r : ℝ) - 1) / 8 ≤
      (#Tn.edgeFinset : ℝ) by linarith) hchoose_pos.le
    rwa [sub_div, mul_div_cancel_right₀ _ hchoose_pos.ne', div_div] at hdiv
  have htail : (ρ : ℝ) * (((r : ℝ) - 1) / (8 * (n.choose 2 : ℝ))) < ε := by
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    have hn_gt : (ρ : ℝ) * ((r : ℝ) - 1) / (2 * ε) < (n : ℝ) := by
      have h1 := Nat.le_ceil ((ρ : ℝ) * ((r : ℝ) - 1) / (2 * ε))
      have h2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN₂_le
      dsimp only [N₂] at h2; push_cast at h2; linarith
    have h1 := (div_lt_iff₀ (show (0 : ℝ) < 2 * ε by positivity)).mp hn_gt
    have h2 := mul_le_mul_of_nonneg_left hn_le_sq (show (0 : ℝ) ≤ 2 * ε by positivity)
    have hge := sq_div_four_le_choose_two h2_le
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have := mul_le_mul_of_nonneg_left hdir_lb ρ.coe_nonneg
  dsimp only [ε] at hbound htail; linarith

/-- **Undirected mixed graphs with `χ(H) = r ≥ 3`** (`1 + 1 / (r - 2)` form):
`turanDensityCoeff (ofSimpleGraph H) = ENNReal.ofReal (1 + 1 / (r - 2))`. -/
theorem turanDensityCoeff_ofSimpleGraph_of_three_le_chromaticNumber {W : Type*} [Finite W]
    (H : SimpleGraph W) {r : ℕ} (hr : 3 ≤ r) (hchi : H.chromaticNumber = r) :
    turanDensityCoeff (ofSimpleGraph H) = ENNReal.ofReal (1 + 1 / ((r : ℝ) - 2)) := by
  have hr2 : (r : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [show 1 + 1 / ((r : ℝ) - 2) = ((r : ℝ) - 1) / ((r : ℝ) - 2) by field_simp [hr2]; ring]
  exact le_antisymm
    (turanDensityCoeff_ofSimpleGraph_le_of_three_le_chromaticNumber H hr hchi)
    (ofReal_le_turanDensityCoeff
      (isValidDensityCoeff_ofSimpleGraph_of_three_le_chromaticNumber H hr hchi))

/-- **Undirected mixed graphs with `χ(H) = r ≥ 3`** (`(r - 1) / (r - 2)` form):
`turanDensityCoeff (ofSimpleGraph H) = ENNReal.ofReal ((r - 1) / (r - 2))`. -/
theorem turanDensityCoeff_ofSimpleGraph_of_three_le_chromaticNumber_div {W : Type*} [Finite W]
    (H : SimpleGraph W) {r : ℕ} (hr : 3 ≤ r) (hchi : H.chromaticNumber = r) :
    turanDensityCoeff (ofSimpleGraph H) = ENNReal.ofReal (((r : ℝ) - 1) / ((r : ℝ) - 2)) := by
  have hr2 : (r : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [turanDensityCoeff_ofSimpleGraph_of_three_le_chromaticNumber H hr hchi]
  congr 1; field_simp [hr2]; ring

/-- Real-valued Turán density coefficient of an undirected finite mixed graph with `χ(H) = r ≥ 3`:
`turanDensityCoeffReal (ofSimpleGraph H) = 1 + 1 / (r - 2)`. -/
theorem turanDensityCoeffReal_ofSimpleGraph_of_three_le_chromaticNumber {W : Type*} [Finite W]
    (H : SimpleGraph W) {r : ℕ} (hr : 3 ≤ r) (hchi : H.chromaticNumber = r) :
    turanDensityCoeffReal (ofSimpleGraph H) = 1 + 1 / ((r : ℝ) - 2) := by
  have hr2 : (0 : ℝ) < (r : ℝ) - 2 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [turanDensityCoeffReal_def,
    turanDensityCoeff_ofSimpleGraph_of_three_le_chromaticNumber H hr hchi,
    ENNReal.toReal_ofReal (by positivity)]

/-- For every mixed graph `F`, forgetting all arc orientations yields an upper bound
`turanDensityCoeff F ≤ turanDensityCoeff (ofSimpleGraph F.underlying)`. -/
theorem turanDensityCoeff_le_ofSimpleGraph_underlying {W : Type*} (F : MixedGraph W) :
    turanDensityCoeff F ≤ turanDensityCoeff (ofSimpleGraph F.underlying) :=
  IsContained.turanDensityCoeff_le (ofSimpleGraph_underlying_isContained F)

end UndirectedMixedGraphs

end Papers.arxiv_2210_12888
