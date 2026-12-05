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

public import Papers.arxiv_2210_12888.TuranDensityCoeff

import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supersaturation and Blowup Invariance for Mixed Graphs

This module formalizes the supersaturation lemma and finite-case blowup invariance from Section 2.1
of Mani and Yu, *Turán Problems for Mixed Graphs* (`arXiv:2210.12888`), under standard Lean axioms:

1. **Supersaturation (Lemma 2.3)**: `copySubsetCount`, induced-subgraph averaging over
   `n₀`-element vertex subsets (`sum_powersetCard_undirEdgeCount`,
   `sum_powersetCard_dirEdgeCount`, `sum_powersetCard_weightedDensity`), and supersaturation
   bounds (`exists_copySubsetCount_ge_of_weightedDensity`,
   `exists_card_copy_ge_of_weightedDensity`).
2. **Blowup invariance (Lemma 2.5)**: `turanDensityCoeff (F.blowup t) = turanDensityCoeff F`
   for `t ≥ 1` and `turanDensityCoeff F ≠ ⊤` (`turanDensityCoeff_blowup`,
   `turanDensityCoeffReal_blowup`), proved by aligned random-coloring reduction to the
   Erdős complete-multipartite hypergraph Turán bound.

## Main declarations

- `Papers.arxiv_2210_12888.copySubsetCount`,
  `Papers.arxiv_2210_12888.copySubsetCount_pos_iff`,
  `Papers.arxiv_2210_12888.copySubsetCount_le_card_copy`,
  `Papers.arxiv_2210_12888.sum_powersetCard_weightedDensity`,
  `Papers.arxiv_2210_12888.exists_copySubsetCount_ge_of_weightedDensity`,
  `Papers.arxiv_2210_12888.exists_card_copy_ge_of_weightedDensity`
- `Papers.arxiv_2210_12888.turanDensityCoeff_eq_top_of_card_le_one`,
  `Papers.arxiv_2210_12888.two_le_card_of_turanDensityCoeff_ne_top`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_blowup`,
  `Papers.arxiv_2210_12888.turanDensityCoeffReal_blowup`

## Source correspondence

- `arxiv_submission.tex`:
  - `\label{prop.kpdg-supersat}` (Lemma 2.3): `copySubsetCount`,
    `sum_powersetCard_weightedDensity`, `exists_copySubsetCount_ge_of_weightedDensity`,
    `exists_card_copy_ge_of_weightedDensity`.
  - `\label{prop.mixedgraph-blowup}` (Lemma 2.5): `turanDensityCoeff_blowup`,
    `turanDensityCoeffReal_blowup` (extended unconditionally to `θ(F) = ∞` in
    `Papers.arxiv_2210_12888.BipartiteUndirected`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for global errata documentation).
-/

public section

namespace Papers.arxiv_2210_12888

open Combinatorics Combinatorics.MixedGraph Filter Finset Function
open scoped Combinatorics.MixedGraph ENNReal NNReal SimpleGraph

section Helpers

private lemma finite_copy {W V : Type*} [Finite W] [Finite V]
    (F : MixedGraph W) (G : MixedGraph V) : Finite (F.Copy G) :=
  Finite.of_injective (DFunLike.coe : F.Copy G → W → V) DFunLike.coe_injective

private lemma card_filter_subset_powersetCard {V : Type*} [Fintype V] [DecidableEq V]
    (T : Finset V) {n₀ : ℕ} (hT : #T ≤ n₀) :
    #{S ∈ (univ : Finset V).powersetCard n₀ | T ⊆ S} =
      (Fintype.card V - #T).choose (n₀ - #T) := by
  have hcard_sdiff : #(univ \ T) = Fintype.card V - #T := by
    rw [Finset.card_sdiff_of_subset (subset_univ T), card_univ]
  rw [← hcard_sdiff, ← Finset.card_powersetCard]
  refine Finset.card_nbij (fun S ↦ S \ T) ?_ ?_ ?_
  · intro S hS
    rw [mem_coe, mem_filter, mem_powersetCard] at hS
    exact mem_coe.mpr (mem_powersetCard.mpr
      ⟨sdiff_subset_sdiff (subset_univ S) subset_rfl,
        by rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]⟩)
  · intro S₁ hS₁ S₂ hS₂ hEq
    rw [mem_coe, mem_filter] at hS₁ hS₂; dsimp only at hEq
    rw [← sdiff_union_of_subset hS₁.2, hEq, sdiff_union_of_subset hS₂.2]
  · intro R hR
    rw [mem_coe, mem_powersetCard] at hR
    have hdisj : Disjoint R T :=
      Finset.disjoint_left.mpr fun x hxR hxT ↦ (mem_sdiff.mp (hR.1 hxR)).2 hxT
    refine ⟨R ∪ T, mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
      subset_union_right⟩), union_sdiff_cancel_right hdisj⟩
    rw [card_union_of_disjoint hdisj, hR.2, Nat.sub_add_cancel hT]

private lemma sum_powersetCard_card_rel {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R] (hirrefl : ∀ v, ¬ R v v) {n₀ : ℕ} (hn₀ : 2 ≤ n₀) :
    ∑ S ∈ (univ : Finset V).powersetCard n₀,
        #{p : ↥(S : Set V) × ↥(S : Set V) | R p.1.1 p.2.1} =
      (Fintype.card V - 2).choose (n₀ - 2) * #{p : V × V | R p.1 p.2} := by
  classical
  let A : Finset (V × V) := univ.filter fun p ↦ R p.1 p.2
  have hS_eq : ∀ S : Finset V,
      #{p : ↥(S : Set V) × ↥(S : Set V) | R p.1.1 p.2.1} = #{p ∈ A | p.1 ∈ S ∧ p.2 ∈ S} :=
    fun S ↦ Finset.card_nbij (fun p : ↥(S : Set V) × ↥(S : Set V) ↦ (p.1.1, p.2.1))
      (fun p hp ↦ by
        rw [mem_coe, mem_filter] at hp ⊢
        exact ⟨mem_filter.mpr ⟨mem_univ _, hp.2⟩, p.1.2, p.2.2⟩)
      (fun _ _ _ _ h ↦
        Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
      (fun q hq ↦ by
        rw [mem_coe, mem_filter] at hq
        exact ⟨(⟨q.1, hq.2.1⟩, ⟨q.2, hq.2.2⟩),
          mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq.1).2⟩), rfl⟩)
  have hterm : ∀ p ∈ A,
      (∑ S ∈ (univ : Finset V).powersetCard n₀, if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0) =
        (Fintype.card V - 2).choose (n₀ - 2) := fun p hp ↦ by
    have hcard_pair : #({p.1, p.2} : Finset V) = 2 :=
      card_pair fun h ↦ hirrefl p.1 (h ▸ (mem_filter.mp hp).2)
    rw [← card_filter]
    have hfilt : {S ∈ (univ : Finset V).powersetCard n₀ | p.1 ∈ S ∧ p.2 ∈ S} =
        {S ∈ (univ : Finset V).powersetCard n₀ | ({p.1, p.2} : Finset V) ⊆ S} := by
      ext S; simp [insert_subset_iff]
    rw [hfilt, card_filter_subset_powersetCard {p.1, p.2} (by omega), hcard_pair]
  calc
    ∑ S ∈ (univ : Finset V).powersetCard n₀,
        #{p : ↥(S : Set V) × ↥(S : Set V) | R p.1.1 p.2.1}
        = ∑ S ∈ (univ : Finset V).powersetCard n₀,
            ∑ p ∈ A, if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0 :=
          Finset.sum_congr rfl fun S _ ↦ by rw [hS_eq S, card_filter]
    _ = ∑ p ∈ A, ∑ S ∈ (univ : Finset V).powersetCard n₀,
            if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ _p ∈ A, (Fintype.card V - 2).choose (n₀ - 2) := Finset.sum_congr rfl hterm
    _ = (Fintype.card V - 2).choose (n₀ - 2) * #A := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_undir_pairs_eq_two_mul {U : Type*} [Fintype U]
    (H : MixedGraph U) [DecidableRel H.undir.Adj] :
    #{p : U × U | H.undir.Adj p.1 p.2} = 2 * H.undirEdgeCount := by
  rw [← H.sum_undirDegree]
  simp_rw [H.undirDegree_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, card_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← card_filter]; congr 1; ext v; simp

end Helpers

section Supersaturation

/-- Number of `|W|`-element vertex subsets `T` of a finite mixed graph `G` whose induced subgraph
`G.induce T` contains a copy of `F`. -/
noncomputable def copySubsetCount {W V : Type*} [Fintype W] [Fintype V]
    (F : MixedGraph W) (G : MixedGraph V) : ℕ := by
  classical
  exact #(((univ : Finset V).powersetCard (Fintype.card W)).filter fun T : Finset V ↦
    F ⊑ₘ G.induce (T : Set V))

lemma copySubsetCount_def {W V : Type*} [Fintype W] [Fintype V]
    (F : MixedGraph W) (G : MixedGraph V) :
    copySubsetCount F G =
      {T : Finset V | #T = Fintype.card W ∧ F ⊑ₘ G.induce (T : Set V)}.ncard := by
  classical
  rw [copySubsetCount, ← Set.ncard_coe_finset]; congr 1; ext T; simp

/-- Explicit `Finset.filter` formula for `copySubsetCount`. -/
theorem copySubsetCount_eq_card_filter {W V : Type*} [Fintype W] [Fintype V]
    (F : MixedGraph W) (G : MixedGraph V)
    [DecidablePred fun T : Finset V ↦ F ⊑ₘ G.induce (T : Set V)] :
    copySubsetCount F G =
      #(((univ : Finset V).powersetCard (Fintype.card W)).filter fun T : Finset V ↦
        F ⊑ₘ G.induce (T : Set V)) := by
  rw [copySubsetCount]; congr!

/-- `copySubsetCount F G` is positive if and only if `F ⊑ₘ G`. -/
theorem copySubsetCount_pos_iff {W V : Type*} [Fintype W] [Fintype V]
    {F : MixedGraph W} {G : MixedGraph V} :
    0 < copySubsetCount F G ↔ F ⊑ₘ G := by
  classical
  rw [copySubsetCount_eq_card_filter, Finset.card_pos]
  refine ⟨fun ⟨T, hT⟩ ↦ (mem_filter.mp hT).2.trans (G.induce_isContained (T : Set V)),
    fun ⟨φ⟩ ↦ ?_⟩
  let T : Finset V := univ.image φ
  refine ⟨T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩⟩
  · rw [card_image_of_injective _ φ.injective, card_univ]
  · exact isContained_iff_exists_injective.mpr
      ⟨fun w ↦ ⟨φ w, mem_image_of_mem φ (mem_univ w)⟩,
        fun _ _ h ↦ φ.injective (congrArg Subtype.val h),
        fun _ _ h ↦ (G.induce_adj (T : Set V) _ _).mpr (φ.map_undir h),
        fun _ _ h ↦ (G.induce_dir_adj (T : Set V) _ _).mpr (φ.map_dir h)⟩

/-- An `F`-free mixed graph has `0` vertex subsets inducing a copy of `F`. -/
theorem copySubsetCount_eq_zero_of_free {W V : Type*} [Fintype W] [Fintype V]
    {F : MixedGraph W} {G : MixedGraph V} (h : F.Free G) :
    copySubsetCount F G = 0 := by
  by_contra hne; exact h (copySubsetCount_pos_iff.mp (Nat.pos_of_ne_zero hne))

/-- Every `|W|`-element subset inducing a copy of `F` yields a distinct copy `F.Copy G`, so
`copySubsetCount F G ≤ Nat.card (F.Copy G)`. -/
theorem copySubsetCount_le_card_copy {W V : Type*} [Fintype W] [Fintype V]
    (F : MixedGraph W) (G : MixedGraph V) :
    copySubsetCount F G ≤ Nat.card (F.Copy G) := by
  classical
  have : Finite (F.Copy G) := finite_copy F G
  have : Fintype (F.Copy G) := Fintype.ofFinite (F.Copy G)
  rw [copySubsetCount_eq_card_filter, Nat.card_eq_fintype_card]
  let S : Finset (Finset V) :=
    ((univ : Finset V).powersetCard (Fintype.card W)).filter fun T ↦ F ⊑ₘ G.induce (T : Set V)
  change #S ≤ Fintype.card (F.Copy G)
  rcases S.eq_empty_or_nonempty with hS | ⟨T₀, hT₀⟩
  · rw [hS, card_empty]; exact Nat.zero_le _
  · let φ₀ : F.Copy G := (Copy.induce G (T₀ : Set V)).comp (Classical.choice (mem_filter.mp hT₀).2)
    let toCopy (T : Finset V) : F.Copy G :=
      if h : F ⊑ₘ G.induce (T : Set V) then (Copy.induce G (T : Set V)).comp (Classical.choice h)
      else φ₀
    have himg : ∀ T ∈ S, univ.image (toCopy T) = T := fun T hT ↦ by
      have hT' := mem_filter.mp hT
      refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
      · rcases mem_image.mp hv with ⟨w, -, rfl⟩
        simp only [toCopy, hT'.2, ↓reduceDIte, Copy.comp_apply, Copy.induce_apply]
        exact (Classical.choice hT'.2 w).2
      · rw [card_image_of_injective _ (toCopy T).injective, card_univ,
          (mem_powersetCard.mp hT'.1).2]
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn toCopy (fun _ _ ↦ mem_coe.mpr (mem_univ _))
      fun T₁ hT₁ T₂ hT₂ hEq ↦ by rw [← himg T₁ (mem_coe.mp hT₁), ← himg T₂ (mem_coe.mp hT₂), hEq]

/-- Non-vacuity witness for `copySubsetCount`: the undirected edge `K_2` occurs in `K_3`
(`0 < copySubsetCount`) and not in `empty (Fin 3)` (`copySubsetCount = 0`). -/
theorem exists_copySubsetCount_pos_and_zero :
    0 < copySubsetCount (ofSimpleGraph (⊤ : SimpleGraph (Fin 2)))
          (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) ∧
      copySubsetCount (ofSimpleGraph (⊤ : SimpleGraph (Fin 2))) (empty (Fin 3)) = 0 := by
  refine ⟨copySubsetCount_pos_iff.mpr ?_, copySubsetCount_eq_zero_of_free ?_⟩
  · rw [ofSimpleGraph_isContained_iff]
    exact ⟨⟨⟨Fin.castLE (by omega), fun {_ _} h ↦ by simpa [Fin.ext_iff] using h⟩,
      Fin.castLE_injective (by omega)⟩⟩
  · rw [ofSimpleGraph_free_iff_underlying, underlying_empty]
    rintro ⟨f⟩; exact f.toHom.map_adj (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by decide)

/-- For `1 ≤ ρ`, every finite mixed graph `G` satisfies `weightedDensity ρ G ≤ ρ`. -/
theorem weightedDensity_le_of_one_le {V : Type*} [Fintype V] {ρ : ℝ} (hρ : 1 ≤ ρ)
    (G : MixedGraph V) : weightedDensity ρ G ≤ ρ := by
  rw [weightedDensity_eq]
  nlinarith [undirDensity_nonneg G, undirDensity_add_dirDensity_le_one G]

/-- Averaging identity for undirected edge counts over all `n₀`-element induced subgraphs. -/
theorem sum_powersetCard_undirEdgeCount {V : Type*} [Fintype V]
    (G : MixedGraph V) {n₀ : ℕ} (hn₀ : 2 ≤ n₀) :
    ∑ S ∈ (univ : Finset V).powersetCard n₀, (G.induce (S : Set V)).undirEdgeCount =
      (Fintype.card V - 2).choose (n₀ - 2) * G.undirEdgeCount := by
  classical
  have hrel := sum_powersetCard_card_rel G.undir.Adj G.undir_loopless hn₀
  have hsum :
      ∑ S ∈ (univ : Finset V).powersetCard n₀,
          #{p : ↥(S : Set V) × ↥(S : Set V) | G.undir.Adj p.1.1 p.2.1} =
        2 * ∑ S ∈ (univ : Finset V).powersetCard n₀, (G.induce (S : Set V)).undirEdgeCount := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ card_undir_pairs_eq_two_mul (G.induce (S : Set V))
  rw [hsum, card_undir_pairs_eq_two_mul G, ← mul_left_comm] at hrel
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hrel

/-- Averaging identity for directed arc counts over all `n₀`-element induced subgraphs. -/
theorem sum_powersetCard_dirEdgeCount {V : Type*} [Fintype V]
    (G : MixedGraph V) {n₀ : ℕ} (hn₀ : 2 ≤ n₀) :
    ∑ S ∈ (univ : Finset V).powersetCard n₀, (G.induce (S : Set V)).dirEdgeCount =
      (Fintype.card V - 2).choose (n₀ - 2) * G.dirEdgeCount := by
  classical
  have hrel := sum_powersetCard_card_rel G.dir.Adj G.dir_loopless hn₀
  rw [← G.dirEdgeCount_eq_card_filter] at hrel
  rw [← hrel]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [(G.induce (S : Set V)).dirEdgeCount_eq_card_filter]
  congr 1; ext p; simp

/-- Exact averaging of `ρ`-weighted density over all `n₀`-element induced subgraphs
(`2 ≤ n₀ ≤ |V|`). -/
theorem sum_powersetCard_weightedDensity {V : Type*} [Fintype V]
    (ρ : ℝ) (G : MixedGraph V) {n₀ : ℕ} (hn₀ : 2 ≤ n₀) (hn : n₀ ≤ Fintype.card V) :
    ∑ S ∈ (univ : Finset V).powersetCard n₀, weightedDensity ρ (G.induce (S : Set V)) =
      ((Fintype.card V).choose n₀ : ℝ) * weightedDensity ρ G := by
  have hcard_eq : ∀ S ∈ (univ : Finset V).powersetCard n₀,
      weightedDensity ρ (G.induce (S : Set V)) =
        weightedEdgeCount ρ (G.induce (S : Set V)) * (n₀.choose 2 : ℝ)⁻¹ := fun S hS ↦ by
    have hcardS : Fintype.card (S : Set V) = n₀ :=
      (Fintype.card_coe S).trans (mem_powersetCard.mp hS).2
    rw [weightedDensity_def, hcardS, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hcard_eq, ← Finset.sum_mul, ← div_eq_mul_inv]
  have hsum_w :
      ∑ S ∈ (univ : Finset V).powersetCard n₀, weightedEdgeCount ρ (G.induce (S : Set V)) =
        ((Fintype.card V - 2).choose (n₀ - 2) : ℝ) * weightedEdgeCount ρ G := by
    simp_rw [weightedEdgeCount_def]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
      sum_powersetCard_undirEdgeCount G hn₀, sum_powersetCard_dirEdgeCount G hn₀]
    push_cast; ring
  have hbinom :
      ((Fintype.card V).choose n₀ : ℝ) * (n₀.choose 2 : ℝ) =
        ((Fintype.card V).choose 2 : ℝ) * ((Fintype.card V - 2).choose (n₀ - 2) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := Fintype.card V) hn₀
  have hn₀_pos : (0 : ℝ) < (n₀.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn₀)
  have hn_pos : (0 : ℝ) < ((Fintype.card V).choose 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hn₀.trans hn))
  rw [hsum_w, weightedDensity_def, div_eq_iff hn₀_pos.ne']
  have h1 : (((Fintype.card V).choose 2 : ℝ) * ((Fintype.card V - 2).choose (n₀ - 2) : ℝ)) *
      (weightedEdgeCount ρ G / ((Fintype.card V).choose 2 : ℝ)) =
      ((Fintype.card V - 2).choose (n₀ - 2) : ℝ) * weightedEdgeCount ρ G := by
    field_simp [hn_pos.ne']
  rw [← h1, ← hbinom]; ring

private lemma pow_div_le_choose {r n : ℕ} (h2r : 2 * r ≤ n) :
    (n : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ)) ≤ (n.choose r : ℝ) := by
  have hsub : (n : ℝ) / 2 ≤ ((n + 1 - r : ℕ) : ℝ) := by
    have hreal : (n : ℝ) ≤ 2 * ((n + 1 - r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n + 1 - r))
    linarith
  have hchoose : (((n + 1 - r : ℕ) : ℝ) ^ r) / (r.factorial : ℝ) ≤ (n.choose r : ℝ) := by
    simpa using (Nat.pow_le_choose (α := ℝ) r n)
  calc
    (n : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ))
        = ((n : ℝ) / 2) ^ r / (r.factorial : ℝ) := by rw [div_pow, div_div]
    _ ≤ ((n + 1 - r : ℕ) : ℝ) ^ r / (r.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsub r) (by positivity)
    _ ≤ (n.choose r : ℝ) := hchoose

private lemma card_dense_powersetCard_ge {V : Type*} [Fintype V]
    (G : MixedGraph V) {ρ ε : ℝ} (hρ : 1 ≤ ρ) (hε : 0 < ε) {n₀ : ℕ}
    (hn₀ : 2 ≤ n₀) (hn : n₀ ≤ Fintype.card V) (hdens : 1 + ε ≤ weightedDensity ρ G)
    [DecidablePred fun S : Finset V ↦ 1 + ε / 2 ≤ weightedDensity ρ (G.induce (S : Set V))] :
    ((Fintype.card V).choose n₀ : ℝ) * (ε / 2) ≤
      (#(((univ : Finset V).powersetCard n₀).filter fun S : Finset V ↦
          1 + ε / 2 ≤ weightedDensity ρ (G.induce (S : Set V))) : ℝ) * ρ := by
  let P : Finset (Finset V) := (univ : Finset V).powersetCard n₀
  let Good := P.filter fun S : Finset V ↦ 1 + ε / 2 ≤ weightedDensity ρ (G.induce (S : Set V))
  let Bad := P.filter fun S : Finset V ↦ ¬ (1 + ε / 2 ≤ weightedDensity ρ (G.induce (S : Set V)))
  have hsum_avg := sum_powersetCard_weightedDensity ρ G hn₀ hn
  have hsplit := (Finset.sum_filter_add_sum_filter_not P
    (fun S : Finset V ↦ 1 + ε / 2 ≤ weightedDensity ρ (G.induce (S : Set V)))
    (fun S ↦ weightedDensity ρ (G.induce (S : Set V)))).symm
  have hGood_ub : ∑ S ∈ Good, weightedDensity ρ (G.induce (S : Set V)) ≤ (#Good : ℝ) * ρ :=
    (Finset.sum_le_sum fun _ _ ↦ weightedDensity_le_of_one_le hρ _).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hBad_le : (#Bad : ℝ) ≤ ((Fintype.card V).choose n₀ : ℝ) := by
    have hP : #P = (Fintype.card V).choose n₀ := by simp [P]
    rw [← hP]; exact_mod_cast Finset.card_le_card (filter_subset _ P)
  have hBad_ub : ∑ S ∈ Bad, weightedDensity ρ (G.induce (S : Set V)) ≤
      ((Fintype.card V).choose n₀ : ℝ) * (1 + ε / 2) :=
    ((Finset.sum_le_sum fun S hS ↦ le_of_not_ge (mem_filter.mp hS).2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      (mul_le_mul_of_nonneg_right hBad_le (by positivity))
  have havg_lb : ((Fintype.card V).choose n₀ : ℝ) * (1 + ε) ≤
      ((Fintype.card V).choose n₀ : ℝ) * weightedDensity ρ G :=
    mul_le_mul_of_nonneg_left hdens (Nat.cast_nonneg _)
  linarith

/-- **Mixed-graph supersaturation (vertex-subset count form)**: if `F` is a finite mixed graph
with `θ(F) < ∞` and `ε > 0`, then there exist `c > 0` and `N₀ : ℕ` such that every finite mixed
graph `G` on `n ≥ N₀` vertices with `α(G) + θ(F) * β(G) ≥ 1 + ε` has at least `c * n ^ |W|`
subsets of size `|W|` inducing a copy of `F`. -/
theorem exists_copySubsetCount_ge_of_weightedDensity {W : Type*} [Fintype W]
    (F : MixedGraph W) (hfin : turanDensityCoeff F ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : MixedGraph V),
      N₀ ≤ Fintype.card V →
      1 + ε ≤ undirDensity G + turanDensityCoeffReal F * dirDensity G →
      c * (Fintype.card V : ℝ) ^ (Fintype.card W) ≤ (copySubsetCount F G : ℝ) := by
  let ρ : ℝ := turanDensityCoeffReal F
  have hρ1 : 1 ≤ ρ := one_le_turanDensityCoeffReal hfin
  have hρpos : 0 < ρ := by linarith
  obtain ⟨N₁, hN₁⟩ :=
    (isValidDensityCoeff_self hfin).eventually_fintype (ε := ε / 4) (by positivity)
  let r : ℕ := Fintype.card W
  let n₀ : ℕ := max N₁ (max 2 r)
  have hN₁_le : N₁ ≤ n₀ := le_max_left _ _
  have h2_le : 2 ≤ n₀ := (le_max_left 2 r).trans (le_max_right _ _)
  have hr_le : r ≤ n₀ := (le_max_right 2 r).trans (le_max_right _ _)
  have hn₀r_pos : (0 : ℝ) < (n₀.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr_le)
  have hrfact_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  let c : ℝ := ε / (2 * ρ * (n₀.choose r : ℝ) * ((2 : ℝ) ^ r * (r.factorial : ℝ)))
  refine ⟨c, by positivity, max n₀ (2 * r), fun {V} _ G hnV hdens ↦ ?_⟩
  classical
  have hn₀_le_V : n₀ ≤ Fintype.card V := (le_max_left n₀ (2 * r)).trans hnV
  have h2r_le_V : 2 * r ≤ Fintype.card V := (le_max_right n₀ (2 * r)).trans hnV
  let P : Finset (Finset V) := (univ : Finset V).powersetCard n₀
  let Good : Finset (Finset V) :=
    P.filter fun S ↦ 1 + ε / 2 ≤ weightedDensity ρ (G.induce (S : Set V))
  have hGood_lb : ((Fintype.card V).choose n₀ : ℝ) * (ε / 2) ≤ (#Good : ℝ) * ρ :=
    card_dense_powersetCard_ge G hρ1 hε h2_le hn₀_le_V (by simpa [weightedDensity_eq] using hdens)
  let GoodT : Finset (Finset V) :=
    ((univ : Finset V).powersetCard r).filter fun T ↦ F ⊑ₘ G.induce (T : Set V)
  have hGood_has_T : ∀ S ∈ Good, 1 ≤ #{T ∈ GoodT | T ⊆ S} := fun S hS ↦ by
    have hScard : Fintype.card (S : Set V) = n₀ :=
      (Fintype.card_coe S).trans (mem_powersetCard.mp (mem_filter.mp hS).1).2
    have hnotfree : ¬ F.Free (G.induce (S : Set V)) := fun hfree ↦ by
      have hle := hN₁ (S : Set V) (hScard ▸ hN₁_le) (G.induce (S : Set V)) hfree
      have hSdens := (mem_filter.mp hS).2
      rw [weightedDensity_eq] at hSdens; linarith
    obtain ⟨φ⟩ := not_free.mp hnotfree
    let T : Finset V := univ.image fun w ↦ (φ w).1
    have hTcard : #T = r := by
      dsimp only [T]
      rw [card_image_of_injective _ (fun _ _ h ↦ φ.injective (Subtype.ext h)), card_univ]
    have hTF : F ⊑ₘ G.induce (T : Set V) :=
      isContained_iff_exists_injective.mpr
        ⟨fun w ↦ ⟨(φ w).1, mem_image_of_mem _ (mem_univ w)⟩,
          fun _ _ h ↦ φ.injective (Subtype.ext (congrArg (Subtype.val : ↥(T : Set V) → V) h)),
          fun _ _ h ↦ (G.induce_adj (T : Set V) _ _).mpr ((G.induce_adj (S : Set V) _ _).mp
            (φ.map_undir h)),
          fun _ _ h ↦ (G.induce_dir_adj (T : Set V) _ _).mpr ((G.induce_dir_adj (S : Set V) _ _).mp
            (φ.map_dir h))⟩
    exact Finset.card_pos.mpr ⟨T, mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hTcard⟩, hTF⟩,
        fun v hv ↦ by rcases mem_image.mp hv with ⟨w, -, rfl⟩; exact (φ w).2⟩⟩
  have hdouble_nat : #Good ≤ copySubsetCount F G * (Fintype.card V - r).choose (n₀ - r) := by
    calc
      #Good = ∑ _S ∈ Good, 1 := by simp
      _ ≤ ∑ S ∈ Good, #{T ∈ GoodT | T ⊆ S} := Finset.sum_le_sum hGood_has_T
      _ ≤ ∑ S ∈ P, #{T ∈ GoodT | T ⊆ S} := Finset.sum_le_sum_of_subset (filter_subset _ P)
      _ = ∑ S ∈ P, ∑ T ∈ GoodT, if T ⊆ S then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ card_filter _ _
      _ = ∑ T ∈ GoodT, ∑ S ∈ P, if T ⊆ S then 1 else 0 := Finset.sum_comm
      _ = ∑ T ∈ GoodT, (Fintype.card V - r).choose (n₀ - r) :=
        Finset.sum_congr rfl fun T hT ↦ by
          have hTcard : #T = r := (mem_powersetCard.mp (mem_filter.mp hT).1).2
          rw [← card_filter, card_filter_subset_powersetCard T (by omega), hTcard]
      _ = copySubsetCount F G * (Fintype.card V - r).choose (n₀ - r) := by
        rw [Finset.sum_const, smul_eq_mul, ← copySubsetCount_eq_card_filter F G]
  have hdouble :
      (#Good : ℝ) ≤ (copySubsetCount F G : ℝ) * ((Fintype.card V - r).choose (n₀ - r) : ℝ) := by
    exact_mod_cast hdouble_nat
  have hbinom :
      ((Fintype.card V).choose n₀ : ℝ) * (n₀.choose r : ℝ) =
        ((Fintype.card V).choose r : ℝ) * ((Fintype.card V - r).choose (n₀ - r) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := Fintype.card V) hr_le
  have hrem_pos : (0 : ℝ) < ((Fintype.card V - r).choose (n₀ - r) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hstep1 :
      ((Fintype.card V).choose r : ℝ) * (ε / 2) * ((Fintype.card V - r).choose (n₀ - r) : ℝ) ≤
        (copySubsetCount F G : ℝ) * (ρ * (n₀.choose r : ℝ)) *
          ((Fintype.card V - r).choose (n₀ - r) : ℝ) := by
    have := mul_le_mul_of_nonneg_right hGood_lb hn₀r_pos.le
    have := mul_le_mul_of_nonneg_right hdouble (show 0 ≤ ρ * (n₀.choose r : ℝ) by positivity)
    nlinarith
  have hstep2 := le_of_mul_le_mul_right hstep1 hrem_pos
  have hstep3 := (mul_le_mul_of_nonneg_right (pow_div_le_choose h2r_le_V)
    (show (0 : ℝ) ≤ ε / 2 by positivity)).trans hstep2
  have hdiv := (div_le_iff₀ (show 0 < ρ * (n₀.choose r : ℝ) by positivity)).mpr hstep3
  have heq_c :
      ((Fintype.card V : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ))) * (ε / 2) /
          (ρ * (n₀.choose r : ℝ)) = c * (Fintype.card V : ℝ) ^ r := by
    dsimp only [c]; field_simp [hρpos.ne', hn₀r_pos.ne', hrfact_pos.ne']
  rwa [heq_c] at hdiv

/-- **Mixed-graph supersaturation (copy-count form)**: if `F` is a finite mixed graph with
`θ(F) < ∞` and `ε > 0`, then there exist `c > 0` and `N₀ : ℕ` such that every finite mixed graph
`G` on `n ≥ N₀` vertices with `α(G) + θ(F) * β(G) ≥ 1 + ε` satisfies
`c * n ^ |W| ≤ Nat.card (F.Copy G)`. -/
theorem exists_card_copy_ge_of_weightedDensity {W : Type*} [Fintype W]
    (F : MixedGraph W) (hfin : turanDensityCoeff F ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : MixedGraph V),
      N₀ ≤ Fintype.card V →
      1 + ε ≤ undirDensity G + turanDensityCoeffReal F * dirDensity G →
      c * (Fintype.card V : ℝ) ^ (Fintype.card W) ≤ (Nat.card (F.Copy G) : ℝ) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := exists_copySubsetCount_ge_of_weightedDensity F hfin hε
  refine ⟨c, hc, N₀, fun G hnV hdens ↦ (hN₀ G hnV hdens).trans ?_⟩
  exact_mod_cast copySubsetCount_le_card_copy F G

end Supersaturation

section BlowupInvariance

/-- Any mixed graph on at most one vertex has `turanDensityCoeff = ⊤`. -/
theorem turanDensityCoeff_eq_top_of_card_le_one {W : Type*} [Fintype W] (F : MixedGraph W)
    (hcard : Fintype.card W ≤ 1) : turanDensityCoeff F = ⊤ := by
  have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard
  have hF : F = empty W := eq_empty_of_subsingleton F
  rw [turanDensityCoeff_eq_top_iff_dirDensity]
  intro δ _
  filter_upwards [eventually_ge_atTop 1] with n hn G hfree
  exfalso; apply hfree; rw [hF]
  exact isContained_iff_exists_injective.mpr
    ⟨fun _ ↦ ⟨0, hn⟩, fun a b _ ↦ Subsingleton.elim a b, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim⟩

/-- Any finite mixed graph with `turanDensityCoeff F ≠ ⊤` has at least `2` vertices. -/
theorem two_le_card_of_turanDensityCoeff_ne_top {W : Type*} [Fintype W] {F : MixedGraph W}
    (hfin : turanDensityCoeff F ≠ ⊤) : 2 ≤ Fintype.card W := by
  by_contra hlt; exact hfin (turanDensityCoeff_eq_top_of_card_le_one F (by omega))

private lemma exists_aligned_coloring_card_ge {W : Type*} [Fintype W] (F : MixedGraph W)
    {n r : ℕ} (G : MixedGraph (Fin n)) [Fintype (F.Copy G)]
    (eW : W ≃ Fin r) (hrpos : 0 < r) (hrn : r ≤ n) :
    ∃ col : Fin n → Fin r,
      Fintype.card (F.Copy G) ≤ r ^ r * #{φ : F.Copy G | ∀ w : W, col (φ w) = eW w} := by
  classical
  have hcardW : Fintype.card W = r := by simpa using Fintype.card_congr eW
  have hfiber : ∀ φ : F.Copy G,
      r ^ (n - r) ≤ #{col : Fin n → Fin r | ∀ w : W, col (φ w) = eW w} := fun φ ↦ by
    let Img : Finset (Fin n) := univ.image fun w ↦ φ w
    have hImg_card : #Img = r := by rw [card_image_of_injective _ φ.injective, card_univ, hcardW]
    have hcard_dom : Fintype.card ({v : Fin n // v ∉ Img} → Fin r) = r ^ (n - r) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_coe, hImg_card]
    let extend (g : {v : Fin n // v ∉ Img} → Fin r) (v : Fin n) : Fin r :=
      if hv : v ∈ Img then eW (Classical.choose (mem_image.mp hv)) else g ⟨v, hv⟩
    rw [← hcard_dom, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn extend
      (fun g _ ↦ mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun w ↦ by
        have hmem : φ w ∈ Img := mem_image_of_mem (fun w ↦ φ w) (mem_univ w)
        simp only [extend, hmem, ↓reduceDIte]
        exact congrArg eW (φ.injective (Classical.choose_spec (mem_image.mp hmem)).2)⟩))
      fun g₁ _ g₂ _ hEq ↦ funext fun ⟨v, hv⟩ ↦ by simpa [extend, hv] using congrFun hEq v
  have hdouble :
      Fintype.card (F.Copy G) * r ^ (n - r) ≤
        ∑ col : Fin n → Fin r, #{φ : F.Copy G | ∀ w : W, col (φ w) = eW w} := by
    calc
      Fintype.card (F.Copy G) * r ^ (n - r)
          = ∑ _φ : F.Copy G, r ^ (n - r) := by simp
      _ ≤ ∑ φ : F.Copy G, #{col : Fin n → Fin r | ∀ w : W, col (φ w) = eW w} :=
        Finset.sum_le_sum fun φ _ ↦ hfiber φ
      _ = ∑ φ : F.Copy G, ∑ col : Fin n → Fin r,
            if (∀ w : W, col (φ w) = eW w) then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ card_filter _ _
      _ = ∑ col : Fin n → Fin r, ∑ φ : F.Copy G,
            if (∀ w : W, col (φ w) = eW w) then 1 else 0 :=
        Finset.sum_comm
      _ = ∑ col : Fin n → Fin r, #{φ : F.Copy G | ∀ w : W, col (φ w) = eW w} :=
        Finset.sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
  have : Nonempty (Fin r) := ⟨⟨0, hrpos⟩⟩
  obtain ⟨col, -, hcol_max⟩ := Finset.exists_max_image (univ : Finset (Fin n → Fin r))
    (fun col ↦ #{φ : F.Copy G | ∀ w : W, col (φ w) = eW w}) univ_nonempty
  have hsum_le : ∑ col' : Fin n → Fin r, #{φ : F.Copy G | ∀ w : W, col' (φ w) = eW w} ≤
      r ^ n * #{φ : F.Copy G | ∀ w : W, col (φ w) = eW w} :=
    (Finset.sum_le_sum fun col' _ ↦ hcol_max col' (mem_univ col')).trans_eq (by simp)
  have hpow_split : r ^ n = r ^ r * r ^ (n - r) := by rw [← pow_add, Nat.add_sub_of_le hrn]
  have hmul_le : Fintype.card (F.Copy G) * r ^ (n - r) ≤
      (r ^ r * #{φ : F.Copy G | ∀ w : W, col (φ w) = eW w}) * r ^ (n - r) := by
    have h1 := hdouble.trans hsum_le; rw [hpow_split] at h1; linarith
  exact ⟨col, Nat.le_of_mul_le_mul_right hmul_le (Nat.pow_pos hrpos)⟩

private lemma blowup_isContained_of_embeds_aligned_hypergraph {W : Type*} [Fintype W]
    (F : MixedGraph W) {n r t : ℕ} (ht : 1 ≤ t) (G : MixedGraph (Fin n))
    (eW : W ≃ Fin r) (col : Fin n → Fin r)
    (ψ : (Σ _ : Fin r, Fin t) → Fin n) (hψ_inj : Injective ψ)
    (hψ_edge : ∀ g : Fin r → Fin t,
      ∃ φ : F.Copy G, (∀ w : W, col (φ w) = eW w) ∧
        univ.image (fun w ↦ φ w) = univ.image fun i ↦ ψ ⟨i, g i⟩) :
    F.blowup t ⊑ₘ G := by
  classical
  have hbij : ∀ g : Fin r → Fin t, Bijective (fun i : Fin r ↦ col (ψ ⟨i, g i⟩)) := fun g ↦ by
    have hsurj : Surjective (fun i : Fin r ↦ col (ψ ⟨i, g i⟩)) := fun k ↦ by
      obtain ⟨φ, hφ_col, hφ_img⟩ := hψ_edge g
      have hmem : φ (eW.symm k) ∈ univ.image fun i ↦ ψ ⟨i, g i⟩ := by
        rw [← hφ_img]; exact mem_image_of_mem (fun w ↦ φ w) (mem_univ _)
      rcases mem_image.mp hmem with ⟨i, -, hi⟩
      exact ⟨i, by dsimp only; rw [hi, hφ_col, eW.apply_symm_apply]⟩
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  let j₀ : Fin t := ⟨0, ht⟩
  have hcol_const : ∀ (i : Fin r) (j : Fin t), col (ψ ⟨i, j⟩) = col (ψ ⟨i, j₀⟩) := fun i j ↦ by
    let g₁ : Fin r → Fin t := Function.update (fun _ ↦ j₀) i j
    obtain ⟨k, hk⟩ := (hbij fun _ ↦ j₀).2 (col (ψ ⟨i, j⟩))
    by_cases hki : k = i
    · rw [← hk, hki]
    · exact absurd ((hbij g₁).1 (by simpa [g₁, Function.update_of_ne hki] using hk)) hki
  let σ : Fin r ≃ Fin r := Equiv.ofBijective (fun i ↦ col (ψ ⟨i, j₀⟩)) (hbij fun _ ↦ j₀)
  let Φ : W × Fin t → Fin n := fun p ↦ ψ ⟨σ.symm (eW p.1), p.2⟩
  have hΦ_inj : Injective Φ := by
    rintro ⟨w₁, j₁⟩ ⟨w₂, j₂⟩ h
    have hpair := hψ_inj h
    have hw : w₁ = w₂ := eW.injective (σ.symm.injective (congrArg Sigma.fst hpair))
    subst hw; exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj_iff.mp hpair).2)
  have hmatch : ∀ {w₁ w₂ : W}, w₁ ≠ w₂ → ∀ (j₁ j₂ : Fin t),
      ∃ φ : F.Copy G, φ w₁ = Φ (w₁, j₁) ∧ φ w₂ = Φ (w₂, j₂) := fun {w₁ w₂} hne j₁ j₂ ↦ by
    let i₁ : Fin r := σ.symm (eW w₁); let i₂ : Fin r := σ.symm (eW w₂)
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (eW.injective (σ.symm.injective h))
    let g : Fin r → Fin t := fun i ↦ if i = i₁ then j₁ else if i = i₂ then j₂ else j₀
    obtain ⟨φ, hφ_col, hφ_img⟩ := hψ_edge g
    have hval : ∀ (w : W) (j : Fin t), g (σ.symm (eW w)) = j → φ w = Φ (w, j) := fun w j hgj ↦ by
      have hmem : ψ ⟨σ.symm (eW w), j⟩ ∈ univ.image (fun w ↦ φ w) := by
        rw [hφ_img]; exact mem_image.mpr ⟨σ.symm (eW w), mem_univ _, by rw [hgj]⟩
      rcases mem_image.mp hmem with ⟨w', -, hw'⟩
      have hww' : w' = w :=
        eW.injective (by rw [← hφ_col w', hw', hcol_const, show col (ψ ⟨σ.symm (eW w), j₀⟩) =
          σ (σ.symm (eW w)) from rfl, σ.apply_symm_apply])
      rw [hww'] at hw'; exact hw'
    exact ⟨φ, hval w₁ j₁ (by simp [g, i₁]), hval w₂ j₂ (by simp [g, i₁, i₂, hi_ne.symm])⟩
  refine isContained_iff_exists_injective.mpr ⟨Φ, hΦ_inj, fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
  · obtain ⟨φ, h1, h2⟩ := hmatch (F.ne_of_undir_adj hpq) p.2 q.2
    rw [← h1, ← h2]; exact φ.map_undir hpq
  · obtain ⟨φ, h1, h2⟩ := hmatch (F.ne_of_dir_adj hpq) p.2 q.2
    rw [← h1, ← h2]; exact φ.map_dir hpq

/-- **Blowup invariance of the Turán density coefficient** (finite case): for every finite mixed
graph `F` with `turanDensityCoeff F ≠ ⊤` and every `t ≥ 1`,
`turanDensityCoeff (F.blowup t) = turanDensityCoeff F`. -/
theorem turanDensityCoeff_blowup {W : Type*} [Finite W] (F : MixedGraph W)
    (hfin : turanDensityCoeff F ≠ ⊤) {t : ℕ} (ht : 1 ≤ t) :
    turanDensityCoeff (F.blowup t) = turanDensityCoeff F := by
  classical
  cases nonempty_fintype W
  apply le_antisymm (IsContained.turanDensityCoeff_le (isContained_blowup_self ht))
  by_contra hlt; push Not at hlt
  have hnot_valid : ¬ IsValidDensityCoeff (F.blowup t) (turanDensityCoeffReal F) := fun hval ↦ by
    have hle := ofReal_le_turanDensityCoeff hval
    rw [ofReal_turanDensityCoeffReal hfin] at hle; exact not_le_of_gt hlt hle
  rw [isValidDensityCoeff_def] at hnot_valid; push Not at hnot_valid
  obtain ⟨ε, hε, hfreq⟩ := hnot_valid
  rw [frequently_atTop] at hfreq
  obtain ⟨c, hc, N₀, hN₀⟩ := exists_card_copy_ge_of_weightedDensity F hfin hε
  set r : ℕ := Fintype.card W
  have hr2 : 2 ≤ r := two_le_card_of_turanDensityCoeff_ne_top hfin
  let s : Fin r → ℕ := fun _ ↦ t
  obtain ⟨C, hC, hErdos⟩ :=
    TauCeti.UniformHypergraph.exists_card_edges_le_of_not_embeds_completeMultipartite
      r hr2 s (fun _ ↦ ht)
  let δ : ℝ := 1 / (∏ i : Fin (r - 1), (s ⟨i.1, by omega⟩ : ℝ))
  have hprod_pos : (0 : ℝ) < ∏ i : Fin (r - 1), (s ⟨i.1, by omega⟩ : ℝ) :=
    Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr ht
  have hδpos : 0 < δ := by positivity
  let M : ℝ := C * (r : ℝ) ^ r / c + 1
  have hMpos : 0 < M := by positivity
  let N₁ : ℕ := ⌈M ^ (1 / δ)⌉₊ + 1
  obtain ⟨n, hn, G, hfree, hdens⟩ := hfreq (max N₀ (max N₁ r))
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := ((le_max_left N₁ r).trans (le_max_right _ _)).trans hn
  have hrn : r ≤ n := ((le_max_right N₁ r).trans (le_max_right _ _)).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcopy_lb : c * (n : ℝ) ^ r ≤ (Nat.card (F.Copy G) : ℝ) := by
    simpa [Fintype.card_fin] using hN₀ G (by simpa [Fintype.card_fin] using hn₀) hdens.le
  have : Finite (F.Copy G) := finite_copy F G
  have : Fintype (F.Copy G) := Fintype.ofFinite (F.Copy G)
  let eW : W ≃ Fin r := Fintype.equivFin W
  obtain ⟨col, hcol⟩ := exists_aligned_coloring_card_ge F G eW (by omega) hrn
  let Aligned : Finset (F.Copy G) := univ.filter fun φ ↦ ∀ w : W, col (φ w) = eW w
  let H : TauCeti.UniformHypergraph r (Fin n) :=
    { edges := Aligned.image fun φ : F.Copy G ↦ (univ : Finset W).image (fun w ↦ φ w)
      edge_card := fun e he ↦ by
        rcases mem_image.mp he with ⟨φ, -, rfl⟩
        rw [card_image_of_injective _ φ.injective, card_univ] }
  have hH_card : #H.edges = #Aligned := Finset.card_image_of_injOn fun φ₁ hφ₁ φ₂ hφ₂ hEq ↦ by
    have h1 := (mem_filter.mp (mem_coe.mp hφ₁)).2; have h2 := (mem_filter.mp (mem_coe.mp hφ₂)).2
    ext w
    have hmem : φ₁ w ∈ (univ : Finset W).image (fun w ↦ φ₂ w) := by
      rw [← hEq]; exact mem_image_of_mem (fun w ↦ φ₁ w) (mem_univ w)
    rcases mem_image.mp hmem with ⟨w', -, hw'⟩
    have hww' : w' = w := eW.injective (by rw [← h2 w', hw', h1 w])
    rw [← hw', hww']
  have hH_lb : (c / (r : ℝ) ^ r) * (n : ℝ) ^ r ≤ (#H.edges : ℝ) := by
    rw [Nat.card_eq_fintype_card] at hcopy_lb
    have hcol_real : (Fintype.card (F.Copy G) : ℝ) ≤ (r : ℝ) ^ r * (#Aligned : ℝ) := by
      exact_mod_cast hcol
    rw [hH_card, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) ^ r)]
    linarith
  have hpow_gt : C * (r : ℝ) ^ r / c < (n : ℝ) ^ δ := by
    have hceil_lt : M ^ (1 / δ) < (n : ℝ) := by
      have hle1 : M ^ (1 / δ) ≤ (⌈M ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
      have hle3 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₁
      dsimp only [N₁] at hle3; push_cast at hle3; linarith
    have hrpow := Real.rpow_lt_rpow (by positivity) hceil_lt hδpos
    rw [← Real.rpow_mul hMpos.le, one_div_mul_cancel hδpos.ne', Real.rpow_one] at hrpow
    dsimp only [M] at hrpow; linarith
  have hH_gt : C * (n : ℝ) ^ ((r : ℝ) - δ) < (#H.edges : ℝ) := by
    have hrr_pos : (0 : ℝ) < (r : ℝ) ^ r := by positivity
    have h1 : C < (c / (r : ℝ) ^ r) * (n : ℝ) ^ δ := by
      have := mul_lt_mul_of_pos_left hpow_gt (show 0 < c / (r : ℝ) ^ r by positivity)
      have hcancel : c / (r : ℝ) ^ r * (C * (r : ℝ) ^ r / c) = C := by
        field_simp [hc.ne', hrr_pos.ne']
      linarith
    have h2 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hn_pos ((r : ℝ) - δ))
    rw [mul_assoc, ← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_natCast] at h2
    linarith
  have hembeds : (TauCeti.UniformHypergraph.completeMultipartite s).Embeds H := by
    by_contra hno
    have hub := hErdos H hno; rw [Fintype.card_fin] at hub; exact not_le_of_gt hH_gt hub
  obtain ⟨ψ, hψ_inj, hψ_edges⟩ :=
    (TauCeti.UniformHypergraph.embeds_completeMultipartite_iff s H).mp hembeds
  refine hfree (blowup_isContained_of_embeds_aligned_hypergraph F ht G eW col ψ hψ_inj fun g ↦ ?_)
  rcases mem_image.mp (hψ_edges g) with ⟨φ, hφ, hφ_img⟩
  exact ⟨φ, (mem_filter.mp hφ).2, hφ_img⟩

/-- Real-valued blowup invariance of `turanDensityCoeffReal` when `turanDensityCoeff F ≠ ⊤`. -/
theorem turanDensityCoeffReal_blowup {W : Type*} [Finite W] (F : MixedGraph W)
    (hfin : turanDensityCoeff F ≠ ⊤) {t : ℕ} (ht : 1 ≤ t) :
    turanDensityCoeffReal (F.blowup t) = turanDensityCoeffReal F := by
  rw [turanDensityCoeffReal_def, turanDensityCoeffReal_def, turanDensityCoeff_blowup F hfin ht]

end BlowupInvariance

end Papers.arxiv_2210_12888
