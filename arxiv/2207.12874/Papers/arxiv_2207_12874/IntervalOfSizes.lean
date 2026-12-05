module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Long, Laurentiu Ploscaru, "A bipartite
   version of the Erd\H{o}s $-$ McKay conjecture", arXiv:2207.12874,
   https://arxiv.org/abs/2207.12874v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12874.DegreeControl
public import Papers.arxiv_2207_12874.DensityControl
public import Papers.arxiv_2207_12874.ModularObstructions
public import Papers.arxiv_2207_12874.Sumsets

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Dyadic Interval of Induced Subgraph Edge Sizes

This module formalizes the dyadic interval lemma (`\ref{lem-interval-of-sizes}`) from Section 3.4
("Completing the proof of Theorem `\ref{main-theorem}`") of Eoin Long and Laurențiu Ploscaru
(`main.tex`, `arXiv:2207.12874v2`), under standard Lean axioms.

Given `C > 1`, we prove that there exist constants `a_C > 0` and `n_C : ℕ` such that every
`C`-bipartite-Ramsey graph `G` on `V₁ ⊕ V₂` with `|V₁|, |V₂| ≥ n_C` realizes every integer in the
dyadic interval `[a_C |V₁| |V₂|, 2 a_C |V₁| |V₂|]` as the number of edges of an induced subgraph.

## Main declarations

- `Papers.arxiv_2207_12874.lem_interval_of_sizes`: dyadic interval `[a_C |V₁| |V₂|,
  2 a_C |V₁| |V₂|]` of induced subgraph edge sizes in `C`-bipartite-Ramsey graphs.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.12874v2`), Section 3.4,
Lemma `\ref{lem-interval-of-sizes}` (lines 596–668).

## Formalization notes

In observation (ii) of the proof of `\ref{lem-interval-of-sizes}` (lines 624–627), removing the
first vertex `x` of an ordered pair `(x, y)` in a pair-matching from `H(P_M)` and inserting `y`
changes the edge count into `W` by `d^W(y) - d^W(x) = -deg-diff^W(x, y) = -a` rather than `+a`.
Negating `pairMatchingWindow` (`(pairMatchingWindow G P W).image Neg.neg`) preserves both its
cardinality and its symmetric containment in `[-3 √|V₂'|, 3 √|V₂'|]`, restoring exact shift `+b`
for every `b` in the signed window. See `Papers/arxiv_2207_12874/README.md`.
-/

public section

namespace Papers.arxiv_2207_12874

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal Pointwise

/-! ### 1. Disjoint Pair Structures and Sumset Realization -/

section BlockStructures

private inductive BlockStruct {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (ε : ℝ) (k : ℕ) where
  | star (P : PairStar G ε k)
  | matching (P : PairMatching G ε k)

namespace BlockStruct

variable {V₁ V₂ : Type*} [Fintype V₂] {G : SimpleGraph (V₁ ⊕ V₂)} {ε : ℝ} {k : ℕ}

private def head [DecidableEq V₁] : BlockStruct G ε k → Finset V₁
  | .star P => P.head
  | .matching P => P.head

private def verts [DecidableEq V₁] : BlockStruct G ε k → Finset V₁
  | .star P => P.verts
  | .matching P => P.verts

private noncomputable def signedWindow (W : Finset V₂) : BlockStruct G ε k → Finset ℤ
  | .star P => pairStarWindow G P W
  | .matching P => (pairMatchingWindow G P W).image Neg.neg

private lemma head_subset_verts [DecidableEq V₁] (B : BlockStruct G ε k) :
    B.head ⊆ B.verts := by
  cases B with
  | star P => exact P.head_subset_verts
  | matching P => exact P.head_subset_verts

private lemma card_head_le [DecidableEq V₁] (B : BlockStruct G ε k) (hk : 1 ≤ k) :
    B.head.card ≤ k := by
  cases B with
  | star P => simp [head, hk]
  | matching P => simp [head]

private lemma card_verts_le [DecidableEq V₁] (B : BlockStruct G ε k) (hk : 1 ≤ k) :
    B.verts.card ≤ 2 * k := by
  cases B with
  | star P => simp only [verts, PairStar.card_verts]; omega
  | matching P => simp [verts]

private lemma signedWindow_bounds (B : BlockStruct G ε k) (W : Finset V₂) :
    ∀ z ∈ B.signedWindow W,
      -3 * Real.sqrt (Fintype.card V₂) ≤ (z : ℝ) ∧
        (z : ℝ) ≤ 3 * Real.sqrt (Fintype.card V₂) := by
  cases B with
  | star P =>
    intro z hz
    obtain ⟨_, hlo, hhi⟩ := (mem_pairStarWindow G P W z).mp hz
    exact ⟨hlo, hhi⟩
  | matching P =>
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_, hlo, hhi⟩ := (mem_pairMatchingWindow G P W a).mp ha
    push_cast
    exact ⟨by linarith, by linarith⟩

private lemma exists_subset_edgeCount_eq [DecidableEq V₁] (B : BlockStruct G ε k)
    (W : Finset V₂) {z : ℤ} (hz : z ∈ B.signedWindow W) :
    ∃ S : Finset V₁, S ⊆ B.verts ∧ S.card = B.head.card ∧
      (bipartiteEdgeCount G S W : ℤ) = (bipartiteEdgeCount G B.head W : ℤ) + z := by
  cases B with
  | star P =>
    obtain ⟨⟨x, hx, hxz⟩, _, _⟩ := (mem_pairStarWindow G P W z).mp hz
    refine ⟨{x}, ?_, by simp [head], ?_⟩
    · intro y hy
      rw [Finset.mem_singleton.mp hy]
      exact P.leaves_subset_verts hx
    · simp only [head, PairStar.head_def, bipartiteEdgeCount_eq_sum_bipDeg,
        Finset.sum_singleton]
      linarith
  | matching P =>
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨i, hia⟩, _, _⟩ := (mem_pairMatchingWindow G P W a).mp ha
    set x := (P.pairs i).1
    set y := (P.pairs i).2
    have hx_mem : x ∈ P.head := P.fst_mem_head i
    have hy_notMem : y ∉ P.head := P.snd_notMem_head i
    have hy_notErase : y ∉ P.head.erase x :=
      fun h ↦ hy_notMem (Finset.erase_subset x P.head h)
    refine ⟨insert y (P.head.erase x), ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact (P.mem_verts y).mpr (Or.inr ⟨i, rfl⟩)
      · exact P.head_subset_verts (Finset.erase_subset x P.head hu')
    · simp only [head]
      rw [Finset.card_insert_of_notMem hy_notErase, Finset.card_erase_of_mem hx_mem]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x, hx_mem⟩)
    · simp only [head]
      rw [bipartiteEdgeCount_replace G P.head W hx_mem hy_notMem]
      have hsymm : bipDegDiff G W y x = -bipDegDiff G W x y := by
        simp only [bipDegDiff_def]; ring
      rw [hsymm, hia]

end BlockStruct

private lemma bipartiteEdgeCount_biUnion_left {ι V₁ V₂ : Type*} [DecidableEq V₁]
    (G : SimpleGraph (V₁ ⊕ V₂)) {s : Finset ι} {f : ι → Finset V₁}
    (hdisj : (s : Set ι).PairwiseDisjoint f) (W : Finset V₂) :
    bipartiteEdgeCount G (s.biUnion f) W = ∑ i ∈ s, bipartiteEdgeCount G (f i) W := by
  classical
  induction s using Finset.induction with
  | empty => simp [bipartiteEdgeCount_empty_left]
  | @insert a s ha ih =>
    have hdisj_s : (s : Set ι).PairwiseDisjoint f :=
      hdisj.subset (Finset.subset_insert a s)
    have hdisj_a : Disjoint (f a) (s.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun b hb ↦ hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
        (ne_of_mem_of_not_mem hb ha).symm
    rw [Finset.biUnion_insert, bipartiteEdgeCount_union_left G hdisj_a W,
      Finset.sum_insert ha, ih hdisj_s]

private lemma exists_subset_edgeCount_sumset {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₁]
    (G : SimpleGraph (V₁ ⊕ V₂)) {ε : ℝ} {k K_half : ℕ} (hk : 1 ≤ k)
    {U₁ : Finset V₁} (B : Fin K_half → BlockStruct G ε k)
    (hU₁ : ∀ i, (B i).verts ⊆ U₁)
    (hdisj : Pairwise fun i j ↦ Disjoint (B i).verts (B j).verts)
    (W : Finset V₂) {z : ℤ} (hz : z ∈ ∑ i : Fin K_half, (B i).signedWindow W) :
    let e₀ := bipartiteEdgeCount G (Finset.univ.biUnion fun i ↦ (B i).head) W
    ∃ U : Finset V₁, U ⊆ U₁ ∧ U.card ≤ K_half * k ∧
      (bipartiteEdgeCount G U W : ℤ) = (e₀ : ℤ) + z := by
  intro e₀
  obtain ⟨f, hf_mem, rfl⟩ := mem_finset_sum_iff.mp hz
  choose S hS_verts hS_card hS_edge using
    fun i : Fin K_half ↦ (B i).exists_subset_edgeCount_eq W (hf_mem i (Finset.mem_univ i))
  have hhead_disj : ((Finset.univ : Finset (Fin K_half)) : Set (Fin K_half)).PairwiseDisjoint
      (fun i ↦ (B i).head) :=
    fun i _ j _ hij ↦ (hdisj hij).mono (B i).head_subset_verts (B j).head_subset_verts
  have hS_disj : ((Finset.univ : Finset (Fin K_half)) : Set (Fin K_half)).PairwiseDisjoint S :=
    fun i _ j _ hij ↦ (hdisj hij).mono (hS_verts i) (hS_verts j)
  refine ⟨Finset.univ.biUnion S, ?_, ?_, ?_⟩
  · rw [Finset.biUnion_subset_iff_forall_subset]
    exact fun i _ ↦ (hS_verts i).trans (hU₁ i)
  · rw [Finset.card_biUnion hS_disj]
    calc ∑ i : Fin K_half, (S i).card
        = ∑ i : Fin K_half, (B i).head.card := Finset.sum_congr rfl fun i _ ↦ hS_card i
      _ ≤ ∑ _i : Fin K_half, k := Finset.sum_le_sum fun i _ ↦ (B i).card_head_le hk
      _ = K_half * k := by simp
  · have he₀ : (e₀ : ℤ) = ∑ i : Fin K_half, (bipartiteEdgeCount G (B i).head W : ℤ) := by
      dsimp [e₀]
      rw [bipartiteEdgeCount_biUnion_left G hhead_disj W, Nat.cast_sum]
    rw [bipartiteEdgeCount_biUnion_left G hS_disj W, Nat.cast_sum, he₀, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hS_edge i

end BlockStructures

/-! ### 2. Extraction of Vertex-Disjoint Pair Structures -/

section DisjointExtraction

private lemma extract_one_blockStruct {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    {G₀ : SimpleGraph (V₁ ⊕ V₂)} {C ε : ℝ} {n_pm : ℕ}
    (hC : 1 < C) (hG₀_le : G₀ ≤ completeBipartiteGraph V₁ V₂)
    (hG₀_ram : IsBipartiteRamsey G₀ (2 * C))
    (hpm : ∀ {A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] (H : SimpleGraph (A₁ ⊕ A₂)),
      H ≤ completeBipartiteGraph A₁ A₂ → IsBipartiteRamsey H (4 * C) →
      (n_pm : ℝ) ≤ (Fintype.card A₂ : ℝ) / 2 → (Fintype.card A₂ : ℝ) / 2 ≤ (Fintype.card A₁ : ℝ) →
      Nonempty (PairStar H ε ⌈Real.sqrt (Fintype.card A₁)⌉₊) ∨
        Nonempty (PairMatching H ε ⌈Real.sqrt (Fintype.card A₁)⌉₊))
    (hV₁_64 : 64 ≤ Fintype.card V₁) (hV₂_1 : 1 ≤ Fintype.card V₂)
    (hn_pm : 2 * n_pm ≤ Fintype.card V₂)
    {U₁' : Finset V₁} (hU₁'_card : (Fintype.card V₁ : ℝ) ≤ 8 * (U₁'.card : ℝ))
    (hV₂_le_U₁' : Fintype.card V₂ ≤ U₁'.card) :
    ∃ B : BlockStruct G₀ ε ⌈Real.sqrt (Fintype.card V₂)⌉₊, B.verts ⊆ U₁' := by
  have hH_le := bipartiteInduce_le_completeBipartiteGraph hG₀_le U₁' Finset.univ
  have hH_ram : IsBipartiteRamsey (bipartiteInduce G₀ U₁' Finset.univ) (4 * C) := by
    have h4C : 2 * (2 * C) = 4 * C := by ring
    rw [← h4C]
    refine hG₀_ram.bipartiteInduce_of_card_le (M₁ := 8) (M₂ := 1)
      (by positivity) (by norm_num) (by norm_num) ?_ ?_ hU₁'_card (by simp)
    · have : (64 : ℝ) ≤ (Fintype.card V₁ : ℝ) := by exact_mod_cast hV₁_64
      linarith
    · have : (1 : ℝ) ≤ (Fintype.card V₂ : ℝ) := by exact_mod_cast hV₂_1
      linarith
  have hn_pm_real : (n_pm : ℝ) ≤ (Fintype.card (Finset.univ : Finset V₂) : ℝ) / 2 := by
    rw [Fintype.card_coe, Finset.card_univ]
    have : (2 * n_pm : ℝ) ≤ (Fintype.card V₂ : ℝ) := by exact_mod_cast hn_pm
    linarith
  have hhalf_le :
      (Fintype.card (Finset.univ : Finset V₂) : ℝ) / 2 ≤ (Fintype.card U₁' : ℝ) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_univ]
    have : (Fintype.card V₂ : ℝ) ≤ (U₁'.card : ℝ) := by exact_mod_cast hV₂_le_U₁'
    linarith
  have hk_le : ⌈Real.sqrt (Fintype.card V₂)⌉₊ ≤ ⌈Real.sqrt (Fintype.card U₁')⌉₊ := by
    rw [Fintype.card_coe]
    exact Nat.ceil_mono (Real.sqrt_le_sqrt (by exact_mod_cast hV₂_le_U₁'))
  cases hpm (bipartiteInduce G₀ U₁' Finset.univ) hH_le hH_ram hn_pm_real hhalf_le with
  | inl h =>
    obtain ⟨P⟩ := h
    exact ⟨.star (P.take hk_le).liftLeft, (P.take hk_le).liftLeft_verts_subset⟩
  | inr h =>
    obtain ⟨P⟩ := h
    exact ⟨.matching (P.take hk_le).liftLeft, (P.take hk_le).liftLeft_verts_subset⟩

private lemma extract_disjoint_blockStructs {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] {G₀ : SimpleGraph (V₁ ⊕ V₂)} {C ε : ℝ} {n_pm K : ℕ}
    (hC : 1 < C) (hG₀_le : G₀ ≤ completeBipartiteGraph V₁ V₂)
    (hG₀_ram : IsBipartiteRamsey G₀ (2 * C))
    (hpm : ∀ {A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] (H : SimpleGraph (A₁ ⊕ A₂)),
      H ≤ completeBipartiteGraph A₁ A₂ → IsBipartiteRamsey H (4 * C) →
      (n_pm : ℝ) ≤ (Fintype.card A₂ : ℝ) / 2 → (Fintype.card A₂ : ℝ) / 2 ≤ (Fintype.card A₁ : ℝ) →
      Nonempty (PairStar H ε ⌈Real.sqrt (Fintype.card A₁)⌉₊) ∨
        Nonempty (PairMatching H ε ⌈Real.sqrt (Fintype.card A₁)⌉₊))
    (hV₁_64 : 64 ≤ Fintype.card V₁) (hV₂_1 : 1 ≤ Fintype.card V₂)
    (hn_pm : 2 * n_pm ≤ Fintype.card V₂)
    {U₁ : Finset V₁} (hU₁_card : (Fintype.card V₁ : ℝ) ≤ 4 * (U₁.card : ℝ))
    (hK_verts : (2 * K * ⌈Real.sqrt (Fintype.card V₂)⌉₊ : ℝ) ≤ (Fintype.card V₁ : ℝ) / 8)
    (hV₂_eight : 8 * Fintype.card V₂ ≤ Fintype.card V₁) :
    ∃ B : Fin K → BlockStruct G₀ ε ⌈Real.sqrt (Fintype.card V₂)⌉₊,
      (∀ i, (B i).verts ⊆ U₁) ∧ Pairwise fun i j ↦ Disjoint (B i).verts (B j).verts := by
  set k' := ⌈Real.sqrt (Fintype.card V₂)⌉₊
  have hk'1 : 1 ≤ k' :=
    Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hV₂_1))
  suffices hrec : ∀ m ≤ K, ∃ B : Fin m → BlockStruct G₀ ε k',
      (∀ i, (B i).verts ⊆ U₁) ∧ Pairwise fun i j ↦ Disjoint (B i).verts (B j).verts from
    hrec K le_rfl
  intro m hm
  induction m with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨B, hB_sub, hB_disj⟩ := ih (Nat.le_of_succ_le hm)
    let used : Finset V₁ := Finset.univ.biUnion fun j : Fin m ↦ (B j).verts
    let U₁' : Finset V₁ := U₁ \ used
    have hused_le : used.card ≤ 2 * m * k' := by
      calc used.card
          ≤ ∑ j : Fin m, (B j).verts.card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin m, (2 * k') := Finset.sum_le_sum fun j _ ↦ (B j).card_verts_le hk'1
        _ = 2 * m * k' := by simp [Nat.mul_comm, Nat.mul_assoc]
    have hused_real : (used.card : ℝ) ≤ (Fintype.card V₁ : ℝ) / 8 := by
      have hm_le : (2 * m * k' : ℝ) ≤ (2 * K * k' : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right k' (Nat.mul_le_mul_left 2 (Nat.le_of_succ_le hm))
      exact (show (used.card : ℝ) ≤ (2 * m * k' : ℝ) by exact_mod_cast hused_le).trans
        (hm_le.trans hK_verts)
    have hU₁'_card : (Fintype.card V₁ : ℝ) ≤ 8 * (U₁'.card : ℝ) := by
      have hU₁'_nat : U₁.card - used.card ≤ U₁'.card := Finset.le_card_sdiff used U₁
      have hle : (U₁.card : ℝ) - (used.card : ℝ) ≤ (U₁'.card : ℝ) := by
        rcases le_or_gt used.card U₁.card with h | h
        · exact_mod_cast hU₁'_nat
        · have : (U₁.card : ℝ) < (used.card : ℝ) := by exact_mod_cast h
          linarith [Nat.cast_nonneg (α := ℝ) U₁'.card]
      linarith
    have hV₂_le_U₁' : Fintype.card V₂ ≤ U₁'.card := by
      have h1 : (8 * Fintype.card V₂ : ℝ) ≤ (Fintype.card V₁ : ℝ) := by exact_mod_cast hV₂_eight
      have h2 : (Fintype.card V₂ : ℝ) ≤ (U₁'.card : ℝ) := by linarith
      exact_mod_cast h2
    obtain ⟨B₀, hB₀_sub⟩ := extract_one_blockStruct hC hG₀_le hG₀_ram hpm hV₁_64 hV₂_1 hn_pm
      hU₁'_card hV₂_le_U₁'
    refine ⟨Fin.cases B₀ B, fun i ↦ Fin.cases (hB₀_sub.trans sdiff_subset) hB_sub i, ?_⟩
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        simp only [Fin.cases_zero, Fin.cases_succ]
        exact Finset.disjoint_left.mpr fun x hx₀ hxj ↦
          (Finset.mem_sdiff.mp (hB₀_sub hx₀)).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxj⟩)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero, Fin.cases_succ]
        exact Finset.disjoint_right.mpr fun x hx₀ hxi ↦
          (Finset.mem_sdiff.mp (hB₀_sub hx₀)).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩)
      | succ j =>
        simp only [Fin.cases_succ]
        exact hB_disj fun h ↦ hij (congrArg Fin.succ h)

end DisjointExtraction

/-! ### 3. Probabilistic Union Bound for the Random Subset -/

section ProbabilisticSelection

private lemma prob_card_boolToFinset_lt_quarter_le {V₂ : Type*} [Fintype V₂]
    (hV₂ : 32 ≤ Fintype.card V₂) :
    (uniformBoolCubeMeasure V₂).real
        {b : V₂ → Bool | ((boolToFinset b).card : ℝ) < (Fintype.card V₂ : ℝ) / 4} ≤
      1 / 8 := by
  classical
  let μ := uniformBoolCubeMeasure V₂
  have hn_pos : 0 < Fintype.card V₂ := by omega
  have : Nonempty V₂ := Fintype.card_pos_iff.mp hn_pos
  let Y : V₂ → (V₂ → Bool) → ℝ := fun v b ↦ if b v then (1 : ℝ) else 0
  let X : (V₂ → Bool) → ℝ := fun b ↦ ∑ v : V₂, Y v b
  have hY_mem : ∀ v : V₂, MemLp (Y v) 2 μ := fun v ↦
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2
      (integrable_uniformBoolCubeMeasure _)
  have hX_eq_sum : X = ∑ v : V₂, Y v := by ext b; simp [X, Y]
  have hX_mem : MemLp X 2 μ := by rw [hX_eq_sum]; simp
  have hY_int : ∀ v : V₂, μ[Y v] = 1 / 2 := fun v ↦ by
    change ∫ b, (if b v then (1 : ℝ) else 0) ∂μ = 1 / 2
    rw [integral_ite_eval_uniformBoolCubeMeasure]
    change (2 : ℝ)⁻¹ * (1 + 0) = 1 / 2
    ring
  have hX_int : μ[X] = (Fintype.card V₂ : ℝ) / 2 := by
    change ∫ b, ∑ v : V₂, Y v b ∂μ = _
    rw [integral_finsetSum Finset.univ (fun v _ ↦ (hY_mem v).integrable one_le_two)]
    simp [hY_int, div_eq_mul_inv]
  have hY_var : ∀ v : V₂, Var[Y v; μ] ≤ 1 / 4 := fun v ↦ by
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hY_int v]
    have hconst : ∀ b : V₂ → Bool, (Y v b - 1 / 2) ^ 2 = 1 / 4 := fun b ↦ by
      rcases Bool.dichotomy (b v) with hb | hb <;> simp [Y, hb] <;> ring
    simp_rw [hconst]
    rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hY_ind : Set.Pairwise ((Finset.univ : Finset V₂) : Set V₂) (fun u v ↦ Y u ⟂ᵢ[μ] Y v) := by
    have hind : iIndepFun Y μ :=
      (iIndepFun_eval_uniformBoolCubeMeasure V₂).comp
        (fun _ (t : Bool) ↦ if t then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)
    exact fun u _ v _ huv ↦ hind.indepFun huv
  have hX_var : Var[X; μ] ≤ (Fintype.card V₂ : ℝ) / 4 := by
    rw [hX_eq_sum, IndepFun.variance_sum (fun v _ ↦ hY_mem v) hY_ind]
    calc ∑ v : V₂, Var[Y v; μ]
        ≤ ∑ _v : V₂, (1 / 4 : ℝ) := Finset.sum_le_sum fun v _ ↦ hY_var v
      _ = (Fintype.card V₂ : ℝ) / 4 := by simp [div_eq_mul_inv]
  have hX_card : ∀ b : V₂ → Bool, X b = ((boolToFinset b).card : ℝ) := fun b ↦ by
    simp only [X, Y, boolToFinset_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by cases b v <;> simp
  let t : ℝ := (Fintype.card V₂ : ℝ) / 4
  have ht_pos : 0 < t := by
    dsimp [t]
    have : (0 : ℝ) < (Fintype.card V₂ : ℝ) := Nat.cast_pos.mpr hn_pos
    positivity
  have hsub : {b : V₂ → Bool | ((boolToFinset b).card : ℝ) < t} ⊆
      {b : V₂ → Bool | t ≤ |X b - μ[X]|} := by
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb ⊢
    rw [hX_card b, hX_int, abs_of_neg (by dsimp [t] at hb; linarith)]
    dsimp [t] at hb ⊢
    linarith
  have hcheb := meas_ge_le_variance_div_sq hX_mem ht_pos
  have hle_real : μ.real {b : V₂ → Bool | ((boolToFinset b).card : ℝ) < t} ≤
      Var[X; μ] / t ^ 2 :=
    (measureReal_mono hsub).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg X μ) (sq_nonneg _))))
  refine hle_real.trans ?_
  have hn_real : (32 : ℝ) ≤ (Fintype.card V₂ : ℝ) := by exact_mod_cast hV₂
  rw [div_le_iff₀ (sq_pos_of_pos ht_pos)]
  dsimp [t] at hX_var ⊢
  nlinarith

private lemma prob_good_blocks_lt_half_le {V₂ : Type*} [Fintype V₂]
    {K_half : ℕ} (hK_pos : 1 ≤ K_half)
    (Good : Fin (2 * K_half) → Set (V₂ → Bool))
    (Gset : (V₂ → Bool) → Finset (Fin (2 * K_half)))
    (hGset : ∀ (b : V₂ → Bool) (i : Fin (2 * K_half)), i ∈ Gset b ↔ b ∈ Good i)
    (hGood : ∀ i : Fin (2 * K_half), (3 / 4 : ℝ) ≤ (uniformBoolCubeMeasure V₂).real (Good i)) :
    (uniformBoolCubeMeasure V₂).real
        {b : V₂ → Bool | (Gset b).card < K_half} ≤ 1 / 2 := by
  classical
  let μ := uniformBoolCubeMeasure V₂
  let K := 2 * K_half
  let Bad : Fin K → Set (V₂ → Bool) := fun i ↦ (Good i)ᶜ
  have hBad : ∀ i : Fin K, μ.real (Bad i) ≤ 1 / 4 := fun i ↦ by
    dsimp [Bad]
    rw [probReal_compl_eq_one_sub .of_discrete]
    linarith [hGood i]
  let Bset : (V₂ → Bool) → Finset (Fin K) := fun b ↦ Finset.univ.filter fun i ↦ b ∈ Bad i
  let f : (V₂ → Bool) → ℝ := fun b ↦ ((Bset b).card : ℝ)
  have hpart : ∀ b : V₂ → Bool, (Bset b).card + (Gset b).card = 2 * K_half := fun b ↦ by
    have hG : Gset b = Finset.univ.filter fun i ↦ b ∉ Bad i := by
      ext i; simp [hGset, Bad]
    simpa [Bset, hG, K] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
        (p := fun i ↦ b ∈ Bad i))
  have hsub : {b : V₂ → Bool | (Gset b).card < K_half} ⊆
      {b : V₂ → Bool | (K_half : ℝ) ≤ f b} := by
    intro b hb
    simp only [Set.mem_ofPred_eq, f] at hb ⊢
    have hsum := hpart b
    exact_mod_cast (by omega : K_half ≤ (Bset b).card)
  have hf_eq : ∀ b : V₂ → Bool, f b = ∑ i : Fin K, (Bad i).indicator (fun _ ↦ (1 : ℝ)) b := by
    intro b
    simp only [f, Bset, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : b ∈ Bad i <;> simp [Set.indicator, hi]
  have hf_int : ∫ b, f b ∂μ ≤ (K_half : ℝ) / 2 := by
    simp_rw [hf_eq]
    rw [integral_finsetSum Finset.univ (fun i _ ↦ integrable_uniformBoolCubeMeasure _)]
    calc ∑ i : Fin K, ∫ b, (Bad i).indicator (fun _ ↦ (1 : ℝ)) b ∂μ
        = ∑ i : Fin K, μ.real (Bad i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [integral_indicator_const (1 : ℝ) .of_discrete, smul_eq_mul, mul_one]
      _ ≤ ∑ _i : Fin K, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hBad i
      _ = (K_half : ℝ) / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K,
            Nat.cast_mul, Nat.cast_ofNat]
          ring
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun b ↦ (Nat.cast_nonneg _ : 0 ≤ f b))
    (integrable_uniformBoolCubeMeasure f) (K_half : ℝ)
  have hmeas_le : μ.real {b : V₂ → Bool | (K_half : ℝ) ≤ f b} ≤ 1 / 2 := by
    have hK_real : (0 : ℝ) < (K_half : ℝ) := Nat.cast_pos.mpr hK_pos
    have h1 := hmarkov.trans hf_int
    nlinarith
  exact (measureReal_mono hsub).trans hmeas_le

private lemma prob_good_blockStruct {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) {ε δ δ₁ δ₂ : ℝ} {k : ℕ}
    (hstar : ∀ P : PairStar G ε k,
      (3 / 4 : ℝ) ≤ (uniformBoolCubeMeasure V₂).real
        {b : V₂ → Bool |
          δ₁ * Real.sqrt (Fintype.card V₂) ≤
            ((pairStarWindow G P (boolToFinset b)).card : ℝ)})
    (hmatch : ∀ P : PairMatching G ε k,
      (3 / 4 : ℝ) ≤ (uniformBoolCubeMeasure V₂).real
        {b : V₂ → Bool |
          δ₂ * Real.sqrt (Fintype.card V₂) ≤
            ((pairMatchingWindow G P (boolToFinset b)).card : ℝ)})
    (hδ₁ : δ ≤ δ₁) (hδ₂ : δ ≤ δ₂) (B : BlockStruct G ε k) :
    (3 / 4 : ℝ) ≤ (uniformBoolCubeMeasure V₂).real
      {b : V₂ → Bool |
        δ * Real.sqrt (Fintype.card V₂) ≤ ((B.signedWindow (boolToFinset b)).card : ℝ)} := by
  cases B with
  | star P =>
    refine (hstar P).trans (measureReal_mono fun b hb ↦ ?_)
    simp only [Set.mem_ofPred_eq, BlockStruct.signedWindow] at hb ⊢
    exact (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _)).trans hb
  | matching P =>
    refine (hmatch P).trans (measureReal_mono fun b hb ↦ ?_)
    simp only [Set.mem_ofPred_eq, BlockStruct.signedWindow] at hb ⊢
    rw [Finset.card_image_of_injective _ neg_injective]
    exact (mul_le_mul_of_nonneg_right hδ₂ (Real.sqrt_nonneg _)).trans hb

end ProbabilisticSelection

/-! ### 4. Modular Shift and Greedy Interval Extension -/

section IntervalExtension

private lemma exists_edgeCount_short_interval {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₁]
    (G₀ : SimpleGraph (V₁ ⊕ V₂)) {U₁ U₂ : Finset V₁} (hdisj₁₂ : Disjoint U₁ U₂)
    {W : Finset V₂} (hW_le : W.card ≤ Fintype.card V₂)
    {K_half k' e₀ : ℕ} {a : ℤ} {d d₀ L : ℕ}
    (hd1 : 1 ≤ d) (hdd₀ : d ≤ d₀) (hL_pos : 0 < L)
    (hap : ∀ j : ℕ, j ≤ 9 * Fintype.card V₂ →
      ∃ U : Finset V₁, U ⊆ U₁ ∧ U.card ≤ K_half * k' ∧
        (bipartiteEdgeCount G₀ U W : ℤ) = (e₀ : ℤ) + (a + ((j * d : ℕ) : ℤ)))
    (s₂ : Fin L → V₁) (hs₂_mem : ∀ r, s₂ r ∈ U₂)
    (hmod : ∀ m k : ℕ, 2 ≤ m → m ≤ max d₀ 2 → k ≤ m →
      ∃ r : Fin L, bipDeg G₀ W (s₂ r) ≡ k [MOD m]) :
    ∃ e₁ : ℕ, e₁ ≤ (K_half * k' + 1) * W.card ∧
      ∀ t : ℕ, e₁ ≤ t → t ≤ e₁ + W.card →
        ∃ A : Finset V₁, A ⊆ U₁ ∪ U₂ ∧ bipartiteEdgeCount G₀ A W = t := by
  obtain ⟨U₀, _, hU₀_card, hU₀_edge⟩ := hap 0 (Nat.zero_le _)
  set e_base : ℕ := bipartiteEdgeCount G₀ U₀ W
  have he_base_int : (e_base : ℤ) = (e₀ : ℤ) + a := by simpa [e_base] using hU₀_edge
  have he_base_le : e_base ≤ K_half * k' * W.card :=
    (bipartiteEdgeCount_le_mul G₀ U₀ W).trans (Nat.mul_le_mul_right W.card hU₀_card)
  refine ⟨e_base + W.card, by nlinarith, fun t ht_lo ht_hi ↦ ?_⟩
  have hcong : ∃ r : Fin L, bipDeg G₀ W (s₂ r) % d = (t - e_base) % d := by
    by_cases hd2 : 2 ≤ d
    · have hk_le : (t - e_base) % d ≤ d := Nat.le_of_lt (Nat.mod_lt _ (by omega))
      obtain ⟨r, hr⟩ := hmod d ((t - e_base) % d) hd2 (hdd₀.trans (le_max_left d₀ 2)) hk_le
      refine ⟨r, ?_⟩
      change bipDeg G₀ W (s₂ r) % d = ((t - e_base) % d) % d at hr
      rwa [Nat.mod_mod] at hr
    · have hd_eq : d = 1 := by omega
      exact ⟨⟨0, hL_pos⟩, by rw [hd_eq, Nat.mod_one, Nat.mod_one]⟩
  obtain ⟨r, hr_mod⟩ := hcong
  set deg := bipDeg G₀ W (s₂ r)
  set diff := t - e_base
  have hdeg_le_W : deg ≤ W.card := bipDeg_le_card G₀ W (s₂ r)
  have hW_le_diff : W.card ≤ diff := by omega
  have hdiv_diff := Nat.div_add_mod diff d
  have hdiv_deg := Nat.div_add_mod deg d
  have hmod_lt : diff % d < d := Nat.mod_lt diff hd1
  have hquot_le : deg / d ≤ diff / d := by
    by_contra hlt
    have : diff / d + 1 ≤ deg / d := by omega
    nlinarith
  set j := diff / d - deg / d
  have hj_mul : j * d + deg = diff := by
    have : (diff / d - deg / d) * d + d * (deg / d) = d * (diff / d) := by
      rw [← Nat.mul_comm d (diff / d - deg / d), ← Nat.mul_add, Nat.sub_add_cancel hquot_le]
    nlinarith
  have hj_le : j ≤ 9 * Fintype.card V₂ := by
    have hj_diff : j ≤ diff := (Nat.sub_le _ _).trans (Nat.div_le_self diff d)
    omega
  obtain ⟨U, hU_sub, _, hU_edge⟩ := hap j hj_le
  have hU_nat : bipartiteEdgeCount G₀ U W = e_base + j * d := by
    have hint : (bipartiteEdgeCount G₀ U W : ℤ) = ((e_base + j * d : ℕ) : ℤ) := by
      rw [hU_edge, Nat.cast_add, he_base_int, add_assoc]
    exact Nat.cast_inj.mp hint
  have hs_notMem : s₂ r ∉ U :=
    fun h ↦ Finset.disjoint_left.mp hdisj₁₂ (hU_sub h) (hs₂_mem r)
  refine ⟨insert (s₂ r) U, ?_, ?_⟩
  · exact Finset.insert_subset (Finset.mem_union_right _ (hs₂_mem r))
      (hU_sub.trans Finset.subset_union_left)
  · rw [bipartiteEdgeCount_insert_left G₀ W hs_notMem, hU_nat]
    change deg + (e_base + j * d) = t
    omega

private lemma exists_edgeCount_long_interval {V₁ V₂ : Type*} [DecidableEq V₁]
    (G₀ : SimpleGraph (V₁ ⊕ V₂)) {U₁₂ S₃ : Finset V₁} (hdisj : Disjoint U₁₂ S₃)
    {W : Finset V₂} {e₁ : ℕ}
    (hshort : ∀ t : ℕ, e₁ ≤ t → t ≤ e₁ + W.card →
      ∃ A : Finset V₁, A ⊆ U₁₂ ∧ bipartiteEdgeCount G₀ A W = t) :
    ∀ m : ℕ, e₁ ≤ m → m ≤ e₁ + W.card + bipartiteEdgeCount G₀ S₃ W →
      ∃ B : Finset V₁, B ⊆ U₁₂ ∪ S₃ ∧ bipartiteEdgeCount G₀ B W = m := by
  induction S₃ using Finset.induction with
  | empty =>
    intro m hlo hhi
    rw [bipartiteEdgeCount_empty_left, add_zero] at hhi
    obtain ⟨A, hA_sub, hA_eq⟩ := hshort m hlo hhi
    exact ⟨A, hA_sub.trans Finset.subset_union_left, hA_eq⟩
  | @insert u S hu ih =>
    have hdisj_S : Disjoint U₁₂ S := hdisj.mono_right (Finset.subset_insert u S)
    have hu_not_U₁₂ : u ∉ U₁₂ :=
      fun h ↦ Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self u S)
    intro m hlo hhi
    rw [bipartiteEdgeCount_insert_left G₀ W hu] at hhi
    by_cases hm_le : m ≤ e₁ + W.card + bipartiteEdgeCount G₀ S W
    · obtain ⟨B, hB_sub, hB_eq⟩ := ih hdisj_S m hlo hm_le
      exact ⟨B, hB_sub.trans (Finset.union_subset_union_right (Finset.subset_insert u S)), hB_eq⟩
    · have hdeg_le : bipDeg G₀ W u ≤ W.card := bipDeg_le_card G₀ W u
      obtain ⟨B, hB_sub, hB_eq⟩ :=
        ih hdisj_S (m - bipDeg G₀ W u) (by omega) (by omega)
      have hu_not_B : u ∉ B := fun huB ↦
        (Finset.mem_union.mp (hB_sub huB)).elim hu_not_U₁₂ hu
      refine ⟨insert u B,
        Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_insert_self u S))
          (hB_sub.trans (Finset.union_subset_union_right (Finset.subset_insert u S))), ?_⟩
      rw [bipartiteEdgeCount_insert_left G₀ W hu_not_B, hB_eq]
      omega

end IntervalExtension

/-! ### 5. Main Dyadic Interval Lemma -/

section MainIntervalLemma

private lemma three_part_partition {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 9 ≤ Fintype.card V) :
    ∃ U₁ U₂ U₃ : Finset V,
      Disjoint U₁ U₂ ∧ Disjoint (U₁ ∪ U₂) U₃ ∧
      (Fintype.card V : ℝ) ≤ 4 * (U₁.card : ℝ) ∧
      (Fintype.card V : ℝ) ≤ 4 * (U₂.card : ℝ) ∧
      (Fintype.card V : ℝ) ≤ 4 * (U₃.card : ℝ) := by
  set N := Fintype.card V
  set q := N / 3
  have hN_le_4q : N ≤ 4 * q := by omega
  have hq_le_N : q ≤ (Finset.univ : Finset V).card := by simp; omega
  obtain ⟨U₁, _, hU₁_card⟩ := Finset.exists_subset_card_eq hq_le_N
  have hq_le_rem : q ≤ ((Finset.univ : Finset V) \ U₁).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U₁), Finset.card_univ, hU₁_card]
    omega
  obtain ⟨U₂, hU₂_sub, hU₂_card⟩ := Finset.exists_subset_card_eq hq_le_rem
  have hdisj₁₂ : Disjoint U₁ U₂ :=
    Finset.disjoint_right.mpr fun x hx₂ hx₁ ↦ (Finset.mem_sdiff.mp (hU₂_sub hx₂)).2 hx₁
  let U₃ : Finset V := Finset.univ \ (U₁ ∪ U₂)
  have hU₃_card : q ≤ U₃.card := by
    dsimp [U₃]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint hdisj₁₂, hU₁_card, hU₂_card]
    omega
  refine ⟨U₁, U₂, U₃, hdisj₁₂, Finset.disjoint_sdiff, ?_, ?_, ?_⟩ <;>
    exact_mod_cast (by omega : N ≤ 4 * _)

private lemma private_nbr_lift_card {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (G₀ : SimpleGraph (V₁ ⊕ V₂)) (U₂ : Finset V₁) {L : ℕ}
    (u : Fin L → U₂) (i : Fin L) :
    ((bipNbr (bipartiteInduce G₀ U₂ Finset.univ) Finset.univ (u i) \
      (Finset.univ.filter (fun j : Fin L ↦ j < i)).biUnion
        (fun j ↦ bipNbr (bipartiteInduce G₀ U₂ Finset.univ) Finset.univ (u j))).card) =
    ((bipNbr G₀ Finset.univ (u i).1 \
      (Finset.univ.filter (fun j : Fin L ↦ j < i)).biUnion
        (fun j ↦ bipNbr G₀ Finset.univ (u j).1)).card) := by
  let emb : (Finset.univ : Finset V₂) ↪ V₂ := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← Finset.card_map emb]
  congr 1
  ext v
  simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, Finset.mem_sdiff,
    Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_bipNbr,
    bipartiteInduce_adj, Sum.map_inl, Sum.map_inr]
  exact ⟨fun ⟨⟨_, _⟩, ⟨hadj, hnot⟩, rfl⟩ ↦ ⟨hadj, fun ⟨j, hj, h⟩ ↦ hnot ⟨j, hj, h⟩⟩,
    fun ⟨hadj, hnot⟩ ↦ ⟨⟨v, Finset.mem_univ v⟩, ⟨hadj, fun ⟨j, hj, h⟩ ↦ hnot ⟨j, hj, h⟩⟩, rfl⟩⟩

private lemma exists_interval_params {C δ C_sum : ℝ} {n_pm n_priv n_inc L D : ℕ}
    (hC : 1 < C) (hC_sum : 1 ≤ C_sum) :
    ∃ (c a_C : ℝ) (n_C : ℕ),
      0 < c ∧ 0 < a_C ∧ c ≤ 1 / 16 ∧
      32 * C_sum * c ≤ 1 / 8 ∧
      9 * C_sum * c ^ 2 ≤ a_C ∧
      2 * a_C ≤ (1 / (192 * C)) * (c / 32) ∧
      ∀ {N₁ N₂ : ℕ}, n_C ≤ N₁ → n_C ≤ N₂ →
        let N₂' := ⌊c * (N₂ : ℝ)⌋₊
        64 ≤ N₁ ∧ 4 * n_priv ≤ N₁ ∧ 4 * n_inc ≤ N₁ ∧
        (2 / c) ^ 2 ≤ (N₂ : ℝ) ∧
        (c / 2) * (N₂ : ℝ) ≤ (N₂' : ℝ) ∧
        (N₂ : ℝ) ≤ (2 / c) * (N₂' : ℝ) ∧
        (N₂' : ℝ) ≤ c * (N₂ : ℝ) ∧ N₂' ≤ N₂ ∧
        32 ≤ N₂' ∧ 2 * n_pm ≤ N₂' ∧ n_priv ≤ N₂' ∧ 4 * n_inc ≤ N₂' ∧
        (256 * C) ^ L * (D : ℝ) ≤ (N₂' : ℝ) ∧ (2 / δ) ^ 2 ≤ (N₂' : ℝ) := by
  let c : ℝ := 1 / (200000 * C * C_sum)
  have hc_pos : 0 < c := by positivity
  let a_C : ℝ := c / (16000 * C)
  have ha_C_pos : 0 < a_C := by positivity
  have hc_mul : 200000 * C * C_sum * c = 1 := by dsimp [c]; field_simp
  have hc_le_16 : c ≤ 1 / 16 := by
    have : 16 ≤ 200000 * C * C_sum := by nlinarith
    nlinarith
  have hc_C_sum : 32 * C_sum * c ≤ 1 / 8 := by
    have : 256 * C_sum ≤ 200000 * C * C_sum := by nlinarith
    nlinarith
  have hc_sq : 9 * C_sum * c ^ 2 ≤ a_C := by
    have h1 : 9 * C_sum * c ≤ 1 / (16000 * C) := by
      rw [le_div_iff₀ (by positivity)]
      have : 144000 * C * C_sum ≤ 200000 * C * C_sum := by nlinarith
      nlinarith
    calc 9 * C_sum * c ^ 2 = c * (9 * C_sum * c) := by ring
      _ ≤ c * (1 / (16000 * C)) := mul_le_mul_of_nonneg_left h1 hc_pos.le
      _ = a_C := by dsimp [a_C]; ring
  have h2aC : 2 * a_C ≤ (1 / (192 * C)) * (c / 32) := by
    dsimp [a_C]
    rw [div_mul_div_comm, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hrew : 2 * c / (16000 * C) * (192 * C * 32) = c * (12288 / 16000) := by
      field_simp; ring
    rw [hrew]
    nlinarith
  let N₂'_min : ℕ :=
    max (max 32 (2 * n_pm))
      (max (max n_priv (4 * n_inc))
        (max ⌈(256 * C) ^ L * (D : ℝ)⌉₊ (⌈(2 / δ) ^ 2⌉₊ + 1)))
  let n_C : ℕ :=
    max (max 64 (4 * max n_priv n_inc))
      (max ⌈(2 / c) ^ 2⌉₊ ⌈((N₂'_min : ℝ) + 2) / c⌉₊)
  refine ⟨c, a_C, n_C, hc_pos, ha_C_pos, hc_le_16, hc_C_sum, hc_sq, h2aC,
    fun {N₁ N₂} hn_V₁ hn_V₂ ↦ ?_⟩
  intro N₂'
  have hN₁_64 : 64 ≤ N₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hn_V₁
  have hN₁_4max : 4 * max n_priv n_inc ≤ N₁ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hn_V₁
  have hN₁_priv : 4 * n_priv ≤ N₁ :=
    (Nat.mul_le_mul_left 4 (le_max_left _ _)).trans hN₁_4max
  have hN₁_inc : 4 * n_inc ≤ N₁ :=
    (Nat.mul_le_mul_left 4 (le_max_right _ _)).trans hN₁_4max
  have hN₂_sq_c : (2 / c) ^ 2 ≤ (N₂ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      (((le_max_left _ _).trans (le_max_right _ _)).trans hn_V₂))
  have hN₂_ceil_min : ((N₂'_min : ℝ) + 2) / c ≤ (N₂ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      (((le_max_right _ _).trans (le_max_right _ _)).trans hn_V₂))
  have hcN₂_ge : (N₂'_min : ℝ) + 2 ≤ c * (N₂ : ℝ) := by
    rw [div_le_iff₀ hc_pos] at hN₂_ceil_min
    linarith
  have hN₂'_ge_min : N₂'_min ≤ N₂' := Nat.le_floor (by linarith)
  have hN₂'_le_cN₂ : (N₂' : ℝ) ≤ c * (N₂ : ℝ) := Nat.floor_le (by positivity)
  have hcN₂_half : (c / 2) * (N₂ : ℝ) ≤ (N₂' : ℝ) := by
    have hlt : c * (N₂ : ℝ) < (N₂' : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmin_nn : (0 : ℝ) ≤ (N₂'_min : ℝ) := Nat.cast_nonneg _
    linarith
  have hN₂_le_div : (N₂ : ℝ) ≤ (2 / c) * (N₂' : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
    linarith
  have hN₂'_le_N₂ : N₂' ≤ N₂ := by
    have : (N₂' : ℝ) ≤ (N₂ : ℝ) :=
      hN₂'_le_cN₂.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) N₂])
    exact_mod_cast this
  have h32 : 32 ≤ N₂' := ((le_max_left _ _).trans (le_max_left _ _)).trans hN₂'_ge_min
  have hpm_le : 2 * n_pm ≤ N₂' := ((le_max_right _ _).trans (le_max_left _ _)).trans hN₂'_ge_min
  have hpriv_le : n_priv ≤ N₂' :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN₂'_ge_min
  have hinc_le : 4 * n_inc ≤ N₂' :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN₂'_ge_min
  have hD_le : (256 * C) ^ L * (D : ℝ) ≤ (N₂' : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN₂'_ge_min))
  have hδ_le : (2 / δ) ^ 2 ≤ (N₂' : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN₂'_ge_min)))
  exact ⟨hN₁_64, hN₁_priv, hN₁_inc, hN₂_sq_c, hcN₂_half, hN₂_le_div, hN₂'_le_cN₂, hN₂'_le_N₂,
    h32, hpm_le, hpriv_le, hinc_le, hD_le, hδ_le⟩

private lemma lem_interval_of_sizes_type0_le {C : ℝ} (hC : 1 < C) :
    ∃ a_C : ℝ, 0 < a_C ∧ ∃ n_C : ℕ,
      ∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)),
        G ≤ completeBipartiteGraph V₁ V₂ → IsBipartiteRamsey G C →
        Fintype.card V₂ ≤ Fintype.card V₁ →
        n_C ≤ Fintype.card V₁ → n_C ≤ Fintype.card V₂ →
        ∀ m : ℕ,
          a_C * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) ≤ (m : ℝ) →
          (m : ℝ) ≤ 2 * a_C * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) →
          m ∈ inducedEdgeSizes G := by
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have h4C : 1 < 4 * C := by linarith
  obtain ⟨ε, hε, n_pm, hpm⟩ := exists_pairStar_or_pairMatching.{0, 0} h4C
  obtain ⟨δ₁, hδ₁, hgood_star⟩ := lemma_good_star.{0, 0} hε
  obtain ⟨δ₂, hδ₂, hgood_match⟩ := lemma_good_matching.{0, 0} hε
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨C_sum, d₀, hC_sum, hd₀, hsumset⟩ :=
    exists_arithProg_subset_sumset (δ := δ / 3) (B := 1) (by positivity) one_pos
  have hC_sum_pos : 0 < C_sum := zero_lt_one.trans_le hC_sum
  obtain ⟨L, D, hL_pos, _, hmod_lem⟩ :=
    modular_lem.{0, 0} (d := max d₀ 2) (by omega) (ε := 1 / 8) (by norm_num)
  obtain ⟨n_priv, hpriv_lem⟩ := private_ngh_lemma.{0, 0} h4C L
  obtain ⟨n_inc, hinc_lem⟩ := increasing_set_corr.{0, 0} h4C
  obtain ⟨c, a_C, n_C, hc_pos, ha_C_pos, hc_le_16, hc_C_sum_le, hc_sq_le_aC, h2aC_le, hparams⟩ :=
    exists_interval_params (δ := δ) (n_pm := n_pm) (n_priv := n_priv) (n_inc := n_inc)
      (L := L) (D := D) hC hC_sum
  refine ⟨a_C, ha_C_pos, n_C, fun {V₁ V₂} _ _ G hG_le hG_ram hV₂_le_V₁ hn_V₁ hn_V₂ ↦ ?_⟩
  classical
  set N₁ := Fintype.card V₁
  set N₂ := Fintype.card V₂
  obtain ⟨hN₁_64, hN₁_priv, hN₁_inc, hN₂_sq_c, hcN₂_half, hN₂_le_div, hN₂'_le_cN₂, hN₂'_le_N₂,
    hN₂'_32, hN₂'_pm, hN₂'_priv, hN₂'_inc, hN₂'_D, hN₂'_δ⟩ := hparams hn_V₁ hn_V₂
  have hN₂'_univ : ⌊c * (N₂ : ℝ)⌋₊ ≤ (Finset.univ : Finset V₂).card := by
    simpa [N₂] using hN₂'_le_N₂
  obtain ⟨V₂', _, hV₂'_card⟩ := Finset.exists_subset_card_eq hN₂'_univ
  set N₂' := V₂'.card
  rw [← hV₂'_card] at hcN₂_half hN₂_le_div hN₂'_le_cN₂ hN₂'_32 hN₂'_pm hN₂'_priv hN₂'_inc
  rw [← hV₂'_card] at hN₂'_D hN₂'_δ
  have hN₂'_1 : 1 ≤ N₂' := by omega
  let V₁' := (Finset.univ : Finset V₁)
  let G₀ : SimpleGraph (V₁' ⊕ V₂') := bipartiteInduce G Finset.univ V₂'
  have hV₁'_card : Fintype.card V₁' = N₁ := by simp [V₁', N₁]
  have hV₂'_fcard : Fintype.card V₂' = N₂' := Fintype.card_coe V₂'
  have hG₀_le : G₀ ≤ completeBipartiteGraph V₁' V₂' :=
    bipartiteInduce_le_completeBipartiteGraph hG_le Finset.univ V₂'
  have hG₀_ram : IsBipartiteRamsey G₀ (2 * C) := by
    refine hG_ram.bipartiteInduce_of_card_le (M₁ := 1) (M₂ := 2 / c)
      (by positivity) one_pos (by positivity) ?_ hN₂_sq_c (by simp) hN₂_le_div
    have : (64 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁_64
    linarith
  obtain ⟨U₁, U₂, U₃, hdisj₁₂, hdisj_12_3, hU₁_card, hU₂_card, hU₃_card⟩ :=
    three_part_partition (V := V₁') (by rw [hV₁'_card]; omega)
  set k' := ⌈Real.sqrt (Fintype.card V₂')⌉₊
  set K_half := ⌈3 * C_sum * Real.sqrt (Fintype.card V₂')⌉₊
  set K := 2 * K_half
  have hs_ge_one : 1 ≤ Real.sqrt (Fintype.card V₂') := by
    rw [hV₂'_fcard]
    exact Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hN₂'_1)
  have hk'_pos : 1 ≤ k' := Nat.ceil_pos.mpr (zero_lt_one.trans_le hs_ge_one)
  have hK_half_pos : 1 ≤ K_half := Nat.ceil_pos.mpr (by positivity)
  have hprod_Kk : (K_half : ℝ) * (k' : ℝ) ≤ 8 * C_sum * (N₂' : ℝ) := by
    have hk'_le : (k' : ℝ) ≤ 2 * Real.sqrt (N₂' : ℝ) := by
      have hlt : (k' : ℝ) < Real.sqrt (Fintype.card V₂') + 1 :=
        Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
      rw [hV₂'_fcard] at hlt hs_ge_one
      linarith
    have hK_le : (K_half : ℝ) ≤ 4 * C_sum * Real.sqrt (N₂' : ℝ) := by
      have hlt : (K_half : ℝ) < 3 * C_sum * Real.sqrt (Fintype.card V₂') + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      rw [hV₂'_fcard] at hlt hs_ge_one
      have : 1 ≤ C_sum * Real.sqrt (N₂' : ℝ) := one_le_mul_of_one_le_of_one_le hC_sum hs_ge_one
      linarith
    calc (K_half : ℝ) * (k' : ℝ)
        ≤ (4 * C_sum * Real.sqrt (N₂' : ℝ)) * (2 * Real.sqrt (N₂' : ℝ)) :=
          mul_le_mul hK_le hk'_le (Nat.cast_nonneg _) (by positivity)
      _ = 8 * C_sum * (Real.sqrt (N₂' : ℝ) * Real.sqrt (N₂' : ℝ)) := by ring
      _ = 8 * C_sum * (N₂' : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hN₂_le_N₁_real : (N₂ : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hV₂_le_V₁
  have hK_verts : (2 * K * k' : ℝ) ≤ (Fintype.card V₁' : ℝ) / 8 := by
    rw [hV₁'_card]
    have h4 : (2 * K * k' : ℝ) = 4 * ((K_half : ℝ) * (k' : ℝ)) := by dsimp [K]; push_cast; ring
    rw [h4]
    calc 4 * ((K_half : ℝ) * (k' : ℝ))
        ≤ 32 * C_sum * (N₂' : ℝ) := by linarith
      _ ≤ 32 * C_sum * (c * (N₂ : ℝ)) := mul_le_mul_of_nonneg_left hN₂'_le_cN₂ (by positivity)
      _ = (32 * C_sum * c) * (N₂ : ℝ) := by ring
      _ ≤ (1 / 8) * (N₁ : ℝ) :=
          mul_le_mul hc_C_sum_le hN₂_le_N₁_real (Nat.cast_nonneg _) (by norm_num)
      _ = (N₁ : ℝ) / 8 := by ring
  have hV₂'_eight : 8 * Fintype.card V₂' ≤ Fintype.card V₁' := by
    rw [hV₁'_card, hV₂'_fcard]
    have hcN₁ : (N₂' : ℝ) ≤ (1 / 16) * (N₁ : ℝ) :=
      hN₂'_le_cN₂.trans (mul_le_mul hc_le_16 hN₂_le_N₁_real (Nat.cast_nonneg _) (by norm_num))
    exact_mod_cast (by linarith : (8 * N₂' : ℝ) ≤ (N₁ : ℝ))
  obtain ⟨B_all, hB_all_sub, hB_all_disj⟩ :=
    extract_disjoint_blockStructs hC hG₀_le hG₀_ram hpm
      (by rw [hV₁'_card]; exact hN₁_64) (by rw [hV₂'_fcard]; exact hN₂'_1)
      (by rw [hV₂'_fcard]; exact hN₂'_pm) hU₁_card hK_verts hV₂'_eight
  -- Private neighborhood sequence in U₂
  have hU₂_ram : IsBipartiteRamsey (bipartiteInduce G₀ U₂ Finset.univ) (4 * C) := by
    rw [show 4 * C = 2 * (2 * C) by ring]
    refine hG₀_ram.bipartiteInduce_of_card_le (M₁ := 4) (M₂ := 1)
      (by positivity) (by norm_num) (by norm_num) ?_ ?_ hU₂_card (by simp)
    · rw [hV₁'_card]; exact_mod_cast (by omega : 16 ≤ N₁)
    · rw [hV₂'_fcard]; exact_mod_cast hN₂'_1
  have hn_priv_U₂ : n_priv ≤ Fintype.card U₂ := by
    rw [Fintype.card_coe]
    have hU₂_nat : N₁ ≤ 4 * U₂.card := by rw [hV₁'_card] at hU₂_card; exact_mod_cast hU₂_card
    omega
  obtain ⟨u₂, _, hu₂_priv⟩ := hpriv_lem (bipartiteInduce G₀ U₂ Finset.univ)
    (bipartiteInduce_le_completeBipartiteGraph hG₀_le U₂ Finset.univ) hU₂_ram
    hn_priv_U₂ (by rw [Fintype.card_coe, Finset.card_univ, hV₂'_fcard]; exact hN₂'_priv)
  let s₂ : Fin L → V₁' := fun i ↦ (u₂ i).1
  have hs₂_mem : ∀ i : Fin L, s₂ i ∈ U₂ := fun i ↦ (u₂ i).2
  have hs₂_priv_D : ∀ i : Fin L,
      D ≤ (bipNbr G₀ Finset.univ (s₂ i) \
        (Finset.univ.filter (fun j : Fin L ↦ j < i)).biUnion
          (fun j ↦ bipNbr G₀ Finset.univ (s₂ j))).card := by
    intro i
    rw [← private_nbr_lift_card G₀ U₂ u₂ i]
    have h1 := (hu₂_priv i).1
    rw [Fintype.card_coe, Finset.card_univ, hV₂'_fcard] at h1
    have hpow_le : (64 * (4 * C))⁻¹ ^ L ≤ (64 * (4 * C))⁻¹ ^ (i.val + 1) :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) i.isLt
    have hD_real : (D : ℝ) ≤ (64 * (4 * C))⁻¹ ^ L * (N₂' : ℝ) := by
      rw [show (64 * (4 * C))⁻¹ ^ L = ((256 * C) ^ L)⁻¹ by rw [inv_pow]; congr 2; ring,
        inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    exact_mod_cast hD_real.trans
      ((mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)).trans h1)
  -- Probabilistic selection of W = boolToFinset b₀ ⊆ V₂'
  let μ := uniformBoolCubeMeasure V₂'
  let Good_i : Fin K → Set (V₂' → Bool) := fun i ↦
    {b : V₂' → Bool |
      δ * Real.sqrt (Fintype.card V₂') ≤
        (((B_all i).signedWindow (boolToFinset b)).card : ℝ)}
  let Gset : (V₂' → Bool) → Finset (Fin K) := fun b ↦
    Finset.univ.filter fun i : Fin K ↦ b ∈ Good_i i
  have hGood_prob : ∀ i : Fin K, (3 / 4 : ℝ) ≤ μ.real (Good_i i) := fun i ↦
    prob_good_blockStruct G₀
      (fun P ↦ hgood_star G₀ (Nat.le_ceil _) P)
      (fun P ↦ hgood_match G₀ (Nat.le_ceil _) P)
      (min_le_left _ _) (min_le_right _ _) (B_all i)
  let E₁c : Set (V₂' → Bool) := {b : V₂' → Bool | (Gset b).card < K_half}
  let E₂ : Set (V₂' → Bool) :=
    {b : V₂' → Bool | ∀ m k : ℕ, 2 ≤ m → m ≤ max d₀ 2 → k ≤ m →
      ∃ r : Fin L, bipDeg G₀ (Finset.univ.filter fun v ↦ b v = true) (s₂ r) ≡ k [MOD m]}
  let E₃c : Set (V₂' → Bool) :=
    {b : V₂' → Bool | ((boolToFinset b).card : ℝ) < (Fintype.card V₂' : ℝ) / 4}
  have hE₁c : μ.real E₁c ≤ 1 / 2 :=
    prob_good_blocks_lt_half_le hK_half_pos Good_i Gset (fun _ _ ↦ Finset.mem_filter.trans
      (and_iff_right (Finset.mem_univ _))) hGood_prob
  have hE₂c : μ.real E₂ᶜ ≤ 1 / 8 := by
    have hE₂ := hmod_lem G₀ s₂ hs₂_priv_D
    rw [probReal_compl_eq_one_sub .of_discrete]
    linarith
  have hE₃c : μ.real E₃c ≤ 1 / 8 :=
    prob_card_boolToFinset_lt_quarter_le (by rw [hV₂'_fcard]; exact hN₂'_32)
  have hgood_nonempty : (E₁c ∪ E₂ᶜ ∪ E₃c)ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hunion : μ.real (E₁c ∪ E₂ᶜ ∪ E₃c) ≤ 3 / 4 := by
      have h12 : μ.real (E₁c ∪ E₂ᶜ) ≤ μ.real E₁c + μ.real E₂ᶜ := measureReal_union_le E₁c E₂ᶜ
      have h123 : μ.real (E₁c ∪ E₂ᶜ ∪ E₃c) ≤ μ.real (E₁c ∪ E₂ᶜ) + μ.real E₃c :=
        measureReal_union_le (E₁c ∪ E₂ᶜ) E₃c
      linarith
    have hpos : (1 / 4 : ℝ) ≤ μ.real (E₁c ∪ E₂ᶜ ∪ E₃c)ᶜ := by
      rw [probReal_compl_eq_one_sub .of_discrete]; linarith
    rw [hemp, measureReal_empty] at hpos
    norm_num at hpos
  obtain ⟨b₀, hb₀⟩ := hgood_nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hb₀
  rcases hb₀ with ⟨⟨hb₁, hb₂⟩, hb₃⟩
  rw [not_not] at hb₂
  set W : Finset V₂' := boolToFinset b₀
  have hW_ge_quarter : (N₂' : ℝ) / 4 ≤ (W.card : ℝ) := by
    simp only [E₃c, Set.mem_ofPred_eq, not_lt, hV₂'_fcard] at hb₃; exact hb₃
  have hW_le_N₂' : W.card ≤ Fintype.card V₂' := by simpa using Finset.card_le_univ W
  -- Select K_half good BlockStructs and apply sumset progression lemma
  have hgoodIdx_card : K_half ≤ (Gset b₀).card := by
    simp only [E₁c, Set.mem_ofPred_eq, not_lt] at hb₁; exact hb₁
  obtain ⟨I_good, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hgoodIdx_card
  let σ : Fin K_half ≃ I_good :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI_card])).symm
  let B_good : Fin K_half → BlockStruct G₀ ε k' := fun j ↦ B_all (σ j).1
  have hB_good_sub : ∀ j, (B_good j).verts ⊆ U₁ := fun j ↦ hB_all_sub (σ j).1
  have hB_good_disj : Pairwise fun i j ↦ Disjoint (B_good i).verts (B_good j).verts :=
    fun _ _ hij ↦ hB_all_disj (Subtype.val_injective.ne (σ.injective.ne hij))
  let M : ℝ := 3 * Real.sqrt (Fintype.card V₂')
  have hCM_le_K : C_sum * M ≤ (K_half : ℝ) := by
    have hceil : 3 * C_sum * Real.sqrt (Fintype.card V₂') ≤ (K_half : ℝ) := Nat.le_ceil _
    dsimp [M]; linarith
  have h2_le_δs : 2 ≤ δ * Real.sqrt (Fintype.card V₂') := by
    rw [hV₂'_fcard]
    have hle : 2 / δ ≤ Real.sqrt (N₂' : ℝ) := Real.le_sqrt_of_sq_le hN₂'_δ
    rwa [div_le_iff₀ hδ, mul_comm] at hle
  have hB_bounds : ∀ j : Fin K_half, ∀ x ∈ (B_good j).signedWindow W,
      -M ≤ (x : ℝ) ∧ (x : ℝ) ≤ M := by
    intro j x hx
    obtain ⟨hlo, hhi⟩ := (B_good j).signedWindow_bounds W x hx
    dsimp [M]
    exact ⟨by linarith, hhi⟩
  have hB_card : ∀ j : Fin K_half,
      (δ / 3) * M ≤ (((B_good j).signedWindow W).card : ℝ) ∧
        2 ≤ ((B_good j).signedWindow W).card := by
    intro j
    have hj_good : b₀ ∈ Good_i (σ j).1 := (Finset.mem_filter.mp (hI_sub (σ j).2)).2
    simp only [Good_i, Set.mem_ofPred_eq] at hj_good
    exact ⟨by dsimp [M]; linarith, by exact_mod_cast h2_le_δs.trans hj_good⟩
  obtain ⟨a, d, hd1, hdd₀, hap_raw⟩ :=
    hsumset (fun j ↦ (B_good j).signedWindow W) (by positivity) hCM_le_K hB_bounds hB_card
  set e₀ := bipartiteEdgeCount G₀ (Finset.univ.biUnion fun j ↦ (B_good j).head) W
  have hap : ∀ j : ℕ, j ≤ 9 * Fintype.card V₂' →
      ∃ U : Finset V₁', U ⊆ U₁ ∧ U.card ≤ K_half * k' ∧
        (bipartiteEdgeCount G₀ U W : ℤ) = (e₀ : ℤ) + (a + ((j * d : ℕ) : ℤ)) := by
    intro j hj
    refine exists_subset_edgeCount_sumset G₀ hk'_pos B_good hB_good_sub hB_good_disj W
      (hap_raw j ?_)
    have hM_sq : 1 * M ^ 2 = 9 * (Fintype.card V₂' : ℝ) := by
      dsimp [M]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    rw [hM_sq]; exact_mod_cast hj
  have hmod_W : ∀ m k : ℕ, 2 ≤ m → m ≤ max d₀ 2 → k ≤ m →
      ∃ r : Fin L, bipDeg G₀ W (s₂ r) ≡ k [MOD m] := hb₂
  obtain ⟨e₁, he₁_le, hshort⟩ := exists_edgeCount_short_interval G₀ hdisj₁₂ hW_le_N₂'
    hd1 hdd₀ hL_pos hap s₂ hs₂_mem hmod_W
  -- Greedy interval extension via S₃ ⊆ U₃
  have hU₃W_ram : IsBipartiteRamsey (bipartiteInduce G₀ U₃ W) (4 * C) := by
    rw [show 4 * C = 2 * (2 * C) by ring]
    refine hG₀_ram.bipartiteInduce_of_card_le (M₁ := 4) (M₂ := 4)
      (by positivity) (by norm_num) (by norm_num) ?_ ?_ hU₃_card ?_
    · rw [hV₁'_card]; exact_mod_cast (by omega : 16 ≤ N₁)
    · rw [hV₂'_fcard]; exact_mod_cast (by omega : 16 ≤ N₂')
    · rw [hV₂'_fcard]; linarith
  have hn_inc_U₃ : n_inc ≤ Fintype.card U₃ := by
    rw [Fintype.card_coe]
    have hU₃_nat : N₁ ≤ 4 * U₃.card := by rw [hV₁'_card] at hU₃_card; exact_mod_cast hU₃_card
    omega
  have hn_inc_W : n_inc ≤ Fintype.card W := by
    rw [Fintype.card_coe]
    have h4n : (4 * n_inc : ℝ) ≤ (N₂' : ℝ) := by exact_mod_cast hN₂'_inc
    exact_mod_cast (by linarith : (n_inc : ℝ) ≤ (W.card : ℝ))
  obtain ⟨S₃', hS₃'_card, hS₃'_deg⟩ := hinc_lem (bipartiteInduce G₀ U₃ W)
    (bipartiteInduce_le_completeBipartiteGraph hG₀_le U₃ W) hU₃W_ram hn_inc_U₃ hn_inc_W
  let S₃ : Finset V₁' := S₃'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS₃_sub : S₃ ⊆ U₃ := fun x hx ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2
  have hS₃_edges :
      (1 / (192 * C)) * (U₃.card : ℝ) * (W.card : ℝ) ≤ (bipartiteEdgeCount G₀ S₃ W : ℝ) := by
    have hdeg_lb : ∀ x ∈ S₃, (128 * C)⁻¹ * (W.card : ℝ) ≤ (bipDeg G₀ W x : ℝ) := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      have hd := (hS₃'_deg u hu).1
      rwa [Fintype.card_coe, bipDeg_bipartiteInduce_univ G₀ U₃ W u,
        show (32 * (4 * C))⁻¹ = (128 * C)⁻¹ by ring] at hd
    have hcard_S₃ : (2 / 3 : ℝ) * (U₃.card : ℝ) ≤ (S₃.card : ℝ) := by
      simpa [S₃, Fintype.card_coe] using hS₃'_card
    rw [bipartiteEdgeCount_eq_sum_bipDeg, Nat.cast_sum]
    calc (1 / (192 * C)) * (U₃.card : ℝ) * (W.card : ℝ)
        = ((2 / 3 : ℝ) * (U₃.card : ℝ)) * ((128 * C)⁻¹ * (W.card : ℝ)) := by ring
      _ ≤ (S₃.card : ℝ) * ((128 * C)⁻¹ * (W.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_S₃ (by positivity)
      _ = ∑ _x ∈ S₃, (128 * C)⁻¹ * (W.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S₃, (bipDeg G₀ W x : ℝ) := Finset.sum_le_sum hdeg_lb
  have hN₂'_nn : (0 : ℝ) ≤ (N₂' : ℝ) := Nat.cast_nonneg _
  have hN₁_nn : (0 : ℝ) ≤ (N₁ : ℝ) := Nat.cast_nonneg _
  have hN₂_nn : (0 : ℝ) ≤ (N₂ : ℝ) := Nat.cast_nonneg _
  have hN₁N₂_nn : (0 : ℝ) ≤ (N₁ : ℝ) * (N₂ : ℝ) := mul_nonneg hN₁_nn hN₂_nn
  have hC_sum_nn : (0 : ℝ) ≤ C_sum := hC_sum_pos.le
  have hc_nn : (0 : ℝ) ≤ c := hc_pos.le
  have hinvC_nn : (0 : ℝ) ≤ 1 / (192 * C) :=
    div_nonneg one_pos.le (mul_nonneg (by norm_num) hC_pos.le)
  have he₁_upper : (e₁ : ℝ) ≤ a_C * (N₁ : ℝ) * (N₂ : ℝ) := by
    have hW_N₂' : (W.card : ℝ) ≤ (N₂' : ℝ) := by rw [← hV₂'_fcard]; exact_mod_cast hW_le_N₂'
    have h1 : (e₁ : ℝ) ≤ ((K_half : ℝ) * (k' : ℝ) + 1) * (W.card : ℝ) := by exact_mod_cast he₁_le
    have hN₂'_one : (1 : ℝ) ≤ C_sum * (N₂' : ℝ) :=
      one_le_mul_of_one_le_of_one_le hC_sum (by exact_mod_cast hN₂'_1)
    have h8_nn : (0 : ℝ) ≤ 8 * C_sum * (N₂' : ℝ) + C_sum * (N₂' : ℝ) :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_sum_nn) hN₂'_nn)
        (mul_nonneg hC_sum_nn hN₂'_nn)
    have h2 : ((K_half : ℝ) * (k' : ℝ) + 1) * (W.card : ℝ) ≤ 9 * C_sum * (N₂' : ℝ) ^ 2 := by
      calc ((K_half : ℝ) * (k' : ℝ) + 1) * (W.card : ℝ)
          ≤ (8 * C_sum * (N₂' : ℝ) + C_sum * (N₂' : ℝ)) * (N₂' : ℝ) :=
            mul_le_mul (add_le_add hprod_Kk hN₂'_one) hW_N₂' (Nat.cast_nonneg _) h8_nn
        _ = 9 * C_sum * (N₂' : ℝ) ^ 2 := by ring
    have hN₂'_sq : (N₂' : ℝ) ^ 2 ≤ c ^ 2 * ((N₁ : ℝ) * (N₂ : ℝ)) := by
      have hcN₁ : (N₂' : ℝ) ≤ c * (N₁ : ℝ) :=
        hN₂'_le_cN₂.trans (mul_le_mul_of_nonneg_left hN₂_le_N₁_real hc_nn)
      calc (N₂' : ℝ) ^ 2 = (N₂' : ℝ) * (N₂' : ℝ) := sq _
        _ ≤ (c * (N₁ : ℝ)) * (c * (N₂ : ℝ)) :=
            mul_le_mul hcN₁ hN₂'_le_cN₂ hN₂'_nn (mul_nonneg hc_nn hN₁_nn)
        _ = c ^ 2 * ((N₁ : ℝ) * (N₂ : ℝ)) := by ring
    calc (e₁ : ℝ) ≤ 9 * C_sum * (N₂' : ℝ) ^ 2 := h1.trans h2
      _ ≤ 9 * C_sum * (c ^ 2 * ((N₁ : ℝ) * (N₂ : ℝ))) :=
          mul_le_mul_of_nonneg_left hN₂'_sq (mul_nonneg (by norm_num) hC_sum_nn)
      _ = (9 * C_sum * c ^ 2) * ((N₁ : ℝ) * (N₂ : ℝ)) := by ring
      _ ≤ a_C * ((N₁ : ℝ) * (N₂ : ℝ)) := mul_le_mul_of_nonneg_right hc_sq_le_aC hN₁N₂_nn
      _ = a_C * (N₁ : ℝ) * (N₂ : ℝ) := by ring
  have hS₃_lower : 2 * a_C * (N₁ : ℝ) * (N₂ : ℝ) ≤ (bipartiteEdgeCount G₀ S₃ W : ℝ) := by
    have hU₃_lb : (N₁ : ℝ) / 4 ≤ (U₃.card : ℝ) := by rw [hV₁'_card] at hU₃_card; linarith
    have hW_lb : (c / 8) * (N₂ : ℝ) ≤ (W.card : ℝ) := by linarith
    have hprod : (c / 32) * ((N₁ : ℝ) * (N₂ : ℝ)) ≤ (U₃.card : ℝ) * (W.card : ℝ) := by
      calc (c / 32) * ((N₁ : ℝ) * (N₂ : ℝ))
          = ((N₁ : ℝ) / 4) * ((c / 8) * (N₂ : ℝ)) := by ring
        _ ≤ (U₃.card : ℝ) * (W.card : ℝ) :=
            mul_le_mul hU₃_lb hW_lb (mul_nonneg (div_nonneg hc_nn (by norm_num)) hN₂_nn)
              (Nat.cast_nonneg _)
    calc 2 * a_C * (N₁ : ℝ) * (N₂ : ℝ)
        = (2 * a_C) * ((N₁ : ℝ) * (N₂ : ℝ)) := by ring
      _ ≤ ((1 / (192 * C)) * (c / 32)) * ((N₁ : ℝ) * (N₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right h2aC_le hN₁N₂_nn
      _ = (1 / (192 * C)) * ((c / 32) * ((N₁ : ℝ) * (N₂ : ℝ))) := by ring
      _ ≤ (1 / (192 * C)) * ((U₃.card : ℝ) * (W.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod hinvC_nn
      _ = (1 / (192 * C)) * (U₃.card : ℝ) * (W.card : ℝ) := by ring
      _ ≤ (bipartiteEdgeCount G₀ S₃ W : ℝ) := hS₃_edges
  intro m hm_lo hm_hi
  have hm_ge_e₁ : e₁ ≤ m := by exact_mod_cast he₁_upper.trans hm_lo
  have hm_le_top : m ≤ e₁ + W.card + bipartiteEdgeCount G₀ S₃ W := by
    have hreal : (m : ℝ) ≤ ((e₁ + W.card + bipartiteEdgeCount G₀ S₃ W : ℕ) : ℝ) := by
      push_cast
      linarith [hm_hi, hS₃_lower, Nat.cast_nonneg (α := ℝ) e₁, Nat.cast_nonneg (α := ℝ) W.card]
    exact_mod_cast hreal
  obtain ⟨B_set, _, hB_edge⟩ :=
    exists_edgeCount_long_interval G₀ (hdisj_12_3.mono_right hS₃_sub) hshort m hm_ge_e₁ hm_le_top
  refine inducedEdgeSizes_bipartiteInduce_subset G Finset.univ V₂' ?_
  rw [← hB_edge]
  exact bipartiteEdgeCount_mem_inducedEdgeSizes hG₀_le B_set W

private lemma comap_equiv_transfer {V₁ V₂ : Type*} {W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {C : ℝ}
    (e₁ : W₁ ≃ V₁) (e₂ : W₂ ≃ V₂)
    (hG_le : G ≤ completeBipartiteGraph V₁ V₂)
    (hG_ram : IsBipartiteRamsey G C) :
    let G' : SimpleGraph (W₁ ⊕ W₂) := G.comap (Equiv.sumCongr e₁ e₂)
    G' ≤ completeBipartiteGraph W₁ W₂ ∧
      IsBipartiteRamsey G' C ∧
      inducedEdgeSizes G' ⊆ inducedEdgeSizes G := by
  classical
  intro G'
  refine ⟨?_, ?_, ?_⟩
  · rintro (u | v) (u' | v') h
    · have := hG_le h; simp [completeBipartiteGraph_adj] at this
    · simp [completeBipartiteGraph_adj]
    · simp [completeBipartiteGraph_adj]
    · have := hG_le h; simp [completeBipartiteGraph_adj] at this
  · rw [isBipartiteRamsey_iff] at hG_ram ⊢
    intro t₁ t₂ ht₁ ht₂ hlog₁ hlog₂
    rw [Fintype.card_congr e₁] at hlog₁
    rw [Fintype.card_congr e₂] at hlog₂
    have hfree := hG_ram t₁ t₂ ht₁ ht₂ hlog₁ hlog₂
    rw [isBipartiteHomoFree_def] at hfree ⊢
    refine ⟨fun ⟨A₁, A₂, c₁, c₂, hadj⟩ ↦
      hfree.1 ⟨A₁.map e₁.toEmbedding, A₂.map e₂.toEmbedding, by simpa using c₁, by simpa using c₂,
        fun u hu v hv ↦ ?_⟩,
      fun ⟨A₁, A₂, c₁, c₂, hnadj⟩ ↦
      hfree.2 ⟨A₁.map e₁.toEmbedding, A₂.map e₂.toEmbedding, by simpa using c₁, by simpa using c₂,
        fun u hu v hv ↦ ?_⟩⟩
    · obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      exact hadj u' hu' v' hv'
    · obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      exact hnadj u' hu' v' hv'
  · rintro m ⟨S, rfl⟩
    let esum : W₁ ⊕ W₂ ≃ V₁ ⊕ V₂ := Equiv.sumCongr e₁ e₂
    let S' : Finset (V₁ ⊕ V₂) := S.map esum.toEmbedding
    let eqv : (S : Set (W₁ ⊕ W₂)) ≃ (S' : Set (V₁ ⊕ V₂)) :=
      { toFun := fun x ↦ ⟨esum x.1, Finset.mem_map_of_mem _ x.2⟩
        invFun := fun y ↦ ⟨esum.symm y.1, by
          obtain ⟨z, hz, hze⟩ := Finset.mem_map.mp y.2
          have : esum.symm y.1 = z := by simpa using congrArg esum.symm hze.symm
          rwa [this]⟩
        left_inv := fun ⟨x, _⟩ ↦ by ext; simp
        right_inv := fun ⟨y, _⟩ ↦ by ext; simp }
    let iso : G'.induce (S : Set (W₁ ⊕ W₂)) ≃g G.induce (S' : Set (V₁ ⊕ V₂)) :=
      { toEquiv := eqv
        map_rel_iff' := fun {x y} ↦ by simp [G', esum, eqv] }
    refine ⟨S', ?_⟩
    rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
    exact Fintype.card_congr iso.symm.mapEdgeSet

/-- Given `C > 1`, there exist constants `a_C > 0` and `n_C : ℕ` such that for every
`C`-bipartite-Ramsey graph `G` on `V₁ ⊕ V₂` with `|V₁|, |V₂| ≥ n_C`, every natural number `m` in
`[a_C |V₁| |V₂|, 2 a_C |V₁| |V₂|]` is the number of edges of some induced subgraph of `G`. -/
theorem lem_interval_of_sizes {C : ℝ} (hC : 1 < C) :
    ∃ a_C : ℝ, 0 < a_C ∧ ∃ n_C : ℕ,
      ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)),
        G ≤ completeBipartiteGraph V₁ V₂ → IsBipartiteRamsey G C →
        n_C ≤ Fintype.card V₁ → n_C ≤ Fintype.card V₂ →
        ∀ m : ℕ,
          a_C * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) ≤ (m : ℝ) →
          (m : ℝ) ≤ 2 * a_C * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) →
          m ∈ inducedEdgeSizes G := by
  obtain ⟨a_C, ha_C, n_C, hmain⟩ := lem_interval_of_sizes_type0_le hC
  refine ⟨a_C, ha_C, n_C, fun {V₁ V₂} _ _ G hG_le hG_ram hn_V₁ hn_V₂ m hm_lo hm_hi ↦ ?_⟩
  let e₁ : Fin (Fintype.card V₁) ≃ V₁ := (Fintype.equivFin V₁).symm
  let e₂ : Fin (Fintype.card V₂) ≃ V₂ := (Fintype.equivFin V₂).symm
  obtain ⟨hG'_le, hG'_ram, hG'_sub⟩ := comap_equiv_transfer e₁ e₂ hG_le hG_ram
  refine hG'_sub ?_
  rcases le_total (Fintype.card V₂) (Fintype.card V₁) with hle | hle
  · refine hmain _ hG'_le hG'_ram (by simpa using hle) (by simpa using hn_V₁)
      (by simpa using hn_V₂) m ?_ ?_
    · simpa using hm_lo
    · simpa using hm_hi
  · rw [← inducedEdgeSizes_bipartiteSwap]
    refine hmain _ (bipartiteSwap_le_completeBipartiteGraph hG'_le)
      hG'_ram.bipartiteSwap (by simpa using hle) (by simpa using hn_V₂)
      (by simpa using hn_V₁) m ?_ ?_
    · simp only [Fintype.card_fin]; linarith
    · simp only [Fintype.card_fin]; linarith

end MainIntervalLemma

end Papers.arxiv_2207_12874
