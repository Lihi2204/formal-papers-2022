module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Guillemot, "Alternative
   polynomial-time algorithm for Bipartite Matching", arXiv:2211.00711,
   https://arxiv.org/abs/2211.00711. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_00711.HypergraphMatching
public import «Papers».arxiv_2211_00711.RunningTime

import Mathlib.Tactic.IntervalCases

/-!
# Counterexample for Literal Lemma 3 and Non-Vacuity Witnesses

This module provides:

* `Papers.«arxiv-2211.00711».lem3_literal_counterexample`: a concrete 7-vertex, 4-hyperedge
  balanced tree hypergraph showing that the literal wording of Lemma 3 (`main.tex:278-279`), which
  omits the hypothesis `v_{k+1} ∈ R`, is false even when `σ(v) ∈ N_{H'}(v)` holds for every
  `v ∈ V'` with `σ(v) ≠ ⊥`.
* Non-degenerate joint-hypothesis non-vacuity witnesses for both Section 2 (`GraphAssignment`,
  `prop1`, `prop2`, `thm1`, `thm2`) and Section 3 (`IsBalanced`, `HyperAssignment`, `thm3`,
  `prop5`, `prop6`, `thm4`), covering both the matching-exists and no-matching outcomes.
-/

public section

namespace Papers.arxiv_2211_00711

section Lemma3Counterexample

/-- Vertices and hyperedges of the 7-vertex, 4-hyperedge tree hypergraph refuting the literal
wording of Lemma 3 (`main.tex:278-279`) without `v_{k+1} ∈ R`. -/
private inductive CexNode
  | a | d | x | q | y | b | w
  | e₂ | e₃ | e₄ | e₅
  deriving DecidableEq

private def cexV : Set CexNode :=
  {.a, .d, .x, .q, .y, .b, .w}

private def cexE : Set CexNode :=
  {.e₂, .e₃, .e₄, .e₅}

private def cexU : Set CexNode :=
  {.a, .d, .x, .q}

private def cexAdjBool : CexNode → CexNode → Bool
  | .a, .e₂ | .e₂, .a => true
  | .y, .e₂ | .e₂, .y => true
  | .y, .e₃ | .e₃, .y => true
  | .b, .e₃ | .e₃, .b => true
  | .d, .e₃ | .e₃, .d => true
  | .b, .e₄ | .e₄, .b => true
  | .w, .e₄ | .e₄, .w => true
  | .x, .e₄ | .e₄, .x => true
  | .w, .e₅ | .e₅, .w => true
  | .q, .e₅ | .e₅, .q => true
  | _, _ => false

private def cexGraph : SimpleGraph CexNode where
  Adj u v := cexAdjBool u v = true
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact Bool.false_ne_true h⟩

private theorem cexNode_finite : Finite CexNode := by
  let f : CexNode → Fin 11
    | .a => 0 | .d => 1 | .x => 2 | .q => 3 | .y => 4 | .b => 5 | .w => 6
    | .e₂ => 7 | .e₃ => 8 | .e₄ => 9 | .e₅ => 10
  exact Finite.of_injective f fun u v h ↦ by cases u <;> cases v <;> simp [f] at h <;> rfl

private theorem cexGraph_isBipartiteWith : cexGraph.IsBipartiteWith cexV cexE where
  disjoint := by
    rw [Set.disjoint_left]
    intro u huV huE
    cases u <;> simp [cexV, cexE] at huV huE
  mem_of_adj u v huv := by
    cases u <;> cases v <;> simp [cexGraph, cexAdjBool] at huv <;> simp [cexV, cexE]

private theorem cexGraph_isBalanced : IsBalanced cexGraph := by
  rw [isBalanced_iff]
  intro k hk hcyc
  obtain ⟨C, hC⟩ := hasStrongCycle_iff.mp hcyc
  obtain ⟨_, hinj, hadj⟩ := isStrongCycle_iff.mp hC
  have hdeg2C : ∀ t : Fin (4 * k + 2), ∃ t₁ t₂ : Fin (4 * k + 2),
      t₁ ≠ t₂ ∧ cexGraph.Adj (C t) (C t₁) ∧ cexGraph.Adj (C t) (C t₂) := by
    intro t
    let tp : Fin (4 * k + 2) := ⟨(t.1 + 1) % (4 * k + 2), Nat.mod_lt _ (by omega)⟩
    let tm : Fin (4 * k + 2) := ⟨(t.1 + (4 * k + 2) - 1) % (4 * k + 2), Nat.mod_lt _ (by omega)⟩
    have htm_mod : (tm.1 + 1) % (4 * k + 2) = t.1 := by
      dsimp only [tm]
      by_cases h0 : t.1 = 0
      · rw [h0]; simp only [Nat.zero_add]
        rw [Nat.mod_eq_of_lt (by omega : 4 * k + 2 - 1 < 4 * k + 2)]
        have : 4 * k + 2 - 1 + 1 = 4 * k + 2 := by omega
        rw [this, Nat.mod_self]
      · have hrew : t.1 + (4 * k + 2) - 1 = (t.1 - 1) + (4 * k + 2) := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t.1 - 1 < 4 * k + 2)]
        have : t.1 - 1 + 1 = t.1 := by omega
        rw [this, Nat.mod_eq_of_lt t.2]
    have hne_idx : tp ≠ tm := by
      intro heq
      have hval : tp.1 = tm.1 := congrArg Fin.val heq
      have hp : t.1 + 1 = tp.1 ∨ (t.1 + 1 = 4 * k + 2 ∧ tp.1 = 0) :=
        (mod_succ_eq_iff t.2 tp.2).mp rfl
      have hm : tm.1 + 1 = t.1 ∨ (tm.1 + 1 = 4 * k + 2 ∧ t.1 = 0) :=
        (mod_succ_eq_iff tm.2 t.2).mp htm_mod
      have ht := t.isLt
      rcases hp with h1 | ⟨h1, h2⟩ <;> rcases hm with h3 | ⟨h3, h4⟩ <;> omega
    exact ⟨tp, tm, hne_idx, (hadj t tp).mpr (Or.inl rfl), (hadj t tm).mpr (Or.inr htm_mod)⟩
  have hno_leaf : ∀ t : Fin (4 * k + 2),
      C t ≠ .a ∧ C t ≠ .d ∧ C t ≠ .x ∧ C t ≠ .q := by
    intro t
    obtain ⟨t₁, t₂, hne, h1, h2⟩ := hdeg2C t
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (intro hc; rw [hc] at h1 h2
       cases hc1 : C t₁ <;> rw [hc1] at h1 <;> simp [cexGraph, cexAdjBool] at h1
       cases hc2 : C t₂ <;> rw [hc2] at h2 <;> simp [cexGraph, cexAdjBool] at h2
       exact hne (hinj (hc1.trans hc2.symm)))
  have hno_e25 : ∀ t : Fin (4 * k + 2), C t ≠ .e₂ ∧ C t ≠ .e₅ := by
    intro t
    obtain ⟨t₁, t₂, hne, h1, h2⟩ := hdeg2C t
    have h1n := hno_leaf t₁
    have h2n := hno_leaf t₂
    refine ⟨?_, ?_⟩ <;> intro hc <;> rw [hc] at h1 h2
    · cases hc1 : C t₁ <;> rw [hc1] at h1 <;> simp [cexGraph, cexAdjBool] at h1
      · exact h1n.1 hc1
      · cases hc2 : C t₂ <;> rw [hc2] at h2 <;> simp [cexGraph, cexAdjBool] at h2
        · exact h2n.1 hc2
        · exact hne (hinj (hc1.trans hc2.symm))
    · cases hc1 : C t₁ <;> rw [hc1] at h1 <;> simp [cexGraph, cexAdjBool] at h1
      · exact h1n.2.2.2 hc1
      · cases hc2 : C t₂ <;> rw [hc2] at h2 <;> simp [cexGraph, cexAdjBool] at h2
        · exact h2n.2.2.2 hc2
        · exact hne (hinj (hc1.trans hc2.symm))
  have hno_yw : ∀ t : Fin (4 * k + 2), C t ≠ .y ∧ C t ≠ .w := by
    intro t
    obtain ⟨t₁, t₂, hne, h1, h2⟩ := hdeg2C t
    have h1n := hno_e25 t₁
    have h2n := hno_e25 t₂
    refine ⟨?_, ?_⟩ <;> intro hc <;> rw [hc] at h1 h2
    · cases hc1 : C t₁ <;> rw [hc1] at h1 <;> simp [cexGraph, cexAdjBool] at h1
      · exact h1n.1 hc1
      · cases hc2 : C t₂ <;> rw [hc2] at h2 <;> simp [cexGraph, cexAdjBool] at h2
        · exact h2n.1 hc2
        · exact hne (hinj (hc1.trans hc2.symm))
    · cases hc1 : C t₁ <;> rw [hc1] at h1 <;> simp [cexGraph, cexAdjBool] at h1
      · cases hc2 : C t₂ <;> rw [hc2] at h2 <;> simp [cexGraph, cexAdjBool] at h2
        · exact hne (hinj (hc1.trans hc2.symm))
        · exact h2n.2 hc2
      · exact h1n.2 hc1
  have hrem : ∀ t : Fin (4 * k + 2), C t = .b ∨ C t = .e₃ ∨ C t = .e₄ := by
    intro t
    have h1 := hno_leaf t; have h2 := hno_e25 t; have h3 := hno_yw t
    cases hc : C t <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr rfl) | exact False.elim (by simp [hc] at h1 h2 h3)
  let proj : Fin (4 * k + 2) → Fin 3 := fun t ↦
    match C t with
    | .b => 0
    | .e₃ => 1
    | _ => 2
  have hproj_inj : Function.Injective proj := by
    intro t₁ t₂ heq
    rcases hrem t₁ with h1 | h1 | h1 <;> rcases hrem t₂ with h2 | h2 | h2 <;>
      simp [proj, h1, h2] at heq
    all_goals exact hinj (h1.trans h2.symm)
  have hle := Fintype.card_le_of_injective proj hproj_inj
  simp at hle
  omega

private theorem cexU_indep : IsHyperIndep cexGraph cexV cexE cexU := by
  refine isHyperIndep_iff.mpr ⟨?_, splits_iff.mpr ?_⟩
  · intro u hu; cases u <;> simp [cexU, cexV] at hu ⊢
  · intro e he u hu v hv
    rcases hu with ⟨huN, huU⟩
    rcases hv with ⟨hvN, hvU⟩
    cases e <;> simp [cexE] at he <;>
      cases u <;> simp [cexU, SimpleGraph.mem_neighborSet, cexGraph, cexAdjBool] at huN huU <;>
      cases v <;> simp [cexU, SimpleGraph.mem_neighborSet, cexGraph, cexAdjBool] at hvN hvU <;> rfl

private theorem cexU_trans : IsHyperTransversal cexGraph cexV cexE cexU := by
  refine isHyperTransversal_iff.mpr ⟨?_, covers_iff.mpr ?_⟩
  · intro u hu; cases u <;> simp [cexU, cexV] at hu ⊢
  · intro e he
    cases e <;> simp [cexE] at he
    · exact ⟨.a, rfl, by simp [cexU]⟩
    · exact ⟨.d, rfl, by simp [cexU]⟩
    · exact ⟨.x, rfl, by simp [cexU]⟩
    · exact ⟨.q, rfl, by simp [cexU]⟩

private def cexR : Set (AugHyperNode CexNode cexU) :=
  {.v₀, .v₁, .orig .a, .orig .y, .orig .b, .orig .d, .orig .w, .orig .q}

private def cexσ : AugHyperNode CexNode cexU → Option (AugHyperNode CexNode cexU)
  | .v₁ => some (.f ⟨.a, by simp [cexU]⟩)
  | .orig .y => some (.orig .e₃)
  | .orig .w => some (.orig .e₅)
  | .orig .x => some (.f ⟨.x, by simp [cexU]⟩)
  | _ => none

private theorem cexσ_cases {u e : AugHyperNode CexNode cexU} (he : cexσ u = some e) :
    (u = .v₁ ∧ e = .f ⟨.a, by simp [cexU]⟩) ∨
    (u = .orig .y ∧ e = .orig .e₃) ∨
    (u = .orig .w ∧ e = .orig .e₅) ∨
    (u = .orig .x ∧ e = .f ⟨.x, by simp [cexU]⟩) := by
  cases u with
  | v₁ => cases he; exact Or.inl ⟨rfl, rfl⟩
  | orig z =>
    cases z <;> simp only [cexσ, Option.some.injEq, reduceCtorEq] at he <;> subst he
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | v₀ => simp [cexσ] at he
  | e₀ => simp [cexσ] at he
  | f u => simp [cexσ] at he

private def cexAssign : HyperAssignment cexGraph cexV cexE cexU where
  R := cexR
  σ := cexσ
  R_sub := by
    intro v hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cexV]
  v₀_mem := Or.inl rfl
  σ_mem := by
    intro v _ e he
    rcases cexσ_cases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [cexE]
  c1 := by
    intro v hv e he
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [cexσ, Option.some.injEq, reduceCtorEq] at he
    · subst he
      refine ⟨augHyperGraph_adj_v₁_f _ _ _, fun u hu hne ↦ ?_⟩
      rcases augHyperGraph_adj_f_iff.mp hu with rfl | rfl
      · exact False.elim (hne rfl)
      · exact ⟨by simp [cexR], rfl⟩
    · subst he
      refine ⟨(augHyperGraph_adj_orig_orig _ _ _ _).mpr rfl, fun u hu hne ↦ ?_⟩
      rcases augHyperGraph_adj_orig_iff.mp hu with ⟨z, rfl, hw⟩ | ⟨u', rfl, heu⟩
      · cases z <;> simp [cexGraph, cexAdjBool] at hw
        · exact ⟨by simp [cexR], rfl⟩
        · exact False.elim (hne rfl)
        · exact ⟨by simp [cexR], rfl⟩
      · have := u'.2; rw [← heu] at this; simp [cexU] at this
    · subst he
      refine ⟨(augHyperGraph_adj_orig_orig _ _ _ _).mpr rfl, fun u hu hne ↦ ?_⟩
      rcases augHyperGraph_adj_orig_iff.mp hu with ⟨z, rfl, hw⟩ | ⟨u', rfl, heu⟩
      · cases z <;> simp [cexGraph, cexAdjBool] at hw
        · exact ⟨by simp [cexR], rfl⟩
        · exact False.elim (hne rfl)
      · have := u'.2; rw [← heu] at this; simp [cexU] at this
  c2 := by
    intro v hv hnone e he
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [augHyperGraph_adj_v₀_iff] at he; subst he
      exact ⟨.v₁, augHyperGraph_adj_e₀_v₁ _ _, by simp [cexR], by simp [cexσ]⟩
    · simp [cexσ] at hnone
    · rcases augHyperGraph_adj_orig_iff.mp he with ⟨w', rfl, hw'⟩ | ⟨u, rfl, _⟩
      · cases w' <;> simp [cexGraph, cexAdjBool] at hw'
        exact ⟨.orig .y, (augHyperGraph_adj_orig_orig _ _ _ _).mpr rfl,
          by simp [cexR], by simp [cexσ]⟩
      · exact ⟨.v₁, augHyperGraph_adj_f_v₁ _ _ u, by simp [cexR], by simp [cexσ]⟩
    · simp [cexσ] at hnone
    · rcases augHyperGraph_adj_orig_iff.mp he with ⟨w', rfl, hw'⟩ | ⟨u, rfl, hu⟩
      · cases w' <;> simp [cexGraph, cexAdjBool] at hw'
        · exact ⟨.orig .y, (augHyperGraph_adj_orig_orig _ _ _ _).mpr rfl,
            by simp [cexR], by simp [cexσ]⟩
        · exact ⟨.orig .w, (augHyperGraph_adj_orig_orig _ _ _ _).mpr rfl,
            by simp [cexR], by simp [cexσ]⟩
      · have := u.2; rw [← hu] at this; simp [cexU] at this
    · rcases augHyperGraph_adj_orig_iff.mp he with ⟨w', rfl, hw'⟩ | ⟨u, rfl, _⟩
      · cases w' <;> simp [cexGraph, cexAdjBool] at hw'
        exact ⟨.orig .y, (augHyperGraph_adj_orig_orig _ _ _ _).mpr rfl,
          by simp [cexR], by simp [cexσ]⟩
      · exact ⟨.v₁, augHyperGraph_adj_f_v₁ _ _ u, by simp [cexR], by simp [cexσ]⟩
    · simp [cexσ] at hnone
    · rcases augHyperGraph_adj_orig_iff.mp he with ⟨w', rfl, hw'⟩ | ⟨u, rfl, _⟩
      · cases w' <;> simp [cexGraph, cexAdjBool] at hw'
        exact ⟨.orig .w, (augHyperGraph_adj_orig_orig _ _ _ _).mpr rfl,
          by simp [cexR], by simp [cexσ]⟩
      · exact ⟨.v₁, augHyperGraph_adj_f_v₁ _ _ u, by simp [cexR], by simp [cexσ]⟩
  c3_card := by
    intro v hv u₁ hu₁ u₂ hu₂
    have huniq : ∀ z ∈ cexR, ∃ target : AugHyperNode CexNode cexU,
        ∀ u ∈ sigmaNeighbors cexGraph cexV cexU cexσ z, u = target := by
      intro z hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨.v₀, fun u hu ↦ ?_⟩
        rcases mem_sigmaNeighbors.mp hu with ⟨_, _, e, hσ, hadj⟩
        rcases cexσ_cases hσ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          simp [augHyperGraph_adj_f_iff, augHyperGraph_adj_orig_iff] at hadj
      · refine ⟨.orig .x, fun u hu ↦ ?_⟩
        rcases mem_sigmaNeighbors.mp hu with ⟨_, hne, e, hσ, hadj⟩
        rcases cexσ_cases hσ with ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · exact False.elim (hne rfl)
        · simp [augHyperGraph_adj_orig_iff] at hadj
        · simp [augHyperGraph_adj_orig_iff] at hadj
        · rfl
      · refine ⟨.v₁, fun u hu ↦ ?_⟩
        rcases mem_sigmaNeighbors.mp hu with ⟨_, _, e, hσ, hadj⟩
        rcases cexσ_cases hσ with ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rfl
        · simp [cexGraph, cexAdjBool] at hadj
        · simp [cexGraph, cexAdjBool] at hadj
        · simp at hadj
      · refine ⟨.v₀, fun u hu ↦ ?_⟩
        rcases mem_sigmaNeighbors.mp hu with ⟨_, hne, e, hσ, hadj⟩
        rcases cexσ_cases hσ with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · simp at hadj
        · exact False.elim (hne rfl)
        · simp [cexGraph, cexAdjBool] at hadj
        · simp at hadj
      · refine ⟨.orig .y, fun u hu ↦ ?_⟩
        rcases mem_sigmaNeighbors.mp hu with ⟨_, _, e, hσ, hadj⟩
        rcases cexσ_cases hσ with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · simp at hadj
        · rfl
        · simp [cexGraph, cexAdjBool] at hadj
        · simp at hadj
      · refine ⟨.orig .y, fun u hu ↦ ?_⟩
        rcases mem_sigmaNeighbors.mp hu with ⟨_, _, e, hσ, hadj⟩
        rcases cexσ_cases hσ with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · simp at hadj
        · rfl
        · simp [cexGraph, cexAdjBool] at hadj
        · simp at hadj
      · refine ⟨.v₀, fun u hu ↦ ?_⟩
        rcases mem_sigmaNeighbors.mp hu with ⟨_, hne, e, hσ, hadj⟩
        rcases cexσ_cases hσ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl⟩
        · simp at hadj
        · simp [cexGraph, cexAdjBool] at hadj
        · exact False.elim (hne rfl)
        · simp at hadj
      · refine ⟨.orig .w, fun u hu ↦ ?_⟩
        rcases mem_sigmaNeighbors.mp hu with ⟨_, _, e, hσ, hadj⟩
        rcases cexσ_cases hσ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl⟩
        · simp at hadj
        · simp [cexGraph, cexAdjBool] at hadj
        · rfl
        · simp at hadj
    obtain ⟨target, ht⟩ := huniq v hv
    exact (ht u₁ hu₁).trans (ht u₂ hu₂).symm
  c3_v₀ := by
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hu
    rcases mem_sigmaNeighbors.mp hu with ⟨_, _, e, hσ, hadj⟩
    have he0 : e = .e₀ := augHyperGraph_adj_v₀_iff.mp hadj.symm
    subst he0
    rcases cexσ_cases hσ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- Boolean code for the 10-node play `P = [(v₀, e₀), (v₁, f_a), (a, e₂), (y, e₃), (b, e₄)]`. -/
private def cexPlayNode : Fin 10 → AugHyperNode CexNode cexU
  | 0 => .v₀
  | 1 => .e₀
  | 2 => .v₁
  | 3 => .f ⟨.a, by simp [cexU]⟩
  | 4 => .orig .a
  | 5 => .orig .e₂
  | 6 => .orig .y
  | 7 => .orig .e₃
  | 8 => .orig .b
  | 9 => .orig .e₄

private def cexPlayAdjBool (i j : Fin 10) : Bool :=
  match i.1, j.1 with
  | 0, 1 | 1, 0 => true
  | 1, 2 | 2, 1 => true
  | 2, 3 | 3, 2 => true
  | 3, 4 | 4, 3 => true
  | 4, 5 | 5, 4 => true
  | 5, 6 | 6, 5 => true
  | 6, 7 | 7, 6 => true
  | 7, 8 | 8, 7 => true
  | 8, 9 | 9, 8 => true
  | _, _ => false

private theorem cexPlay_adj_iff (i j : Fin 10) :
    (augHyperGraph cexGraph cexU).Adj (cexPlayNode i) (cexPlayNode j) ↔
      cexPlayAdjBool i j = true := by
  fin_cases i
  · dsimp only [cexPlayNode]; rw [augHyperGraph_adj_v₀_iff]
    fin_cases j <;> simp [cexPlayAdjBool]
  · dsimp only [cexPlayNode]; rw [augHyperGraph_adj_e₀_iff]
    fin_cases j <;> simp [cexPlayAdjBool]
  · dsimp only [cexPlayNode]; rw [augHyperGraph_adj_v₁_iff]
    fin_cases j <;> simp [cexPlayAdjBool]
  · dsimp only [cexPlayNode]; rw [augHyperGraph_adj_f_iff]
    fin_cases j <;> simp [cexPlayAdjBool]
  · dsimp only [cexPlayNode]; rw [augHyperGraph_adj_orig_iff]
    fin_cases j <;> simp [cexPlayAdjBool, cexGraph, cexAdjBool]
  · dsimp only [cexPlayNode]; rw [augHyperGraph_adj_orig_iff]
    fin_cases j <;> simp [cexPlayAdjBool, cexGraph, cexAdjBool]
  · dsimp only [cexPlayNode]; rw [augHyperGraph_adj_orig_iff]
    fin_cases j <;> simp [cexPlayAdjBool, cexGraph, cexAdjBool]
  · dsimp only [cexPlayNode]; rw [augHyperGraph_adj_orig_iff]
    fin_cases j <;> simp [cexPlayAdjBool, cexGraph, cexAdjBool]
  · dsimp only [cexPlayNode]; rw [augHyperGraph_adj_orig_iff]
    fin_cases j <;> simp [cexPlayAdjBool, cexGraph, cexAdjBool]
  · dsimp only [cexPlayNode]; rw [augHyperGraph_adj_orig_iff]
    fin_cases j <;> simp [cexPlayAdjBool, cexGraph, cexAdjBool]

/-- **Counterexample to the literal wording of Lemma 3 (`main.tex:278-279`)**: without requiring
`v_{k+1} ∈ A.R`, there exists a finite balanced hypergraph `H` (a 7-vertex, 4-hyperedge tree) with
independent transversal `U`, a valid assignment `A = (R, σ)` with `σ(v₀) = ⊥` (even satisfying
`H'.Adj v e` whenever `σ(v) = some e` for all `v ∈ V'`), a compatible play `P` with `k = 4` even,
and `v₅ ∈ N_H(e₄) \ {v₄}` with `σ(v₅) = some e₅ ≠ ⊥` such that `P v₅ e₅` is **not** a strong path
in `H'` (because `e₅ = f_x` is adjacent to `v₁ = P[1].1`). -/
theorem lem3_literal_counterexample :
    ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W) (V E U : Set W),
      H.IsBipartiteWith V E ∧ IsBalanced H ∧
      IsHyperIndep H V E U ∧ IsHyperTransversal H V E U ∧
      ∃ (A : HyperAssignment H V E U) (P : List (AugHyperNode W U × AugHyperNode W U))
        (vn en : AugHyperNode W U) (hpos : 0 < P.length),
        A.σ .v₀ = none ∧
        (∀ v e, A.σ v = some e → (augHyperGraph H U).Adj v e) ∧
        IsCompatiblePlay H V E U A P ∧
        (P.length - 1) % 2 = 0 ∧
        (∃ w_e w_v : W, (P[P.length - 1]'(by omega)).2 = .orig w_e ∧ vn = .orig w_v ∧
          H.Adj w_e w_v) ∧
        vn ≠ (P[P.length - 1]'(by omega)).1 ∧
        A.σ vn = some en ∧
        ¬ IsStrongPath (augHyperGraph H U) (flattenHyperPlay (P ++ [(vn, en)])) := by
  let P : List (AugHyperNode CexNode cexU × AugHyperNode CexNode cexU) :=
    [(.v₀, .e₀), (.v₁, .f ⟨.a, by simp [cexU]⟩), (.orig .a, .orig .e₂),
      (.orig .y, .orig .e₃), (.orig .b, .orig .e₄)]
  refine ⟨CexNode, cexNode_finite, cexGraph, cexV, cexE, cexU,
    cexGraph_isBipartiteWith, cexGraph_isBalanced, cexU_indep, cexU_trans,
    cexAssign, P, .orig .x, .f ⟨.x, by simp [cexU]⟩, by simp [P], rfl, ?_, ?_,
    by simp [P], ⟨.e₄, .x, rfl, rfl, rfl⟩, by simp [P], rfl, ?_⟩
  · intro v e he
    rcases cexσ_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact augHyperGraph_adj_v₁_f _ _ _
    · exact (augHyperGraph_adj_orig_orig _ _ _ _).mpr rfl
    · exact (augHyperGraph_adj_orig_orig _ _ _ _).mpr rfl
    · exact (augHyperGraph_adj_orig_f _ _ _ _).mpr rfl
  · refine isCompatiblePlay_iff.mpr ⟨isHyperPlay_iff.mpr ⟨rfl, ?_, isStrongPath_iff.mpr ⟨?_, ?_⟩⟩,
      ?_, ?_, ?_⟩
    · intro p hp
      simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [cexV, cexE]
    · simp [P]
    · intro i j
      have hflat : ∀ idx : Fin 10,
          (flattenHyperPlay P)[idx.1]'(by simp [P]) = cexPlayNode idx := by
        intro idx; fin_cases idx <;> simp [P, cexPlayNode]
      have hlen : (flattenHyperPlay P).length = 10 := by simp [P]
      let i' : Fin 10 := ⟨i.1, hlen ▸ i.2⟩
      let j' : Fin 10 := ⟨j.1, hlen ▸ j.2⟩
      have hi_eq : (flattenHyperPlay P)[i] = cexPlayNode i' := hflat i'
      have hj_eq : (flattenHyperPlay P)[j] = cexPlayNode j' := hflat j'
      rw [hi_eq, hj_eq, cexPlay_adj_iff i' j']
      have hdec : ∀ a b : Fin 10, (cexPlayAdjBool a b = true) ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 :=
        by decide
      exact hdec i' j'
    · intro i hi
      simp only [P, List.length_cons, List.length_nil] at hi
      interval_cases i <;> simp [P, cexAssign, cexR]
    · intro i hi hodd
      simp only [P, List.length_cons, List.length_nil] at hi
      interval_cases i <;> simp at hodd <;> rfl
    · intro i hi hev
      simp only [P, List.length_cons, List.length_nil] at hi
      interval_cases i <;> simp at hev <;> rfl
  · intro hsp
    set L2 := flattenHyperPlay (P ++ [(.orig .x, .f ⟨.x, by simp [cexU]⟩)])
    have hadj := (isStrongPath_iff.mp hsp).2
      ⟨2, by simp [L2, P]⟩ ⟨11, by simp [L2, P]⟩
    have htrue : (augHyperGraph cexGraph cexU).Adj
        (L2[2]'(by simp [L2, P])) (L2[11]'(by simp [L2, P])) := by
      simp [L2, P]
    have hidx := hadj.mp htrue
    dsimp only at hidx
    omega

end Lemma3Counterexample

section NonVacuityWitnesses

/-- Non-degenerate 4-vertex bipartite graph (`P₄`: `u₀ - w₀`, `u₀ - w₁`, `u₁ - w₁`) witnessing
joint satisfiability of Section 2's matching-exists regime (`GraphAssignment` with `σ v₀ ≠ ⊥`,
matching covering `V₁`, and `Player1HasWinningStrategy`). -/
theorem section2_matching_nonvacuity :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (V₁ V₂ : Set V),
      G.IsBipartiteWith V₁ V₂ ∧ 2 ≤ V₁.ncard ∧ 2 ≤ V₂.ncard ∧
      (∃ A : GraphAssignment (augGraph G V₁) .v₀, A.σ .v₀ ≠ none) ∧
      (∃ M : G.Subgraph, M.IsMatching ∧ ∀ v ∈ V₁, v ∈ M.verts) ∧
      Player1HasWinningStrategy (augGraph G V₁) .v₀ := by
  let G : SimpleGraph (Fin 2 ⊕ Fin 2) := SimpleGraph.fromRel fun x y ↦
    match x, y with
    | .inl 0, .inr 0 => True
    | .inl 0, .inr 1 => True
    | .inl 1, .inr 1 => True
    | _, _ => False
  let V₁ : Set (Fin 2 ⊕ Fin 2) := Set.range Sum.inl
  let V₂ : Set (Fin 2 ⊕ Fin 2) := Set.range Sum.inr
  have hG : G.IsBipartiteWith V₁ V₂ := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ ⟨b, h⟩; cases h
    · intro x y hxy
      rcases x with a | a <;> rcases y with b | b <;>
        simp [G, SimpleGraph.fromRel] at hxy
      · left; exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      · right; exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
  have hV₁c : 2 ≤ V₁.ncard := by
    rw [Set.ncard_range_of_injective Sum.inl_injective]; simp
  have hV₂c : 2 ≤ V₂.ncard := by
    rw [Set.ncard_range_of_injective Sum.inr_injective]; simp
  have hall : ∀ S ⊆ V₁, S.ncard ≤ (graphNeighborSet G S).ncard := by
    intro S hS
    let φ : S → graphNeighborSet G S := fun ⟨x, hx⟩ ↦
      match hx' : x with
      | .inl a => ⟨.inr a, mem_graphNeighborSet.mpr ⟨fun hmem ↦ by
            obtain ⟨b, hb⟩ := hS hmem
            exact Sum.inl_ne_inr hb,
          ⟨Sum.inl a, hx' ▸ hx, by fin_cases a <;> simp [G, SimpleGraph.fromRel]⟩⟩⟩
      | .inr b => False.elim (by obtain ⟨a, ha⟩ := hS hx; exact Sum.inl_ne_inr ha)
    have hφ_inj : Function.Injective φ := by
      rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
      rcases x₁ with a₁ | b₁ <;> rcases x₂ with a₂ | b₂
      · simp only [φ, Subtype.mk.injEq, Sum.inr.injEq] at heq
        exact Subtype.ext (congrArg Sum.inl heq)
      · exact False.elim (by obtain ⟨a, ha⟩ := hS hx₂; cases ha)
      · exact False.elim (by obtain ⟨a, ha⟩ := hS hx₁; cases ha)
      · exact False.elim (by obtain ⟨a, ha⟩ := hS hx₁; cases ha)
    rw [Set.ncard_def, Set.ncard_def]
    exact Nat.card_le_card_of_injective φ hφ_inj
  have hmatch : ∃ M : G.Subgraph, M.IsMatching ∧ ∀ v ∈ V₁, v ∈ M.verts := thm1 hG hall
  classical
  obtain ⟨A, hA⟩ : ∃ A : GraphAssignment (augGraph G V₁) .v₀, A.σ .v₀ ≠ none := by
    obtain ⟨⟨A, _, _⟩, _⟩ := thm2 hG (Fintype.equivFin (AugVertex (Fin 2 ⊕ Fin 2))).symm
    by_cases hσ : A.σ .v₀ = none
    · exfalso
      obtain ⟨S, hS_sub, hS_lt⟩ := prop2_obstruction hG A hσ
      exact absurd (hall S hS_sub) (not_le_of_gt hS_lt)
    · exact ⟨A, hσ⟩
  exact ⟨Fin 2 ⊕ Fin 2, inferInstance, inferInstance, G, inferInstance, V₁, V₂,
    hG, hV₁c, hV₂c, ⟨A, hA⟩, hmatch, prop1_player1 A hA⟩

/-- Non-degenerate 3-edge-containing balanced hypergraphs witnessing joint satisfiability of
Section 3 (`IsBalanced`, `HyperAssignment`, `thm3`, `prop5`, `prop6`, `thm4`) in both outcomes:
(1) `cexGraph` (7 vertices, 4 hyperedges of sizes 2–3, `|U| = 4`, no matching covering `U`,
Player 1 wins); and (2) a 5-vertex, 2-hyperedge balanced hypergraph with disjoint hyperedges
`e₁ = {0, 1, 3}` (size 3) and `e₂ = {2, 4}` (size 2), `U = {0, 2}`, having a matching covering `U`
where Player 2 wins. -/
theorem section3_both_regimes_nonvacuity :
    (∃ (W : Type) (_ : Finite W) (H : SimpleGraph W) (V E U : Set W),
      H.IsBipartiteWith V E ∧ IsBalanced H ∧
      IsHyperIndep H V E U ∧ IsHyperTransversal H V E U ∧
      (∃ A : HyperAssignment H V E U, A.σ .v₀ = none) ∧
      HyperPlayer1HasWinningStrategy H V E U ∧
      ¬ (∃ M, IsHyperMatching H V E M ∧ Covers H M U)) ∧
    (∃ (W : Type) (_ : Finite W) (H : SimpleGraph W) (V E U : Set W),
      H.IsBipartiteWith V E ∧ IsBalanced H ∧
      IsHyperIndep H V E U ∧ IsHyperTransversal H V E U ∧
      (∃ A : HyperAssignment H V E U, A.σ .v₀ ≠ none) ∧
      HyperPlayer2HasWinningStrategy H V E U ∧
      (∃ M, IsHyperMatching H V E M ∧ Covers H M U)) := by
  constructor
  · have _ : Finite CexNode := cexNode_finite
    have hP1 : HyperPlayer1HasWinningStrategy cexGraph cexV cexE cexU :=
      prop5_player1 cexGraph_isBipartiteWith cexGraph_isBalanced
        (isHyperTransversal_iff.mp cexU_trans).1 cexAssign rfl
    have hno : ¬ ∃ M, IsHyperMatching cexGraph cexV cexE M ∧ Covers cexGraph M cexU := by
      intro hM
      have hP2 := (thm4 cexGraph_isBipartiteWith cexGraph_isBalanced
        cexU_indep cexU_trans).mp hM
      exact not_both_hyper_winning_strategies ⟨hP1, hP2⟩
    exact ⟨CexNode, cexNode_finite, cexGraph, cexV, cexE, cexU,
      cexGraph_isBipartiteWith, cexGraph_isBalanced, cexU_indep, cexU_trans,
      ⟨cexAssign, rfl⟩, hP1, hno⟩
  · -- 5 hypervertices `{0,1,2,3,4}` and 2 disjoint hyperedges `{5,6}`: `{0,1,3}` and `{2,4}`.
    let adj2 : Fin 7 → Fin 7 → Bool
      | ⟨0, _⟩, ⟨5, _⟩ | ⟨5, _⟩, ⟨0, _⟩ => true
      | ⟨1, _⟩, ⟨5, _⟩ | ⟨5, _⟩, ⟨1, _⟩ => true
      | ⟨3, _⟩, ⟨5, _⟩ | ⟨5, _⟩, ⟨3, _⟩ => true
      | ⟨2, _⟩, ⟨6, _⟩ | ⟨6, _⟩, ⟨2, _⟩ => true
      | ⟨4, _⟩, ⟨6, _⟩ | ⟨6, _⟩, ⟨4, _⟩ => true
      | _, _ => false
    let H₂ : SimpleGraph (Fin 7) :=
      { Adj := fun u v ↦ adj2 u v = true
        symm := ⟨fun u v ↦ by revert u v; decide⟩
        loopless := ⟨fun u ↦ by revert u; decide⟩ }
    let V₂ : Set (Fin 7) := {x | x.1 < 5}
    let E₂ : Set (Fin 7) := {5, 6}
    let U₂ : Set (Fin 7) := {0, 2}
    have hH₂ : H₂.IsBipartiteWith V₂ E₂ := by
      refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
      · intro x hxV hxE
        rcases hxE with rfl | rfl <;> exact absurd hxV (by decide)
      · intro x y hxy
        have hdec : ∀ a b : Fin 7, adj2 a b = true →
            (a.1 < 5 ∧ (b = 5 ∨ b = 6)) ∨ ((a = 5 ∨ a = 6) ∧ b.1 < 5) := by decide
        exact hdec x y hxy
    have hBal₂ : IsBalanced H₂ := by
      rw [isBalanced_iff]
      intro k hk hcyc
      obtain ⟨C, hC⟩ := hasStrongCycle_iff.mp hcyc
      obtain ⟨_, hinj, hadj⟩ := isStrongCycle_iff.mp hC
      have hexE : ∀ r : Fin 3, ∃ b : Fin 2, C ⟨2 * r.1 + b.1, by omega⟩ ∈ E₂ := by
        intro r
        have hadjr : H₂.Adj (C ⟨2 * r.1, by omega⟩) (C ⟨2 * r.1 + 1, by omega⟩) :=
          (hadj ⟨2 * r.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩).mpr
            (Or.inl (by dsimp only; exact Nat.mod_eq_of_lt (by omega)))
        rcases hH₂.mem_of_adj hadjr with ⟨_, hE⟩ | ⟨hE, _⟩
        · exact ⟨1, hE⟩
        · exact ⟨0, hE⟩
      let pick : Fin 3 → E₂ := fun r ↦
        ⟨C ⟨2 * r.1 + (hexE r).choose.1, by omega⟩, (hexE r).choose_spec⟩
      have hpick_inj : Function.Injective pick := by
        intro r₁ r₂ heq
        have hidx := congrArg Fin.val (hinj (congrArg Subtype.val heq))
        dsimp only at hidx
        have hb1 := (hexE r₁).choose.isLt
        have hb2 := (hexE r₂).choose.isLt
        exact Fin.ext (by omega)
      let projE : E₂ → Fin 2 := fun x ↦ if x.1 = 5 then 0 else 1
      have hproj_inj : Function.Injective projE := by
        rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> simp [projE] at heq ⊢
      have hcard := Fintype.card_le_of_injective (projE ∘ pick) (hproj_inj.comp hpick_inj)
      simp at hcard
    have hU₂_ind : IsHyperIndep H₂ V₂ E₂ U₂ := by
      refine isHyperIndep_iff.mpr ⟨by rintro x (rfl | rfl) <;> decide, splits_iff.mpr ?_⟩
      intro e he u hu v hv
      rcases hu with ⟨huN, huU⟩; rcases hv with ⟨hvN, hvU⟩
      rcases he with rfl | rfl <;> rcases huU with rfl | rfl <;> rcases hvU with rfl | rfl <;>
        first | rfl | exact absurd huN (by decide) | exact absurd hvN (by decide)
    have hU₂_tr : IsHyperTransversal H₂ V₂ E₂ U₂ := by
      refine isHyperTransversal_iff.mpr ⟨by rintro x (rfl | rfl) <;> decide, covers_iff.mpr ?_⟩
      rintro e (rfl | rfl)
      · exact ⟨0, rfl, Or.inl rfl⟩
      · exact ⟨2, rfl, Or.inr rfl⟩
    have hM₂ : ∃ M, IsHyperMatching H₂ V₂ E₂ M ∧ Covers H₂ M U₂ := by
      refine ⟨E₂, isHyperMatching_iff.mpr ⟨Set.Subset.rfl, splits_iff.mpr ?_⟩, covers_iff.mpr ?_⟩
      · intro v _ e₁ he₁ e₂ he₂
        rcases he₁ with ⟨h1N, h1E⟩; rcases he₂ with ⟨h2N, h2E⟩
        rcases h1E with rfl | rfl <;> rcases h2E with rfl | rfl
        · rfl
        · exfalso; revert v h1N h2N; decide
        · exfalso; revert v h1N h2N; decide
        · rfl
      · rintro u (rfl | rfl)
        · exact ⟨5, rfl, Or.inl rfl⟩
        · exact ⟨6, rfl, Or.inr rfl⟩
    obtain ⟨A₂, hσ₂⟩ := prop6_matching hH₂ hU₂_ind hU₂_tr hM₂
    have hP2 := (thm4 hH₂ hBal₂ hU₂_ind hU₂_tr).mp hM₂
    exact ⟨Fin 7, inferInstance, H₂, V₂, E₂, U₂, hH₂, hBal₂, hU₂_ind, hU₂_tr,
      ⟨A₂, hσ₂⟩, hP2, hM₂⟩

end NonVacuityWitnesses

end Papers.arxiv_2211_00711
