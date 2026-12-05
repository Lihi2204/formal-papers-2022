module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Delcourt, Reaz Huq, Pawel Pralat,
   "Almost All 9-Regular Graphs Have a Modulo-5 Orientation", arXiv:2210.12103,
   https://arxiv.org/abs/2210.12103, DOI: https://doi.org/10.37236/12513. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12103.CycleParameters
public import Papers.arxiv_2210_12103.CycleUntwistedMoments
public import Papers.arxiv_2210_12103.FirstMoment

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Tilted Cycle Counting Bounds and Cyclic Sink Orientations

This module establishes the pairing-counting lemmas used in the tilted joint cycle factorial
moment computation (Delcourt–Huq–Prałat, `arXiv:2210.12103`, Section 2, Equations `(674)`–`(719)`):

1. **Overlapping cycle tuple upper bound (`sum_validOrientationCount_extending_le`)**:
   uniform upper bound $(9m - e)! \, 72^v \, 36^{2m - v}$ on the sum of `validOrientationCount`
   over pairings extending a consistent cycle tuple $D$ with $v$ vertices and $e$ edges.
2. **Cyclic edge orientations with prescribed sink count (`card_cycleEdgeOrient_with_sinks`)**:
   exact count $\binom{k}{2i}$ of orientations of a $k$-cycle having $i$ sinks.
3. **Disjoint cycle tuple exact fiber count (`card_pairing_extending_flipping_disjoint_eq`)**:
   exact count $(9m - V)!$ (or $0$) of pairings extending a vertex-disjoint cycle tuple $C$
   and flipping a prescribed half-edge direction assignment.

## Main declarations

* `Papers.arxiv_2210_12103.sum_validOrientationCount_extending_le`.
* `Papers.arxiv_2210_12103.isCycleSink`,
  `Papers.arxiv_2210_12103.card_cycleEdgeOrient_with_sinks`.
* `Papers.arxiv_2210_12103.card_pairing_extending_flipping_disjoint_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Section 2,
Equations `(674)`–`(719)`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2210_12103

private lemma card_localValidDir_eq :
    Fintype.card {d : Fin 9 → Bool //
      #{j : Fin 9 | d j = true} = 2 ∨ #{j : Fin 9 | d j = true} = 7} = 72 := by
  decide

private lemma card_pairing_extending_flipping_le {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hC : IsConsistentCycleTuple C)
    (he : #(tupleEdgePairs C) ≤ 9 * m) (dir : NineHalfEdge (2 * m) → Bool)
    [DecidablePred fun σ ↦ IsDistinctCycleTuple σ C ∧ ∀ x, dir (σ x) = !dir x] :
    #((SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter fun σ ↦
        IsDistinctCycleTuple σ C ∧ ∀ x, dir (σ x) = !dir x) ≤
      (9 * m - #(tupleEdgePairs C))! := by
  classical
  rcases hC with ⟨σ₀, hσ₀P, hσ₀C⟩
  have hσ₀ := SimpleGraph.mem_pairingFinset.mp hσ₀P
  let H := tupleHalfEdges C
  have hH_card : #H = 2 * #(tupleEdgePairs C) :=
    card_tupleHalfEdges_eq_two_mul ⟨σ₀, hσ₀P, hσ₀C⟩
  have hH_inv : ∀ x ∈ H, σ₀ x ∈ H := by
    intro x hx
    dsimp only [H] at hx ⊢
    rw [mem_tupleHalfEdges_iff] at hx ⊢
    rcases hx with ⟨s, t, hx⟩
    rcases hx with rfl | rfl
    · let t' := t - 1
      have ht' : t' + 1 = t := sub_add_cancel t 1
      have hp := congrArg σ₀ ((hσ₀C.1 s).2.2 t')
      rw [hσ₀.1, ht'] at hp
      exact ⟨s, t', Or.inr hp.symm⟩
    · rw [(hσ₀C.1 s).2.2 t]
      exact ⟨s, t + 1, Or.inl rfl⟩
  let r := 9 * m - #(tupleEdgePairs C)
  have hcompl_card : Fintype.card {x : NineHalfEdge (2 * m) // x ∉ H} = 2 * r := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hH_card]
    have htot : Fintype.card (NineHalfEdge (2 * m)) = 18 * m := by
      rw [card_nineHalfEdge]
      ring
    omega
  let TSet := {x : NineHalfEdge (2 * m) // x ∉ H ∧ dir x = true}
  let FSet := {x : NineHalfEdge (2 * m) // x ∉ H ∧ dir x = false}
  let Fib := {σ : NinePairing (2 * m) //
    σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)) ∧
      IsDistinctCycleTuple σ C ∧ ∀ x, dir (σ x) = !dir x}
  by_cases hTF : Fintype.card TSet = r ∧ Fintype.card FSet = r
  · have hbij_TF : (TSet ≃ FSet) ≃ Equiv.Perm (Fin r) :=
      Equiv.equivCongr (Fintype.equivFinOfCardEq hTF.1) (Fintype.equivFinOfCardEq hTF.2)
    have hcard_eq : Fintype.card (TSet ≃ FSet) = r ! := by
      rw [Fintype.card_congr hbij_TF, Fintype.card_perm, Fintype.card_fin]
    have hag : ∀ (σ : NinePairing (2 * m)),
        σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)) →
        IsDistinctCycleTuple σ C → ∀ x ∈ H, σ x = σ₀ x := by
      intro σ hσP hσC x hx
      have hσ := SimpleGraph.mem_pairingFinset.mp hσP
      dsimp only [H] at hx
      rw [mem_tupleHalfEdges_iff] at hx
      rcases hx with ⟨s, t, hx⟩
      rcases hx with rfl | rfl
      · let t' := t - 1
        have ht' : t' + 1 = t := sub_add_cancel t 1
        have hp := congrArg σ ((hσC.1 s).2.2 t')
        have hp0 := congrArg σ₀ ((hσ₀C.1 s).2.2 t')
        rw [hσ.1, ht'] at hp
        rw [hσ₀.1, ht'] at hp0
        exact hp.symm.trans hp0
      · exact ((hσC.1 s).2.2 t).trans ((hσ₀C.1 s).2.2 t).symm
    let enc (u : Fib) : TSet ≃ FSet :=
      have hσ := SimpleGraph.mem_pairingFinset.mp u.2.1
      have hnotH : ∀ x ∉ H, u.1 x ∉ H := by
        intro x hx hmem
        have h1 := hag u.1 u.2.1 u.2.2.1 (u.1 x) hmem
        rw [hσ.1] at h1
        have hmem0 := hH_inv (u.1 x) hmem
        rw [← h1] at hmem0
        exact hx hmem0
      { toFun := fun x ↦ ⟨u.1 x.1, hnotH x.1 x.2.1, by simp [u.2.2.2, x.2.2]⟩
        invFun := fun y ↦ ⟨u.1 y.1, hnotH y.1 y.2.1, by simp [u.2.2.2, y.2.2]⟩
        left_inv := fun x ↦ Subtype.ext (hσ.1 x.1)
        right_inv := fun y ↦ Subtype.ext (hσ.1 y.1) }
    have henc_inj : Function.Injective enc := by
      intro u₁ u₂ heq
      have hσ₁ := SimpleGraph.mem_pairingFinset.mp u₁.2.1
      have hσ₂ := SimpleGraph.mem_pairingFinset.mp u₂.2.1
      refine Subtype.ext <| Equiv.ext fun x ↦ ?_
      by_cases hxH : x ∈ H
      · exact (hag u₁.1 u₁.2.1 u₁.2.2.1 x hxH).trans (hag u₂.1 u₂.2.1 u₂.2.2.1 x hxH).symm
      · cases hdir : dir x
        · have hy : (⟨x, hxH, hdir⟩ : FSet) = ⟨x, hxH, hdir⟩ := rfl
          have hsym := congrArg (fun e : TSet ≃ FSet ↦ (e.symm ⟨x, hxH, hdir⟩).1) heq
          exact hsym
        · have hto := congrArg (fun e : TSet ≃ FSet ↦ (e ⟨x, hxH, hdir⟩).1) heq
          exact hto
    rw [← Fintype.card_coe,
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter)]
    exact (Fintype.card_le_of_injective enc henc_inj).trans_eq hcard_eq
  · have hemp : IsEmpty Fib := by
      refine ⟨fun u ↦ hTF ?_⟩
      have hσ := SimpleGraph.mem_pairingFinset.mp u.2.1
      have hnotH : ∀ x ∉ H, u.1 x ∉ H := by
        intro x hx hmem
        dsimp only [H] at hmem
        rw [mem_tupleHalfEdges_iff] at hmem
        rcases hmem with ⟨s, t, hmem⟩
        have hag_y : u.1 (u.1 x) = σ₀ (u.1 x) := by
          rcases hmem with hy | hy
          · let t' := t - 1
            have ht' : t' + 1 = t := sub_add_cancel t 1
            have hp := congrArg u.1 ((u.2.2.1.1 s).2.2 t')
            have hp0 := congrArg σ₀ ((hσ₀C.1 s).2.2 t')
            rw [hσ.1, ht'] at hp
            rw [hσ₀.1, ht'] at hp0
            rw [hy]
            exact hp.symm.trans hp0
          · rw [hy, (u.2.2.1.1 s).2.2 t, (hσ₀C.1 s).2.2 t]
        rw [hσ.1] at hag_y
        have hmem0 := hH_inv (u.1 x) (by
          dsimp only [H]
          rw [mem_tupleHalfEdges_iff]
          exact ⟨s, t, hmem⟩)
        rw [← hag_y] at hmem0
        exact hx hmem0
      have heq_TF : Fintype.card TSet = Fintype.card FSet := by
        refine Fintype.card_congr
          { toFun := fun x ↦ ⟨u.1 x.1, hnotH x.1 x.2.1, by simp [u.2.2.2, x.2.2]⟩
            invFun := fun y ↦ ⟨u.1 y.1, hnotH y.1 y.2.1, by simp [u.2.2.2, y.2.2]⟩
            left_inv := fun x ↦ Subtype.ext (hσ.1 x.1)
            right_inv := fun y ↦ Subtype.ext (hσ.1 y.1) }
      have hsum_TF : Fintype.card TSet + Fintype.card FSet = 2 * r := by
        rw [← hcompl_card]
        have hbij_sum :
            Fintype.card (TSet ⊕ FSet) = Fintype.card {x : NineHalfEdge (2 * m) // x ∉ H} := by
          refine Fintype.card_congr
            { toFun := fun z ↦ match z with
                | Sum.inl x => ⟨x.1, x.2.1⟩
                | Sum.inr y => ⟨y.1, y.2.1⟩
              invFun := fun x ↦ if hd : dir x.1 = true then Sum.inl ⟨x.1, x.2, hd⟩
                else Sum.inr ⟨x.1, x.2, Bool.eq_false_iff.mpr hd⟩
              left_inv := fun z ↦ by
                rcases z with x | y
                · simp [x.2.2]
                · simp [y.2.2]
              right_inv := fun x ↦ by
                dsimp only
                split_ifs <;> rfl }
        rw [← hbij_sum, Fintype.card_sum]
      omega
    rw [← Fintype.card_coe,
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter),
      Fintype.card_eq_zero]
    exact Nat.zero_le _

/-- Upper bound on the sum of `validOrientationCount (2 * m) σ` over all pairings `σ` extending
a given consistent cycle tuple `C` (Section 2, lines 678–682 of `arXiv:2210.12103`). -/
theorem sum_validOrientationCount_extending_le {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hC : IsConsistentCycleTuple C)
    (he : #(tupleEdgePairs C) ≤ 9 * m)
    [DecidablePred fun σ ↦ IsDistinctCycleTuple σ C] :
    ∑ σ ∈ (SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter
      (fun σ ↦ IsDistinctCycleTuple σ C),
      validOrientationCount (2 * m) σ ≤
    72 ^ (2 * m) * (9 * m - #(tupleEdgePairs C))! := by
  classical
  let P := SimpleGraph.pairingFinset (NineHalfEdge (2 * m))
  let DirSet := (Finset.univ : Finset (NineHalfEdge (2 * m) → Bool)).filter fun dir ↦
    ∀ v : Fin (2 * m),
      #{j : Fin 9 | dir ⟨v, j⟩ = true} = 2 ∨ #{j : Fin 9 | dir ⟨v, j⟩ = true} = 7
  have hcard_Dir : #DirSet = 72 ^ (2 * m) := by
    have hbij :
        Fintype.card DirSet =
        Fintype.card (Fin (2 * m) → {d : Fin 9 → Bool //
          #{j : Fin 9 | d j = true} = 2 ∨ #{j : Fin 9 | d j = true} = 7}) := by
      refine Fintype.card_congr
        { toFun := fun dir ↦ fun v ↦
            ⟨fun j ↦ dir.1 ⟨v, j⟩, (Finset.mem_filter.mp dir.2).2 v⟩
          invFun := fun f ↦
            ⟨fun x ↦ (f x.1).1 x.2,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ↦ (f v).2⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
    rw [← Fintype.card_coe, hbij, Fintype.card_pi]
    simp_rw [card_localValidDir_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ∀ σ ∈ P.filter (fun σ ↦ IsDistinctCycleTuple σ C),
      validOrientationCount (2 * m) σ =
      #(DirSet.filter fun dir ↦ ∀ x, dir (σ x) = !dir x) := by
    intro σ _
    rw [validOrientationCount_def]
    congr 1
    ext dir
    simp only [mem_validOrientationSet, isValidPairingOrientation_iff_inDegree_two_or_seven,
      DirSet, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.pairingInDegree_def]
    tauto
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ dir ∈ DirSet,
        ∑ σ ∈ P.filter (fun σ ↦ IsDistinctCycleTuple σ C),
          (if ∀ x, dir (σ x) = !dir x then 1 else 0)
      = ∑ dir ∈ DirSet,
          #(P.filter fun σ ↦ IsDistinctCycleTuple σ C ∧ ∀ x, dir (σ x) = !dir x) := by
        refine Finset.sum_congr rfl fun dir _ ↦ ?_
        rw [Finset.card_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        split_ifs <;> simp_all
    _ ≤ ∑ _ ∈ DirSet, (9 * m - #(tupleEdgePairs C))! :=
        Finset.sum_le_sum fun dir _ ↦ card_pairing_extending_flipping_le hC he dir
    _ = 72 ^ (2 * m) * (9 * m - #(tupleEdgePairs C))! := by
        rw [Finset.sum_const, hcard_Dir, smul_eq_mul]

/-! ### 2. Cycle Edge Orientations with Given Sink Count ($a_i = 2\binom{k}{2i}$) -/

/-- Vertex `t : Fin k` is a cycle-sink of an edge orientation `b : Fin k → Bool` when edge
`t - 1 → t` is oriented forward (`b (t - 1) = true`) and edge `t → t + 1` is oriented backward
(`b t = false`). -/
def isCycleSink {k : ℕ} [NeZero k] (b : Fin k → Bool) (t : Fin k) : Prop :=
  b (t - 1) = true ∧ b t = false

instance {k : ℕ} [NeZero k] (b : Fin k → Bool) (t : Fin k) : Decidable (isCycleSink b t) :=
  instDecidableAnd

/-- Number of cycle edge orientations `b : Fin k → Bool` with exactly `i` cycle-sinks equals
`cycleOrientSinkCount k i = 2 * k.choose (2 * i)`. -/
theorem card_cycleEdgeOrient_with_sinks {k i : ℕ} [NeZero k] :
    #((Finset.univ : Finset (Fin k → Bool)).filter fun b ↦
      #{t : Fin k | isCycleSink b t} = i) =
    cycleOrientSinkCount k i := by
  classical
  have hk_pos : 0 < k := NeZero.pos k
  let chg (b : Fin k → Bool) : Finset (Fin k) :=
    Finset.univ.filter fun t : Fin k ↦ b (t - 1) ≠ b t
  let recB (p : Bool × {S : Finset (Fin k) // #S = 2 * i}) (t : Fin k) : Bool :=
    xor p.1 (decide (Odd #{u ∈ p.2.1 | 1 ≤ u.val ∧ u.val ≤ t.val}))
  have hrec_zero : ∀ p : Bool × {S : Finset (Fin k) // #S = 2 * i}, recB p 0 = p.1 := by
    intro p
    dsimp only [recB]
    have hemp : (p.2.1.filter fun u : Fin k ↦ 1 ≤ u.val ∧ u.val ≤ (0 : Fin k).val) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h1
      simp only [Fin.val_zero]
      omega
    rw [hemp, Finset.card_empty]
    cases p.1 <;> decide
  have hrec_step : ∀ (p : Bool × {S : Finset (Fin k) // #S = 2 * i}) (t : Fin k),
      (recB p (t - 1) ≠ recB p t) ↔ t ∈ p.2.1 := by
    intro p t
    by_cases ht0 : t = 0
    · subst ht0
      rw [hrec_zero]
      dsimp only [recB]
      have hsub_eq : (p.2.1.filter fun u : Fin k ↦
          1 ≤ u.val ∧ u.val ≤ ((0 : Fin k) - 1).val) = p.2.1.erase 0 := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
        constructor
        · rintro ⟨huS, h1, _⟩
          exact ⟨fun h0 ↦ by simp [h0] at h1, huS⟩
        · rintro ⟨hne, huS⟩
          have hu_pos : 1 ≤ u.val := Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ hne (Fin.ext h0))
          have hlast : ((0 : Fin k) - 1).val = k - 1 := by
            rcases k with _ | _ | d
            · omega
            · simp
            · rw [Fin.val_sub]; simp
          exact ⟨huS, hu_pos, by have := u.2; omega⟩
      rw [hsub_eq]
      by_cases h0S : (0 : Fin k) ∈ p.2.1
      · have hodd_er : Odd #(p.2.1.erase 0) := by
          rw [Finset.card_erase_of_mem h0S, p.2.2]
          have hpos : 0 < #p.2.1 := Finset.card_pos.mpr ⟨0, h0S⟩
          have hcard := p.2.2
          exact ⟨i - 1, by omega⟩
        simp only [h0S, iff_true, decide_eq_true_eq.mpr hodd_er]
        cases p.1 <;> decide
      · have hnot_odd : ¬ Odd #(p.2.1.erase 0) := by
          rw [Finset.erase_eq_of_notMem h0S]
          have hcard := p.2.2
          rintro ⟨m, hm⟩
          omega
        simp only [h0S, iff_false, decide_eq_false_iff_not.mpr hnot_odd]
        cases p.1 <;> decide
    · have ht_pos : 1 ≤ t.val := Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ ht0 (Fin.ext h0))
      have htm1_val : (t - 1).val = t.val - 1 := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with hk1 | hk_gt
        · subst hk1; exact absurd (Subsingleton.elim t 0) ht0
        · rw [Fin.val_sub]
          simp only [Fin.val_one', Nat.mod_eq_of_lt hk_gt]
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      let A := p.2.1.filter fun u : Fin k ↦ 1 ≤ u.val ∧ u.val ≤ (t - 1).val
      let B := p.2.1.filter fun u : Fin k ↦ 1 ≤ u.val ∧ u.val ≤ t.val
      dsimp only [recB]
      change (xor p.1 (decide (Odd #A)) ≠ xor p.1 (decide (Odd #B))) ↔ t ∈ p.2.1
      by_cases htS : t ∈ p.2.1
      · have hB_eq : B = insert t A := by
          ext u
          simp only [B, A, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨huS, h1, hle⟩
            by_cases hut : u = t
            · exact Or.inl hut
            · right
              have hne_v : u.val ≠ t.val := fun hv ↦ hut (Fin.ext hv)
              exact ⟨huS, h1, by omega⟩
          · rintro (rfl | ⟨huS, h1, hle⟩)
            · exact ⟨htS, ht_pos, le_rfl⟩
            · exact ⟨huS, h1, by omega⟩
        have ht_notA : t ∉ A := by
          simp only [A, Finset.mem_filter, htm1_val]
          omega
        rw [hB_eq, Finset.card_insert_of_notMem ht_notA]
        simp only [htS, iff_true]
        rcases p.1 <;> by_cases hodd : Odd #A <;> simp [hodd, Nat.odd_add_one]
      · have hB_eq : B = A := by
          ext u
          simp only [B, A, Finset.mem_filter, htm1_val]
          constructor
          · rintro ⟨huS, h1, hle⟩
            have hne_u : u ≠ t := fun h ↦ htS (h ▸ huS)
            have hne_v : u.val ≠ t.val := fun hv ↦ hne_u (Fin.ext hv)
            exact ⟨huS, h1, by omega⟩
          · rintro ⟨huS, h1, hle⟩
            exact ⟨huS, h1, by omega⟩
        rw [hB_eq]
        simp [htS]
  have hrec_sinks : ∀ p : Bool × {S : Finset (Fin k) // #S = 2 * i},
      #{t : Fin k | isCycleSink (recB p) t} = i := by
    intro p
    rcases eq_or_ne i 0 with rfl | hi_pos
    · have hS_emp : p.2.1 = ∅ := Finset.card_eq_zero.mp (by simpa using p.2.2)
      have hemp : (Finset.univ.filter fun t : Fin k ↦ isCycleSink (recB p) t) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hs
        have hchg : recB p (t - 1) ≠ recB p t := by rw [hs.1, hs.2]; decide
        have hm := (hrec_step p t).mp hchg
        rw [hS_emp] at hm
        exact Finset.notMem_empty t hm
      rw [hemp, Finset.card_empty]
    · -- Order the `2 * i` change points `u_0 < u_1 < ... < u_{2*i - 1}`
      have h2i_pos : 0 < 2 * i := by omega
      let eS : Fin (2 * i) ≃o p.2.1 := p.2.1.orderIsoOfFin p.2.2
      have hcard_eS : ∀ m : Fin (2 * i),
          #{u ∈ p.2.1 | 1 ≤ u.val ∧ u.val ≤ (eS m).1.val} =
            if (0 : Fin k) ∈ p.2.1 then m.val else m.val + 1 := by
        intro m
        let F := p.2.1.filter fun u : Fin k ↦ 1 ≤ u.val ∧ u.val ≤ (eS m).1.val
        by_cases h0S : (0 : Fin k) ∈ p.2.1
        · simp only [h0S, ↓reduceIte]
          have heS0 : (eS ⟨0, h2i_pos⟩).1 = 0 := by
            have hle : eS ⟨0, h2i_pos⟩ ≤ eS (eS.symm ⟨(0 : Fin k), h0S⟩) :=
              eS.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
            rw [eS.apply_symm_apply] at hle
            exact Fin.ext (Nat.le_zero.mp hle)
          have hbij_m : Fintype.card F = Fintype.card (Fin m.val) := by
            refine Fintype.card_congr
              { toFun := fun x ↦
                  let r := eS.symm ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
                  ⟨r.val - 1, by
                    have hr_eq : (eS r).1 = x.1 :=
                      congrArg Subtype.val (eS.apply_symm_apply _)
                    have hr_ne0 : r.val ≠ 0 := by
                      intro hr0
                      have he0 : eS r = eS ⟨0, h2i_pos⟩ := congrArg eS (Fin.ext hr0)
                      have hx0_fin : x.1 = 0 := by
                        rw [← hr_eq, congrArg Subtype.val he0, heS0]
                      have hx0 : x.1.val = 0 := congrArg Fin.val hx0_fin
                      have := (Finset.mem_filter.mp x.2).2.1
                      omega
                    have hle : r ≤ m := eS.le_iff_le.mp <| by
                      change (eS r).1 ≤ (eS m).1
                      rw [hr_eq]
                      exact (Finset.mem_filter.mp x.2).2.2
                    have hle_v : r.val ≤ m.val := hle
                    omega⟩
                invFun := fun r ↦
                  let u := eS ⟨r.val + 1, by omega⟩
                  ⟨u.1, Finset.mem_filter.mpr ⟨u.2, by
                    have hgt : (eS ⟨0, h2i_pos⟩).1 < u.1 :=
                      eS.strictMono (Fin.mk_lt_mk.mpr (by omega))
                    rw [heS0] at hgt
                    have hle : u.1 ≤ (eS m).1 :=
                      eS.monotone (Fin.mk_le_mk.mpr (by omega))
                    exact ⟨by have : (0 : Fin k).val < u.1.val := hgt; omega, hle⟩⟩⟩
                left_inv := fun x ↦ by
                  ext
                  dsimp only
                  set r := eS.symm ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
                  have hr_eq : (eS r).1 = x.1 :=
                    congrArg Subtype.val (eS.apply_symm_apply _)
                  have hr_ne0 : r.val ≠ 0 := by
                    intro hr0
                    have he0 : eS r = eS ⟨0, h2i_pos⟩ := congrArg eS (Fin.ext hr0)
                    have hx0_fin : x.1 = 0 := by
                      rw [← hr_eq, congrArg Subtype.val he0, heS0]
                    have hx0 : x.1.val = 0 := congrArg Fin.val hx0_fin
                    have := (Finset.mem_filter.mp x.2).2.1
                    omega
                  have hsub : r.val - 1 + 1 = r.val := by omega
                  have hfin : (⟨r.val - 1 + 1, by omega⟩ : Fin (2 * i)) = r := Fin.ext hsub
                  rw [hfin, hr_eq]
                right_inv := fun r ↦ by
                  ext
                  dsimp only
                  rw [eS.symm_apply_apply]
                  dsimp only
                  omega }
          rw [← Fintype.card_coe, hbij_m, Fintype.card_fin]
        · simp only [h0S, ↓reduceIte]
          have hbij_m : Fintype.card F = Fintype.card (Fin (m.val + 1)) := by
            refine Fintype.card_congr
              { toFun := fun x ↦
                  let r := eS.symm ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
                  ⟨r.val, by
                    have hr_eq : (eS r).1 = x.1 :=
                      congrArg Subtype.val (eS.apply_symm_apply _)
                    have hle : r ≤ m := eS.le_iff_le.mp <| by
                      change (eS r).1 ≤ (eS m).1
                      rw [hr_eq]
                      exact (Finset.mem_filter.mp x.2).2.2
                    have hle_v : r.val ≤ m.val := hle
                    omega⟩
                invFun := fun r ↦
                  let u := eS ⟨r.val, by omega⟩
                  ⟨u.1, Finset.mem_filter.mpr ⟨u.2, by
                    have hne0 : u.1 ≠ 0 := fun h0 ↦ h0S (h0 ▸ u.2)
                    have hle : u.1 ≤ (eS m).1 :=
                      eS.monotone (Fin.mk_le_mk.mpr (by omega))
                    exact ⟨Nat.one_le_iff_ne_zero.mpr (fun hv ↦ hne0 (Fin.ext hv)), hle⟩⟩⟩
                left_inv := fun x ↦ by
                  ext
                  dsimp only
                  simp only [Fin.eta]
                  exact congrArg (fun z : p.2.1 ↦ z.1.val) (eS.apply_symm_apply _)
                right_inv := fun r ↦ by
                  ext
                  dsimp only
                  rw [eS.symm_apply_apply] }
          rw [← Fintype.card_coe, hbij_m, Fintype.card_fin]
      -- Each sink belongs to `p.2.1`, hence equals `eS m` for a unique `m : Fin (2 * i)`
      have hsink_iff_m : ∀ m : Fin (2 * i),
          isCycleSink (recB p) (eS m).1 ↔
            xor p.1 (decide (Odd (if (0 : Fin k) ∈ p.2.1 then m.val else m.val + 1))) = false := by
        intro m
        have hchg : recB p ((eS m).1 - 1) ≠ recB p (eS m).1 :=
          (hrec_step p (eS m).1).mpr (eS m).2
        have hval : recB p (eS m).1 =
            xor p.1 (decide (Odd (if (0 : Fin k) ∈ p.2.1 then m.val else m.val + 1))) := by
          dsimp only [recB]
          rw [hcard_eS m]
        dsimp only [isCycleSink]
        rw [hval] at hchg ⊢
        generalize recB p ((eS m).1 - 1) = b1 at hchg ⊢
        generalize xor p.1 (decide (Odd (if (0 : Fin k) ∈ p.2.1 then m.val else m.val + 1))) =
          b2 at hchg ⊢
        cases b1 <;> cases b2 <;> simp_all
      have hbij_sinks :
          Fintype.card {t : Fin k // isCycleSink (recB p) t} =
          Fintype.card {m : Fin (2 * i) //
            xor p.1 (decide (Odd (if (0 : Fin k) ∈ p.2.1 then m.val else m.val + 1))) = false} := by
        refine Fintype.card_congr
          { toFun := fun t ↦
              have htS : t.1 ∈ p.2.1 :=
                (hrec_step p t.1).mp (by rw [t.2.1, t.2.2]; decide)
              ⟨eS.symm ⟨t.1, htS⟩, by
                rw [← hsink_iff_m]
                have heq : (eS (eS.symm ⟨t.1, htS⟩)).1 = t.1 :=
                  congrArg Subtype.val (eS.apply_symm_apply ⟨t.1, htS⟩)
                rw [heq]
                exact t.2⟩
            invFun := fun m ↦ ⟨(eS m.1).1, (hsink_iff_m m.1).mpr m.2⟩
            left_inv := fun t ↦ Subtype.ext <| by
              dsimp only
              exact congrArg Subtype.val (eS.apply_symm_apply _)
            right_inv := fun m ↦ Subtype.ext <| by
              dsimp only
              exact eS.symm_apply_apply m.1 }
      rw [← Fintype.card_subtype, hbij_sinks]
      -- Exactly half of `m : Fin (2 * i)` satisfy the parity condition
      have hhalf :
          Fintype.card {m : Fin (2 * i) //
            xor p.1 (decide (Odd (if (0 : Fin k) ∈ p.2.1 then m.val else m.val + 1))) = false} =
          Fintype.card (Fin i) := by
        refine Fintype.card_congr
          { toFun := fun m ↦ ⟨m.1.val / 2, by omega⟩
            invFun := fun r ↦
              ⟨⟨2 * r.val + if xor p.1 (decide ((0 : Fin k) ∉ p.2.1)) then 1 else 0, by
                split_ifs <;> omega⟩, by
                by_cases h0S : (0 : Fin k) ∈ p.2.1 <;> by_cases hp1 : p.1 = true <;>
                  simp [h0S, hp1, Nat.odd_iff]; omega⟩
            left_inv := fun m ↦ Subtype.ext <| Fin.ext <| by
              have hm := m.2
              by_cases h0S : (0 : Fin k) ∈ p.2.1 <;> by_cases hp1 : p.1 = true <;>
                simp [h0S, hp1, Nat.odd_iff] at hm ⊢ <;> omega
            right_inv := fun r ↦ Fin.ext <| by
              dsimp only
              split_ifs <;> omega }
      rw [hhalf, Fintype.card_fin]
  -- Bijection between `Bool × {S : Finset (Fin k) // #S = 2 * i}` and orientations with `i` sinks
  have hchg_card : ∀ b : {b : Fin k → Bool // #{t : Fin k | isCycleSink b t} = i},
      #(chg b.1) = 2 * i := by
    intro b
    let Sinks := Finset.univ.filter fun t : Fin k ↦ b.1 (t - 1) = true ∧ b.1 t = false
    let Sources := Finset.univ.filter fun t : Fin k ↦ b.1 (t - 1) = false ∧ b.1 t = true
    have hdisj : Disjoint Sinks Sources := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      rw [Finset.mem_filter] at h1 h2
      rw [h1.2.1] at h2
      exact absurd h2.2.1 (by decide)
    have hunion : chg b.1 = Sinks ∪ Sources := by
      ext t
      simp only [chg, Sinks, Sources, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]
      cases b.1 (t - 1) <;> cases b.1 t <;> decide
    have heq_SS : #Sinks = #Sources := by
      -- Telescoping parity around `Fin k`: sum of `+1` at sinks and `-1` at sources is `0`
      have hstep_z : ∀ t : Fin k,
          ((if b.1 t then (1 : ℤ) else 0) - (if b.1 (t - 1) then 1 else 0)) =
          (if b.1 (t - 1) = false ∧ b.1 t = true then 1 else 0) -
            (if b.1 (t - 1) = true ∧ b.1 t = false then 1 else 0) := by
        intro t
        cases b.1 (t - 1) <;> cases b.1 t <;> decide
      have hsum0 : ∑ t : Fin k,
          ((if b.1 t then (1 : ℤ) else 0) - (if b.1 (t - 1) then 1 else 0)) = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        exact (Fintype.sum_bijective (fun t : Fin k ↦ t - 1)
          (Equiv.subRight (1 : Fin k)).bijective _ _ fun _ ↦ rfl).symm
      simp_rw [hstep_z, Finset.sum_sub_distrib, sub_eq_zero] at hsum0
      have hcast_eq : (#Sources : ℤ) = (#Sinks : ℤ) := by
        dsimp only [Sources, Sinks]
        rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum]
        simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hsum0
      exact Int.ofNat.inj hcast_eq.symm
    rw [hunion, Finset.card_union_of_disjoint hdisj, ← heq_SS, ← two_mul]
    congr 1
    exact b.2
  have hbij_all :
      Fintype.card {b : Fin k → Bool // #{t : Fin k | isCycleSink b t} = i} =
      Fintype.card (Bool × {S : Finset (Fin k) // #S = 2 * i}) := by
    refine Fintype.card_congr
      { toFun := fun b ↦ ⟨b.1 0, ⟨chg b.1, hchg_card b⟩⟩
        invFun := fun p ↦ ⟨recB p, hrec_sinks p⟩
        left_inv := fun b ↦ Subtype.ext <| funext fun t ↦ by
          -- Induction on `t.val`
          rcases t with ⟨tv, htv⟩
          induction tv with
          | zero =>
            exact hrec_zero _
          | succ d ih =>
            have hd_lt : d < k := by omega
            let t' : Fin k := ⟨d + 1, htv⟩
            have ih' : recB (b.1 0, ⟨chg b.1, hchg_card b⟩) ⟨d, hd_lt⟩ = b.1 ⟨d, hd_lt⟩ := ih hd_lt
            change recB (b.1 0, ⟨chg b.1, hchg_card b⟩) t' = b.1 t'
            have htm1 : t' - 1 = ⟨d, hd_lt⟩ := by
              have hk_gt : 1 < k := by omega
              ext
              rw [Fin.val_sub]
              simp only [t', Fin.val_one', Nat.mod_eq_of_lt hk_gt]
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
            have hstep_b := hrec_step ⟨b.1 0, ⟨chg b.1, hchg_card b⟩⟩ t'
            rw [htm1, ih'] at hstep_b
            have hmem_chg : t' ∈ chg b.1 ↔ b.1 ⟨d, hd_lt⟩ ≠ b.1 t' := by
              simp [chg, htm1]
            rw [hmem_chg] at hstep_b
            cases hb0 : b.1 ⟨d, hd_lt⟩ <;> cases hb1 : b.1 t' <;>
              cases hr : recB ⟨b.1 0, ⟨chg b.1, hchg_card b⟩⟩ t' <;> simp_all
        right_inv := fun p ↦ by
          rcases p with ⟨b₀, ⟨S, hS⟩⟩
          ext1
          · exact hrec_zero _
          · apply Subtype.ext
            ext t
            simp only [chg, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hrec_step ⟨b₀, ⟨S, hS⟩⟩ t }
  have hpow : (Finset.univ.filter fun S : Finset (Fin k) ↦ #S = 2 * i) =
      Finset.univ.powersetCard (2 * i) := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  rw [← Fintype.card_subtype, hbij_all, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_subtype, hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rfl

/-! ### 3. Exact Tilted Orientation Count for Vertex-Disjoint Cycle Tuples -/

private lemma card_fin7_eq_zero :
    Fintype.card {d : Fin 7 → Bool // #{j : Fin 7 | d j = true} = 0} = 1 := by decide

private lemma card_fin7_eq_five :
    Fintype.card {d : Fin 7 → Bool // #{j : Fin 7 | d j = true} = 5} = 21 := by decide

private lemma card_fin7_eq_two :
    Fintype.card {d : Fin 7 → Bool // #{j : Fin 7 | d j = true} = 2} = 21 := by decide

private lemma card_fin7_eq_seven :
    Fintype.card {d : Fin 7 → Bool // #{j : Fin 7 | d j = true} = 7} = 1 := by decide

private lemma card_fin7_eq_one :
    Fintype.card {d : Fin 7 → Bool // #{j : Fin 7 | d j = true} = 1} = 7 := by decide

private lemma card_fin7_eq_six :
    Fintype.card {d : Fin 7 → Bool // #{j : Fin 7 | d j = true} = 6} = 7 := by decide

private lemma card_fin9_eq_two :
    Fintype.card {d : Fin 9 → Bool // #{j : Fin 9 | d j = true} = 2} = 36 := by decide

private lemma card_fin9_eq_seven :
    Fintype.card {d : Fin 9 → Bool // #{j : Fin 9 | d j = true} = 7} = 36 := by decide

private lemma card_fin9_rem_eq (j₁ j₂ : Fin 9) (hj : j₁ ≠ j₂) (t₁ t₂ : Bool) (c : ℕ) :
    Fintype.card {d : Fin 9 → Bool //
      d j₁ = t₁ ∧ d j₂ = t₂ ∧
      #{j : Fin 9 | j ≠ j₁ ∧ j ≠ j₂ ∧ d j = true} = c} =
    Fintype.card {d : Fin 7 → Bool // #{j : Fin 7 | d j = true} = c} := by
  classical
  let Rem := {j : Fin 9 // j ≠ j₁ ∧ j ≠ j₂}
  have hcard_rem : Fintype.card Rem = 7 := by
    dsimp only [Rem]
    have hset : (Finset.univ.filter fun j : Fin 9 ↦ j ≠ j₁ ∧ j ≠ j₂) =
        (Finset.univ.erase j₁).erase j₂ := by
      ext j; simp [and_comm]
    rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
      Finset.card_univ, Fintype.card_fin]
    · exact Finset.mem_univ j₁
    · exact Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j₂⟩
  let e_rem : Rem ≃ Fin 7 := Fintype.equivFinOfCardEq hcard_rem
  refine Fintype.card_congr
    { toFun := fun d ↦ ⟨fun u ↦ d.1 (e_rem.symm u).1, by
        refine (Finset.card_bij (fun u _ ↦ (e_rem.symm u).1) ?_ ?_ ?_).trans d.2.2.2
        · intro u hu
          rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, (e_rem.symm u).2.1, (e_rem.symm u).2.2, hu.2⟩
        · intro u₁ _ u₂ _ heq
          exact e_rem.symm.injective (Subtype.ext heq)
        · intro j hj_mem
          rw [Finset.mem_filter] at hj_mem
          refine ⟨e_rem ⟨j, hj_mem.2.1, hj_mem.2.2.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [hj_mem.2.2.2]
          · simp⟩
      invFun := fun g ↦
        ⟨fun j ↦ if h1 : j = j₁ then t₁ else if h2 : j = j₂ then t₂ else g.1 (e_rem ⟨j, h1, h2⟩),
          by
            refine ⟨?_, ?_, ?_⟩
            · simp
            · dsimp only
              rw [dite_eq_right_of_eq_false (eq_false hj.symm)]
              simp
            · refine (Finset.card_bij
                (fun j hj_mem ↦
                  have h := (Finset.mem_filter.mp hj_mem).2
                  e_rem ⟨j, h.1, h.2.1⟩) ?_ ?_ ?_).trans g.2
              · intro j hj_mem
                have h := (Finset.mem_filter.mp hj_mem).2
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                have hd := h.2.2
                dsimp only at hd
                rw [dite_eq_right_of_eq_false (eq_false h.1),
                  dite_eq_right_of_eq_false (eq_false h.2.1)] at hd
                exact hd
              · intro a₁ ha₁ a₂ ha₂ heq
                exact Subtype.mk.inj (e_rem.injective heq)
              · intro u hu
                have hu_t := (Finset.mem_filter.mp hu).2
                refine ⟨(e_rem.symm u).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (e_rem.symm u).2.1, (e_rem.symm u).2.2, ?_⟩, by simp⟩
                dsimp only
                rw [dite_eq_right_of_eq_false (eq_false (e_rem.symm u).2.1),
                  dite_eq_right_of_eq_false (eq_false (e_rem.symm u).2.2)]
                simpa using hu_t⟩
      left_inv := fun d ↦ Subtype.ext <| funext fun j ↦ by
        dsimp only
        by_cases h1 : j = j₁
        · subst h1; simp [d.2.1]
        · by_cases h2 : j = j₂
          · subst h2
            rw [dite_eq_right_of_eq_false (eq_false hj.symm), dite_eq_left_of_eq_true (eq_true rfl),
              d.2.2.1]
          · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
            simp
      right_inv := fun g ↦ Subtype.ext <| funext fun u ↦ by
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false (e_rem.symm u).2.1),
          dite_eq_right_of_eq_false (eq_false (e_rem.symm u).2.2)]
        simp }

theorem card_pairing_extending_flipping_disjoint_eq {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hC : IsConsistentCycleTuple C)
    (hdisj : IsDisjointCycleTuple C) (hmV : totalCycleLen K j ≤ 9 * m)
    {dir : NineHalfEdge (2 * m) → Bool}
    [DecidablePred fun σ ↦ IsDistinctCycleTuple σ C ∧ ∀ x, dir (σ x) = !dir x]
    (hflipC : ∀ (s : CycleSlot K j) (t : Fin (s.1.val + 1)),
      dir ⟨(C s).1 (t + 1), (C s).2.1 (t + 1)⟩ = !dir ⟨(C s).1 t, (C s).2.2 t⟩) :
    #((SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter fun σ ↦
        IsDistinctCycleTuple σ C ∧ ∀ x, dir (σ x) = !dir x) =
    if #{x : NineHalfEdge (2 * m) | x ∉ tupleHalfEdges C ∧ dir x = true} =
      9 * m - totalCycleLen K j then
      (9 * m - totalCycleLen K j)!
    else 0 := by
  classical
  rcases hC with ⟨σ₀, hσ₀P, hσ₀C⟩
  have hσ₀ := SimpleGraph.mem_pairingFinset.mp hσ₀P
  let H := tupleHalfEdges C
  have he_eq : #(tupleEdgePairs C) = totalCycleLen K j := by
    have hfib : (tupleHalfEdges C).biUnion (fun x ↦ {x.1}) = tupleVertexSet C := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_singleton, mem_tupleHalfEdges_iff,
        mem_tupleVertexSet_iff]
      constructor
      · rintro ⟨x, ⟨s, t, rfl | rfl⟩, rfl⟩ <;> exact ⟨s, t, rfl⟩
      · rintro ⟨s, t, rfl⟩
        exact ⟨⟨(C s).1 t, (C s).2.1 t⟩, ⟨s, t, Or.inl rfl⟩, rfl⟩
    have hle_v : ∀ v ∈ tupleVertexSet C,
        2 ≤ #((tupleHalfEdges C).filter fun x : NineHalfEdge (2 * m) ↦ x.1 = v) := by
      intro v hv
      rw [mem_tupleVertexSet_iff] at hv
      rcases hv with ⟨s, t, rfl⟩
      let x₁ : NineHalfEdge (2 * m) := ⟨(C s).1 t, (C s).2.1 t⟩
      let x₂ : NineHalfEdge (2 * m) := ⟨(C s).1 t, (C s).2.2 t⟩
      have hne : x₁ ≠ x₂ := fun h ↦
        (hσ₀C.1 s).2.1 t (heq_iff_eq.mp (Sigma.mk.inj h).2)
      have hsub : ({x₁, x₂} : Finset (NineHalfEdge (2 * m))) ⊆
          (tupleHalfEdges C).filter fun x ↦ x.1 = (C s).1 t := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_filter]
        rcases hz with rfl | rfl
        · exact ⟨mem_tupleHalfEdges_iff.mpr ⟨s, t, Or.inl rfl⟩, rfl⟩
        · exact ⟨mem_tupleHalfEdges_iff.mpr ⟨s, t, Or.inr rfl⟩, rfl⟩
      calc 2 = #({x₁, x₂} : Finset (NineHalfEdge (2 * m))) := (Finset.card_pair hne).symm
        _ ≤ #((tupleHalfEdges C).filter fun x ↦ x.1 = (C s).1 t) := Finset.card_le_card hsub
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := tupleHalfEdges C) (t := tupleVertexSet C) (f := fun x : NineHalfEdge (2 * m) ↦ x.1)
      (fun x hx ↦ by
        rw [Finset.mem_coe, ← hfib]
        exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_singleton.mpr rfl⟩)
    have hconst_sum : ∑ _ ∈ tupleVertexSet C, 2 = 2 * #(tupleVertexSet C) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2v : 2 * #(tupleVertexSet C) ≤ #(tupleHalfEdges C) := by
      rw [hpart, ← hconst_sum]
      exact Finset.sum_le_sum fun v hv ↦ hle_v v hv
    have h2e := card_tupleHalfEdges_eq_two_mul ⟨σ₀, hσ₀P, hσ₀C⟩
    have he_le := card_tupleEdgePairs_le C
    have hdisj_card : #(tupleVertexSet C) = totalCycleLen K j := hdisj
    omega
  have hH_card : #H = 2 * totalCycleLen K j := by
    rw [card_tupleHalfEdges_eq_two_mul ⟨σ₀, hσ₀P, hσ₀C⟩, he_eq]
  have hH_inv : ∀ x ∈ H, σ₀ x ∈ H := by
    intro x hx
    dsimp only [H] at hx ⊢
    rw [mem_tupleHalfEdges_iff] at hx ⊢
    rcases hx with ⟨s, t, hx⟩
    rcases hx with rfl | rfl
    · let t' := t - 1
      have ht' : t' + 1 = t := sub_add_cancel t 1
      have hp := congrArg σ₀ ((hσ₀C.1 s).2.2 t')
      rw [hσ₀.1, ht'] at hp
      exact ⟨s, t', Or.inr hp.symm⟩
    · rw [(hσ₀C.1 s).2.2 t]
      exact ⟨s, t + 1, Or.inl rfl⟩
  have hH_flip : ∀ x ∈ H, dir (σ₀ x) = !dir x := by
    intro x hx
    dsimp only [H] at hx
    rw [mem_tupleHalfEdges_iff] at hx
    rcases hx with ⟨s, t, hx⟩
    rcases hx with rfl | rfl
    · let t' := t - 1
      have ht' : t' + 1 = t := sub_add_cancel t 1
      have hp := congrArg σ₀ ((hσ₀C.1 s).2.2 t')
      rw [hσ₀.1, ht'] at hp
      rw [← hp, ← ht', hflipC s t', Bool.not_not]
    · rw [(hσ₀C.1 s).2.2 t, hflipC s t]
  let r := 9 * m - totalCycleLen K j
  have hcompl_card : Fintype.card {x : NineHalfEdge (2 * m) // x ∉ H} = 2 * r := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hH_card]
    have htot : Fintype.card (NineHalfEdge (2 * m)) = 18 * m := by
      rw [card_nineHalfEdge]
      ring
    omega
  let TSet := {x : NineHalfEdge (2 * m) // x ∉ H ∧ dir x = true}
  let FSet := {x : NineHalfEdge (2 * m) // x ∉ H ∧ dir x = false}
  have hsum_TF : Fintype.card TSet + Fintype.card FSet = 2 * r := by
    rw [← hcompl_card]
    have hbij_sum :
        Fintype.card (TSet ⊕ FSet) = Fintype.card {x : NineHalfEdge (2 * m) // x ∉ H} := by
      refine Fintype.card_congr
        { toFun := fun z ↦ match z with
            | Sum.inl x => ⟨x.1, x.2.1⟩
            | Sum.inr y => ⟨y.1, y.2.1⟩
          invFun := fun x ↦ if hd : dir x.1 = true then Sum.inl ⟨x.1, x.2, hd⟩
            else Sum.inr ⟨x.1, x.2, Bool.eq_false_iff.mpr hd⟩
          left_inv := fun z ↦ by
            rcases z with x | y
            · simp [x.2.2]
            · simp [y.2.2]
          right_inv := fun x ↦ by
            dsimp only
            split_ifs <;> rfl }
    rw [← hbij_sum, Fintype.card_sum]
  have hT_card : Fintype.card TSet =
      #{x : NineHalfEdge (2 * m) | x ∉ tupleHalfEdges C ∧ dir x = true} :=
    Fintype.card_subtype _
  split_ifs with hcond
  · have hTF1 : Fintype.card TSet = r := hT_card.trans hcond
    have hTF2 : Fintype.card FSet = r := by omega
    have hag : ∀ (σ : NinePairing (2 * m)),
        σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)) →
        IsDistinctCycleTuple σ C → ∀ x ∈ H, σ x = σ₀ x := by
      intro σ hσP hσC x hx
      have hσ := SimpleGraph.mem_pairingFinset.mp hσP
      dsimp only [H] at hx
      rw [mem_tupleHalfEdges_iff] at hx
      rcases hx with ⟨s, t, hx⟩
      rcases hx with rfl | rfl
      · let t' := t - 1
        have ht' : t' + 1 = t := sub_add_cancel t 1
        have hp := congrArg σ ((hσC.1 s).2.2 t')
        have hp0 := congrArg σ₀ ((hσ₀C.1 s).2.2 t')
        rw [hσ.1, ht'] at hp
        rw [hσ₀.1, ht'] at hp0
        exact hp.symm.trans hp0
      · exact ((hσC.1 s).2.2 t).trans ((hσ₀C.1 s).2.2 t).symm
    let Fib := {σ : NinePairing (2 * m) //
      σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)) ∧
        IsDistinctCycleTuple σ C ∧ ∀ x, dir (σ x) = !dir x}
    have hbij_fib : Fintype.card Fib = Fintype.card (TSet ≃ FSet) := by
      refine Fintype.card_congr
        { toFun := fun u ↦
            have hσ := SimpleGraph.mem_pairingFinset.mp u.2.1
            have hnotH : ∀ x ∉ H, u.1 x ∉ H := by
              intro x hx hmem
              have h1 := hag u.1 u.2.1 u.2.2.1 (u.1 x) hmem
              rw [hσ.1] at h1
              have hmem0 := hH_inv (u.1 x) hmem
              rw [← h1] at hmem0
              exact hx hmem0
            { toFun := fun x ↦ ⟨u.1 x.1, hnotH x.1 x.2.1, by simp [u.2.2.2, x.2.2]⟩
              invFun := fun y ↦ ⟨u.1 y.1, hnotH y.1 y.2.1, by simp [u.2.2.2, y.2.2]⟩
              left_inv := fun x ↦ Subtype.ext (hσ.1 x.1)
              right_inv := fun y ↦ Subtype.ext (hσ.1 y.1) }
          invFun := fun e ↦
            let g (x : NineHalfEdge (2 * m)) : NineHalfEdge (2 * m) :=
              if hx : x ∈ H then σ₀ x
              else if hd : dir x = true then (e ⟨x, hx, hd⟩).1
              else (e.symm ⟨x, hx, Bool.eq_false_iff.mpr hd⟩).1
            have hg_invol : ∀ x, g (g x) = x := by
              intro x
              by_cases hx : x ∈ H
              · have hx0 : σ₀ x ∈ H := hH_inv x hx
                dsimp only [g]
                rw [dite_eq_left_of_eq_true (eq_true hx),
                  dite_eq_left_of_eq_true (eq_true hx0), hσ₀.1 x]
              · by_cases hd : dir x = true
                · set y := e ⟨x, hx, hd⟩
                  have hyH : y.1 ∉ H := y.2.1
                  have hyd : ¬ dir y.1 = true := by simp [y.2.2]
                  dsimp only [g]
                  rw [dite_eq_right_of_eq_false (eq_false hx),
                    dite_eq_left_of_eq_true (eq_true hd),
                    dite_eq_right_of_eq_false (eq_false hyH),
                    dite_eq_right_of_eq_false (eq_false hyd),
                    e.symm_apply_apply]
                · set y := e.symm ⟨x, hx, Bool.eq_false_iff.mpr hd⟩
                  have hyH : y.1 ∉ H := y.2.1
                  have hyd : dir y.1 = true := y.2.2
                  dsimp only [g]
                  rw [dite_eq_right_of_eq_false (eq_false hx),
                    dite_eq_right_of_eq_false (eq_false hd),
                    dite_eq_right_of_eq_false (eq_false hyH),
                    dite_eq_left_of_eq_true (eq_true hyd),
                    e.apply_symm_apply]
            have hg_ne : ∀ x, g x ≠ x := by
              intro x
              by_cases hx : x ∈ H
              · dsimp only [g]
                rw [dite_eq_left_of_eq_true (eq_true hx)]
                exact hσ₀.2 x
              · by_cases hd : dir x = true
                · dsimp only [g]
                  rw [dite_eq_right_of_eq_false (eq_false hx),
                    dite_eq_left_of_eq_true (eq_true hd)]
                  intro heq
                  have h2 := (e ⟨x, hx, hd⟩).2.2
                  rw [heq, hd] at h2
                  exact absurd h2 (by decide)
                · dsimp only [g]
                  rw [dite_eq_right_of_eq_false (eq_false hx),
                    dite_eq_right_of_eq_false (eq_false hd)]
                  intro heq
                  have h2 := (e.symm ⟨x, hx, Bool.eq_false_iff.mpr hd⟩).2.2
                  rw [heq] at h2
                  exact hd h2
            let σ : NinePairing (2 * m) :=
              { toFun := g, invFun := g, left_inv := hg_invol, right_inv := hg_invol }
            ⟨σ, SimpleGraph.mem_pairingFinset.mpr ⟨hg_invol, hg_ne⟩,
             ⟨fun s ↦ ⟨(hσ₀C.1 s).1, (hσ₀C.1 s).2.1, fun t ↦ by
                have hm : (⟨(C s).1 t, (C s).2.2 t⟩ : NineHalfEdge (2 * m)) ∈ H := by
                  dsimp only [H]
                  rw [mem_tupleHalfEdges_iff]
                  exact ⟨s, t, Or.inr rfl⟩
                change g _ = _
                dsimp only [g]
                rw [dite_eq_left_of_eq_true (eq_true hm)]
                exact (hσ₀C.1 s).2.2 t⟩, hσ₀C.2⟩,
             fun x ↦ by
               change dir (g x) = !dir x
               by_cases hx : x ∈ H
               · dsimp only [g]
                 rw [dite_eq_left_of_eq_true (eq_true hx)]
                 exact hH_flip x hx
               · by_cases hd : dir x = true
                 · dsimp only [g]
                   rw [dite_eq_right_of_eq_false (eq_false hx),
                     dite_eq_left_of_eq_true (eq_true hd),
                     (e ⟨x, hx, hd⟩).2.2, hd]
                   rfl
                 · dsimp only [g]
                   rw [dite_eq_right_of_eq_false (eq_false hx),
                     dite_eq_right_of_eq_false (eq_false hd),
                     (e.symm ⟨x, hx, Bool.eq_false_iff.mpr hd⟩).2.2,
                     Bool.eq_false_iff.mpr hd]
                   rfl⟩
          left_inv := fun u ↦ Subtype.ext <| Equiv.ext fun x ↦ by
            change (if hx : x ∈ H then σ₀ x else _) = u.1 x
            by_cases hx : x ∈ H
            · rw [dite_eq_left_of_eq_true (eq_true hx)]
              exact (hag u.1 u.2.1 u.2.2.1 x hx).symm
            · rw [dite_eq_right_of_eq_false (eq_false hx)]
              by_cases hd : dir x = true
              · rw [dite_eq_left_of_eq_true (eq_true hd)]; rfl
              · rw [dite_eq_right_of_eq_false (eq_false hd)]
                dsimp only [Equiv.coe_fn_symm_mk]
          right_inv := fun e ↦ Equiv.ext fun x ↦ Subtype.ext <| by
            change (if hx : x.1 ∈ H then σ₀ x.1 else _) = (e x).1
            rw [dite_eq_right_of_eq_false (eq_false x.2.1),
              dite_eq_left_of_eq_true (eq_true x.2.2)] }
    have hbij_perm : (TSet ≃ FSet) ≃ Equiv.Perm (Fin r) :=
      Equiv.equivCongr (Fintype.equivFinOfCardEq hTF1) (Fintype.equivFinOfCardEq hTF2)
    rw [← Fintype.card_coe,
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter),
      hbij_fib, Fintype.card_congr hbij_perm, Fintype.card_perm, Fintype.card_fin]
  · have hemp :
        (SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter
          (fun σ ↦ IsDistinctCycleTuple σ C ∧ ∀ x, dir (σ x) = !dir x) = ∅ := by
      ext σ
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hσP hσC hflip
      apply hcond
      rw [← hT_card]
      have hσ := SimpleGraph.mem_pairingFinset.mp hσP
      have hnotH : ∀ x ∉ H, σ x ∉ H := by
        intro x hx hmem
        have hag_y : σ (σ x) = σ₀ (σ x) := by
          dsimp only [H] at hmem
          rw [mem_tupleHalfEdges_iff] at hmem
          rcases hmem with ⟨s, t, hy⟩
          rcases hy with hy | hy
          · let t' := t - 1
            have ht' : t' + 1 = t := sub_add_cancel t 1
            have hp := congrArg σ ((hσC.1 s).2.2 t')
            have hp0 := congrArg σ₀ ((hσ₀C.1 s).2.2 t')
            rw [hσ.1, ht'] at hp
            rw [hσ₀.1, ht'] at hp0
            rw [hy]
            exact hp.symm.trans hp0
          · rw [hy, (hσC.1 s).2.2 t, (hσ₀C.1 s).2.2 t]
        rw [hσ.1] at hag_y
        have hmem0 := hH_inv (σ x) hmem
        rw [← hag_y] at hmem0
        exact hx hmem0
      have heq_TF : Fintype.card TSet = Fintype.card FSet :=
        Fintype.card_congr
          { toFun := fun x ↦ ⟨σ x.1, hnotH x.1 x.2.1, by simp [hflip, x.2.2]⟩
            invFun := fun y ↦ ⟨σ y.1, hnotH y.1 y.2.1, by simp [hflip, y.2.2]⟩
            left_inv := fun x ↦ Subtype.ext (hσ.1 x.1)
            right_inv := fun y ↦ Subtype.ext (hσ.1 y.1) }
      omega
    rw [hemp, Finset.card_empty]


end Papers.arxiv_2210_12103
