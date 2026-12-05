module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George Spahn, "Enumerating solutions to grid based puzzles with a fixed number of rows",
arXiv:2202.06234, https://arxiv.org/abs/2202.06234. Original paper copyright (c) 2022 George Spahn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2202_06234.CircuitBoardThreeFrontier

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases

/-!
# Three-Row Circuit Board Frontier Forward and Backward Step Theorems

This module proves the forward and backward column-step invariants `frontier_step_forward` and
`frontier_step_backward` connecting `MatchesFrontier` with transitions of `cb3StepCol` in the
$15$-state $r = 3$ Circuit Board automaton (`arXiv:2202.06234`, Section 6).

## Main declarations

- `Papers.arxiv_2202_06234.frontier_step_forward`
- `Papers.arxiv_2202_06234.frontier_step_backward`

## Source correspondence

- `main.tex` (Section 6, lines 155–165):
  inductive preservation and unique determination of the column-frontier state across each column
  of a $3 \times k$ Circuit Board spanning tree.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2202_06234

open Combinatorics.Grid SimpleGraph Finset

public section

section FrontierStep

private lemma fin3_eq_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private lemma ne_of_fst_ne {k : ℕ} {a b : Fin 3} {c : Fin k} (h : a ≠ b) :
    (a, c) ≠ (b, c) :=
  fun heq ↦ h (congrArg Prod.fst heq)

/-- Forward step invariant: given `MatchesFrontier T c.1 s`, if `cb3StepCol s s' = some
(colOfGraph T c)` (and `s' ≠ accept` when `c` is not the last column), then `MatchesFrontier T
(c.1 + 1) s'` holds and every vertex in column `c` has degree `1` or `3` in `T`. -/
theorem frontier_step_forward {k : ℕ} {T : SimpleGraph (Fin 3 × Fin k)}
    [DecidableRel T.Adj] (hle : T ≤ rectGridGraph 3 k) {c : Fin k} {s s' : CB3State}
    (hfront : MatchesFrontier T c.1 s)
    (hnotacc : c.1 + 1 < k → s' ≠ CB3State.accept)
    (hstep : cb3StepCol s s' = some (colOfGraph T c)) :
    MatchesFrontier T (c.1 + 1) s' ∧
      (∀ i : Fin 3, T.degree (i, c) = 1 ∨ T.degree (i, c) = 3) := by
  have hcheck := (cb3StepCol_iff_localStepCheck s s' (colOfGraph T c)).mp hstep
  have hcheck_parts :
      s ≠ CB3State.accept ∧
      cb3ColDegOk s.hMask (colOfGraph T c) = true ∧
      cb3LocalAcyclic s (colOfGraph T c) = true := by
    rw [cb3LocalStepCheck_def] at hcheck
    simp only [Bool.and_eq_true, bne_iff_ne] at hcheck
    exact ⟨hcheck.1.1.1, hcheck.1.1.2, hcheck.1.2⟩
  have hdeg_c : ∀ i : Fin 3, T.degree (i, c) = 1 ∨ T.degree (i, c) = 3 := by
    have hform := cb3_degree_formula T hle c
    dsimp only at hform
    have hdegOk := hcheck_parts.2.1
    rw [cb3ColDegOk_def] at hdegOk
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hdegOk
    have hin0 := congrArg (fun b ↦ if b = true then (1 : ℕ) else 0) (cb3_hIn_eq hfront 0)
    have hin1 := congrArg (fun b ↦ if b = true then (1 : ℕ) else 0) (cb3_hIn_eq hfront 1)
    have hin2 := congrArg (fun b ↦ if b = true then (1 : ℕ) else 0) (cb3_hIn_eq hfront 2)
    intro i
    rcases fin3_eq_cases i with rfl | rfl | rfl
    · rw [hform.1, hin0]; exact hdegOk.1.1
    · rw [hform.2.1, hin1]; exact hdegOk.1.2
    · rw [hform.2.2, hin2]; exact hdegOk.2
  have hGmid_acyc := cb3Gmid_acyc_of_localAcyclic hle hfront hcheck_parts.2.2
  refine ⟨?_, hdeg_c⟩
  have hsucc_ne0 : c.1 + 1 ≠ 0 := Nat.succ_ne_zero _
  by_cases hnext : c.1 + 1 < k
  · have hs'_ne_acc : s' ≠ CB3State.accept := hnotacc hnext
    have hout_not_all_false :
        ¬ ((colOfGraph T c).h0 = false ∧ (colOfGraph T c).h1 = false ∧
          (colOfGraph T c).h2 = false) := fun hall ↦
      hs'_ne_acc ((cb3Step_only_last_accept hstep).mpr hall)
    have hif_false :
        (!(colOfGraph T c).h0 && !(colOfGraph T c).h1 && !(colOfGraph T c).h2) = false := by
      by_contra htrue
      have hbt := Bool.eq_true_of_not_eq_false htrue
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbt
      exact hout_not_all_false ⟨hbt.1.1, hbt.1.2, hbt.2⟩
    rw [cb3LocalStepCheck_def] at hcheck
    simp only [hif_false, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcheck
    have hbranch := hcheck.2
    have hne_start : s' ≠ CB3State.start := hbranch.1.1.1.1.1.1
    have hall_any : ∀ a : Fin 3, ∃ b : Fin 3,
        (colOfGraph T c).hOut b = true ∧ cb3LocalReach s (colOfGraph T c) a b = true := by
      have haa := hbranch.1.2
      simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
        List.mem_cons, List.not_mem_nil, or_false] at haa
      intro a
      obtain ⟨b, _, hb⟩ := haa a (fin3_eq_cases a)
      exact ⟨b, hb⟩
    have hcomp_eq : ∀ a b : Fin 3,
        (colOfGraph T c).hOut a = true → (colOfGraph T c).hOut b = true →
          (cb3LocalReach s (colOfGraph T c) a b = true ↔ s'.compId a = s'.compId b) := by
      have hce := hbranch.2
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_eq_eq_false_or_eq_false, beq_iff_eq,
        List.mem_cons, List.not_mem_nil, or_false] at hce
      intro a b ha hb
      rcases hce a (fin3_eq_cases a) b (fin3_eq_cases b) with (hfa | hfb) | heq
      · rw [ha] at hfa; exact absurd hfa (by decide)
      · rw [hb] at hfb; exact absurd hfb (by decide)
      · rw [heq, beq_iff_eq]
    have hp := prefixWithCut_succ_pendant_props T hle c hnext
    dsimp only at hp
    let c' : Fin k := ⟨c.1 + 1, hnext⟩
    have hpre_ge_mid : cb3Gmid T c ≤ prefixWithCut T (c.1 + 1) := by
      rw [prefixWithCut_succ_eq T hle c]; exact le_sup_left
    have hmask_adj : ∀ i : Fin 3, s'.hMask i = true ↔
        T.Adj (i, ⟨c.1 + 1 - 1, by omega⟩) (i, c') := by
      intro i
      rw [cb3Step_hMask_eq hstep i]
      have hc_eq : (⟨c.1 + 1 - 1, by omega⟩ : Fin k) = c := Fin.ext (by simp)
      rw [hc_eq]
      rcases fin3_eq_cases i with rfl | rfl | rfl <;>
        simp [colOfGraph_def, cb3Col_hOut_zero, cb3Col_hOut_one, cb3Col_hOut_two, hnext, c']
    have hcut_edge : ∀ i : Fin 3, s'.hMask i = true →
        (prefixWithCut T (c.1 + 1)).Adj (i, c) (i, c') := by
      intro i hi
      have hadj : T.Adj (i, c) (i, c') := by
        have h1 := (hmask_adj i).mp hi
        rwa [show (⟨c.1 + 1 - 1, by omega⟩ : Fin k) = c from Fin.ext (by simp)] at h1
      exact ⟨hadj, Or.inl (Nat.lt_succ_self c.1)⟩
    simp only [matchesFrontier_def, hsucc_ne0, ↓reduceIte, hnext, ↓reduceDIte]
    refine ⟨hne_start, hs'_ne_acc, hmask_adj, hp.1 hGmid_acyc, ?_, ?_⟩
    · intro u hu
      obtain ⟨a, hra⟩ := cb3Gmid_hu_reaches_c hfront u hu
      obtain ⟨b, hb_out, hrb⟩ := hall_any a
      have hbm : s'.hMask b = true := by rw [cb3Step_hMask_eq hstep b]; exact hb_out
      exact ⟨b, hbm, (hra.mono hpre_ge_mid).trans
        (((cb3Gmid_reach_iff hle hfront a b).mpr hrb).mono hpre_ge_mid |>.trans
          (hcut_edge b hbm).reachable)⟩
    · intro i j hi hj
      have hi_out : (colOfGraph T c).hOut i = true := by rwa [cb3Step_hMask_eq hstep i] at hi
      have hj_out : (colOfGraph T c).hOut j = true := by rwa [cb3Step_hMask_eq hstep j] at hj
      have hne_c : c ≠ c' := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp only [c'] at this; omega
      have hreach_cc' : (prefixWithCut T (c.1 + 1)).Reachable (i, c') (j, c') ↔
          (prefixWithCut T (c.1 + 1)).Reachable (i, c) (j, c) :=
        ⟨fun h ↦ ((hcut_edge i hi).reachable).trans (h.trans (hcut_edge j hj).symm.reachable),
         fun h ↦ ((hcut_edge i hi).symm.reachable).trans (h.trans (hcut_edge j hj).reachable)⟩
      rw [hreach_cc', hp.2 (i, c) (j, c) hne_c hne_c, cb3Gmid_reach_iff hle hfront i j,
        hcomp_eq i j hi_out hj_out]
  · have hno_out : (colOfGraph T c).h0 = false ∧ (colOfGraph T c).h1 = false ∧
        (colOfGraph T c).h2 = false := by
      simp [colOfGraph_def, hnext]
    have hs'_acc : s' = CB3State.accept := (cb3Step_only_last_accept hstep).mpr hno_out
    have hck : c.1 + 1 = k := by have := c.isLt; omega
    have hGeq : T = cb3Gmid T c := by
      have h1 := prefixWithCut_succ_eq T hle c
      rw [hck, prefixWithCut_eq_self] at h1
      rw [dite_eq_right (fun h ↦ absurd h (by omega)), sup_bot_eq] at h1
      exact h1
    simp only [matchesFrontier_def, hsucc_ne0, ↓reduceIte, hnext, ↓reduceDIte]
    refine ⟨hs'_acc, ?_⟩
    rw [hGeq]
    rw [cb3LocalStepCheck_def] at hcheck
    simp only [hno_out.1, hno_out.2.1, hno_out.2.2, Bool.not_false,
      Bool.and_self, ↓reduceIte, Bool.and_eq_true] at hcheck
    have h01_r : (cb3Gmid T c).Reachable (0, c) (1, c) := by
      rw [cb3Gmid_reach_iff hle hfront 0 1]; exact hcheck.2.1.2
    have h12_r : (cb3Gmid T c).Reachable (1, c) (2, c) := by
      rw [cb3Gmid_reach_iff hle hfront 1 2]; exact hcheck.2.2
    have hall_reach : ∀ a b : Fin 3, (cb3Gmid T c).Reachable (a, c) (b, c) := by
      intro a b
      rcases fin3_eq_cases a with rfl | rfl | rfl <;>
        rcases fin3_eq_cases b with rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact h01_r
      · exact h01_r.trans h12_r
      · exact h01_r.symm
      · exact SimpleGraph.Reachable.refl _
      · exact h12_r
      · exact (h01_r.trans h12_r).symm
      · exact h12_r.symm
      · exact SimpleGraph.Reachable.refl _
    have hne : Nonempty (Fin 3 × Fin k) := ⟨(0, c)⟩
    refine ⟨⟨fun u v ↦ ?_⟩, hGmid_acyc⟩
    obtain ⟨a, hua⟩ := cb3Gmid_hu_reaches_c hfront u (by rw [hck]; exact u.2.isLt)
    obtain ⟨b, hvb⟩ := cb3Gmid_hu_reaches_c hfront v (by rw [hck]; exact v.2.isLt)
    exact hua.trans ((hall_reach a b).trans hvb.symm)

private lemma cb3Gmid_adj_of_le {k : ℕ} {T : SimpleGraph (Fin 3 × Fin k)} [DecidableRel T.Adj]
    (hle : T ≤ rectGridGraph 3 k) {c : Fin k} {u v : Fin 3 × Fin k}
    (hadj : T.Adj u v) (hu : u.2.1 ≤ c.1) (hv : v.2.1 ≤ c.1) :
    (cb3Gmid T c).Adj u v := by
  rw [cb3Gmid_def]
  by_cases hlt : u.2.1 < c.1 ∨ v.2.1 < c.1
  · left; left; exact ⟨hadj, hlt⟩
  · push Not at hlt
    have huc : u.2 = c := Fin.ext (by omega)
    have hvc : v.2 = c := Fin.ext (by omega)
    have hrect := rectGridGraph_adj_iff.mp (hle hadj)
    rcases hrect with ⟨_, h1 | h2⟩ | ⟨_, _⟩
    · omega
    · omega
    · have hvert := adj_vert_edges_of_col T c hadj huc hvc hle
      rcases hvert with h01 | h12
      · left; right; exact h01
      · right; exact h12

private lemma cb3Gmid_exit_col_of_walk {k : ℕ} {T : SimpleGraph (Fin 3 × Fin k)}
    [DecidableRel T.Adj] (hle : T ≤ rectGridGraph 3 k) {c : Fin k} {u v : Fin 3 × Fin k}
    (w : T.Walk u v) (hu : u.2.1 ≤ c.1) (hv : c.1 < v.2.1) :
    ∃ b : Fin 3, ∃ hnext : c.1 + 1 < k,
      T.Adj (b, c) (b, ⟨c.1 + 1, hnext⟩) ∧ (cb3Gmid T c).Reachable u (b, c) := by
  induction w with
  | nil => omega
  | @cons x y z hxy q ih =>
    by_cases hy : c.1 < y.2.1
    · have hrect := rectGridGraph_adj_iff.mp (hle hxy)
      rcases hrect with ⟨hrow, h1 | h2⟩ | ⟨hcol, _⟩
      · have hxc : x.2 = c := Fin.ext (by omega)
        have hnext : c.1 + 1 < k := by have := y.2.isLt; rw [← hxc]; omega
        have hy_eq : y = (x.1, ⟨c.1 + 1, hnext⟩) :=
          Prod.ext hrow.symm (Fin.ext (by dsimp only; rw [← hxc]; exact h1.symm))
        have hx_eq : x = (x.1, c) := Prod.ext rfl hxc
        refine ⟨x.1, hnext, ?_, ?_⟩
        · rw [← hx_eq, ← hy_eq]; exact hxy
        · rw [← hx_eq]
      · omega
      · have : x.2.1 = y.2.1 := congrArg Fin.val hcol; omega
    · push Not at hy
      obtain ⟨b, hnext, hadj, hreach⟩ := ih hy hv
      exact ⟨b, hnext, hadj, (cb3Gmid_adj_of_le hle hxy hu hy).reachable.trans hreach⟩

private lemma not_adj_of_le_of_isAcyclic {V : Type*} {G T : SimpleGraph V}
    (hle : G ≤ T) (hacyc : T.IsAcyclic) {u v : V}
    (hr : G.Reachable u v) (hadj : T.Adj u v) : G.Adj u v := by
  classical
  by_contra hnadj
  obtain ⟨w⟩ := hr
  let p : G.Path u v := w.toPath
  let pT : T.Path u v := ⟨p.1.mapLe hle, p.2.mapLe hle⟩
  let qT : T.Path u v := ⟨hadj.toWalk, hadj.isPath_toWalk⟩
  have heq : pT = qT := (hacyc.subsingleton_path u v).elim pT qT
  have hlen : p.1.length = 1 := by
    have h := congrArg (fun x : T.Path u v ↦ x.1.length) heq
    simpa [pT, qT] using h
  cases hp : p.1 with
  | nil => rw [hp] at hlen; simp at hlen
  | cons h1 rest =>
    rw [hp] at hlen
    cases rest with
    | nil => exact hnadj h1
    | cons _ _ => simp at hlen

/-- Backward step existence and uniqueness: for any valid Circuit Board tree `T` on `Fin 3 ×
Fin k` and frontier state `s` matching column boundary `c.1`, there is a unique next state `s'`
advancing along `colOfGraph T c` and matching frontier `c.1 + 1`. -/
theorem frontier_step_backward {k : ℕ} {T : SimpleGraph (Fin 3 × Fin k)}
    [DecidableRel T.Adj] (hT : IsCircuitBoardTree 3 k T) {c : Fin k} {s : CB3State}
    (hfront : MatchesFrontier T c.1 s) :
    ∃! s' : CB3State, cb3StepCol s s' = some (colOfGraph T c) ∧ MatchesFrontier T (c.1 + 1) s' := by
  rw [isCircuitBoardTree_iff_degree] at hT
  obtain ⟨hle, htree, hdeg⟩ := hT
  have hs_ne_acc : s ≠ CB3State.accept := by
    by_cases hc0 : c.1 = 0
    · simp only [matchesFrontier_def, hc0, ↓reduceIte] at hfront
      subst hfront; decide
    · have hlt : c.1 < k := c.isLt
      simp only [matchesFrontier_def, hc0, ↓reduceIte, hlt, ↓reduceDIte] at hfront
      exact hfront.2.1
  have hdegOk : cb3ColDegOk s.hMask (colOfGraph T c) = true := by
    have hform := cb3_degree_formula T hle c
    dsimp only at hform
    have hd0 := hdeg (0, c)
    have hd1 := hdeg (1, c)
    have hd2 := hdeg (2, c)
    have hin0 := congrArg (fun b ↦ if b = true then (1 : ℕ) else 0) (cb3_hIn_eq hfront 0)
    have hin1 := congrArg (fun b ↦ if b = true then (1 : ℕ) else 0) (cb3_hIn_eq hfront 1)
    have hin2 := congrArg (fun b ↦ if b = true then (1 : ℕ) else 0) (cb3_hIn_eq hfront 2)
    rw [hform.1, hin0] at hd0
    rw [hform.2.1, hin1] at hd1
    rw [hform.2.2, hin2] at hd2
    rw [cb3ColDegOk_def]
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨hd0, hd1⟩, hd2⟩
  have hG0_reach := (cb3_G0_acyc_and_reach hle hfront).2
  have hG0_not_adj : ∀ a b : Fin 3, ¬ (prefixWithCut T c.1).Adj (a, c) (b, c) := by
    intro a b hadj
    have h := (prefixWithCut_adj_at_col hle hadj).2.2.1 rfl
    dsimp only at h
    omega
  have hac : cb3LocalAcyclic s (colOfGraph T c) = true := by
    by_contra hfalse
    have hf : cb3LocalAcyclic s (colOfGraph T c) = false := Bool.eq_false_iff.mpr hfalse
    rw [cb3LocalAcyclic_def] at hf
    simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
      bne_eq_false_iff_eq] at hf
    rcases hf with (((⟨⟨⟨hv01, hm0⟩, hm1⟩, hcid01⟩ | ⟨⟨⟨hv12, hm1⟩, hm2⟩, hcid12⟩)) |
        ⟨⟨⟨⟨hv01, hv12⟩, hm0⟩, hm2⟩, hcid02⟩)
    · have hadj : T.Adj (0, c) (1, c) := by simpa [colOfGraph_def] using hv01
      have hr : (prefixWithCut T c.1).Reachable (0, c) (1, c) :=
        (hG0_reach 0 1).mpr (Or.inr ⟨hm0, hm1, hcid01⟩)
      exact hG0_not_adj 0 1
        (not_adj_of_le_of_isAcyclic (prefixWithCut_le T c.1) htree.isAcyclic hr hadj)
    · have hadj : T.Adj (1, c) (2, c) := by simpa [colOfGraph_def] using hv12
      have hr : (prefixWithCut T c.1).Reachable (1, c) (2, c) :=
        (hG0_reach 1 2).mpr (Or.inr ⟨hm1, hm2, hcid12⟩)
      exact hG0_not_adj 1 2
        (not_adj_of_le_of_isAcyclic (prefixWithCut_le T c.1) htree.isAcyclic hr hadj)
    · have h01 : T.Adj (0, c) (1, c) := by simpa [colOfGraph_def] using hv01
      have h12 : T.Adj (1, c) (2, c) := by simpa [colOfGraph_def] using hv12
      let e01 : SimpleGraph (Fin 3 × Fin k) := SimpleGraph.edge (0, c) (1, c)
      let G01 : SimpleGraph (Fin 3 × Fin k) := prefixWithCut T c.1 ⊔ e01
      have hle_G01 : G01 ≤ T := by
        refine sup_le (prefixWithCut_le T c.1) ?_
        intro u v huv; rw [SimpleGraph.edge_adj] at huv
        rcases huv with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · exact h01
        · exact h01.symm
      have hr02 : G01.Reachable (0, c) (2, c) :=
        ((hG0_reach 0 2).mpr (Or.inr ⟨hm0, hm2, hcid02⟩)).mono le_sup_left
      have hadj01 : G01.Adj (1, c) (0, c) := by
        right; rw [SimpleGraph.edge_adj]
        exact ⟨Or.inr ⟨rfl, rfl⟩, ne_of_fst_ne (by decide)⟩
      have hr12 : G01.Reachable (1, c) (2, c) := hadj01.reachable.trans hr02
      have hnadj12 : ¬ G01.Adj (1, c) (2, c) := by
        rintro (hpre | he)
        · exact hG0_not_adj 1 2 hpre
        · rw [SimpleGraph.edge_adj] at he
          rcases he with ⟨⟨h1, _⟩ | ⟨_, h2⟩, _⟩
          · have hrow := congrArg (fun x : Fin 3 × Fin k ↦ x.1.1) h1
            dsimp only at hrow; omega
          · have hrow := congrArg (fun x : Fin 3 × Fin k ↦ x.1.1) h2
            dsimp only at hrow; omega
      exact hnadj12 (not_adj_of_le_of_isAcyclic hle_G01 htree.isAcyclic hr12 h12)
  have hconn :
      (if !(colOfGraph T c).h0 && !(colOfGraph T c).h1 && !(colOfGraph T c).h2 then
        (cb3LocalReach s (colOfGraph T c) 0 1 && cb3LocalReach s (colOfGraph T c) 1 2) = true
      else
        ([0, 1, 2].all fun a : Fin 3 ↦
          [0, 1, 2].any fun b : Fin 3 ↦
            (colOfGraph T c).hOut b && cb3LocalReach s (colOfGraph T c) a b) = true) := by
    by_cases hnext : c.1 + 1 < k
    · let c' : Fin k := ⟨c.1 + 1, hnext⟩
      have hexit : ∀ a : Fin 3, ∃ b : Fin 3,
          (colOfGraph T c).hOut b = true ∧ cb3LocalReach s (colOfGraph T c) a b = true := by
        intro a
        obtain ⟨w⟩ := htree.connected (a, c) (0, c')
        obtain ⟨b, hnext', hadj, hreach⟩ :=
          cb3Gmid_exit_col_of_walk hle w (le_refl c.1) (by dsimp only [c']; omega)
        refine ⟨b, ?_, (cb3Gmid_reach_iff hle hfront a b).mp hreach⟩
        rcases fin3_eq_cases b with rfl | rfl | rfl <;>
          simpa [colOfGraph_def, cb3Col_hOut_zero, cb3Col_hOut_one, cb3Col_hOut_two, hnext'] using
            hadj
      have hnot_all_false :
          (!(colOfGraph T c).h0 && !(colOfGraph T c).h1 && !(colOfGraph T c).h2) = false := by
        obtain ⟨_, hb, _⟩ := hexit 0
        exact cb3Col_not_all_false_of_hOut (colOfGraph T c) hb
      rw [ite_eq_right (fun h ↦ by rw [hnot_all_false] at h; exact Bool.false_ne_true h)]
      simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
        List.mem_cons, List.not_mem_nil, or_false]
      intro a _
      obtain ⟨b, hb_out, hrb⟩ := hexit a
      exact ⟨b, fin3_eq_cases b, hb_out, hrb⟩
    · have hno_out : (colOfGraph T c).h0 = false ∧ (colOfGraph T c).h1 = false ∧
          (colOfGraph T c).h2 = false := by
        simp [colOfGraph_def, hnext]
      have hcond :
          ((!(colOfGraph T c).h0 && !(colOfGraph T c).h1 && !(colOfGraph T c).h2) = true) := by
        simp [hno_out.1, hno_out.2.1, hno_out.2.2]
      rw [ite_eq_left hcond]
      have hck : c.1 + 1 = k := by have := c.isLt; omega
      have hGeq : T = cb3Gmid T c := by
        have h1 := prefixWithCut_succ_eq T hle c
        rw [hck, prefixWithCut_eq_self] at h1
        rw [dite_eq_right (fun h ↦ hnext (by omega)), sup_bot_eq] at h1
        exact h1
      have h01 : (cb3Gmid T c).Reachable (0, c) (1, c) := by
        rw [← hGeq]; exact htree.connected _ _
      have h12 : (cb3Gmid T c).Reachable (1, c) (2, c) := by
        rw [← hGeq]; exact htree.connected _ _
      rw [Bool.and_eq_true]
      exact ⟨(cb3Gmid_reach_iff hle hfront 0 1).mp h01, (cb3Gmid_reach_iff hle hfront 1 2).mp h12⟩
  obtain ⟨s', hs'⟩ := cb3Step_exists_next s (colOfGraph T c) hs_ne_acc hdegOk hac hconn
  have hnotacc : c.1 + 1 < k → s' ≠ CB3State.accept := by
    intro hnext hs'_acc
    have hno_out := (cb3Step_only_last_accept hs').mp hs'_acc
    obtain ⟨w⟩ := htree.connected (0, c) (0, ⟨c.1 + 1, hnext⟩)
    obtain ⟨b, hnext', hadj, _⟩ := cb3Gmid_exit_col_of_walk hle w (le_refl c.1) (by simp)
    rcases fin3_eq_cases b with rfl | rfl | rfl
    · have : (colOfGraph T c).h0 = true := by simpa [colOfGraph_def, hnext'] using hadj
      rw [hno_out.1] at this; exact Bool.false_ne_true this
    · have : (colOfGraph T c).h1 = true := by simpa [colOfGraph_def, hnext'] using hadj
      rw [hno_out.2.1] at this; exact Bool.false_ne_true this
    · have : (colOfGraph T c).h2 = true := by simpa [colOfGraph_def, hnext'] using hadj
      rw [hno_out.2.2] at this; exact Bool.false_ne_true this
  refine ⟨s', ⟨hs', (frontier_step_forward hle hfront hnotacc hs').1⟩, fun t ht ↦ ?_⟩
  exact cb3Step_unique_next s t s' (colOfGraph T c) ht.1 hs'

end FrontierStep

end

end Papers.arxiv_2202_06234
