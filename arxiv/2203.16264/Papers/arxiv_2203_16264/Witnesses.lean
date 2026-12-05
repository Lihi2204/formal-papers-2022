module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, David M. Mount, "Optimally
   Tracking Labels on an Evolving Tree", arXiv:2203.16264, https://arxiv.org/abs/2203.16264.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16264.DistanceLowerBound
public import Papers.arxiv_2203_16264.SpeedupLowerBound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample Witnesses and Joint Non-Vacuity Certificates

This module provides:

1. Compiling standard-axiom counterexamples supporting `## Formalization Notes` in
   `Papers/arxiv_2203_16264/README.md`:
   * `lem_t2_unaligned_counterexample`: on `pathGraph 5` with speedup `c = 6`, iteration `j = 1`
     starts at `t = 11` with `D_1 = 2` and ends at `t = 16` (`Δt_1 = 5 < (6 / 8) * (2 + 5) = 21/4`),
     showing that the unaligned literal phrasing of Lemma `lem:t2` (`main.tex:258-260`) requires
     the `- 2` boundary-rounding correction captured by `iterLen_ge_periodic` (while `lem:t2`
     holds verbatim whenever `iterSwaps ≤ Δt_j / c`, as in `iterLen_ge_of_swaps_le`).
   * `cor_max_distance_layer_counterexample`: explicit family of complete binary trees (maximum
     degree `≤ 3`) showing that `overallDist T M_T M_H ≤ 2 * n` alone does not imply
     `|{l | M_H l = v}| = O(√n)` for `k ≥ 3` (whereas `max_labels_at_vertex_bound` establishes
     Corollary `cor:max` directly via the visit bound and Chernoff, and
     `max_labels_at_vertex_path_bound` establishes the distance-layer argument for `k = 2`).
2. Joint non-vacuity witnesses (`nonvacuity_*`) on non-degenerate finite trees (`n ≥ 2`) for every
   headline theorem in the formalization.
-/

public section

namespace Papers.arxiv_2203_16264

open SimpleGraph

section Counterexamples

/-- Helper: `pathGraph n` has maximum degree at most `2`. -/
private theorem degree_pathGraph_le_two (n : ℕ) (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  classical
  have hsub : (pathGraph n).neighborFinset v ⊆
      ({⟨v.val - 1, by omega⟩, ⟨min (v.val + 1) (n - 1), by omega⟩} : Finset (Fin n)) := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset, pathGraph_adj] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hu with h1 | h2
    · right; apply Fin.ext; dsimp; omega
    · left; apply Fin.ext; dsimp; omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_le_two (a := (⟨v.val - 1, by omega⟩ : Fin n))
    (b := ⟨min (v.val + 1) (n - 1), by omega⟩)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
  omega

/-- **Counterexample to unaligned literal Lemma `lem:t2` (`main.tex:258-260`)**:
On `pathGraph 5` (`n = 5`) at speedup `c = 6`, with `M_T(0) = id`, `M_H(0) = ![0, 1, 2, 0, 1]`,
and an oblivious evolver swapping edge `s(1, 2)` at every swap tick (`t = 6, 12, ...`), iteration
`j = 1` runs over `[11, 16)` with `iterStartDist = 2`, `iterLen = 5`, and
`5 < (6 / (6 + 2)) * (2 + 5) = 21 / 4`. -/
theorem lem_t2_unaligned_counterexample :
    ∃ (n : ℕ) (hn : 0 < n) (c : ℝ) (hc : 2 ≤ c)
      (E : AdversarialEvolver (pathGraph n) (trackingAlg (pathGraph n) hn (Equiv.refl (Fin n))))
      (st₀ : ExecState (pathGraph n) (trackingAlg (pathGraph n) hn (Equiv.refl (Fin n))))
      (hinit : trackingPhase st₀ = 0) (j : ℕ),
      (iterLen (isTree_pathGraph hn) E hc st₀ hinit j : ℝ) <
        c / (c + 2) * ((iterStartDist (isTree_pathGraph hn) E hc st₀ hinit j : ℝ) + (n : ℝ)) := by
  have hn : 0 < 5 := by decide
  let hT := isTree_pathGraph hn
  let A := trackingAlg (pathGraph 5) hn (Equiv.refl (Fin 5))
  have hc : (2 : ℝ) ≤ 6 := by norm_num
  let e12 : (pathGraph 5).edgeSet := ⟨s(1, 2), by simp [pathGraph_adj]⟩
  let E : AdversarialEvolver (pathGraph 5) A := AdversarialEvolver.ofSeq fun _ ↦ e12
  let hyp0 : Fin 5 → Fin 5 := fun i ↦ if i = 3 then 0 else if i = 4 then 1 else i
  let st₀ : ExecState (pathGraph 5) A := ⟨Equiv.refl (Fin 5), hyp0, (0, 0)⟩
  have hinit : trackingPhase st₀ = 0 := by rw [trackingPhase_eq]; rfl
  refine ⟨5, hn, 6, hc, E, st₀, hinit, 1, ?_⟩
  let r := runExec hT A E 6 st₀
  have hst_ev : ∀ t : ℕ, evolverSteps (6 : ℝ) t = t / 6 := fun t ↦ by
    simpa using evolverSteps_nat (k := 6) (by decide) t
  have hstep_noswap (t : ℕ) (h0 : (t + 1) / 6 - t / 6 = 0) :
      r (t + 1) = algStep hT A (r t) := by
    change runExec hT A E 6 st₀ (t + 1) = algStep hT A (r t)
    rw [runExec_succ, tickStep_eq, hst_ev (t + 1), hst_ev t, h0, applyEvolverSwaps_zero]
  have hstep_oneswap (t : ℕ) (h1 : (t + 1) / 6 - t / 6 = 1) :
      r (t + 1) = evolverStep E (t / 6) (algStep hT A (r t)) := by
    change runExec hT A E 6 st₀ (t + 1) = evolverStep E (t / 6) (algStep hT A (r t))
    rw [runExec_succ, tickStep_eq, hst_ev (t + 1), hst_ev t, h1,
      applyEvolverSwaps_succ, applyEvolverSwaps_zero]
  let M12 : Fin 5 ≃ Fin 5 := swapLabels e12.1 (Equiv.refl (Fin 5))
  have hM12_self : swapLabels e12.1 M12 = Equiv.refl (Fin 5) := swapLabels_swapLabels e12.1 _
  have hevol_step (st : ExecState (pathGraph 5) A) (k : ℕ) :
      evolverStep E k st =
        { trueLabeling := swapLabels e12.1 st.trueLabeling
          hypLabeling := st.hypLabeling
          algState := st.algState } := by
    cases hev : evolverStep E k st
    have htr : (evolverStep E k st).trueLabeling = swapLabels e12.1 st.trueLabeling := by
      rw [evolverStep_trueLabeling, AdversarialEvolver.ofSeq_chooseEdge]
    have hh : (evolverStep E k st).hypLabeling = st.hypLabeling := evolverStep_hypLabeling ..
    have ha : (evolverStep E k st).algState = st.algState := evolverStep_algState ..
    rw [hev] at htr hh ha
    subst htr; subst hh; subst ha; rfl
  -- Helper: one `fix` tick when `st.hypLabeling st.algState.2 = st.trueLabeling st.algState.2`.
  have halg_fix (st : ExecState (pathGraph 5) A)
      (hfix : st.hypLabeling st.algState.2 = st.trueLabeling st.algState.2) :
      algStep hT A st =
        { trueLabeling := st.trueLabeling
          hypLabeling := st.hypLabeling
          algState := if hlt : st.algState.2.val + 1 < 5 then
              (st.algState.1, ⟨st.algState.2.val + 1, hlt⟩)
            else (st.algState.1 + 1, ⟨0, hn⟩) } := by
    cases hst_eq : algStep hT A st
    have htr : (algStep hT A st).trueLabeling = st.trueLabeling := algStep_trueLabeling hT A st
    have hfixB : isFixState st = true := (isFixState_eq_true_iff st).mpr hfix
    obtain ⟨hh, hph⟩ := algStep_tracking_of_fix hT st hfixB
    have ha : (algStep hT A st).algState =
        if hlt : st.algState.2.val + 1 < 5 then
          (st.algState.1, ⟨st.algState.2.val + 1, hlt⟩)
        else (st.algState.1 + 1, ⟨0, hn⟩) := by
      rw [trackingPhase_eq, trackingPhase_eq] at hph
      change (algStep hT A st).algState.1 * 5 + (algStep hT A st).algState.2.val =
        st.algState.1 * 5 + st.algState.2.val + 1 at hph
      have hlt1 := (algStep hT A st).algState.2.isLt
      have hlt2 := st.algState.2.isLt
      split_ifs with hlt
      · exact Prod.ext (by omega) (Fin.ext (by dsimp; omega))
      · exact Prod.ext (by omega) (Fin.ext (by dsimp; omega))
    rw [hst_eq] at htr hh ha
    subst htr; subst hh; subst ha; rfl
  -- Helper: one `move-right` tick when `hyp idx < true idx`.
  have halg_right (st : ExecState (pathGraph 5) A)
      (hlt : (st.hypLabeling st.algState.2).val < (st.trueLabeling st.algState.2).val) :
      algStep hT A st =
        { trueLabeling := st.trueLabeling
          hypLabeling := Function.update st.hypLabeling st.algState.2
            ⟨(st.hypLabeling st.algState.2).val + 1, by omega⟩
          algState := st.algState } := by
    cases hst_eq : algStep hT A st
    have htr := algStep_trueLabeling hT A st
    have hne : st.hypLabeling st.algState.2 ≠ st.trueLabeling st.algState.2 := by
      intro heq; rw [heq] at hlt; omega
    have hmove : isFixState st = false := by
      cases hf : isFixState st
      · rfl
      · exact absurd ((isFixState_eq_true_iff st).mp hf) hne
    obtain ⟨ha', _, hother, hdist⟩ := algStep_tracking_of_move hT st hmove
    change (algStep hT A st).algState = st.algState at ha'
    have hother' : ∀ l : Fin 5, l ≠ st.algState.2 →
        (algStep hT A st).hypLabeling l = st.hypLabeling l := fun l hl ↦ hother l hl
    let u : Fin 5 := st.hypLabeling st.algState.2
    let v : Fin 5 := (algStep hT A st).hypLabeling st.algState.2
    let w : Fin 5 := st.trueLabeling st.algState.2
    have hdist' : (pathGraph 5).dist w v + 1 = (pathGraph 5).dist w u := hdist
    have hv_valid : v = u ∨ (pathGraph 5).Adj u v := by
      change (algStep hT A st).hypLabeling st.algState.2 = st.hypLabeling st.algState.2 ∨
        (pathGraph 5).Adj (st.hypLabeling st.algState.2)
          ((algStep hT A st).hypLabeling st.algState.2)
      rw [algStep_hypLabeling]
      have hq1 : (A.query st.algState st.hypLabeling).1 = st.algState.2 := rfl
      rw [hq1, Function.update_self]
      have hmv := A.move_valid st.algState st.hypLabeling
        (treeOracle (pathGraph 5) hT st.trueLabeling (A.query st.algState st.hypLabeling).1
          (A.query st.algState st.hypLabeling).2)
      simpa only [hq1] using hmv
    have hv_eq : v = ⟨u.val + 1, by omega⟩ := by
      rw [dist_pathGraph, dist_pathGraph] at hdist'
      rcases hv_valid with heq | hadj
      · rw [heq] at hdist'; omega
      · rw [pathGraph_adj] at hadj
        exact Fin.ext (by dsimp; omega)
    have hh' : (algStep hT A st).hypLabeling =
        Function.update st.hypLabeling st.algState.2 ⟨u.val + 1, by omega⟩ := by
      funext l
      by_cases hl : l = st.algState.2
      · subst hl; simpa [Function.update_self] using hv_eq
      · simp [Function.update_of_ne hl, hother' l hl]
    rw [hst_eq] at htr hh' ha'
    subst htr; subst hh'; subst ha'; rfl
  -- Trace ticks `t = 0 .. 16` explicitly.
  have hM12_apply (x : Fin 5) : M12 x = swapSym2 s(1, 2) x := by
    dsimp only [M12]; rw [swapLabels_apply]; rfl
  have hr0 : r 0 = ⟨Equiv.refl (Fin 5), hyp0, (0, 0)⟩ := runExec_zero hT A E 6 st₀
  have hr1 : r 1 = ⟨Equiv.refl (Fin 5), hyp0, (0, 1)⟩ := by
    rw [hstep_noswap 0 (by decide), hr0, halg_fix _ (by simp [hyp0])]; rfl
  have hr2 : r 2 = ⟨Equiv.refl (Fin 5), hyp0, (0, 2)⟩ := by
    rw [hstep_noswap 1 (by decide), hr1, halg_fix _ (by simp [hyp0])]; rfl
  have hr3 : r 3 = ⟨Equiv.refl (Fin 5), hyp0, (0, 3)⟩ := by
    rw [hstep_noswap 2 (by decide), hr2, halg_fix _ (by simp [hyp0])]; rfl
  have hr4 : r 4 = ⟨Equiv.refl (Fin 5), Function.update hyp0 3 1, (0, 3)⟩ := by
    rw [hstep_noswap 3 (by decide), hr3, halg_right _ (by simp [hyp0])]; rfl
  have hr5 :
      r 5 = ⟨Equiv.refl (Fin 5), Function.update (Function.update hyp0 3 1) 3 2, (0, 3)⟩ := by
    rw [hstep_noswap 4 (by decide), hr4, halg_right _ (by simp [hyp0])]; rfl
  let hyp3 : Fin 5 → Fin 5 := fun i ↦ if i = 4 then 1 else i
  have hhyp3 : Function.update (Function.update (Function.update hyp0 3 1) 3 2) 3 3 = hyp3 := by
    funext i; fin_cases i <;> decide
  have hr6 : r 6 = ⟨M12, hyp3, (0, 3)⟩ := by
    rw [hstep_oneswap 5 (by decide), hr5, halg_right _ (by simp), hevol_step]
    congr 1
  have hr7 : r 7 = ⟨M12, hyp3, (0, 4)⟩ := by
    rw [hstep_noswap 6 (by decide), hr6, halg_fix _ (by
      dsimp; rw [hM12_apply]; simp [hyp3, swapSym2_mk, Equiv.swap_apply_def])]
    rfl
  have hM12_4 : M12 4 = 4 := by rw [hM12_apply]; simp [swapSym2_mk, Equiv.swap_apply_def]
  have hr8 : r 8 = ⟨M12, Function.update hyp3 4 2, (0, 4)⟩ := by
    rw [hstep_noswap 7 (by decide), hr7, halg_right _ (by simp [hyp3, hM12_4])]; rfl
  have hr9 : r 9 = ⟨M12, Function.update (Function.update hyp3 4 2) 4 3, (0, 4)⟩ := by
    rw [hstep_noswap 8 (by decide), hr8, halg_right _ (by simp [hM12_4])]; rfl
  have hhyp4 : Function.update (Function.update (Function.update hyp3 4 2) 4 3) 4 4 = id := by
    funext i; fin_cases i <;> decide
  have hr10 : r 10 = ⟨M12, id, (0, 4)⟩ := by
    rw [hstep_noswap 9 (by decide), hr9, halg_right _ (by simp [hM12_4])]
    congr 1
  have hr11 : r 11 = ⟨M12, id, (1, 0)⟩ := by
    rw [hstep_noswap 10 (by decide), hr10, halg_fix _ (by simp [hM12_4])]; rfl
  have hM12_0 : M12 0 = 0 := by rw [hM12_apply]; simp [swapSym2_mk, Equiv.swap_apply_def]
  have hr12 : r 12 = ⟨Equiv.refl (Fin 5), id, (1, 1)⟩ := by
    rw [hstep_oneswap 11 (by decide), hr11, halg_fix _ (by simp [hM12_0]), hevol_step]
    simp only [hM12_self]; rfl
  have hr13 : r 13 = ⟨Equiv.refl (Fin 5), id, (1, 2)⟩ := by
    rw [hstep_noswap 12 (by decide), hr12, halg_fix _ (by simp)]; rfl
  have hr14 : r 14 = ⟨Equiv.refl (Fin 5), id, (1, 3)⟩ := by
    rw [hstep_noswap 13 (by decide), hr13, halg_fix _ (by simp)]; rfl
  have hr15 : r 15 = ⟨Equiv.refl (Fin 5), id, (1, 4)⟩ := by
    rw [hstep_noswap 14 (by decide), hr14, halg_fix _ (by simp)]; rfl
  have hr16 : r 16 = ⟨Equiv.refl (Fin 5), id, (2, 0)⟩ := by
    rw [hstep_noswap 15 (by decide), hr15, halg_fix _ (by simp)]; rfl
  have hphase_eq (t : ℕ) : trackingPhase (r t) = (r t).algState.1 * 5 + (r t).algState.2.val :=
    trackingPhase_eq (r t)
  have hit1 : iterTime hT E hc st₀ hinit 1 = 11 := by
    have hge : 11 ≤ iterTime hT E hc st₀ hinit 1 := by
      by_contra hlt; push Not at hlt
      have hph := trackingPhase_phaseTime hT E hc st₀ hinit (1 * 5)
      rw [← iterTime_eq_phaseTime] at hph
      have hlt11 : iterTime hT E hc st₀ hinit 1 ≤ 10 := by omega
      have hmono := trackingPhase_runExec_mono hT E 6 st₀ hlt11
      change trackingPhase (r (iterTime hT E hc st₀ hinit 1)) ≤ trackingPhase (r 10) at hmono
      rw [hphase_eq 10, hr10] at hmono
      change trackingPhase (r (iterTime hT E hc st₀ hinit 1)) = 1 * 5 at hph
      dsimp at hmono; omega
    have hle : iterTime hT E hc st₀ hinit 1 ≤ 11 := by
      rw [iterTime_eq_phaseTime]
      refine phaseTime_le_of_eq hT E hc st₀ hinit ?_
      change trackingPhase (r 11) = 1 * 5
      rw [hphase_eq 11, hr11]; rfl
    omega
  have hit2 : iterTime hT E hc st₀ hinit 2 = 16 := by
    have hge : 16 ≤ iterTime hT E hc st₀ hinit 2 := by
      by_contra hlt; push Not at hlt
      have hph := trackingPhase_phaseTime hT E hc st₀ hinit (2 * 5)
      rw [← iterTime_eq_phaseTime] at hph
      have hlt16 : iterTime hT E hc st₀ hinit 2 ≤ 15 := by omega
      have hmono := trackingPhase_runExec_mono hT E 6 st₀ hlt16
      change trackingPhase (r (iterTime hT E hc st₀ hinit 2)) ≤ trackingPhase (r 15) at hmono
      rw [hphase_eq 15, hr15] at hmono
      change trackingPhase (r (iterTime hT E hc st₀ hinit 2)) = 2 * 5 at hph
      dsimp at hmono; omega
    have hle : iterTime hT E hc st₀ hinit 2 ≤ 16 := by
      rw [iterTime_eq_phaseTime]
      refine phaseTime_le_of_eq hT E hc st₀ hinit ?_
      change trackingPhase (r 16) = 2 * 5
      rw [hphase_eq 16, hr16]; rfl
    omega
  have hlen1 : iterLen hT E hc st₀ hinit 1 = 5 := by
    have hadd := iterTime_add_iterLen hT E hc st₀ hinit 1
    simp only [Nat.reduceAdd] at hadd
    omega
  have hD1 : iterStartDist hT E hc st₀ hinit 1 = 2 := by
    rw [iterStartDist_eq_overallDist, hit1]
    change overallDist (pathGraph 5) (r 11).trueLabeling (r 11).hypLabeling = 2
    rw [hr11, overallDist_eq_sum]
    simp only [Fin.sum_univ_five, dist_pathGraph, id_eq]
    have h0 : M12 0 = 0 := hM12_0
    have h1 : M12 1 = 2 := by rw [hM12_apply]; simp [swapSym2_mk]
    have h2 : M12 2 = 1 := by rw [hM12_apply]; simp [swapSym2_mk]
    have h3 : M12 3 = 3 := by rw [hM12_apply]; simp [swapSym2_mk, Equiv.swap_apply_def]
    have h4 : M12 4 = 4 := hM12_4
    rw [h0, h1, h2, h3, h4]
    decide
  rw [hlen1, hD1]
  norm_num

/-- Parent index `(i - 1) / 2` in a binary heap tree on `Fin (2 ^ (h + 1) - 1)`. -/
private def binParent (h : ℕ) (u : Fin (2 ^ (h + 1) - 1)) : Fin (2 ^ (h + 1) - 1) :=
  ⟨(u.val - 1) / 2, by omega⟩

/-- Complete binary tree of height `h` on `2 ^ (h + 1) - 1` vertices (maximum degree `≤ 3`). -/
private def binTree (h : ℕ) : SimpleGraph (Fin (2 ^ (h + 1) - 1)) where
  Adj u v := (u.val ≠ 0 ∧ binParent h u = v) ∨ (v.val ≠ 0 ∧ binParent h v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, hp⟩ | ⟨hu, hp⟩
    · have hv := congrArg Fin.val hp; dsimp [binParent] at hv; omega
    · have hv := congrArg Fin.val hp; dsimp [binParent] at hv; omega⟩

private instance instDecidableRelBinTreeAdj (h : ℕ) : DecidableRel (binTree h).Adj := fun u v ↦ by
  unfold binTree
  infer_instance

private theorem isTree_binTree (h : ℕ) : (binTree h).IsTree := by
  classical
  have hpos : 0 < 2 ^ (h + 1) - 1 := by
    have : 2 ≤ 2 ^ (h + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let root : Fin (2 ^ (h + 1) - 1) := ⟨0, hpos⟩
  have hne : Nonempty (Fin (2 ^ (h + 1) - 1)) := ⟨root⟩
  have : Fintype (binTree h).edgeSet := Fintype.ofFinite _
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hreach : ∀ u : Fin (2 ^ (h + 1) - 1), (binTree h).Reachable u root := by
    intro u
    induction hu : u.val using Nat.strong_induction_on generalizing u with
    | ind k ih =>
      by_cases hk : k = 0
      · have : u = root := Fin.ext (by dsimp [root]; omega)
        subst this; exact SimpleGraph.Reachable.refl _
      · have hadj : (binTree h).Adj u (binParent h u) := Or.inl ⟨by omega, rfl⟩
        have hlt : (binParent h u).val < k := by dsimp [binParent]; omega
        exact hadj.reachable.trans (ih _ hlt (binParent h u) rfl)
  refine ⟨⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩, ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hbij :
      (Finset.univ.filter fun u : Fin (2 ^ (h + 1) - 1) ↦ u ≠ root).card =
        (Finset.univ : Finset (binTree h).edgeSet).card := by
    refine Finset.card_bij
      (fun u hu ↦ ⟨s(u, binParent h u), (mem_edgeSet (G := binTree h)).mpr
        (Or.inl ⟨fun h0 ↦ (Finset.mem_filter.mp hu).2 (Fin.ext h0), rfl⟩)⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ hu₁ u₂ hu₂ heq
      have hne1 : u₁.val ≠ 0 := fun h0 ↦ (Finset.mem_filter.mp hu₁).2 (Fin.ext h0)
      have hne2 : u₂.val ≠ 0 := fun h0 ↦ (Finset.mem_filter.mp hu₂).2 (Fin.ext h0)
      have hsym : s(u₁, binParent h u₁) = s(u₂, binParent h u₂) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, _⟩ | ⟨h1, h2⟩
      · rfl
      · have hv1 := congrArg Fin.val h1
        have hv2 := congrArg Fin.val h2
        dsimp [binParent] at hv1 hv2
        omega
    · intro e _
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ u v =>
        have hadj : (binTree h).Adj u v := (mem_edgeSet (G := binTree h)).mp hes
        rcases hadj with ⟨hu, hp⟩ | ⟨hv, hp⟩
        · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ hu (congrArg Fin.val h0)⟩,
            ?_⟩
          apply Subtype.ext; dsimp; rw [hp]
        · refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ hv (congrArg Fin.val h0)⟩,
            ?_⟩
          apply Subtype.ext; dsimp; rw [hp]; exact Sym2.eq_swap
  have hcard_nonr :
      (Finset.univ.filter fun u : Fin (2 ^ (h + 1) - 1) ↦ u ≠ root).card + 1 =
        2 ^ (h + 1) - 1 := by
    have hfilt : (Finset.univ.filter fun u : Fin (2 ^ (h + 1) - 1) ↦ u ≠ root) =
        Finset.univ.erase root := by ext u; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ root), Finset.card_univ, Fintype.card_fin]
    omega
  rw [← Finset.card_univ, ← hbij]
  exact hcard_nonr

private theorem degree_binTree_le_three (h : ℕ) (u : Fin (2 ^ (h + 1) - 1)) :
    (binTree h).degree u ≤ 3 := by
  classical
  let N := 2 ^ (h + 1) - 1
  have hpos : 0 < N := by
    have : 2 ≤ 2 ^ (h + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [N]; omega
  let p : Fin N := binParent h u
  let c1 : Fin N := ⟨min (2 * u.val + 1) (N - 1), by omega⟩
  let c2 : Fin N := ⟨min (2 * u.val + 2) (N - 1), by omega⟩
  have hsub : (binTree h).neighborFinset u ⊆ ({p, c1, c2} : Finset (Fin N)) := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hv with ⟨_, hp⟩ | ⟨hv0, hp⟩
    · left; exact hp.symm
    · have hval := congrArg Fin.val hp
      dsimp [binParent] at hval
      have hv_lt : v.val < N := v.isLt
      have hcases : v.val = 2 * u.val + 1 ∨ v.val = 2 * u.val + 2 := by omega
      rcases hcases with h1 | h2
      · right; left; apply Fin.ext; dsimp [c1]; omega
      · right; right; apply Fin.ext; dsimp [c2]; omega
  have h1 := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
  have h3 : ({p, c1, c2} : Finset (Fin N)).card ≤ 3 := by
    calc
      ({p, c1, c2} : Finset (Fin N)).card
          ≤ ({c1, c2} : Finset (Fin N)).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right (Finset.card_le_two) 1
      _ = 3 := rfl
  exact h1.trans h3

private theorem dist_binTree_zero_le (h : ℕ) (hpos : 0 < 2 ^ (h + 1) - 1) :
    ∀ (d : ℕ) (u : Fin (2 ^ (h + 1) - 1)),
      u.val < 2 ^ (d + 1) - 1 → (binTree h).dist u ⟨0, hpos⟩ ≤ d := by
  intro d
  induction d with
  | zero =>
    intro u hu
    have hu0 : u = ⟨0, hpos⟩ := Fin.ext (by dsimp; omega)
    subst hu0; simp
  | succ d ih =>
    intro u hu
    by_cases hu0 : u.val = 0
    · have : u = ⟨0, hpos⟩ := Fin.ext hu0
      subst this; simp
    · have hadj : (binTree h).Adj u (binParent h u) := Or.inl ⟨hu0, rfl⟩
      have hplt : (binParent h u).val < 2 ^ (d + 1) - 1 := by
        dsimp [binParent]
        have hpow : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by ring
        omega
      have htri := (isTree_binTree h).connected.dist_triangle
        (u := u) (v := binParent h u) (w := ⟨0, hpos⟩)
      have h1 : (binTree h).dist u (binParent h u) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have h2 := ih (binParent h u) hplt
      omega

/-- **Counterexample to the `k ≥ 3` distance-layer step (`main.tex:362-367`)**:
For every constant `C : ℝ`, there exists a finite tree `T` of maximum degree `≤ 3` on `n` vertices,
a labeling pair `(M_T, M_H)`, and a vertex `v` such that `overallDist T M_T M_H ≤ 2 * n` while
`C * √n < |{l | M_H l = v}|`. Thus Corollary `cor:max` cannot be proved solely from `D = O(n)`
via distance-layer counting when `k ≥ 3`. -/
theorem cor_max_distance_layer_counterexample (C : ℝ) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
      T.IsTree ∧ (∀ v : Fin n, T.degree v ≤ 3) ∧
      ∃ (M_T : Fin n ≃ Fin n) (M_H : Fin n → Fin n) (v : Fin n),
        overallDist T M_T M_H ≤ 2 * n ∧
        C * Real.sqrt n < ((Finset.univ.filter fun l : Fin n ↦ M_H l = v).card : ℝ) := by
  let p : ℕ := max 4 (Nat.ceil (C ^ 2) + 1)
  have hp4 : 4 ≤ p := le_max_left _ _
  have h2p : 2 * p + 2 ≤ 2 ^ p := by
    have haux : ∀ q : ℕ, 4 ≤ q → 2 * q + 2 ≤ 2 ^ q := by
      intro q hq
      induction q with
      | zero => omega
      | succ q ih =>
        by_cases hq4 : q = 3
        · subst hq4; norm_num
        · have ih' := ih (by omega)
          have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
          omega
    exact haux p hp4
  let d : ℕ := 2 ^ p
  let h : ℕ := d + p
  let n : ℕ := 2 ^ (h + 1) - 1
  have hn_pos : 0 < n := by
    have : 2 ≤ 2 ^ (h + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [n]; omega
  let w : ℕ := 2 ^ (d + 1) - 1
  have hw_le_n : w ≤ n := by
    have : 2 ^ (d + 1) ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by dsimp [h]; omega)
    dsimp [w, n]; omega
  let root : Fin n := ⟨0, hn_pos⟩
  let M_H : Fin n → Fin n := fun l ↦ if l.val < w then root else l
  refine ⟨n, binTree h, instDecidableRelBinTreeAdj h, isTree_binTree h, degree_binTree_le_three h,
    Equiv.refl (Fin n), M_H, root, ?_, ?_⟩
  · -- `overallDist (binTree h) id M_H ≤ 2 * n`.
    rw [overallDist_eq_sum]
    have hterm : ∀ l : Fin n,
        (binTree h).dist ((Equiv.refl (Fin n)) l) (M_H l) ≤ if l.val < w then d else 0 := by
      intro l
      dsimp only [Equiv.refl_apply, M_H]
      split_ifs with hlt
      · exact dist_binTree_zero_le h hn_pos d l hlt
      · simp
    have hsum_le :
        (∑ l : Fin n, (binTree h).dist ((Equiv.refl (Fin n)) l) (M_H l)) ≤ w * d := by
      calc
        (∑ l : Fin n, (binTree h).dist ((Equiv.refl (Fin n)) l) (M_H l))
            ≤ ∑ l : Fin n, (if l.val < w then d else 0) := Finset.sum_le_sum fun l _ ↦ hterm l
        _ = (Finset.univ.filter fun l : Fin n ↦ l.val < w).card * d := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        _ = w * d := by
              congr 1
              have hcard : (Finset.univ.filter fun l : Fin n ↦ l.val < w).card =
                  (Finset.range w).card := by
                refine Finset.card_bij (fun l _ ↦ l.val) ?_ ?_ ?_
                · intro l hl; exact Finset.mem_range.mpr (Finset.mem_filter.mp hl).2
                · intro l₁ _ l₂ _ hval; exact Fin.ext hval
                · intro k hk
                  have hklt : k < w := Finset.mem_range.mp hk
                  exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩, rfl⟩
              rw [hcard, Finset.card_range]
    have hwd : w * d ≤ 2 * n := by
      have hpow : 2 ^ (d + 1) * 2 ^ p = 2 ^ (h + 1) := by
        dsimp [h]; rw [← pow_add]; congr 1; omega
      have h1 : w * d ≤ 2 ^ (d + 1) * 2 ^ p := Nat.mul_le_mul_right d (Nat.sub_le _ _)
      have h2 : 2 ^ (h + 1) ≤ 2 * n := by dsimp [n]; omega
      omega
    exact hsum_le.trans hwd
  · -- `C * √n < |{l | M_H l = root}|`.
    have hcard_ge : w ≤ (Finset.univ.filter fun l : Fin n ↦ M_H l = root).card := by
      have hsub : (Finset.univ.filter fun l : Fin n ↦ l.val < w) ⊆
          Finset.univ.filter fun l : Fin n ↦ M_H l = root := by
        intro l hl
        have hlt : l.val < w := (Finset.mem_filter.mp hl).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [M_H, hlt]⟩
      have hcard_w : (Finset.univ.filter fun l : Fin n ↦ l.val < w).card = w := by
        have h1 : (Finset.univ.filter fun l : Fin n ↦ l.val < w).card = (Finset.range w).card := by
          refine Finset.card_bij (fun l _ ↦ l.val) ?_ ?_ ?_
          · intro l hl; exact Finset.mem_range.mpr (Finset.mem_filter.mp hl).2
          · intro l₁ _ l₂ _ hval; exact Fin.ext hval
          · intro k hk
            have hklt : k < w := Finset.mem_range.mp hk
            exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩, rfl⟩
        rw [h1, Finset.card_range]
      rw [← hcard_w]
      exact Finset.card_le_card hsub
    have hw_ge_2d : 2 ^ d ≤ w := by
      have h1 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      dsimp [w]; omega
    have hw_pos : (0 : ℝ) < (w : ℝ) := by
      have : 0 < w := by
        have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        omega
      positivity
    by_cases hC0 : C ≤ 0
    · have h1 : C * Real.sqrt n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 (Real.sqrt_nonneg _)
      have h2 : (w : ℝ) ≤ ((Finset.univ.filter fun l : Fin n ↦ M_H l = root).card : ℝ) := by
        exact_mod_cast hcard_ge
      linarith
    · push Not at hC0
      have hCsq_lt : C ^ 2 < (2 ^ (p + 1) : ℝ) := by
        have h1 : C ^ 2 ≤ (Nat.ceil (C ^ 2) : ℝ) := Nat.le_ceil _
        have h2 : Nat.ceil (C ^ 2) < p := by dsimp [p]; omega
        have h3 : (p : ℝ) < (2 ^ (p + 1) : ℝ) := by
          have : p < 2 ^ (p + 1) := by
            have : 2 ^ (p + 1) = 2 * 2 ^ p := by ring
            omega
          exact_mod_cast this
        have h2R : (Nat.ceil (C ^ 2) : ℝ) < (p : ℝ) := by exact_mod_cast h2
        linarith
      have hpow_nat : 2 ^ (p + 1) * 2 ^ (h + 1) ≤ (2 ^ d) ^ 2 := by
        rw [← pow_add, ← pow_mul]
        refine Nat.pow_le_pow_right (by decide) ?_
        dsimp [h, d]; omega
      have hsq_lt : C ^ 2 * (n : ℝ) < (w : ℝ) ^ 2 := by
        have hn_lt : (n : ℝ) < (2 ^ (h + 1) : ℝ) := by
          have : n < 2 ^ (h + 1) := by dsimp [n]; omega
          exact_mod_cast this
        have hpowR : (2 ^ (p + 1) : ℝ) * (2 ^ (h + 1) : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast hpow_nat
        have hwR : ((2 ^ d : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_ge_2d
        have hwsq : ((2 ^ d : ℕ) : ℝ) ^ 2 ≤ (w : ℝ) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (2 ^ d)]
        have hmul : C ^ 2 * (n : ℝ) < (2 ^ (p + 1) : ℝ) * (2 ^ (h + 1) : ℝ) := by
          have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
          have hC2 : (0 : ℝ) < C ^ 2 := by positivity
          calc
            C ^ 2 * (n : ℝ) < C ^ 2 * (2 ^ (h + 1) : ℝ) :=
              mul_lt_mul_of_pos_left hn_lt hC2
            _ < (2 ^ (p + 1) : ℝ) * (2 ^ (h + 1) : ℝ) :=
              mul_lt_mul_of_pos_right hCsq_lt (by positivity)
        linarith
      have hsqrt_lt : C * Real.sqrt n < (w : ℝ) := by
        have hprod : (C * Real.sqrt n) ^ 2 = C ^ 2 * (n : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        nlinarith [Real.sqrt_nonneg n]
      have hcardR : (w : ℝ) ≤ ((Finset.univ.filter fun l : Fin n ↦ M_H l = root).card : ℝ) := by
        exact_mod_cast hcard_ge
      linarith

end Counterexamples

section NonVacuity

/-- Joint non-vacuity witness for `adversarial_evolver_steady_state_dist` (Theorem `thm:fin2`) on a
non-degenerate tree (`pathGraph 4`, `n = 4 ≥ 2`) at speedup `c = 3`. -/
theorem nonvacuity_adversarial_steady_state :
    ∃ (z : ℕ), ∀ j : ℕ, z < j →
      let hT := isTree_pathGraph (by decide : 0 < 4)
      let A := trackingAlg (pathGraph 4) (by decide) (Equiv.refl (Fin 4))
      let e0 : (pathGraph 4).edgeSet := ⟨s(0, 1), by simp [pathGraph_adj]⟩
      let E := AdversarialEvolver.ofSeq (A := A) fun _ ↦ e0
      let st₀ : ExecState (pathGraph 4) A := ⟨Equiv.refl (Fin 4), id, (0, 0)⟩
      (iterStartDist hT E (by norm_num : (2 : ℝ) ≤ 3) st₀ (by rw [trackingPhase_eq]; rfl) j : ℝ) ≤
        (1 + 4 / (3 - 2 : ℝ)) * 4 + 4 * 3 / (3 - 2) := by
  let hT := isTree_pathGraph (by decide : 0 < 4)
  let A := trackingAlg (pathGraph 4) (by decide) (Equiv.refl (Fin 4))
  let e0 : (pathGraph 4).edgeSet := ⟨s(0, 1), by simp [pathGraph_adj]⟩
  let E := AdversarialEvolver.ofSeq (A := A) fun _ ↦ e0
  let st₀ : ExecState (pathGraph 4) A := ⟨Equiv.refl (Fin 4), id, (0, 0)⟩
  simpa using adversarial_evolver_steady_state_dist hT (by decide : 0 < 4)
    (Fintype.card_fin 4) (Equiv.refl (Fin 4)) (by norm_num : (2 : ℝ) < 3) E st₀
    (by rw [trackingPhase_eq]; rfl)

/-- Joint non-vacuity witness for `random_evolver_steady_state_dist` (Theorem `thm:fin1`) and
`max_labels_at_vertex_bound` (Corollary `cor:max`) on a non-degenerate path graph `pathGraph n`
with `n ≥ 2`. -/
theorem nonvacuity_random_evolver_and_cor_max :
    ∃ (n : ℕ) (hn : 2 ≤ n) (C α : ℝ), 0 < C ∧ 0 < α ∧
      ∃ (j M : ℕ) (e₀ : (pathGraph n).edgeSet) (_ : Fintype (pathGraph n).edgeSet)
        (_ : Nonempty (pathGraph n).edgeSet),
        let hT := isTree_pathGraph (by omega : 0 < n)
        let A := trackingAlg (pathGraph n) (by omega) (Equiv.refl (Fin n))
        let st₀ : ExecState (pathGraph n) A := ⟨Equiv.refl (Fin n), id, (0, ⟨0, by omega⟩)⟩
        ((Cslib.Probability.PMF.uniformOfFintype (Fin M → (pathGraph n).edgeSet)).toOuterMeasure
            {f |
              let E := AdversarialEvolver.ofSeq (A := A) (extendSwaps e₀ f)
              C * (n : ℝ) < (iterStartDist hT E (le_refl 2) st₀
                (by rw [trackingPhase_eq]; simp [st₀]) j : ℝ)}).toReal ≤
          Real.exp (-α * (n : ℝ)) := by
  classical
  obtain ⟨C, α, N₀, z, hC0, hα0, hmain⟩ := random_evolver_steady_state_dist 2
  let n : ℕ := max N₀ 2
  have hn2 : 2 ≤ n := le_max_right _ _
  have hnN : N₀ ≤ n := le_max_left _ _
  let e₀ : (pathGraph n).edgeSet := ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pathGraph_adj]⟩
  have hfe : Fintype (pathGraph n).edgeSet := Fintype.ofFinite _
  have hne : Nonempty (pathGraph n).edgeSet := ⟨e₀⟩
  let j : ℕ := z n + 1
  let M : ℕ := (j + 1) * n ^ 2
  refine ⟨n, hn2, C, α, hC0, hα0, j, M, e₀, hfe, hne, ?_⟩
  exact hmain (isTree_pathGraph (by omega : 0 < n)) (by omega) (Fintype.card_fin n) hnN
    (degree_pathGraph_le_two n) (Equiv.refl (Fin n))
    ⟨Equiv.refl (Fin n), id, (0, ⟨0, by omega⟩)⟩
    (by rw [trackingPhase_eq]; simp) e₀ j M (Nat.lt_succ_self _) le_rfl

/-- Joint non-vacuity witness for `distance_lower_bound` (Theorem `thm:lower_bound`) on a
non-degenerate path graph `pathGraph n` (`n ≥ 2`) with `c = 2` and `trackingAlg`. -/
theorem nonvacuity_distance_lower_bound :
    ∃ (n : ℕ) (_ : 2 ≤ n) (γ α : ℝ), 0 < γ ∧ 0 < α ∧
      ∃ (t M : ℕ) (e₀ : (pathGraph n).edgeSet) (_ : Fintype (pathGraph n).edgeSet)
        (_ : Nonempty (pathGraph n).edgeSet),
        let hT := isTree_pathGraph (by omega : 0 < n)
        let A := trackingAlg (pathGraph n) (by omega) (Equiv.refl (Fin n))
        let st₀ : ExecState (pathGraph n) A := ⟨Equiv.refl (Fin n), id, (0, ⟨0, by omega⟩)⟩
        ((Cslib.Probability.PMF.uniformOfFintype (Fin M → (pathGraph n).edgeSet)).toOuterMeasure
            {f |
              let E := AdversarialEvolver.ofSeq (A := A) (extendSwaps e₀ f)
              (overallDist (pathGraph n) (runExec hT A E 2 st₀ t).trueLabeling
                (runExec hT A E 2 st₀ t).hypLabeling : ℝ) < γ * (n : ℝ)}).toReal ≤
          Real.exp (-α * (n : ℝ)) := by
  classical
  obtain ⟨γ, α, N₀, t₀, hγ0, hα0, hmain⟩ := distance_lower_bound 2 (by norm_num : (1 : ℝ) ≤ 2)
  let n : ℕ := max N₀ 2
  have hn2 : 2 ≤ n := le_max_right _ _
  have hnN : N₀ ≤ n := le_max_left _ _
  let e₀ : (pathGraph n).edgeSet := ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pathGraph_adj]⟩
  have hfe : Fintype (pathGraph n).edgeSet := Fintype.ofFinite _
  have hne : Nonempty (pathGraph n).edgeSet := ⟨e₀⟩
  let t : ℕ := t₀ n
  let M : ℕ := evolverSteps (2 : ℝ) t
  refine ⟨n, hn2, γ, α, hγ0, hα0, t, M, e₀, hfe, hne, ?_⟩
  exact hmain (isTree_pathGraph (by omega : 0 < n)) (Fintype.card_fin n) hnN
    (degree_pathGraph_le_two n) (trackingAlg (pathGraph n) (by omega) (Equiv.refl (Fin n)))
    ⟨Equiv.refl (Fin n), id, (0, ⟨0, by omega⟩)⟩ e₀ t M le_rfl le_rfl

/-- Joint non-vacuity witness for `speedup_lower_bound` (Theorem `thm:twominus`) at `δ = 1 / 2`
(`c = 3 / 2`) instantiated with `trackingAlg`. -/
theorem nonvacuity_speedup_lower_bound :
    ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∃ (hn2 : 2 ≤ n),
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : SimpleGraph V) (hT : T.IsTree)
        (_ : Fintype.card V = n) (sw : ℕ → T.edgeSet) (enum : Fin n ≃ V) (t : ℕ),
        let A := trackingAlg T (by omega) enum
        let st₀ : ExecState T A := ⟨Equiv.refl V, id, (0, ⟨0, by omega⟩)⟩
        0 < t ∧
        C * (n : ℝ) ^ 2 ≤
          (overallDist T
            (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - (1 / 2 : ℝ)) st₀ t).trueLabeling
            (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - (1 / 2 : ℝ)) st₀ t).hypLabeling :
              ℝ) := by
  obtain ⟨C, N₀, hC0, hmain⟩ := speedup_lower_bound (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let n : ℕ := max N₀ 2
  have hn2 : 2 ≤ n := le_max_right _ _
  obtain ⟨V, hFV, hDV, T, hT, hcard, sw, hall⟩ := hmain 0 n (le_max_left _ _)
  let enum : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let A : ClassCAlgorithm (L := V) T := trackingAlg T (by omega) enum
  let st₀ : ExecState T A := ⟨Equiv.refl V, id, (0, ⟨0, by omega⟩)⟩
  obtain ⟨t, ht0, hdist⟩ := hall A st₀
  exact ⟨C, n, hC0, hn2, V, hFV, hDV, T, hT, hcard, sw, enum, t, ht0, hdist⟩

end NonVacuity

end Papers.arxiv_2203_16264

end
