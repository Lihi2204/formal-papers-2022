module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Roychoudhury, Jatin Yadav,
   "Efficient Algorithms for Sorting in Trees", arXiv:2205.15912,
   https://arxiv.org/abs/2205.15912. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15912.SeparatorDNC

import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: An `O(dn log n + n log² n)` Algorithm (`GET-CENTROID` and `GET-EDGES`)

This module formalizes Section 4 (L258–L334) of *Efficient Algorithms for Sorting in Trees*
(`arXiv:2205.15912`), entirely under standard Lean axioms:

- **`loopSuccProb_sample_ofFreeM`** and **`uniformIndexPMF`**: reusable success-probability and
  uniform-index sampling helpers for Las Vegas `repeatUntil` loops.
- **`GET-CENTROID` (Section 4, L260–L290)**: `getCentroidStepProg`, `getCentroidIterProg`,
  `getCentroidProg`, and Lemma L283–L290 (`getCentroidProg_spec`: probability-1 unique centroid in
  `O(dn + n log n)` expected worst-case time and query complexity).
- **`GET-EDGES` (Section 4, L293–L334)**: `getEdgesProg` and Lemma L321–L334 (`getEdgesProg_spec`:
  probability-1 exact `treeEdges H` in `O(dn log n + n log² n)` expected worst-case time and query
  complexity).
-/

public section

namespace Papers.arxiv_2205_15912

open scoped ENNReal BigOperators
open Cslib Cslib.Probability.PMF

/-! ## 1. Success Probability and Uniform Index Helpers -/

section Helpers

/-- Elementary lower bound `1 / 2 ≤ Real.log 2` (used for explicit `log₂` constants). -/
theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.log ((1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  rw [one_div, Real.log_inv] at h1
  linarith

/-- Finite sum commutes with `tsum` in `ℝ≥0∞`. -/
private theorem tsum_finset_sum_ennreal {ι κ : Type*} (s : Finset κ) (f : ι → κ → ℝ≥0∞) :
    (∑' a : ι, ∑ b ∈ s, f a b) = ∑ b ∈ s, ∑' a : ι, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    rw [tsum_add, ih]

/-- Exact success probability of a single `.sample d fun r ↦ .ofFreeM (p r)` loop iteration. -/
theorem loopSuccProb_sample_ofFreeM {α γ β : Type} [Fintype γ] (O : α → α → CompResult)
    (d : PMF γ) (p : γ → FreeM (TimedCompQuery α) (β × Bool)) :
    loopSuccProb (evalDist O (.sample d fun r ↦ .ofFreeM (p r))) =
      ∑ r : γ, if ((p r).eval (TimedCompQuery.oracleOf O)).2 = true then d r else 0 := by
  classical
  have hdist : evalDist O (.sample d fun r ↦ .ofFreeM (p r)) =
      PMF.bind d fun r ↦ PMF.pure (some ((p r).eval (TimedCompQuery.oracleOf O),
        timedQueryCount O (p r), timedTimeCost O (p r) + 1)) := by
    rw [evalDist_sample]
    refine congrArg (PMF.bind d) (funext fun r ↦ ?_)
    rw [evalDist_ofFreeM]
    ext y
    rw [PMF.map_apply, tsum_eq_single (some ((p r).eval (TimedCompQuery.oracleOf O),
      timedQueryCount O (p r), timedTimeCost O (p r)))]
    · simp [PMF.pure_apply]
    · intro x hx; simp [PMF.pure_apply, hx]
  rw [loopSuccProb_eq_tsum, hdist]
  have hterm : ∀ (b : β) (q t : ℕ),
      (PMF.bind d fun r ↦ PMF.pure (some ((p r).eval (TimedCompQuery.oracleOf O),
        timedQueryCount O (p r), timedTimeCost O (p r) + 1))) (some ((b, true), q, t)) =
      ∑ r : γ, if (p r).eval (TimedCompQuery.oracleOf O) = (b, true) ∧
          timedQueryCount O (p r) = q ∧ timedTimeCost O (p r) + 1 = t then d r else 0 := by
    intro b q t
    rw [PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [PMF.pure_apply, Option.some.injEq, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
    by_cases h : (p r).eval (TimedCompQuery.oracleOf O) = (b, true) ∧
        timedQueryCount O (p r) = q ∧ timedTimeCost O (p r) + 1 = t
    · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩]
  simp_rw [hterm, tsum_finset_sum_ennreal]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  set ev := (p r).eval (TimedCompQuery.oracleOf O)
  by_cases htr : ev.2 = true
  · rw [ite_eq_left htr]
    rw [tsum_eq_single ev.1]
    · rw [tsum_eq_single (timedQueryCount O (p r))]
      · rw [tsum_eq_single (timedTimeCost O (p r) + 1)]
        · have heq : ev = (ev.1, true) := Prod.ext rfl htr
          exact ite_eq_left ⟨heq, rfl, rfl⟩
        · intro t ht; exact ite_eq_right fun h ↦ ht h.2.2.symm
      · intro q hq
        rw [tsum_eq_zero_iff]
        intro t
        exact ite_eq_right fun h ↦ hq h.2.1.symm
    · intro b hb
      rw [tsum_eq_zero_iff]
      intro q
      rw [tsum_eq_zero_iff]
      intro t
      exact ite_eq_right fun h ↦ hb (congrArg Prod.fst h.1).symm
  · rw [ite_eq_right htr]
    rw [tsum_eq_zero_iff]
    intro b
    rw [tsum_eq_zero_iff]
    intro q
    rw [tsum_eq_zero_iff]
    intro t
    exact ite_eq_right fun h ↦ htr (congrArg Prod.snd h.1)

/-- Uniform distribution on `Fin xs.length` for a nonempty list `xs`. -/
noncomputable def uniformIndexPMF {α : Type} (xs : List α) (hne : xs ≠ []) : PMF (Fin xs.length) :=
  PMF.ofFintype (fun _ ↦ (xs.length : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : xs.length ≠ 0 := (List.length_pos_of_ne_nil hne).ne'
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _))

theorem uniformIndexPMF_apply {α : Type} (xs : List α) (hne : xs ≠ []) (i : Fin xs.length) :
    uniformIndexPMF xs hne i = (xs.length : ℝ≥0∞)⁻¹ := by
  simp [uniformIndexPMF]

end Helpers

/-! ## 2. Algorithm `GET-CENTROID` (Section 4, L260–L290) -/

section GetCentroid

/-- Deterministic body of one iteration of `GET-CENTROID` (Section 4, L272–L278) given a sampled
element `x ∈ xs`. -/
def getCentroidStepProg {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    FreeM (TimedCompQuery α) (α × Bool) := do
  let ancPair ← partitionAncestorsProg x xs
  let Y := ancPair.1
  let Ysorted ← sortChainDescProg Y
  let ask : ℕ → FreeM (TimedCompQuery α) Bool := fun j ↦
    if h : j < Ysorted.length then do
      let sz ← countSubtreeInProg Ysorted[j] xs
      pure (decide (xs.length ≤ 2 * sz))
    else pure false
  let idx ← lastIndexTrueProg ask Ysorted.length
  let t := if h : idx < Ysorted.length then Ysorted[idx] else x
  let ok ← isCentroidProg xs t
  pure (t, ok)

/-- One randomized iteration of `GET-CENTROID`: pick `x` uniformly from `xs` and run
`getCentroidStepProg xs x`. -/
noncomputable def getCentroidIterProg {α : Type} [DecidableEq α] (xs : List α) (hne : xs ≠ []) :
    RandProg α (α × Bool) :=
  RandProg.sample (uniformIndexPMF xs hne) fun i ↦
    RandProg.ofFreeM (getCentroidStepProg xs xs[i.1])

/-- **Algorithm `GET-CENTROID` (Section 4, L260–L281)**: Las Vegas algorithm finding the unique
centroid of a single-rooted tree `H` in expected `O(dn + n log n)` time and queries. -/
noncomputable def getCentroidProg {α : Type} [DecidableEq α] (xs : List α) (hne : xs ≠ []) :
    RandProg α α :=
  RandProg.repeatUntil (getCentroidIterProg xs hne) RandProg.pure

private theorem getCentroidStepProg_spec {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (hT : IsTreePoset α) {H : Finset α} (hSR : SingleRooted H)
    {xs : List α} (hnd : xs.Nodup) (hxs : xs.toFinset = H) {x : α} (hxH : x ∈ H) :
    let res := (getCentroidStepProg xs x).eval (TimedCompQuery.oracleOf compOracleFn)
    (res.2 = true ↔ IsCentroid H res.1) ∧
    (∀ c, IsCentroid H c → x ≤ c → res.1 = c ∧ res.2 = true) ∧
    timedTimeCost compOracleFn (getCentroidStepProg xs x) ≤
      (2 * maxTreeDeg H + 4) * H.card + H.card * (Nat.clog 2 H.card + Nat.log 2 H.card) := by
  have hlen_xs : xs.length = H.card := (List.toFinset_card_of_nodup hnd).symm.trans (by rw [hxs])
  obtain ⟨r, hrH, hrTop⟩ := singleRooted_iff_exists_top.mp hSR
  set Y := ((partitionAncestorsProg x xs).eval (TimedCompQuery.oracleOf compOracleFn)).1
  have hndY : Y.Nodup := (nodup_eval_partitionAncestorsProg x hnd).1
  have hYmem : ∀ y, y ∈ Y ↔ y ∈ H ∧ x ≤ y := fun y ↦ by
    simp only [Y, mem_eval_partitionAncestorsProg_fst, ← hxs, List.mem_toFinset]
  have hYchain : ∀ a ∈ Y, ∀ b ∈ Y, a ≤ b ∨ b ≤ a := fun a ha b hb ↦
    hT.le_ancestors_comparable (hYmem a |>.mp ha).2 (hYmem b |>.mp hb).2
  set Ysorted := (sortChainDescProg Y).eval (TimedCompQuery.oracleOf compOracleFn)
  have hperm : Ysorted.Perm Y := eval_sortChainDescProg_perm compOracleFn Y
  have hpw : Ysorted.Pairwise (fun a b ↦ b < a) :=
    eval_sortChainDescProg_strictPairwise hndY hYchain
  have hYsorted_mem : ∀ y, y ∈ Ysorted ↔ y ∈ H ∧ x ≤ y := fun y ↦ by
    rw [hperm.mem_iff, hYmem]
  have hrIn : r ∈ Ysorted := (hYsorted_mem r).mpr ⟨hrH, hrTop x hxH⟩
  have hYpos : 0 < Ysorted.length := List.length_pos_of_mem hrIn
  have hYle : Ysorted.length ≤ H.card := by
    have hYlen : Y.length ≤ xs.length := by
      have := length_eval_partitionAncestorsProg_add x xs
      dsimp only [Y]
      omega
    rw [hperm.length_eq, ← hlen_xs]
    exact hYlen
  have hY0 : Ysorted[0] = r := by
    obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hrIn
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hjEq
    · have hlt : Ysorted[j] < Ysorted[0] := (List.pairwise_iff_getElem.mp hpw) 0 j hYpos hj hjpos
      rw [hjEq] at hlt
      have h0H : Ysorted[0] ∈ H := ((hYsorted_mem Ysorted[0]).mp (List.getElem_mem hYpos)).1
      exact absurd hlt (not_lt_of_ge (hrTop _ h0H))
  let ask : ℕ → FreeM (TimedCompQuery α) Bool := fun j ↦
    if h : j < Ysorted.length then do
      let sz ← countSubtreeInProg Ysorted[j] xs
      pure (decide (xs.length ≤ 2 * sz))
    else pure false
  have hask_eval : ∀ (j : ℕ) (hj : j < Ysorted.length),
      (ask j).eval (TimedCompQuery.oracleOf compOracleFn) =
        decide (H.card ≤ 2 * (subtree H Ysorted[j]).card) := by
    intro j hj
    dsimp only [ask]
    rw [dite_eq_left hj, FreeM.eval_bind, FreeM.eval_pure, eval_countSubtreeInProg_eq_card _ hnd,
      hxs, hlen_xs]
  have hask0 : (ask 0).eval (TimedCompQuery.oracleOf compOracleFn) = true := by
    rw [hask_eval 0 hYpos, hY0, decide_eq_true_eq]
    have hsub_r : subtree H r = H := by
      ext z; simp only [mem_subtree]; exact ⟨And.left, fun hz ↦ ⟨hz, hrTop z hz⟩⟩
    rw [hsub_r]; omega
  have hask_mono : ∀ m m', m ≤ m' → m' < Ysorted.length →
      (ask m').eval (TimedCompQuery.oracleOf compOracleFn) = true →
      (ask m).eval (TimedCompQuery.oracleOf compOracleFn) = true := by
    intro m m' hmm' hm' htrue
    have hm : m < Ysorted.length := lt_of_le_of_lt hmm' hm'
    rw [hask_eval m' hm', decide_eq_true_eq] at htrue
    rw [hask_eval m hm, decide_eq_true_eq]
    have hle : Ysorted[m'] ≤ Ysorted[m] := by
      rcases eq_or_lt_of_le hmm' with rfl | hlt
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hpw) m m' hm hm' hlt)
    have hcard_le := Finset.card_le_card (subtree_mono (H := H) hle)
    omega
  set idx := (lastIndexTrueProg ask Ysorted.length).eval (TimedCompQuery.oracleOf compOracleFn)
  obtain ⟨hidx_lt, hidx_true, hidx_false⟩ :=
    eval_lastIndexTrueProg_spec compOracleFn ask hYpos hask0 hask_mono
  set t := Ysorted[idx]
  have htH : t ∈ H := ((hYsorted_mem t).mp (List.getElem_mem hidx_lt)).1
  obtain ⟨hok_iff, hok_cost⟩ := isCentroidProg_spec hT htH hnd hxs
  have heval_eq : (getCentroidStepProg xs x).eval (TimedCompQuery.oracleOf compOracleFn) =
      (t, (isCentroidProg xs t).eval (TimedCompQuery.oracleOf compOracleFn)) := by
    dsimp only [getCentroidStepProg]
    rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind]
    change (isCentroidProg xs (if h : idx < Ysorted.length then Ysorted[idx] else x) >>= fun ok ↦
        pure (if h : idx < Ysorted.length then Ysorted[idx] else x, ok)).eval
      (TimedCompQuery.oracleOf compOracleFn) = _
    rw [dite_eq_left hidx_lt, FreeM.eval_bind, FreeM.eval_pure]
  rw [heval_eq]
  refine ⟨hok_iff, ?_, ?_⟩
  · intro c hc hxc
    have hcIn : c ∈ Ysorted := (hYsorted_mem c).mpr ⟨hc.1, hxc⟩
    obtain ⟨j₀, hj₀, hj₀Eq⟩ := List.getElem_of_mem hcIn
    have hj₀_true : (ask j₀).eval (TimedCompQuery.oracleOf compOracleFn) = true := by
      rw [hask_eval j₀ hj₀, hj₀Eq, decide_eq_true_eq]
      exact hc.2.1
    have hj₀_le : j₀ ≤ idx := by
      by_contra hlt
      push Not at hlt
      have hf := hidx_false j₀ hlt hj₀
      rw [hj₀_true] at hf
      exact Bool.noConfusion hf
    have hidx_le : idx ≤ j₀ := by
      by_contra hlt
      push Not at hlt
      have hlt_elem : Ysorted[idx] < Ysorted[j₀] :=
        (List.pairwise_iff_getElem.mp hpw) j₀ idx hj₀ hidx_lt hlt
      rw [hj₀Eq] at hlt_elem
      have hsmall := card_subtree_lt_half_of_lt_pseudoCentroid hT hc.isPseudoCentroid htH hlt_elem
      rw [hask_eval idx hidx_lt, decide_eq_true_eq] at hidx_true
      dsimp only [t] at hsmall
      omega
    have heq_idx : idx = j₀ := le_antisymm hidx_le hj₀_le
    have htc : t = c := by
      dsimp only [t]
      simpa [heq_idx] using hj₀Eq
    exact ⟨htc, hok_iff.mpr (htc ▸ hc)⟩
  · dsimp only [getCentroidStepProg]
    rw [timedTimeCost_bind, timedTimeCost_partitionAncestorsProg]
    rw [timedTimeCost_bind]
    have hc_sort : timedTimeCost compOracleFn (sortChainDescProg Y) ≤
        H.card * Nat.clog 2 H.card := by
      calc timedTimeCost compOracleFn (sortChainDescProg Y)
          ≤ Y.length * Nat.clog 2 Y.length := timedTimeCost_sortChainDescProg_le _ Y
        _ = Ysorted.length * Nat.clog 2 Ysorted.length := by rw [hperm.length_eq]
        _ ≤ H.card * Nat.clog 2 H.card :=
            Nat.mul_le_mul hYle (Nat.clog_mono_right 2 hYle)
    rw [timedTimeCost_bind]
    have hc_bs : timedTimeCost compOracleFn (lastIndexTrueProg ask Ysorted.length) ≤
        H.card * (Nat.log 2 H.card + 1) := by
      have h1 := timedTimeCost_lastIndexTrueProg_le compOracleFn ask (c := H.card)
        (n := Ysorted.length) (fun m hm ↦ by
          dsimp only [ask]
          rw [dite_eq_left hm, timedTimeCost_bind, timedTimeCost_countSubtreeInProg,
            timedTimeCost_pure, add_zero, hlen_xs])
      exact h1.trans (Nat.mul_le_mul_left H.card
        (Nat.add_le_add_right (Nat.log_mono_right hYle) 1))
    change xs.length + (timedTimeCost compOracleFn (sortChainDescProg Y) +
        (timedTimeCost compOracleFn (lastIndexTrueProg ask Ysorted.length) +
          timedTimeCost compOracleFn
            (isCentroidProg xs (if h : idx < Ysorted.length then Ysorted[idx] else x) >>= fun ok ↦
              pure (if h : idx < Ysorted.length then Ysorted[idx] else x, ok)))) ≤ _
    rw [dite_eq_left hidx_lt, timedTimeCost_bind, timedTimeCost_pure, add_zero]
    rw [hlen_xs]
    have hmul_sum : H.card * (Nat.log 2 H.card + 1) = H.card * Nat.log 2 H.card + H.card := by ring
    have hmul_dist : H.card * (Nat.clog 2 H.card + Nat.log 2 H.card) =
        H.card * Nat.clog 2 H.card + H.card * Nat.log 2 H.card := by ring
    have hlin : H.card + (H.card + (2 * maxTreeDeg H + 2) * H.card) =
        (2 * maxTreeDeg H + 4) * H.card := by ring
    dsimp only [t] at hok_cost
    omega

/-- **Lemma (Section 4, L283–L290)**: `GET-CENTROID` terminates with probability 1, returns the
unique centroid of any single-rooted tree `H`, and has worst-case expected time and query
complexity at most `16 * (d * n + n * log n)` (`O(dn + n log n)`). -/
theorem getCentroidProg_spec {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (hT : IsTreePoset α) {H : Finset α} (hSR : SingleRooted H)
    {xs : List α} (hnd : xs.Nodup) (hxs : xs.toFinset = H) (hne : xs ≠ []) :
    evalDist compOracleFn (getCentroidProg xs hne) none = 0 ∧
    (∀ c q t, some (c, q, t) ∈ (evalDist compOracleFn (getCentroidProg xs hne)).support →
      IsCentroid H c) ∧
    expectedTime compOracleFn (getCentroidProg xs hne) ≤
      ENNReal.ofReal (16 * ((maxTreeDeg H : ℝ) * H.card + H.card * Real.log H.card)) := by
  classical
  subst hxs
  have hlen_xs : xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  have hHpos : 1 ≤ xs.toFinset.card := Finset.card_pos.mpr hSR.nonempty
  have hdpos : 1 ≤ maxTreeDeg xs.toFinset := hSR.maxTreeDeg_pos
  obtain ⟨c, hcCent, _⟩ := existsUnique_centroid hT hSR
  have hbody_none : evalDist compOracleFn (getCentroidIterProg xs hne) none = 0 :=
    evalDist_sample_none_eq_zero _ _ _ fun _ _ ↦ evalDist_ofFreeM_none_eq_zero _ _
  have hhalf_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hsucc_ge : (1 / 2 : ℝ≥0∞) ≤
      loopSuccProb (evalDist compOracleFn (getCentroidIterProg xs hne)) := by
    rw [getCentroidIterProg, loopSuccProb_sample_ofFreeM]
    let S : Finset (Fin xs.length) := Finset.univ.filter fun i ↦ xs[i.1]'i.2 ≤ c
    have hScard : S.card = (subtree xs.toFinset c).card := by
      refine Finset.card_bij (fun (i : Fin xs.length) _ ↦ xs[i.1]'i.2) ?_ ?_ ?_
      · intro i hi
        have hiH : xs[i.1]'i.2 ∈ xs.toFinset := List.mem_toFinset.mpr (List.getElem_mem i.2)
        exact mem_subtree.mpr ⟨hiH, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
      · intro y hy
        have hyxs : y ∈ xs := List.mem_toFinset.mp (mem_subtree.mp hy).1
        obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hyxs
        exact ⟨⟨j, hj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjEq.symm ▸ (mem_subtree.mp hy).2⟩, hjEq⟩
    have hsumS : ∑ i ∈ S, (xs.length : ℝ≥0∞)⁻¹ =
        ((subtree xs.toFinset c).card : ℝ≥0∞) * (xs.toFinset.card : ℝ≥0∞)⁻¹ := by
      calc ∑ i ∈ S, (xs.length : ℝ≥0∞)⁻¹
          = (S.card : ℝ≥0∞) * (xs.length : ℝ≥0∞)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((subtree xs.toFinset c).card : ℝ≥0∞) * (xs.toFinset.card : ℝ≥0∞)⁻¹ := by
            rw [hScard, hlen_xs]
    have hsum_eq : (∑ i ∈ S, (xs.length : ℝ≥0∞)⁻¹) =
        ∑ i ∈ S, uniformIndexPMF xs hne i :=
      Finset.sum_congr rfl fun i _ ↦ (uniformIndexPMF_apply xs hne i).symm
    have hhalf : (1 / 2 : ℝ≥0∞) ≤
        ((subtree xs.toFinset c).card : ℝ≥0∞) * (xs.toFinset.card : ℝ≥0∞)⁻¹ := by
      have hreal : (1 / 2 : ℝ) ≤ ((subtree xs.toFinset c).card : ℝ) / (xs.toFinset.card : ℝ) := by
        have hposR : (0 : ℝ) < xs.toFinset.card := by exact_mod_cast hHpos
        rw [div_le_div_iff₀ (by norm_num) hposR]
        have hc2 : (xs.toFinset.card : ℝ) ≤ 2 * ((subtree xs.toFinset c).card : ℝ) := by
          exact_mod_cast hcCent.2.1
        linarith
      calc (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := hhalf_eq
        _ ≤ ENNReal.ofReal (((subtree xs.toFinset c).card : ℝ) / (xs.toFinset.card : ℝ)) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ((subtree xs.toFinset c).card : ℝ≥0∞) * (xs.toFinset.card : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hHpos), div_eq_mul_inv,
              ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have hsub_le : ∑ i ∈ S, uniformIndexPMF xs hne i ≤
        ∑ i : Fin xs.length,
          if ((getCentroidStepProg xs xs[i.1]).eval (TimedCompQuery.oracleOf compOracleFn)).2 = true
          then uniformIndexPMF xs hne i else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
      have hile : xs[i.1]'i.2 ≤ c := (Finset.mem_filter.mp hi).2
      have hiH : xs[i.1]'i.2 ∈ xs.toFinset := List.mem_toFinset.mpr (List.getElem_mem i.2)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((getCentroidStepProg_spec hT hSR hnd rfl hiH).2.1 c hcCent hile).2⟩
    calc (1 / 2 : ℝ≥0∞) ≤
          ((subtree xs.toFinset c).card : ℝ≥0∞) * (xs.toFinset.card : ℝ≥0∞)⁻¹ := hhalf
      _ = ∑ i ∈ S, (xs.length : ℝ≥0∞)⁻¹ := hsumS.symm
      _ = ∑ i ∈ S, uniformIndexPMF xs hne i := hsum_eq
      _ ≤ _ := hsub_le
  have hsucc_ne : loopSuccProb (evalDist compOracleFn (getCentroidIterProg xs hne)) ≠ 0 :=
    fun h0 ↦ by
      rw [h0] at hsucc_ge
      norm_num at hsucc_ge
  have hiter_time : expectedTime compOracleFn (getCentroidIterProg xs hne) ≤
      ENNReal.ofReal (8 * ((maxTreeDeg xs.toFinset : ℝ) * xs.toFinset.card +
        xs.toFinset.card * Real.log xs.toFinset.card)) := by
    rw [getCentroidIterProg, expectedTime_sample]
    set B : ℕ := (2 * maxTreeDeg xs.toFinset + 4) * xs.toFinset.card +
      xs.toFinset.card * (Nat.clog 2 xs.toFinset.card + Nat.log 2 xs.toFinset.card)
    have hper : ∀ i : Fin xs.length,
        expectedTime compOracleFn (.ofFreeM (getCentroidStepProg xs xs[i.1])) ≤ (B : ℝ≥0∞) := by
      intro i
      rw [expectedTime_ofFreeM]
      have hiH : xs[i.1]'i.2 ∈ xs.toFinset := List.mem_toFinset.mpr (List.getElem_mem i.2)
      exact_mod_cast (getCentroidStepProg_spec hT hSR hnd rfl hiH).2.2
    have hsum_le : (∑' i : Fin xs.length, uniformIndexPMF xs hne i *
        expectedTime compOracleFn (.ofFreeM (getCentroidStepProg xs xs[i.1]))) ≤ (B : ℝ≥0∞) := by
      calc _ ≤ ∑' i : Fin xs.length, uniformIndexPMF xs hne i * (B : ℝ≥0∞) :=
            tsum_le_tsum fun i ↦ mul_le_mul_right (hper i) _
        _ = (B : ℝ≥0∞) := by
            rw [ENNReal.tsum_mul_right, (uniformIndexPMF xs hne).tsum_coe, one_mul]
    calc (1 : ℝ≥0∞) + ∑' i, uniformIndexPMF xs hne i *
            expectedTime compOracleFn (.ofFreeM (getCentroidStepProg xs xs[i.1]))
        ≤ (1 : ℝ≥0∞) + (B : ℝ≥0∞) := add_le_add le_rfl hsum_le
      _ = ((1 + B : ℕ) : ℝ≥0∞) := by push_cast; rfl
      _ = ENNReal.ofReal ((1 + B : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal (8 * ((maxTreeDeg xs.toFinset : ℝ) * xs.toFinset.card +
            xs.toFinset.card * Real.log xs.toFinset.card)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hlog_pos : 0 ≤ Real.log (xs.toFinset.card : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hHpos)
          have hlog2 := half_le_log_two
          have hdiv_le : Real.log (xs.toFinset.card : ℝ) / Real.log 2 ≤
              2 * Real.log (xs.toFinset.card : ℝ) := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          have hL1 : (Nat.log 2 xs.toFinset.card : ℝ) ≤ 2 * Real.log (xs.toFinset.card : ℝ) :=
            le_trans (nat_log_two_le_real_log hHpos) hdiv_le
          have hL2 : (Nat.clog 2 xs.toFinset.card : ℝ) ≤
              2 * Real.log (xs.toFinset.card : ℝ) + 1 :=
            le_trans (nat_clog_two_le_real_log_add_one hHpos) (by linarith)
          have hH_r : (1 : ℝ) ≤ (xs.toFinset.card : ℝ) := by exact_mod_cast hHpos
          have hd_r : (1 : ℝ) ≤ (maxTreeDeg xs.toFinset : ℝ) := by exact_mod_cast hdpos
          dsimp only [B]
          push_cast
          nlinarith
  refine ⟨?_, ?_, ?_⟩
  · exact evalDist_repeatUntil_none_eq_zero _ _ _ hbody_none hsucc_ne fun _ _ _ _ ↦
      evalDist_pure_none_eq_zero _ _
  · intro c' q t hsup
    obtain ⟨b, q₀, t₀, _, _, hbody_sup, hpure_sup⟩ :=
      mem_support_evalDist_repeatUntil _ _ _ hsup
    rw [evalDist_pure, PMF.mem_support_pure_iff] at hpure_sup
    simp only [Option.some.injEq, Prod.mk.injEq] at hpure_sup
    rcases hpure_sup with ⟨rfl, _, _⟩
    obtain ⟨i, _, _, hfree_sup, _⟩ := mem_support_evalDist_sample _ _ _ hbody_sup
    obtain ⟨heval, _, _⟩ := mem_support_evalDist_ofFreeM _ _ hfree_sup
    have hiH : xs[i.1]'i.2 ∈ xs.toFinset := List.mem_toFinset.mpr (List.getElem_mem i.2)
    have hspec := (getCentroidStepProg_spec hT hSR hnd rfl hiH).1
    have htr : ((getCentroidStepProg xs xs[i.1]).eval
        (TimedCompQuery.oracleOf compOracleFn)).2 = true := by rw [← heval]
    have h1 : ((getCentroidStepProg xs xs[i.1]).eval
        (TimedCompQuery.oracleOf compOracleFn)).1 = c' := by rw [← heval]
    rw [← h1]
    exact hspec.mp htr
  · have hwald := expectedTime_repeatUntil_le compOracleFn (getCentroidIterProg xs hne)
      RandProg.pure (q := (1 / 2 : ℝ≥0∞))
      (M := ENNReal.ofReal (8 * ((maxTreeDeg xs.toFinset : ℝ) * xs.toFinset.card +
        xs.toFinset.card * Real.log xs.toFinset.card)))
      (K := 0) hbody_none (by norm_num) hsucc_ge hiter_time (fun _ _ _ _ ↦ by simp)
    refine hwald.trans ?_
    rw [add_zero, hhalf_eq, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    ring_nf
    exact le_rfl

end GetCentroid

/-! ## 3. Algorithm `GET-EDGES` (Section 4, L293–L334) -/

section GetEdges

/-- **Algorithm `GET-EDGES` (Section 4, L293–L319)**: randomized tree-sorting edge-finder using
`GET-CENTROID` as the separator. -/
noncomputable def getEdgesProg {α : Type} [DecidableEq α] (xs : List α) :
    RandProg α (List (α × α)) :=
  getEdgesWithSepProg getCentroidProg xs.length xs

/-- **Lemma (Section 4, L321–L334)**: `GET-EDGES(H)` terminates with probability 1, outputs the
exact `|H| - 1` edges of `H`, and has worst-case expected time and query complexity
`O(dn log n + n log² n)`. -/
theorem getEdgesProg_spec {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (hT : IsTreePoset α) {H : Finset α} (hSR : SingleRooted H)
    {xs : List α} (hnd : xs.Nodup) (hxs : xs.toFinset = H) :
    evalDist compOracleFn (getEdgesProg xs) none = 0 ∧
    (∀ E q t, some (E, q, t) ∈ (evalDist compOracleFn (getEdgesProg xs)).support →
      E.Nodup ∧ E.toFinset = treeEdges H ∧ E.length = H.card - 1) ∧
    expectedTime compOracleFn (getEdgesProg xs) ≤
      ENNReal.ofReal (23 * ((maxTreeDeg H : ℝ) * H.card + H.card * Real.log H.card) *
        (1 + Real.log H.card / Real.log 2)) := by
  have hcorr := getEdgesWithSepProg_correct hT getCentroidProg
    (fun H' xs' hne' hSR' _ hnd' hxs' ↦ by
      obtain ⟨h0, hsup, _⟩ := getCentroidProg_spec hT hSR' hnd' hxs' hne'
      exact ⟨h0, fun c q t hc ↦ (hsup c q t hc).isPseudoCentroid⟩)
    xs.length xs hnd (hxs.symm ▸ hSR) le_rfl
  set d := maxTreeDeg H
  have hd_pos : 1 ≤ d := hSR.maxTreeDeg_pos
  have hf_super : ∀ (u v : ℕ), 1 ≤ u → 1 ≤ v →
      ((d : ℝ) * (u : ℝ) + (u : ℝ) * Real.log (u : ℝ)) +
        ((d : ℝ) * (v : ℝ) + (v : ℝ) * Real.log (v : ℝ)) ≤
      (d : ℝ) * ((u + v : ℕ) : ℝ) + ((u + v : ℕ) : ℝ) * Real.log ((u + v : ℕ) : ℝ) := by
    intro u v hu hv
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
    have hlu : Real.log (u : ℝ) ≤ Real.log ((u + v : ℕ) : ℝ) :=
      Real.log_le_log hu_pos (by exact_mod_cast Nat.le_add_right u v)
    have hlv : Real.log (v : ℝ) ≤ Real.log ((u + v : ℕ) : ℝ) :=
      Real.log_le_log hv_pos (by exact_mod_cast Nat.le_add_left v u)
    push_cast at hlu hlv ⊢
    nlinarith
  have htime := getEdgesWithSepProg_time_le hT getCentroidProg (d := d) (shrink := 1 / 2)
    (C := 23) (f := fun n ↦ (d : ℝ) * n + n * Real.log n)
    (by norm_num) (by norm_num) (by norm_num)
    (fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
        positivity)
    hf_super
    (fun H' xs' hne' hSR' hdeg' hge2' hnd' hxs' ↦ by
      obtain ⟨h0, hsup, hET⟩ := getCentroidProg_spec hT hSR' hnd' hxs' hne'
      refine ⟨h0, fun c q t hc ↦ ?_, ?_⟩
      · have hcCent := hsup c q t hc
        refine ⟨hcCent.1, ?_, fun x hxch ↦ ?_⟩
        · have hsdiff := Finset.card_sdiff_add_card_eq_card (subtree_subset (H := H') (t := c))
          have h1 : 2 * (H' \ subtree H' c).card ≤ H'.card := by
            have := hcCent.2.1; omega
          have h1r : (2 : ℝ) * ((H' \ subtree H' c).card : ℝ) ≤ (H'.card : ℝ) := by
            exact_mod_cast h1
          linarith
        · have hlt := hcCent.2.2 x hxch
          have hlr : (2 : ℝ) * ((subtree H' x).card : ℝ) ≤ (H'.card : ℝ) := by
            exact_mod_cast hlt.le
          linarith
      · have hd'le : (maxTreeDeg H' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg'
        have hH'pos : (1 : ℝ) ≤ (H'.card : ℝ) := by exact_mod_cast (show 1 ≤ H'.card by omega)
        have hlog' : 0 ≤ Real.log (H'.card : ℝ) := Real.log_nonneg hH'pos
        have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        calc expectedTime compOracleFn (getCentroidProg xs' hne') +
              ENNReal.ofReal ((2 * (d : ℝ) + 5) * (H'.card : ℝ))
            ≤ ENNReal.ofReal (16 * ((maxTreeDeg H' : ℝ) * H'.card + H'.card * Real.log H'.card)) +
                ENNReal.ofReal ((2 * (d : ℝ) + 5) * (H'.card : ℝ)) := add_le_add hET le_rfl
          _ = ENNReal.ofReal (16 * ((maxTreeDeg H' : ℝ) * H'.card + H'.card * Real.log H'.card) +
                (2 * (d : ℝ) + 5) * (H'.card : ℝ)) :=
              (ENNReal.ofReal_add (by positivity) (by positivity)).symm
          _ ≤ ENNReal.ofReal (23 * ((d : ℝ) * H'.card + H'.card * Real.log H'.card)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              nlinarith)
    xs xs.length hnd (hxs.symm ▸ hSR) (hxs.symm ▸ le_rfl) le_rfl
  rw [hxs] at hcorr htime
  have h1div : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
  rw [h1div] at htime
  exact ⟨hcorr.1, hcorr.2, htime⟩

end GetEdges

end Papers.arxiv_2205_15912
