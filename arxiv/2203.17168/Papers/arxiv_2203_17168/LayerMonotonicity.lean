module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos Leonardos, "Lower bounds for uniform
   read-once threshold formulae in the randomized decision tree model", arXiv:2203.17168,
   https://arxiv.org/abs/2203.17168. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_17168.LayerBellman
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotonicity properties and root-leaf structure for `P_η(k, n)` and `P(k, n)`

This module formalizes Theorem `thm:monotone`, Corollary `cor:monotone` (with its counterexample
at `k = 1, n = 3, η = 1/4`), Lemma `lemma:leaf`, Theorem `thm:monotone2`, and Corollary
`cor:monotone2` from Section 3.3 of `arXiv:2203.17168`.

## Main results

* `Papers.arxiv_2203_17168.minLayerCost_lt_succ`: Theorem `thm:monotone`
  (`P_η(k, n) < P_η(k, n + 1)`).
* `Papers.arxiv_2203_17168.cor_monotone` and `cor_monotone_counterexample`: sharp repaired
  Corollary `cor:monotone` and counterexample at `(1, 3, 1/4)`.
* `Papers.arxiv_2203_17168.lemma_leaf`, `lemma_leaf_queries`: Lemma `lemma:leaf`.
* `Papers.arxiv_2203_17168.layerThresholdExt_lt_pred`, `layerThreshold_lt_pred`: Theorem
  `thm:monotone2` (`P(k, n) < P(k - 1, n - 1)`).
* `Papers.arxiv_2203_17168.cor_monotone2`, `cor_monotone2_queries`: Corollary `cor:monotone2`.
-/

public section

namespace Papers.arxiv_2203_17168

open Cslib Finset
open scoped BigOperators

/-- **Theorem `thm:monotone` (`arxiv.tex:627-638`)**: for any `η ≥ 0` (in particular `η > 0`) and
`1 ≤ k ≤ n`, `P_η(k, n) < P_η(k, n + 1)`. -/
theorem minLayerCost_lt_succ {η : ℝ} (hη : 0 ≤ η) {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    minLayerCost η k n < minLayerCost η k (n + 1) := by
  have hn : 0 < n := by omega
  obtain ⟨Q, hQ, hQopt⟩ := exists_optimal_layerTree η (by omega : k ≤ n + 1) (Nat.succ_pos n)
  cases Q with
  | leaf _ => exact False.elim hQ
  | node r t₀ t₁ =>
    rw [← hQopt]
    -- Couple `X_{k, n}` with `X_{k, n + 1}` by inserting a `false` bit at a uniform position `i`
    have havg :
        ((n + 1 : ℝ)) * layerTreeCost k (n + 1) (by omega) η (.node r t₀ t₁) =
          ∑ i : Fin (n + 1),
            ((n.choose k : ℝ))⁻¹ *
              ∑ x ∈ BitString.weightLayer n k,
                detGenCost (.node r t₀ t₁) (layerCostFn η (n + 1)) (i.insertNth false x) := by
      rw [layerTreeCost_eq_sum]
      have hchoose_pos : (0 : ℝ) < ((n + 1).choose k : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : k ≤ n + 1)
      have hchoose_n_pos : (0 : ℝ) < (n.choose k : ℝ) := by
        exact_mod_cast Nat.choose_pos hkn
      -- Double counting: each `y ∈ weightLayer (n+1) k` has exactly `n + 1 - k` false bits
      have hdc :
          ∑ i : Fin (n + 1),
            ∑ x ∈ BitString.weightLayer n k,
              detGenCost (.node r t₀ t₁) (layerCostFn η (n + 1)) (i.insertNth false x) =
          ((n + 1 - k : ℝ)) *
            ∑ y ∈ BitString.weightLayer (n + 1) k,
              detGenCost (.node r t₀ t₁) (layerCostFn η (n + 1)) y := by
        have hstep (i : Fin (n + 1)) :
            ∑ x ∈ BitString.weightLayer n k,
              detGenCost (.node r t₀ t₁) (layerCostFn η (n + 1)) (i.insertNth false x) =
            ∑ y ∈ (BitString.weightLayer (n + 1) k).filter (fun y ↦ y i = false),
              detGenCost (.node r t₀ t₁) (layerCostFn η (n + 1)) y := by
          refine Finset.sum_bij (fun x _ ↦ i.insertNth false x) ?_ ?_ ?_ ?_
          · intro x hx
            rw [BitString.mem_weightLayer] at hx
            rw [Finset.mem_filter, BitString.mem_weightLayer]
            exact ⟨by rw [weight_insertNth, hx]; simp,
              Fin.insertNth_apply_same (α := fun _ ↦ Bool) i false x⟩
          · intro x₁ _ x₂ _ heq
            have := congrArg i.removeNth heq
            simpa [Fin.removeNth_insertNth] using this
          · intro y hy
            rw [Finset.mem_filter, BitString.mem_weightLayer] at hy
            refine ⟨i.removeNth y, ?_, ?_⟩
            · rw [BitString.mem_weightLayer]
              have hw := weight_insertNth i false (i.removeNth y)
              have hins : i.insertNth false (i.removeNth y) = y := by
                ext j
                by_cases hj : j = i
                · subst hj; simp [hy.2]
                · rw [← succAbove_dropIdx i j hj, Fin.insertNth_apply_succAbove,
                    Fin.removeNth_apply]
              rw [hins, hy.1] at hw
              simpa using hw.symm
            · ext j
              by_cases hj : j = i
              · subst hj; simp [hy.2]
              · rw [← succAbove_dropIdx i j hj, Fin.insertNth_apply_succAbove,
                  Fin.removeNth_apply]
          · intro _ _; rfl
        simp_rw [hstep, Finset.sum_filter]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [BitString.mem_weightLayer] at hy
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : #{i : Fin (n + 1) | y i = false} = n + 1 - k := by
          rw [BitString.card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin, hy]
        rw [hcard, Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add, Nat.cast_one]
      rw [← Finset.mul_sum, hdc]
      have hid : (n + 1 - k) * (n + 1).choose k = (n + 1) * n.choose k := by
        have h2 := Nat.add_one_mul_choose_eq n (n - k)
        have hsym1 : n.choose (n - k) = n.choose k := Nat.choose_symm hkn
        have hsym2 : (n + 1).choose (n + 1 - k) = (n + 1).choose k :=
          Nat.choose_symm (by omega : k ≤ n + 1)
        have hsub : n - k + 1 = n + 1 - k := by omega
        rw [hsub, hsym1, hsym2] at h2
        rw [Nat.mul_comm]
        exact h2.symm
      have hidR : ((n + 1 - k : ℝ)) * ((n + 1).choose k : ℝ) =
          ((n + 1 : ℝ)) * (n.choose k : ℝ) := by
        have hcast : ((n + 1 - k : ℕ) : ℝ) = (n + 1 - k : ℝ) := by
          rw [Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add, Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hid
      have hfactor : ((n + 1 : ℝ)) * ((n + 1).choose k : ℝ)⁻¹ =
          ((n.choose k : ℝ))⁻¹ * (n + 1 - k : ℝ) := by
        field_simp [hchoose_pos.ne', hchoose_n_pos.ne']
        linarith
      rw [← mul_assoc, hfactor, mul_assoc]
    -- Bound every term `i ≠ r` by `≥ P_η(k, n)` and term `i = r` strictly by `> P_η(k, n)`
    have hterm_ne (i : Fin (n + 1)) (hi : i ≠ r) :
        minLayerCost η k n ≤
          ((n.choose k : ℝ))⁻¹ *
            ∑ x ∈ BitString.weightLayer n k,
              detGenCost (.node r t₀ t₁) (layerCostFn η (n + 1)) (i.insertNth false x) := by
      have hnonempty : IsNonEmptyTree (dropCoord i false (.node r t₀ t₁)) := by
        rw [dropCoord_node_ne i false hi.symm]
        trivial
      refine (minLayerCost_le_layerTreeCost η hkn hn _ hnonempty).trans ?_
      rw [layerTreeCost_eq_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
      rw [detGenCost_dropCoord]
      by_cases hmem : i ∈ (DecisionTree.node r t₀ t₁).queries (i.insertNth false x)
      · have hsplit := Finset.add_sum_erase
          (s := (DecisionTree.node r t₀ t₁).queries (i.insertNth false x))
          (f := fun j ↦ layerCostFn η (n + 1) (i.insertNth false x) j) hmem
        rw [detGenCost_eq_sum, ← hsplit]
        simp only [layerCostFn_apply_false _ (Fin.insertNth_apply_same _ _ _)]
        linarith
      · rw [Finset.erase_eq_of_notMem hmem, detGenCost_eq_sum]
    have hterm_eq :
        minLayerCost η k n <
          ((n.choose k : ℝ))⁻¹ *
            ∑ x ∈ BitString.weightLayer n k,
              detGenCost (.node r t₀ t₁) (layerCostFn η (n + 1)) (r.insertNth false x) := by
      have hval :
          ((n.choose k : ℝ))⁻¹ *
            ∑ x ∈ BitString.weightLayer n k,
              detGenCost (.node r t₀ t₁) (layerCostFn η (n + 1)) (r.insertNth false x) =
          1 + layerTreeCost k n hkn η (dropCoord r false t₀) := by
        have hpt : ∀ x ∈ BitString.weightLayer n k,
            detGenCost (.node r t₀ t₁) (layerCostFn η (n + 1)) (r.insertNth false x) =
              1 + detGenCost (dropCoord r false t₀) (layerCostFn η n) x := by
          intro x _; simpa using detGenCost_node_insertNth r t₀ t₁ false η x
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const,
          BitString.card_weightLayer, nsmul_eq_mul, mul_one, mul_add,
          inv_mul_cancel₀ (by exact_mod_cast (Nat.choose_pos hkn).ne'), layerTreeCost_eq_sum]
      rw [hval]
      have hsub := min_zero_minLayerCost_le_layerTreeCost η hkn (dropCoord r false t₀)
      rcases le_or_gt (minLayerCost η k n) 0 with hle0 | hgt0
      · rw [min_eq_right hle0] at hsub
        linarith
      · rw [min_eq_left hgt0.le] at hsub
        have hlt1 : minLayerCost η k n < 1 := by
          rw [minLayerCost_eq_bellmanP η hkn hn]
          refine (bellmanP_le_single_query η hkn hn).trans_lt ?_
          rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ))]
          have : (0 : ℝ) < (k : ℝ) := by positivity
          nlinarith
        linarith
    have hsum_lt :
        ∑ _i : Fin (n + 1), minLayerCost η k n <
          ∑ i : Fin (n + 1),
            ((n.choose k : ℝ))⁻¹ *
              ∑ x ∈ BitString.weightLayer n k,
                detGenCost (.node r t₀ t₁) (layerCostFn η (n + 1)) (i.insertNth false x) := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨r, Finset.mem_univ r, hterm_eq⟩
      by_cases hi : i = r
      · subst hi; exact hterm_eq.le
      · exact hterm_ne i hi
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← havg] at hsum_lt
    push_cast at hsum_lt
    have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    nlinarith

/-- Helper: if `Q` is optimal for `bellmanV η k n` with `0 < η`, then every reachable non-empty
leaf cylinder of `Q` ends in `true`. -/
private theorem last_bit_true_of_optimal_bellmanV {η : ℝ} (hη : 0 < η) :
    ∀ {n k : ℕ} (hk : k ≤ n) (Q : DecisionTree (Fin n) Bool)
      (_hopt : layerTreeCost k n hk η Q = bellmanV η k n)
      {z : List (Fin n × Bool)} (_hz : IsLeafCylinder Q z)
      (_hreach : IsReachableCylinder k n z) (p : Fin n × Bool) (_hlast : z.getLast? = some p),
      p.2 = true
  | _, _, _, .leaf _, _, z, hz, _, _, hlast => by
    simp only [IsLeafCylinder] at hz
    subst hz
    simp at hlast
  | 0, _, _, .node r _ _, _, _, _, _, _, _ => Fin.elim0 r
  | n + 1, k, hk, .node r t₀ t₁, hopt, [], hz, _, _, _ => False.elim hz
  | n + 1, k, hk, .node r t₀ t₁, hopt, (j, b) :: rest, hz, hreach, p, hlast => by
    rcases hz with ⟨rfl, hno, hsub⟩
    have hPopt : layerTreeCost k (n + 1) hk η (.node j t₀ t₁) = minLayerCost η k (n + 1) := by
      have hge := minLayerCost_le_layerTreeCost η hk (Nat.succ_pos n) (.node j t₀ t₁) trivial
      rw [minLayerCost_eq_bellmanP η hk (Nat.succ_pos n)] at hge ⊢
      exact le_antisymm (hopt.le.trans (min_le_right _ _)) hge
    have hP_le0 : minLayerCost η k (n + 1) ≤ 0 := by
      rw [← hPopt, hopt]
      exact min_le_left _ _
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      have hpb : p.2 = b := by rw [← hlast]
      rw [hpb]
      cases b with
      | true => rfl
      | false =>
        exfalso
        have h0 : k ≤ n := by
          rcases hreach with ⟨_, h2⟩
          simp only [cylinderOnes_cons_false, cylinderOnes_nil, List.length_singleton,
            Nat.sub_zero] at h2
          omega
        have hcond := prop_condition hk (Nat.succ_pos n) η (.node j t₀ t₁) trivial hPopt
          (z := [(j, false)]) ⟨rfl, by simp, hsub⟩ hreach
        simp only [cylinderOnes_cons_false, cylinderOnes_nil, List.length_singleton, Nat.sub_zero,
          Nat.add_sub_cancel] at hcond
        by_cases hk0 : k = 0
        · subst hk0
          rw [minLayerCost_eq_bellmanP η hk (Nat.succ_pos n), bellmanP_zero_left] at hP_le0
          linarith
        · have hlt := minLayerCost_lt_succ hη.le (by omega : 1 ≤ k) h0
          linarith
    | cons h2 t2 =>
      obtain ⟨hopt0, hopt1⟩ := optimal_subtrees hk η j t₀ t₁ hPopt
      let rest' : List (Fin n × Bool) := dropCylinder j (h2 :: t2) hno
      have hlen' : rest'.length = (h2 :: t2).length := length_dropCylinder j (h2 :: t2) hno
      have hones' : cylinderOnes rest' = cylinderOnes (h2 :: t2) :=
        cylinderOnes_dropCylinder j (h2 :: t2) hno
      have hlast_tail : (h2 :: t2).getLast? = some p := by
        simpa [List.getLast?_cons_cons] using hlast
      have hrest'_ne : rest' ≠ [] := by
        intro heq
        have := congrArg List.length heq
        rw [hlen'] at this
        simp at this
      have hrest'_ne_none : rest'.getLast? ≠ none :=
        fun h ↦ hrest'_ne (List.getLast?_eq_none_iff.mp h)
      obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.mp hrest'_ne_none
      have hp'2 : p'.2 = p.2 := by
        have hmap := map_snd_dropCylinder j (h2 :: t2) hno
        have h1 : (rest'.map Prod.snd).getLast? = some p'.2 := by
          rw [List.getLast?_map, hp']; rfl
        have h2' : ((h2 :: t2).map Prod.snd).getLast? = some p.2 := by
          rw [List.getLast?_map, hlast_tail]; rfl
        rw [hmap] at h1
        exact Option.some.inj (h1.symm.trans h2')
      rw [← hp'2]
      cases b with
      | false =>
        have hlen_cons : ((j, false) :: h2 :: t2).length = (h2 :: t2).length + 1 := rfl
        have h0 : k ≤ n := by
          rcases hreach with ⟨h1, h2r⟩
          rw [cylinderOnes_cons_false] at h1 h2r
          rw [hlen_cons] at h2r
          have hle := cylinderOnes_le_length (h2 :: t2)
          omega
        have hreach' : IsReachableCylinder k n rest' := by
          rcases hreach with ⟨h1, h2r⟩
          rw [cylinderOnes_cons_false] at h1 h2r
          rw [hlen_cons] at h2r
          have hle := cylinderOnes_le_length (h2 :: t2)
          exact ⟨by rw [hones']; exact h1, by rw [hlen', hones']; omega⟩
        exact last_bit_true_of_optimal_bellmanV hη h0 (dropCoord j false t₀) (hopt0 h0)
          (isLeafCylinder_dropCoord (b := false) hsub hno) hreach' p' hp'
      | true =>
        have hlen_cons : ((j, true) :: h2 :: t2).length = (h2 :: t2).length + 1 := rfl
        have h1 : 1 ≤ k := by
          rcases hreach with ⟨h1', _⟩
          rw [cylinderOnes_cons_true] at h1'
          omega
        have hkm1 : k - 1 ≤ n := by omega
        have hreach' : IsReachableCylinder (k - 1) n rest' := by
          rcases hreach with ⟨h1', h2r⟩
          rw [cylinderOnes_cons_true] at h1' h2r
          rw [hlen_cons] at h2r
          have hle := cylinderOnes_le_length (h2 :: t2)
          exact ⟨by rw [hones']; omega, by rw [hlen', hones']; omega⟩
        exact last_bit_true_of_optimal_bellmanV hη hkm1 (dropCoord j true t₁) (hopt1 h1)
          (isLeafCylinder_dropCoord (b := true) hsub hno) hreach' p' hp'

/-- **Corollary `cor:monotone` (`arxiv.tex:640-657`, sharp repaired form)**: for any `η > 0`,
`1 ≤ k ≤ n`, and reachable leaf cylinder `z` of an optimal non-empty decision tree `Q` for
`P_η(k, n)`, if either `z.length ≥ 2` or `P_η(k, n) ≤ 0` (in particular at `η = P(k, n)`), then
the last bit of `z` is `true`. -/
theorem cor_monotone {η : ℝ} (hη : 0 < η) {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (Q : DecisionTree (Fin n) Bool) (hQ : IsNonEmptyTree Q)
    (hopt : layerTreeCost k n hkn η Q = minLayerCost η k n)
    {z : List (Fin n × Bool)} (hz : IsLeafCylinder Q z)
    (hreach : IsReachableCylinder k n z) {p : Fin n × Bool} (hlast : z.getLast? = some p)
    (hguard : 2 ≤ z.length ∨ minLayerCost η k n ≤ 0) :
    p.2 = true := by
  cases n with
  | zero => omega
  | succ m =>
    cases Q with
    | leaf _ => exact False.elim hQ
    | node r t₀ t₁ =>
      cases z with
      | nil => exact False.elim hz
      | cons head tail =>
        rcases head with ⟨j, b⟩
        rcases hz with ⟨rfl, hno, hsub⟩
        cases tail with
        | nil =>
          have hP_le0 : minLayerCost η k (m + 1) ≤ 0 := by
            rcases hguard with hlen | hle
            · simp at hlen
            · exact hle
          have hoptV : layerTreeCost k (m + 1) hkn η (.node j t₀ t₁) = bellmanV η k (m + 1) := by
            rw [hopt, minLayerCost_eq_bellmanP η hkn (Nat.succ_pos m)]
            rw [minLayerCost_eq_bellmanP η hkn (Nat.succ_pos m)] at hP_le0
            exact (min_eq_right hP_le0).symm
          exact last_bit_true_of_optimal_bellmanV hη hkn (.node j t₀ t₁) hoptV
            (z := [(j, b)]) ⟨rfl, hno, hsub⟩ hreach p hlast
        | cons h2 t2 =>
          obtain ⟨hopt0, hopt1⟩ := optimal_subtrees hkn η j t₀ t₁ hopt
          let rest' : List (Fin m × Bool) := dropCylinder j (h2 :: t2) hno
          have hlen' : rest'.length = (h2 :: t2).length := length_dropCylinder j (h2 :: t2) hno
          have hones' : cylinderOnes rest' = cylinderOnes (h2 :: t2) :=
            cylinderOnes_dropCylinder j (h2 :: t2) hno
          have hlast_tail : (h2 :: t2).getLast? = some p := by
            simpa [List.getLast?_cons_cons] using hlast
          have hrest'_ne : rest' ≠ [] := by
            intro heq
            have := congrArg List.length heq
            rw [hlen'] at this
            simp at this
          have hrest'_ne_none : rest'.getLast? ≠ none :=
            fun h ↦ hrest'_ne (List.getLast?_eq_none_iff.mp h)
          obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.mp hrest'_ne_none
          have hp'2 : p'.2 = p.2 := by
            have hmap := map_snd_dropCylinder j (h2 :: t2) hno
            have h1 : (rest'.map Prod.snd).getLast? = some p'.2 := by
              rw [List.getLast?_map, hp']; rfl
            have h2' : ((h2 :: t2).map Prod.snd).getLast? = some p.2 := by
              rw [List.getLast?_map, hlast_tail]; rfl
            rw [hmap] at h1
            exact Option.some.inj (h1.symm.trans h2')
          rw [← hp'2]
          cases b with
          | false =>
            have hlen_cons : ((j, false) :: h2 :: t2).length = (h2 :: t2).length + 1 := rfl
            have h0 : k ≤ m := by
              rcases hreach with ⟨h1, h2r⟩
              rw [cylinderOnes_cons_false] at h1 h2r
              rw [hlen_cons] at h2r
              have hle := cylinderOnes_le_length (h2 :: t2)
              omega
            have hreach' : IsReachableCylinder k m rest' := by
              rcases hreach with ⟨h1, h2r⟩
              rw [cylinderOnes_cons_false] at h1 h2r
              rw [hlen_cons] at h2r
              have hle := cylinderOnes_le_length (h2 :: t2)
              exact ⟨by rw [hones']; exact h1, by rw [hlen', hones']; omega⟩
            exact last_bit_true_of_optimal_bellmanV hη h0 (dropCoord j false t₀) (hopt0 h0)
              (isLeafCylinder_dropCoord (b := false) hsub hno) hreach' p' hp'
          | true =>
            have hlen_cons : ((j, true) :: h2 :: t2).length = (h2 :: t2).length + 1 := rfl
            have hkm1 : k - 1 ≤ m := by omega
            have hreach' : IsReachableCylinder (k - 1) m rest' := by
              rcases hreach with ⟨h1', h2r⟩
              rw [cylinderOnes_cons_true] at h1' h2r
              rw [hlen_cons] at h2r
              have hle := cylinderOnes_le_length (h2 :: t2)
              exact ⟨by rw [hones']; omega, by rw [hlen', hones']; omega⟩
            exact last_bit_true_of_optimal_bellmanV hη hkm1 (dropCoord j true t₁) (hopt1 hk1)
              (isLeafCylinder_dropCoord (b := true) hsub hno) hreach' p' hp'

/-- **Counterexample for literal unguarded Corollary `cor:monotone` (`arxiv.tex:640-643`)**:
at `k = 1, n = 3, η = 1/4 > 0`, the single-query tree `.node 0 (.leaf false) (.leaf true)` is
optimal for `P_{1/4}(1, 3) = 7/12`, yet its reachable leaf cylinder `[(0, false)]` ends in
`false`. -/
theorem cor_monotone_counterexample :
    ∃ Q : DecisionTree (Fin 3) Bool,
      IsNonEmptyTree Q ∧
      layerTreeCost 1 3 (by omega) (1 / 4) Q = minLayerCost (1 / 4) 1 3 ∧
      IsLeafCylinder Q [(0, false)] ∧
      IsReachableCylinder 1 3 [(0, false)] := by
  let Q : DecisionTree (Fin 3) Bool := .node 0 (.leaf false) (.leaf true)
  refine ⟨Q, trivial, ?_, ⟨rfl, by simp, rfl⟩,
    ⟨by simp [cylinderOnes_cons_false], by simp [cylinderOnes_cons_false]⟩⟩
  rw [minLayerCost_eq_bellmanP (1 / 4) (by omega) (by omega),
    layerTreeCost_node_split (by omega) (1 / 4) 0]
  have h0 : layerTreeCost 1 2 (by omega) (1 / 4) (dropCoord 0 false (.leaf false)) = 0 := by
    simp [layerTreeCost_eq_sum]
  have h1 : layerTreeCost 0 2 (by omega) (1 / 4) (dropCoord 0 true (.leaf true)) = 0 := by
    simp [layerTreeCost_eq_sum]
  simp only [Nat.reduceLeDiff, ↓reduceDIte, le_refl, h0, h1, Nat.sub_self]
  rw [bellmanP_interior (by omega : 1 ≤ 1) (by omega : 1 ≤ 2),
    bellmanV_interior (by omega : 1 ≤ 1) (by omega : 1 ≤ 1),
    bellmanV_self (by norm_num : (0 : ℝ) ≤ 1 / 4) 1,
    Nat.sub_self, bellmanV_zero_left]
  norm_num

/-! ### Lemma `lemma:leaf`, Theorem `thm:monotone2`, Corollary `cor:monotone2` -/

/-- A decision tree is *irredundant* if no variable is queried twice along any root-to-leaf
path. -/
def IsIrredundant {ι β : Type*} [DecidableEq ι] : DecisionTree ι β → Prop
  | .leaf _ => True
  | .node r t₀ t₁ =>
    (∀ x, r ∉ t₀.queries x) ∧ (∀ x, r ∉ t₁.queries x) ∧
      IsIrredundant t₀ ∧ IsIrredundant t₁

private theorem dropCoord_eq_leaf_iff_of_notMem {n : ℕ} {β : Type*} {r : Fin (n + 1)} {b : Bool}
    {t : DecisionTree (Fin (n + 1)) β} (hnot : ∀ x, r ∉ t.queries x) :
    (¬ IsNonEmptyTree (dropCoord r b t)) ↔ ¬ IsNonEmptyTree t := by
  cases t with
  | leaf v => simp
  | node j t₀ t₁ =>
    have hne : j ≠ r := by
      intro heq
      subst heq
      exact hnot (fun _ ↦ false) (by simp [DecisionTree.queries_node])
    rw [dropCoord_node_ne r b hne]
    simp

/-- **Lemma `lemma:leaf` (`arxiv.tex:659-668`, general query-set form)**: if
`P(k, n) < P(k - 1, n - 1)` in `WithTop ℝ`, then any optimal non-empty decision tree `Q` for
`P(k, n)` makes no further queries after reading `true` at its root variable `r`. -/
theorem lemma_leaf_queries {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hlt : layerThresholdExt k n < layerThresholdExt (k - 1) (n - 1))
    (Q : DecisionTree (Fin n) Bool) (hQ : IsNonEmptyTree Q)
    (hopt : layerTreeCost k n hkn (layerThreshold k n) Q =
      minLayerCost (layerThreshold k n) k n) :
    ∃ r : Fin n, ∀ x : Fin n → Bool, x r = true → Q.queries x = {r} := by
  cases n with
  | zero => omega
  | succ m =>
    cases Q with
    | leaf _ => exact False.elim hQ
    | node r t₀ t₁ =>
      refine ⟨r, fun x hxr ↦ ?_⟩
      obtain ⟨_, hopt1⟩ := optimal_subtrees hkn (layerThreshold k (m + 1)) r t₀ t₁ hopt
      have ht1 := hopt1 hk1
      have hdrop_empty : ¬ IsNonEmptyTree (dropCoord r true t₁) := by
        cases m with
        | zero =>
          cases hd : dropCoord r true t₁ with
          | leaf _ => simp
          | node i _ _ => exact Fin.elim0 i
        | succ m' =>
          have hpos : 0 < bellmanP (layerThreshold k (m' + 2)) (k - 1) (m' + 1) := by
            by_cases hk1' : k = 1
            · subst hk1'; simp
            · have hlt' : layerThreshold k (m' + 2) < layerThreshold (k - 1) (m' + 1) := by
                rw [layerThresholdExt_of_ne_zero (by omega),
                  layerThresholdExt_of_ne_zero (by omega), Nat.add_sub_cancel] at hlt
                exact WithTop.coe_lt_coe.mp hlt
              have hlt'' := (zero_lt_minLayerCost_iff (by omega : 1 ≤ k - 1)
                (by omega : k - 1 ≤ m' + 1) (layerThreshold k (m' + 2))).mpr hlt'
              rwa [minLayerCost_eq_bellmanP _ (by omega) (Nat.succ_pos m')] at hlt''
          intro hne
          have hge := bellmanP_le_layerTreeCost (layerThreshold k (m' + 2))
            (by omega : k - 1 ≤ m' + 1) (Nat.succ_pos m') (dropCoord r true t₁) hne
          rw [ht1, bellmanV_eq_zero_of_nonneg hpos.le] at hge
          linarith
      -- Since `dropCoord r true t₁` is a leaf, `(t₁.queries x).erase r = ∅`
      have hins : r.insertNth true (r.removeNth x) = x := by
        ext j
        by_cases hj : j = r
        · subst hj; simp [hxr]
        · rw [← succAbove_dropIdx r j hj, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
      have hq := queries_dropCoord r true t₁ (r.removeNth x)
      rw [hins] at hq
      have hdrop_q : (dropCoord r true t₁).queries (r.removeNth x) = ∅ := by
        cases hd : dropCoord r true t₁ with
        | leaf _ => simp
        | node _ _ _ => exact (hdrop_empty (by simp [hd])).elim
      rw [hdrop_q, Finset.image_empty] at hq
      have herase : (t₁.queries x).erase r = ∅ := hq.symm
      rw [DecisionTree.queries_node, hxr, Bool.cond_true]
      ext j
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | hj)
        · rfl
        · by_cases hjr : j = r
          · exact hjr
          · exfalso
            have hmem : j ∈ (t₁.queries x).erase r := Finset.mem_erase.mpr ⟨hjr, hj⟩
            rw [herase] at hmem
            exact Finset.notMem_empty j hmem
      · rintro rfl; left; rfl

/-- **Lemma `lemma:leaf` (`arxiv.tex:659-668`, leaf-cylinder form)**: for any irredundant optimal
non-empty decision tree `Q` for `P(k, n)`, if `P(k, n) < P(k - 1, n - 1)` then `[(r, true)]` is a
leaf cylinder of `Q`. -/
theorem lemma_leaf {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hlt : layerThresholdExt k n < layerThresholdExt (k - 1) (n - 1))
    (Q : DecisionTree (Fin n) Bool) (hQ : IsNonEmptyTree Q) (hirr : IsIrredundant Q)
    (hopt : layerTreeCost k n hkn (layerThreshold k n) Q =
      minLayerCost (layerThreshold k n) k n) :
    ∃ r : Fin n, IsLeafCylinder Q [(r, true)] := by
  obtain ⟨r, hr⟩ := lemma_leaf_queries hk1 hkn hlt Q hQ hopt
  cases Q with
  | leaf _ => exact False.elim hQ
  | node r' t₀ t₁ =>
    have hreq : r = r' := by
      have h := hr (fun _ ↦ true) rfl
      have hmem : r' ∈ (DecisionTree.node r' t₀ t₁).queries (fun _ ↦ true) := by
        simp [DecisionTree.queries_node]
      rw [h, Finset.mem_singleton] at hmem
      exact hmem.symm
    subst hreq
    refine ⟨r, rfl, by simp, ?_⟩
    cases t₁ with
    | leaf _ => rfl
    | node j l rt =>
      exfalso
      have hne : j ≠ r := by
        intro heq
        subst heq
        exact hirr.2.1 (fun _ ↦ true) (by simp [DecisionTree.queries_node])
      have hmem : j ∈ (DecisionTree.node r t₀ (.node j l rt)).queries (fun _ ↦ true) := by
        simp [DecisionTree.queries_node]
      rw [hr (fun _ ↦ true) rfl, Finset.mem_singleton] at hmem
      exact hne hmem

/-! ### Lipschitz bound on `bellmanV` and Theorem `thm:monotone2` -/

/-- Exact Lipschitz bound `V_η(k - 1, n) - V_η(k, n) ≤ 1 + η`, strict when `k < n`. -/
theorem bellmanV_sub_le {η : ℝ} (hη : 0 < η) :
    ∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
      bellmanV η (k - 1) n - bellmanV η k n ≤ 1 + η ∧
        (k < n → bellmanV η (k - 1) n - bellmanV η k n < 1 + η)
  | 0, _, hk1, hkn => by omega
  | n + 1, k, hk1, hkn => by
    have hV_ge_neg_k : ∀ {m j : ℕ}, j ≤ m → -(j : ℝ) * η ≤ bellmanV η j m := by
      intro m j hj
      by_cases hm0 : m = 0
      · subst hm0
        have hj0 : j = 0 := by omega
        subst hj0; simp
      · refine le_min (by nlinarith) ?_
        obtain ⟨Q, _, hQ⟩ := exists_layerTreeCost_eq_bellmanP η hj (by omega)
        rw [← hQ, layerTreeCost_eq_sum]
        have hpt : ∀ x ∈ BitString.weightLayer m j,
            -(j : ℝ) * η ≤ detGenCost Q (layerCostFn η m) x := by
          intro x hx
          rw [BitString.mem_weightLayer] at hx
          have hsub :
              ∑ i ∈ Q.queries x, layerCostFn η m x i ≥
                ∑ i ∈ (Q.queries x).filter (fun i ↦ x i = true), (-η) := by
            rw [← Finset.sum_filter_add_sum_filter_not (Q.queries x) (fun i ↦ x i = true)]
            have hpos : 0 ≤ ∑ i ∈ (Q.queries x).filter (fun i ↦ ¬ x i = true),
                layerCostFn η m x i :=
              Finset.sum_nonneg fun i hi ↦ by
                have hf : x i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
                simp [hf]
            have heq : ∑ i ∈ (Q.queries x).filter (fun i ↦ x i = true), layerCostFn η m x i =
                ∑ i ∈ (Q.queries x).filter (fun i ↦ x i = true), (-η) :=
              Finset.sum_congr rfl fun i hi ↦ by
                simp [(Finset.mem_filter.mp hi).2]
            linarith
          have hcard : ((Q.queries x).filter (fun i ↦ x i = true)).card ≤ j := by
            rw [← hx, BitString.weight]
            exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
          rw [Finset.sum_const, nsmul_eq_mul] at hsub
          have hcardR : (((Q.queries x).filter (fun i ↦ x i = true)).card : ℝ) ≤ (j : ℝ) := by
            exact_mod_cast hcard
          rw [detGenCost_eq_sum]
          nlinarith
        have hsum : (m.choose j : ℝ) * (-(j : ℝ) * η) ≤
            ∑ x ∈ BitString.weightLayer m j, detGenCost Q (layerCostFn η m) x := by
          calc (m.choose j : ℝ) * (-(j : ℝ) * η)
              = ∑ _x ∈ BitString.weightLayer m j, (-(j : ℝ) * η) := by
                  rw [Finset.sum_const, BitString.card_weightLayer, nsmul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum hpt
        have hpos : (0 : ℝ) < (m.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
        have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at this
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      have h1 := hV_ge_neg_k (m := n + 1) (j := 1) (by omega)
      simp only [Nat.sub_self, bellmanV_zero_left, zero_sub, Nat.cast_one, neg_mul, one_mul] at h1 ⊢
      exact ⟨by linarith, fun _ ↦ by linarith⟩
    · by_cases hkn_eq : k = n + 1
      · subst hkn_eq
        have hself : bellmanV η (n + 1) (n + 1) = -((n + 1 : ℝ)) * η := by
          rw [bellmanV_self hη.le]
          push_cast
          rfl
        -- Querying all `n + 1` bits on `X_{n, n + 1}` costs `1 - n * η`
        have hall : bellmanV η n (n + 1) ≤ 1 - (n : ℝ) * η := by
          let Qall : DecisionTree (Fin (n + 1)) Bool :=
            DecisionTree.queryAll (fun _ ↦ false) (List.finRange (n + 1)) (fun _ ↦ false)
          have hle := min_zero_minLayerCost_le_layerTreeCost η (by omega : n ≤ n + 1) Qall
          rw [minLayerCost_eq_bellmanP η (by omega) (Nat.succ_pos n)] at hle
          refine hle.trans ?_
          rw [layerTreeCost_eq_sum]
          have hq : ∀ (l : List (Fin (n + 1))) (a x : Fin (n + 1) → Bool),
              (DecisionTree.graft l (fun _ ↦ .leaf false) a).queries x = l.toFinset := by
            intro l
            induction l with
            | nil => intro a x; simp [DecisionTree.graft]
            | cons i ls ih =>
              intro a x
              simp only [DecisionTree.graft_cons, DecisionTree.queries_node, List.toFinset_cons]
              cases x i <;> simp [ih]
          have hpt : ∀ x ∈ BitString.weightLayer (n + 1) n,
              detGenCost Qall (layerCostFn η (n + 1)) x = 1 - (n : ℝ) * η := by
            intro x hx
            rw [BitString.mem_weightLayer] at hx
            rw [detGenCost_eq_sum]
            change ∑ i ∈ (DecisionTree.graft (List.finRange (n + 1))
              (fun _ ↦ .leaf false) (fun _ ↦ false)).queries x, layerCostFn η (n + 1) x i = _
            rw [hq, List.toFinset_finRange]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ x i = true)]
            have ht : ∑ i ∈ Finset.univ.filter (fun i ↦ x i = true),
                layerCostFn η (n + 1) x i = -(n : ℝ) * η := by
              have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ x i = true),
                  layerCostFn η (n + 1) x i =
                  ∑ _i ∈ Finset.univ.filter (fun i ↦ x i = true), (-η) :=
                Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
              rw [hcongr, Finset.sum_const, nsmul_eq_mul]
              have hcard : #{i : Fin (n + 1) | x i = true} = n := hx
              rw [hcard]; ring
            have hf : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ x i = true),
                layerCostFn η (n + 1) x i = 1 := by
              have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ x i = true),
                  layerCostFn η (n + 1) x i =
                  ∑ _i ∈ Finset.univ.filter (fun i ↦ ¬ x i = true), (1 : ℝ) :=
                Finset.sum_congr rfl fun i hi ↦ by
                  have hff : x i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
                  simp [hff]
              rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hcard : #{i : Fin (n + 1) | ¬ x i = true} = 1 := by
                have := BitString.card_filter_eq_false_eq_card_sub_weight x
                simp only [Fintype.card_fin, hx, Nat.add_sub_cancel_left] at this
                simpa [Bool.not_eq_true] using this
              rw [hcard]; norm_num
            linarith
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, BitString.card_weightLayer, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (Nat.choose_pos (by omega)).ne'),
            one_mul]
        rw [Nat.add_sub_cancel, hself]
        exact ⟨by linarith, fun hlt ↦ (Nat.lt_irrefl _ hlt).elim⟩
      · -- Interior case `2 ≤ k ≤ n`
        have hk2 : 2 ≤ k := by omega
        have hle_n : k ≤ n := by omega
        have hih1 := bellmanV_sub_le hη (n := n) (k := k) hk1 hle_n
        have hih2 := bellmanV_sub_le hη (n := n) (k := k - 1) (by omega) (by omega)
        have hlt_inner : bellmanV η (k - 2) n - bellmanV η (k - 1) n < 1 + η :=
          hih2.2 (by omega)
        have hdiff_lt : bellmanV η (k - 1) (n + 1) - bellmanV η k (n + 1) < 1 + η := by
          by_cases hVk : 0 ≤ bellmanP η k (n + 1)
          · rw [show bellmanV η k (n + 1) = 0 from min_eq_left hVk]
            have : bellmanV η (k - 1) (n + 1) ≤ 0 := min_le_left _ _
            linarith
          · rw [show bellmanV η k (n + 1) = bellmanP η k (n + 1) from
              min_eq_right (not_le.mp hVk).le]
            have hleP : bellmanV η (k - 1) (n + 1) ≤ bellmanP η (k - 1) (n + 1) := min_le_right _ _
            have hsub_eq :
                bellmanP η (k - 1) (n + 1) - bellmanP η k (n + 1) =
                  (1 / (n + 1 : ℝ)) * (1 + η) +
                    ((n + 1 - k : ℝ) / (n + 1 : ℝ)) *
                      (bellmanV η (k - 1) n - bellmanV η k n) +
                    ((k - 1 : ℝ) / (n + 1 : ℝ)) *
                      (bellmanV η (k - 2) n - bellmanV η (k - 1) n) := by
              rw [bellmanP_interior (by omega) (by omega : k - 1 ≤ n),
                bellmanP_interior hk1 hle_n]
              have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                rw [Nat.cast_sub hk1, Nat.cast_one]
              have hcast2 : ((k - 1 - 1 : ℕ)) = k - 2 := by omega
              rw [hcast2, hcast1]
              have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
              field_simp [hn1]
              ring
            have hbound :
                bellmanP η (k - 1) (n + 1) - bellmanP η k (n + 1) < 1 + η := by
              rw [hsub_eq]
              have hc1 : 0 ≤ (n + 1 - k : ℝ) / (n + 1 : ℝ) := by
                have : (k : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hkn
                exact div_nonneg (by linarith) (by positivity)
              have hc2 : 0 < (k - 1 : ℝ) / (n + 1 : ℝ) := by
                have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
                exact div_pos (by linarith) (by positivity)
              have h1 := mul_le_mul_of_nonneg_left hih1.1 hc1
              have h2 := mul_lt_mul_of_pos_left hlt_inner hc2
              have hsum1 :
                  (1 / (n + 1 : ℝ)) * (1 + η) +
                    ((n + 1 - k : ℝ) / (n + 1 : ℝ)) * (1 + η) +
                    ((k - 1 : ℝ) / (n + 1 : ℝ)) * (1 + η) = 1 + η := by
                have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
                field_simp [hn1]
                ring
              linarith
            linarith
        exact ⟨hdiff_lt.le, fun _ ↦ hdiff_lt⟩

/-- Strict diagonal monotonicity of `P_η`: for every `η > 0` and `2 ≤ k ≤ n`,
`P_η(k, n) < P_η(k - 1, n - 1)`. -/
theorem bellmanP_lt_pred {η : ℝ} (hη : 0 < η) :
    ∀ {n k : ℕ}, 2 ≤ k → k ≤ n → bellmanP η k n < bellmanP η (k - 1) (n - 1)
  | 0, _, hk2, hkn => by omega
  | 1, _, hk2, hkn => by omega
  | n + 2, k, hk2, hkn => by
    by_cases hkeq : k = n + 2
    · subst hkeq
      change bellmanP η (n + 2) (n + 2) < bellmanP η (n + 1) (n + 1)
      rw [bellmanP_self hη.le, bellmanP_self hη.le]
      push_cast
      nlinarith
    · have hkn1 : k ≤ n + 1 := by omega
      change bellmanP η k (n + 2) < bellmanP η (k - 1) (n + 1)
      rw [bellmanP_interior (by omega) hkn1,
        bellmanP_interior (by omega) (by omega : k - 1 ≤ n)]
      have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hcast2 : k - 1 - 1 = k - 2 := by omega
      rw [hcast2, hcast1]
      have hx0 : bellmanV η k (n + 1) ≤ bellmanV η (k - 1) n :=
        min_le_min_left 0 (bellmanP_lt_pred hη hk2 hkn1).le
      have hx1 : bellmanV η (k - 1) (n + 1) ≤ bellmanV η (k - 2) n := by
        by_cases hk3 : 3 ≤ k
        · exact min_le_min_left 0 (bellmanP_lt_pred hη (by omega) (by omega)).le
        · have hk2' : k = 2 := by omega
          subst hk2'
          simp
      let y₀ : ℝ := 1 + bellmanV η (k - 1) n
      let y₁ : ℝ := -η + bellmanV η (k - 2) n
      have hlip := bellmanV_sub_le hη (n := n) (k := k - 1) (by omega) (by omega)
      rw [hcast2] at hlip
      have hy_le : y₁ ≤ y₀ := by
        dsimp [y₀, y₁]; linarith [hlip.1]
      have hc0 : 0 < (n + 2 - k : ℝ) / (n + 2 : ℝ) := by
        have : (k : ℝ) < (n + 2 : ℝ) := by exact_mod_cast (by omega : k < n + 2)
        exact div_pos (by linarith) (by positivity)
      have hc1 : 0 < (k : ℝ) / (n + 2 : ℝ) := by positivity
      have hdiff_weights :
          ((n + 2 - k : ℝ) / (n + 2 : ℝ)) * y₀ + ((k : ℝ) / (n + 2 : ℝ)) * y₁ -
            (((n + 1 - (k - 1) : ℝ) / (n + 1 : ℝ)) * y₀ + (((k : ℝ) - 1) / (n + 1 : ℝ)) * y₁) =
          ((n + 2 - k : ℝ) / ((n + 2 : ℝ) * (n + 1 : ℝ))) * (y₁ - y₀) := by
        have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
        have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
        field_simp [hn1, hn2]
        ring
      have hwt_pos : 0 < (n + 2 - k : ℝ) / ((n + 2 : ℝ) * (n + 1 : ℝ)) := by
        have : (k : ℝ) < (n + 2 : ℝ) := by exact_mod_cast (by omega : k < n + 2)
        exact div_pos (by linarith) (by positivity)
      by_cases hk_lt : k < n + 1
      · have hy_lt : y₁ < y₀ := by
          dsimp [y₀, y₁]; linarith [hlip.2 (by omega)]
        have hstep1 :
            ((n + 2 - k : ℝ) / (n + 2 : ℝ)) * (1 + bellmanV η k (n + 1)) +
              ((k : ℝ) / (n + 2 : ℝ)) * (-η + bellmanV η (k - 1) (n + 1)) ≤
            ((n + 2 - k : ℝ) / (n + 2 : ℝ)) * y₀ + ((k : ℝ) / (n + 2 : ℝ)) * y₁ :=
          add_le_add
            (mul_le_mul_of_nonneg_left (by linarith) hc0.le)
            (mul_le_mul_of_nonneg_left (by linarith) hc1.le)
        have hstep2 :
            ((n + 2 - k : ℝ) / (n + 2 : ℝ)) * y₀ + ((k : ℝ) / (n + 2 : ℝ)) * y₁ <
              ((n + 1 - (k - 1) : ℝ) / (n + 1 : ℝ)) * y₀ + (((k : ℝ) - 1) / (n + 1 : ℝ)) * y₁ := by
          nlinarith [hdiff_weights, hwt_pos, hy_lt]
        push_cast
        rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
        linarith
      · have hkeq1 : k = n + 1 := by omega
        subst hkeq1
        have hsub2 : n + 1 - 2 = n - 1 := by omega
        simp only [Nat.add_sub_cancel, hsub2] at hx0 hx1
        have hy0_eq : y₀ = 1 + bellmanV η n n := rfl
        have hy1_eq : y₁ = -η + bellmanV η (n - 1) n := by
          dsimp [y₁]; rw [hsub2]
        have hx0_lt : bellmanV η (n + 1) (n + 1) < bellmanV η n n := by
          rw [bellmanV_self hη.le, bellmanV_self hη.le]
          push_cast; nlinarith
        have hstep1 :
            ((n + 2 - (n + 1) : ℝ) / (n + 2 : ℝ)) * (1 + bellmanV η (n + 1) (n + 1)) +
              (((n + 1 : ℕ) : ℝ) / (n + 2 : ℝ)) * (-η + bellmanV η n (n + 1)) <
            ((n + 2 - (n + 1) : ℝ) / (n + 2 : ℝ)) * y₀ +
              (((n + 1 : ℕ) : ℝ) / (n + 2 : ℝ)) * y₁ := by
          refine add_lt_add_of_lt_of_le ?_ ?_
          · exact mul_lt_mul_of_pos_left (by rw [hy0_eq]; linarith)
              (by push_cast at hc0 ⊢; exact hc0)
          · exact mul_le_mul_of_nonneg_left (by rw [hy1_eq]; linarith [hx1]) (by positivity)
        have hstep2 :
            ((n + 2 - (n + 1) : ℝ) / (n + 2 : ℝ)) * y₀ +
              (((n + 1 : ℕ) : ℝ) / (n + 2 : ℝ)) * y₁ ≤
              ((n + 1 - ((n + 1) - 1) : ℝ) / (n + 1 : ℝ)) * y₀ +
                ((((n + 1 : ℕ) : ℝ) - 1) / (n + 1 : ℝ)) * y₁ := by
          push_cast at hdiff_weights hwt_pos ⊢
          nlinarith
        push_cast at hstep1 hstep2 ⊢
        rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, ← hy0_eq, ← hy1_eq]
        linarith

/-- **Theorem `thm:monotone2` (`arxiv.tex:670-700`)**: for `0 < k < n`,
`P(k, n) < P(k - 1, n - 1)` in `WithTop ℝ` (with `P(0, n - 1) = ⊤`). -/
theorem layerThresholdExt_lt_pred {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    layerThresholdExt k n < layerThresholdExt (k - 1) (n - 1) := by
  by_cases hk1' : k = 1
  · subst hk1'
    rw [layerThresholdExt_of_ne_zero (by omega), Nat.sub_self, layerThresholdExt_zero]
    exact WithTop.coe_lt_top _
  · have hk2 : 2 ≤ k := by omega
    rw [layerThresholdExt_of_ne_zero (by omega), layerThresholdExt_of_ne_zero (by omega),
      WithTop.coe_lt_coe]
    have hη_pos : 0 < layerThreshold (k - 1) (n - 1) :=
      layerThreshold_pos (by omega) (by omega)
    have hzero := (minLayerCost_layerThreshold (k := k - 1) (n := n - 1) (by omega) (by omega)).1
    rw [minLayerCost_eq_bellmanP _ (by omega) (by omega)] at hzero
    have hlt := bellmanP_lt_pred hη_pos hk2 hkn.le
    rw [hzero] at hlt
    rw [← minLayerCost_lt_zero_iff hk1 hkn.le, minLayerCost_eq_bellmanP _ hkn.le (by omega)]
    exact hlt

/-- Real-valued form of Theorem `thm:monotone2` for `1 < k < n`: `P(k, n) < P(k - 1, n - 1)`. -/
theorem layerThreshold_lt_pred {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    layerThreshold k n < layerThreshold (k - 1) (n - 1) := by
  have h := layerThresholdExt_lt_pred (by omega : 1 ≤ k) hkn
  rw [layerThresholdExt_of_ne_zero (by omega), layerThresholdExt_of_ne_zero (by omega),
    WithTop.coe_lt_coe] at h
  exact h

/-- **Corollary `cor:monotone2` (`arxiv.tex:702-710`)**: for `0 < k < n`, any irredundant optimal
non-empty decision tree `Q` for `P(k, n)` stops immediately on reading `true` at the root
(and in general makes no further queries after reading `true` at the root). -/
theorem cor_monotone2 {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (Q : DecisionTree (Fin n) Bool) (hQ : IsNonEmptyTree Q) (hirr : IsIrredundant Q)
    (hopt : layerTreeCost k n hkn.le (layerThreshold k n) Q =
      minLayerCost (layerThreshold k n) k n) :
    ∃ r : Fin n, IsLeafCylinder Q [(r, true)] :=
  lemma_leaf hk1 hkn.le (layerThresholdExt_lt_pred hk1 hkn) Q hQ hirr hopt

/-- General query-set form of Corollary `cor:monotone2` (no irredundancy assumption). -/
theorem cor_monotone2_queries {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (Q : DecisionTree (Fin n) Bool) (hQ : IsNonEmptyTree Q)
    (hopt : layerTreeCost k n hkn.le (layerThreshold k n) Q =
      minLayerCost (layerThreshold k n) k n) :
    ∃ r : Fin n, ∀ x : Fin n → Bool, x r = true → Q.queries x = {r} :=
  lemma_leaf_queries hk1 hkn.le (layerThresholdExt_lt_pred hk1 hkn) Q hQ hopt


end Papers.arxiv_2203_17168
