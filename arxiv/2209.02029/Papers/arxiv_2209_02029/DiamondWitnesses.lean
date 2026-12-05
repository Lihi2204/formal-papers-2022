module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo A. Carrasco, Diego Fuentes, Eduardo
   Moreno, "Approximation algorithm for resource-constrained project scheduling problems with
   net present value objective", arXiv:2209.02029, https://arxiv.org/abs/2209.02029. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02029.AggregationExtensions
public import Papers.arxiv_2209_02029.ApproximationGuarantee
public import Papers.arxiv_2209_02029.NestedPitClosure

/-!
# End-to-End `Fin 4` Diamond-DAG Intended-Domain Witnesses

Joint intended-domain witnesses on the non-degenerate 4-job, 2-resource diamond precedence DAG
`diamondDag` (`3 → {1, 2} → 0`) for Carrasco, Fuentes, and Moreno
(`main_arXiv.tex`, `arXiv:2209.02029`, Sections 4–5 and Appendix A):

1. **`diamondPosInst` & `diamondPos_endToEnd`**: jointly exercises `kahnPrioritySort` with
   `profitPriorityKey`, verifies `IsAggOptimal`, evaluates `algSort` to `(↑1, ↑3, ↑6, ↑9) ≤ 16`,
   applies repaired Theorem 1 (`algSort_approx_two_eps`), confirms `IsOrigOptimal`,
   `0 < optimalityGap`, `origNPV_ge_inv_one_add_optimalityGap`, and `aggAtEquivBy`.
2. **`diamondMixedInst` & `diamondMixed_pruning_and_kahn`**: exercises Section 5.1 tie-breaking
   `kahnPrioritySort_diamondDag_eq` and Section 5.3 earliest-completion horizon pruning
   `eq_bot_of_horizon_lt_earliestCompletion` (`earliestCompletion 3 = 9 > 8 = horizon`).

## Main declarations

- `Papers.arxiv_2209_02029.diamondPosInst`,
  `Papers.arxiv_2209_02029.diamondPosInst_isAcyclic`,
  `Papers.arxiv_2209_02029.diamondPosInterval`,
  `Papers.arxiv_2209_02029.diamondPosX`,
  `Papers.arxiv_2209_02029.diamondPos_endToEnd`.
- `Papers.arxiv_2209_02029.diamondMixedInst`,
  `Papers.arxiv_2209_02029.diamondMixedInst_isAcyclic`,
  `Papers.arxiv_2209_02029.diamondMixed_pruning_and_kahn`.

## Source correspondence

- `main_arXiv.tex` (`arXiv:2209.02029`): Sections 4, 5.1–5.3,
  and Appendix A.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_02029

open Finset Relation

section Helpers

private lemma nat_ceil_eq (n : ℕ) {x : ℝ} (h1 : ((n - 1 : ℕ) : ℝ) < x) (h2 : x ≤ (n : ℝ)) :
    Nat.ceil x = n := by
  refine le_antisymm (Nat.ceil_le.mpr h2) ?_; by_contra hlt
  linarith [Nat.le_ceil x, (Nat.cast_le.mpr (by omega) : (Nat.ceil x : ℝ) ≤ ((n - 1 : ℕ) : ℝ))]

private lemma card_Icc_inter_le_len (a b u : ℕ) :
    (Finset.Icc a b ∩ Finset.Icc 1 u).card ≤ b + 1 - a :=
  (Finset.card_le_card Finset.inter_subset_left).trans (by rw [Nat.card_Icc])

private lemma card_Icc_inter_le_sub (a b u : ℕ) (ha : 2 ≤ a) :
    (Finset.Icc a b ∩ Finset.Icc 1 u).card ≤ u - 1 := by
  have hsub : Finset.Icc a b ∩ Finset.Icc 1 u ⊆ Finset.Icc 2 u := fun v hv ↦ by
    simp only [Finset.mem_inter, Finset.mem_Icc] at hv ⊢; omega
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

private lemma card_Icc_inter_eq_zero_of_lt {a b u : ℕ} (hu : u < a) :
    (Finset.Icc a b ∩ Finset.Icc 1 u).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv; simp only [Finset.mem_inter, Finset.mem_Icc] at hv; omega

private lemma diamondDag_adj_iff (j k : Fin 4) :
    diamondDag.Adj j k ↔ (j = 3 ∧ (k = 1 ∨ k = 2)) ∨ ((j = 1 ∨ j = 2) ∧ k = 0) := .rfl

private lemma diamondProc_vals :
    diamondProc 0 = 1 ∧ diamondProc 1 = 2 ∧ diamondProc 2 = 5 ∧ diamondProc 3 = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma diamondDag_longestPath_edge {j k : Fin 4} (hjk : diamondDag.Adj j k) :
    longestPathDuration diamondDag diamondDag_isAcyclic diamondProc j k = diamondProc j := by
  obtain ⟨m, hjm, hmk, heq⟩ := exists_adj_longestPathDuration_eq_add diamondDag_isAcyclic
    diamondProc (TransGen.single hjk)
  have hm_eq : m = k := by
    by_contra hne
    have htr : TransGen diamondDag.Adj m k :=
      (reflTransGen_iff_eq_or_transGen.mp hmk).resolve_left (Ne.symm hne)
    have htc := (transClosure_adj diamondDag m k).mpr htr
    rw [transClosure_diamondDag] at htc
    dsimp only at htc
    fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all [diamondDag_adj_iff]
  rw [hm_eq, longestPathDuration_self, Nat.add_zero] at heq; exact heq

end Helpers

/-! ### 1. Positive-Profit `Fin 4` `diamondDag` End-to-End Witness -/

section DiamondEndToEndWitness

/-- Positive-profit 4-job, 2-resource instance on `diamondDag` (`3 → {1, 2} → 0`) with
`horizon = 16`, `procTime = (1, 2, 5, 3)`, `revenue = (2, 6, 4, 5)`, nontrivial `Fin 2` demands,
constant availabilities `(2, 5)`, and `discountRate = 1 / 10`. -/
noncomputable def diamondPosInst : ProjectInstance (Fin 4) (Fin 2) where
  horizon := 16
  revenue | 0 => 2 | 1 => 6 | 2 => 4 | 3 => 5
  procTime := diamondProc
  demand j k := if k = 0 then 1 else (j : ℝ) + 1
  avail _ k := if k = 0 then 2 else 5
  prec := diamondDag
  discountRate := 1 / 10

/-- Acyclicity proof for `diamondPosInst.prec`. -/
lemma diamondPosInst_isAcyclic : diamondPosInst.prec.IsAcyclic := diamondDag_isAcyclic

/-- Optimal aggregated interval vector for `diamondPosInst` at `ε = 1`: jobs `0, 1, 2, 3` finish
in intervals `0, 2, 3, 4`. -/
def diamondPosInterval : Fin 4 → ℕ | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4

/-- Binary aggregated solution `X*` placing each job `j` in `diamondPosInterval j`. -/
def diamondPosX (j : Fin 4) (s : ℕ) : ℝ := if s = diamondPosInterval j then 1 else 0

private lemma diamondPos_prec_check {j k : Fin 4} {Δ t : ℕ}
    (hΔ : longestPathDuration diamondPosInst.prec diamondPosInst_isAcyclic
      diamondPosInst.procTime j k = Δ)
    (ht_le : t ≤ 4)
    (hwhen : diamondPosInterval j ≤ t →
      1 ≤ tau 1 t - (Δ : ℝ) ∧ diamondPosInterval k ≤ intervalIdx 1 (tau 1 t - (Δ : ℝ))) :
    ∑ u ∈ Finset.Icc 0 t, diamondPosX j u ≤
      aggPrecBound 1 t (longestPathDuration diamondPosInst.prec diamondPosInst_isAcyclic
        diamondPosInst.procTime j k) (diamondPosX k) := by
  rw [hΔ]
  by_cases hjt : diamondPosInterval j ≤ t
  · obtain ⟨h1, hk⟩ := hwhen hjt
    rw [aggPrecBound_of_one_le h1]
    have hj_le : ∑ u ∈ Finset.Icc 0 t, diamondPosX j u ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ht_le)
        fun _ _ _ ↦ (Optimization.isBinary_ite _).nonneg).trans (by
          rw [show Finset.Icc 0 4 = {0, 1, 2, 3, 4} by decide]
          fin_cases j <;> norm_num [diamondPosX, diamondPosInterval])
    have hk_mem : diamondPosInterval k ∈ Finset.Icc 0 (intervalIdx 1 (tau 1 t - (Δ : ℝ))) :=
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk⟩
    have h1_le : 1 ≤ ∑ u ∈ Finset.Icc 0 (intervalIdx 1 (tau 1 t - (Δ : ℝ))), diamondPosX k u :=
      (by simp [diamondPosX] : (1 : ℝ) = diamondPosX k (diamondPosInterval k)).trans_le
        (Finset.single_le_sum (f := diamondPosX k)
          (fun u _ ↦ (Optimization.isBinary_ite (u = diamondPosInterval k)).nonneg) hk_mem)
    exact hj_le.trans h1_le
  · rw [Finset.sum_eq_zero fun u hu ↦ by
      simp [diamondPosX, show u ≠ diamondPosInterval j by
        have := (Finset.mem_Icc.mp hu).2; omega]]
    exact aggPrecBound_nonneg fun _ _ ↦ (Optimization.isBinary_ite _).nonneg

private lemma diamondPos_tau_vals :
    tau 1 1 = 2 ∧ tau 1 2 = 4 ∧ tau 1 3 = 8 ∧ tau 1 4 = 16 ∧ tau 1 5 = 32 :=
  ⟨by rw [tau_one]; norm_num, by rw [tau_def]; norm_num, by rw [tau_def]; norm_num,
   by rw [tau_def]; norm_num, by rw [tau_def]; norm_num⟩

private lemma diamondPos_aggHorizon : aggHorizon 1 diamondPosInst.horizon = 4 := by
  dsimp [diamondPosInst]
  rw [aggHorizon_def, Nat.cast_ofNat, ← diamondPos_tau_vals.2.2.2.1, intervalIdx_tau zero_lt_one]

private lemma diamondPos_idx_proc :
    intervalIdx 1 ((diamondPosInst.procTime 0 : ℕ) : ℝ) = 0 ∧
    intervalIdx 1 ((diamondPosInst.procTime 1 : ℕ) : ℝ) = 1 ∧
    intervalIdx 1 ((diamondPosInst.procTime 2 : ℕ) : ℝ) = 3 ∧
    intervalIdx 1 ((diamondPosInst.procTime 3 : ℕ) : ℝ) = 2 := by
  obtain ⟨htau1, htau2, htau3, -, -⟩ := diamondPos_tau_vals
  dsimp [diamondPosInst]; rw [diamondProc_vals.1, diamondProc_vals.2.1,
    diamondProc_vals.2.2.1, diamondProc_vals.2.2.2]
  refine ⟨(intervalIdx_eq_zero_iff zero_lt_one).mpr (by norm_num),
    by rw [Nat.cast_ofNat, ← htau1, intervalIdx_tau zero_lt_one],
    intervalIdx_eq_of_bounds zero_lt_one 3 (by decide) (by rw [htau2]; norm_num)
      (by rw [htau3]; norm_num),
    intervalIdx_eq_of_bounds zero_lt_one 2 (by decide) (by rw [htau1]; norm_num)
      (by rw [htau2]; norm_num)⟩

private lemma diamondPos_deltas :
    longestPathDuration diamondPosInst.prec diamondPosInst_isAcyclic
        diamondPosInst.procTime 1 0 = 2 ∧
    longestPathDuration diamondPosInst.prec diamondPosInst_isAcyclic
        diamondPosInst.procTime 2 0 = 5 ∧
    longestPathDuration diamondPosInst.prec diamondPosInst_isAcyclic
        diamondPosInst.procTime 3 1 = 3 ∧
    longestPathDuration diamondPosInst.prec diamondPosInst_isAcyclic
        diamondPosInst.procTime 3 2 = 3 ∧
    longestPathDuration diamondPosInst.prec diamondPosInst_isAcyclic
        diamondPosInst.procTime 3 0 = 8 :=
  ⟨(diamondDag_longestPath_edge ((diamondDag_adj_iff 1 0).mpr (.inr ⟨.inl rfl, rfl⟩))).trans rfl,
   (diamondDag_longestPath_edge ((diamondDag_adj_iff 2 0).mpr (.inr ⟨.inr rfl, rfl⟩))).trans rfl,
   (diamondDag_longestPath_edge ((diamondDag_adj_iff 3 1).mpr (.inl ⟨rfl, .inl rfl⟩))).trans rfl,
   (diamondDag_longestPath_edge ((diamondDag_adj_iff 3 2).mpr (.inl ⟨rfl, .inr rfl⟩))).trans rfl,
   longestPathDuration_diamondDag_three_zero⟩

private lemma diamondPos_kahn :
    kahnPrioritySort diamondPosInst.prec diamondPosInst_isAcyclic
      (profitPriorityKey diamondPosInterval diamondPosInst.revenue) Finset.univ = [0, 1, 2, 3] := by
  let key := profitPriorityKey diamondPosInterval diamondPosInst.revenue
  change kahnPrioritySort diamondDag diamondDag_isAcyclic key Finset.univ = [0, 1, 2, 3]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  rw [kahnPrioritySort_eq_cons_of_unique_min diamondDag diamondDag_isAcyclic key (j := 0)
      (by decide) (fun k _ ↦ by fin_cases k <;> rw [diamondDag_adj_iff] <;> decide)
      (fun j' _ hr' hne ↦ by
        fin_cases j'
        · exact (hne rfl).elim
        · exact (hr' 0 (by decide) ((diamondDag_adj_iff 1 0).mpr (.inr ⟨.inl rfl, rfl⟩))).elim
        · exact (hr' 0 (by decide) ((diamondDag_adj_iff 2 0).mpr (.inr ⟨.inr rfl, rfl⟩))).elim
        · exact (hr' 1 (by decide) ((diamondDag_adj_iff 3 1).mpr (.inl ⟨rfl, .inl rfl⟩))).elim),
    show ({0, 1, 2, 3} : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide]
  rw [kahnPrioritySort_eq_cons_of_unique_min diamondDag diamondDag_isAcyclic key (j := 1)
      (by decide) (fun k hk ↦ by fin_cases k <;> rw [diamondDag_adj_iff] <;> simp_all)
      (fun j' hj' hr' hne ↦ by
        fin_cases j'
        · simp at hj'
        · exact (hne rfl).elim
        · rw [profitPriorityKey_lt_iff]; left; decide
        · exact (hr' 1 (by decide) ((diamondDag_adj_iff 3 1).mpr (.inl ⟨rfl, .inl rfl⟩))).elim),
    show ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} by decide]
  rw [kahnPrioritySort_eq_cons_of_unique_min diamondDag diamondDag_isAcyclic key (j := 2)
      (by decide) (fun k hk ↦ by fin_cases k <;> rw [diamondDag_adj_iff] <;> simp_all)
      (fun j' hj' hr' hne ↦ by fin_cases j' <;> simp_all [diamondDag_adj_iff]),
    show ({2, 3} : Finset (Fin 4)).erase 2 = {3} by decide]
  rw [kahnPrioritySort_eq_cons_of_unique_min diamondDag diamondDag_isAcyclic key (j := 3)
      (by decide) (fun k hk ↦ by fin_cases k <;> rw [diamondDag_adj_iff] <;> simp_all)
      (fun j' hj' _ hne ↦ by fin_cases j' <;> simp_all),
    show ({3} : Finset (Fin 4)).erase 3 = ∅ by decide, kahnPrioritySort_empty]

private lemma diamondPos_isAggFeasible :
    IsAggFeasible diamondPosInst diamondPosInst_isAcyclic 1 diamondPosX := by
  obtain ⟨htau1, htau2, htau3, htau4, htau5⟩ := diamondPos_tau_vals
  have hTI := diamondPos_aggHorizon
  have hidx_proc := diamondPos_idx_proc
  obtain ⟨hΔ10, hΔ20, hΔ31, hΔ32, hΔ30⟩ := diamondPos_deltas
  have hidx_sum : ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ, tau 1 (k - 1) < x → x ≤ tau 1 k →
      intervalIdx 1 x = k := fun k hk _ hlt hle ↦ intervalIdx_eq_of_bounds zero_lt_one k hk hlt hle
  rw [isAggFeasible_iff]
  refine ⟨fun j s ↦ Optimization.isBinary_ite _,
    fun j s hs ↦ by
      rw [hTI] at hs; fin_cases j <;> simp [diamondPosX, diamondPosInterval, show s ≠ 0 by omega,
        show s ≠ 2 by omega, show s ≠ 3 by omega, show s ≠ 4 by omega],
    fun j s hs ↦ by
      fin_cases j
      · change s < intervalIdx 1 ((diamondPosInst.procTime 0 : ℕ) : ℝ) at hs
        rw [hidx_proc.1] at hs; exact absurd hs (Nat.not_lt_zero s)
      · change s < intervalIdx 1 ((diamondPosInst.procTime 1 : ℕ) : ℝ) at hs
        rw [hidx_proc.2.1] at hs; simp [diamondPosX, diamondPosInterval, show s ≠ 2 by omega]
      · change s < intervalIdx 1 ((diamondPosInst.procTime 2 : ℕ) : ℝ) at hs
        rw [hidx_proc.2.2.1] at hs; simp [diamondPosX, diamondPosInterval, show s ≠ 3 by omega]
      · change s < intervalIdx 1 ((diamondPosInst.procTime 3 : ℕ) : ℝ) at hs
        rw [hidx_proc.2.2.2] at hs; simp [diamondPosX, diamondPosInterval, show s ≠ 4 by omega],
    fun j ↦ by rw [hTI, show Finset.Icc 0 4 = {0, 1, 2, 3, 4} by decide]
               fin_cases j <;> norm_num [diamondPosX, diamondPosInterval],
    fun j k hjk t ht ↦ ?_, fun t ht k ↦ ?_⟩
  · rw [hTI, Finset.mem_Icc] at ht
    have hj_cases : (j = 1 ∧ k = 0) ∨ (j = 2 ∧ k = 0) ∨ (j = 3 ∧ k = 1) ∨ (j = 3 ∧ k = 2) ∨
        (j = 3 ∧ k = 0) := by
      have htc := (transClosure_adj diamondDag j k).mpr hjk
      rw [transClosure_diamondDag] at htc
      rcases htc with hadj | ⟨rfl, rfl⟩
      · rw [diamondDag_adj_iff] at hadj
        rcases hadj with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> tauto
      · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    rcases hj_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact diamondPos_prec_check hΔ10 ht.2 fun h ↦ by
        dsimp [diamondPosInterval] at h
        exact ⟨by have := (tau_le_tau_iff zero_lt_one).mpr h; rw [htau2] at this; norm_cast at *
                  linarith, Nat.zero_le _⟩
    · exact diamondPos_prec_check hΔ20 ht.2 fun h ↦ by
        dsimp [diamondPosInterval] at h
        exact ⟨by have := (tau_le_tau_iff zero_lt_one).mpr h; rw [htau3] at this; norm_cast at *
                  linarith, Nat.zero_le _⟩
    · exact diamondPos_prec_check hΔ31 ht.2 fun h ↦ by
        obtain rfl : t = 4 := by dsimp [diamondPosInterval] at h; omega
        exact ⟨by rw [htau4]; norm_num, by
          rw [htau4, show (16 - (3 : ℕ) : ℝ) = 13 by norm_num,
            hidx_sum 4 (by decide) _ (by rw [htau3]; norm_num) (by rw [htau4]; norm_num)]; decide⟩
    · exact diamondPos_prec_check hΔ32 ht.2 fun h ↦ by
        obtain rfl : t = 4 := by dsimp [diamondPosInterval] at h; omega
        exact ⟨by rw [htau4]; norm_num, by
          rw [htau4, show (16 - (3 : ℕ) : ℝ) = 13 by norm_num,
            hidx_sum 4 (by decide) _ (by rw [htau3]; norm_num) (by rw [htau4]; norm_num)]; decide⟩
    · exact diamondPos_prec_check hΔ30 ht.2 fun h ↦ by
        obtain rfl : t = 4 := by dsimp [diamondPosInterval] at h; omega
        exact ⟨by rw [htau4]; norm_num, by
          rw [htau4, show (16 - (8 : ℕ) : ℝ) = 8 by norm_num, ← htau3,
            intervalIdx_tau zero_lt_one]; decide⟩
  · rw [hTI, Finset.mem_Icc] at ht; rw [Fin.sum_univ_four]
    dsimp only [diamondPosInst]; rw [diamondProc_vals.1, diamondProc_vals.2.1,
      diamondProc_vals.2.2.1, diamondProc_vals.2.2.2]
    push_cast
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with
        rfl | rfl | rfl | rfl | rfl
    · rw [hidx_sum 1 (by decide) _ (by rw [tau_zero]; norm_num) (by rw [tau_zero, htau1]; norm_num),
        hidx_sum 2 (by decide) _ (by rw [tau_zero, htau1]; norm_num)
          (by rw [tau_zero, htau2]; norm_num),
        hidx_sum 3 (by decide) _ (by rw [tau_zero, htau2]; norm_num)
          (by rw [tau_zero, htau3]; norm_num),
        hidx_sum 2 (by decide) _ (by rw [tau_zero, htau1]; norm_num)
          (by rw [tau_zero, htau2]; norm_num),
        tau_zero, nat_ceil_eq 1 (by norm_num) (by norm_num)]
      fin_cases k <;> norm_num [diamondPosX, diamondPosInterval, Finset.sum_Icc_succ_top]
    · rw [hidx_sum 2 (by decide) _ (by rw [htau1]; norm_num) (by rw [htau1, htau2]; norm_num),
        hidx_sum 2 (by decide) _ (by rw [htau1]; norm_num) (by rw [htau1, htau2]; norm_num),
        hidx_sum 3 (by decide) _ (by rw [htau1, htau2]; norm_num) (by rw [htau1, htau3]; norm_num),
        hidx_sum 3 (by decide) _ (by rw [htau1, htau2]; norm_num) (by rw [htau1, htau3]; norm_num),
        nat_ceil_eq 2 (by rw [htau1]; norm_num) (by rw [htau1]; norm_num)]
      fin_cases k <;> norm_num [diamondPosX, diamondPosInterval, htau1, Finset.sum_Icc_succ_top]
    · rw [hidx_sum 3 (by decide) _ (by rw [htau2]; norm_num) (by rw [htau2, htau3]; norm_num),
        hidx_sum 3 (by decide) _ (by rw [htau2]; norm_num) (by rw [htau2, htau3]; norm_num),
        hidx_sum 4 (by decide) _ (by rw [htau2, htau3]; norm_num) (by rw [htau2, htau4]; norm_num),
        hidx_sum 3 (by decide) _ (by rw [htau2]; norm_num) (by rw [htau2, htau3]; norm_num),
        nat_ceil_eq 4 (by rw [htau2]; norm_num) (by rw [htau2]; norm_num)]
      fin_cases k <;>
        norm_num [diamondPosX, diamondPosInterval, htau2, htau3, Finset.sum_Icc_succ_top]
    · rw [hidx_sum 4 (by decide) _ (by rw [htau3]; norm_num) (by rw [htau3, htau4]; norm_num),
        hidx_sum 4 (by decide) _ (by rw [htau3]; norm_num) (by rw [htau3, htau4]; norm_num),
        hidx_sum 4 (by decide) _ (by rw [htau3]; norm_num) (by rw [htau3, htau4]; norm_num),
        hidx_sum 4 (by decide) _ (by rw [htau3]; norm_num) (by rw [htau3, htau4]; norm_num),
        nat_ceil_eq 8 (by rw [htau3]; norm_num) (by rw [htau3]; norm_num)]
      fin_cases k <;>
        norm_num [diamondPosX, diamondPosInterval, htau1, htau2, htau3, Finset.sum_Icc_succ_top]
    · rw [hidx_sum 5 (by decide) _ (by rw [htau4]; norm_num) (by rw [htau4, htau5]; norm_num),
        hidx_sum 5 (by decide) _ (by rw [htau4]; norm_num) (by rw [htau4, htau5]; norm_num),
        hidx_sum 5 (by decide) _ (by rw [htau4]; norm_num) (by rw [htau4, htau5]; norm_num),
        hidx_sum 5 (by decide) _ (by rw [htau4]; norm_num) (by rw [htau4, htau5]; norm_num),
        nat_ceil_eq 16 (by rw [htau4]; norm_num) (by rw [htau4]; norm_num)]
      fin_cases k <;> norm_num [diamondPosX, diamondPosInterval, htau1, htau2, htau3, htau4,
        Finset.sum_Icc_succ_top]

private lemma diamondPos_isAggOptimal :
    IsAggOptimal diamondPosInst diamondPosInst_isAcyclic 1 diamondPosX := by
  obtain ⟨htau1, -, htau3, -, -⟩ := diamondPos_tau_vals
  have hTI := diamondPos_aggHorizon
  have hidx_proc := diamondPos_idx_proc
  obtain ⟨hΔ10, -, -, -, hΔ30⟩ := diamondPos_deltas
  refine ⟨diamondPos_isAggFeasible, fun Y hY ↦ ?_⟩
  have hY1_le : ∀ t ≤ 1, ∑ u ∈ Finset.Icc 0 t, Y 1 u ≤ 0 := fun t ht ↦ by
    have hp := hY.prec_le (TransGen.single ((diamondDag_adj_iff 1 0).mpr (.inr ⟨.inl rfl, rfl⟩)))
      (t := t) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by rw [hTI]; omega⟩)
    rwa [hΔ10, aggPrecBound_of_lt_one (by
      have := (tau_le_tau_iff zero_lt_one).mpr ht; rw [htau1, Nat.cast_ofNat] at *
      linarith)] at hp
  have hY1_0 : Y 1 0 = 0 := le_antisymm (by simpa using hY1_le 0 (by decide)) (hY.nonneg 1 0)
  have hY1_1 : Y 1 1 = 0 := le_antisymm
    ((Finset.single_le_sum (fun u _ ↦ hY.nonneg 1 u)
      (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)).trans (hY1_le 1 (by decide))) (hY.nonneg 1 1)
  have hY2_012 : Y 2 0 = 0 ∧ Y 2 1 = 0 ∧ Y 2 2 = 0 :=
    ⟨hY.eq_zero_of_lt_intervalIdx 2 (by rw [hidx_proc.2.2.1]; decide),
     hY.eq_zero_of_lt_intervalIdx 2 (by rw [hidx_proc.2.2.1]; decide),
     hY.eq_zero_of_lt_intervalIdx 2 (by rw [hidx_proc.2.2.1]; decide)⟩
  have hY3_le : ∀ t ≤ 3, ∑ u ∈ Finset.Icc 0 t, Y 3 u ≤ 0 := fun t ht ↦ by
    have htr : TransGen diamondPosInst.prec.Adj 3 0 :=
      (TransGen.single ((diamondDag_adj_iff 3 1).mpr (.inl ⟨rfl, .inl rfl⟩))).tail
        ((diamondDag_adj_iff 1 0).mpr (.inr ⟨.inl rfl, rfl⟩))
    have hp := hY.prec_le htr (t := t) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by rw [hTI]; omega⟩)
    rwa [hΔ30, aggPrecBound_of_lt_one (by
      have := (tau_le_tau_iff zero_lt_one).mpr ht; rw [htau3, Nat.cast_ofNat] at *
      linarith)] at hp
  have hY3_0 : Y 3 0 = 0 := le_antisymm (by simpa using hY3_le 0 (by decide)) (hY.nonneg 3 0)
  have hY3_1 : Y 3 1 = 0 := le_antisymm ((Finset.single_le_sum (fun u _ ↦ hY.nonneg 3 u)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)).trans (hY3_le 1 (by decide))) (hY.nonneg 3 1)
  have hY3_2 : Y 3 2 = 0 := le_antisymm ((Finset.single_le_sum (fun u _ ↦ hY.nonneg 3 u)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)).trans (hY3_le 2 (by decide))) (hY.nonneg 3 2)
  have hY3_3 : Y 3 3 = 0 := le_antisymm ((Finset.single_le_sum (fun u _ ↦ hY.nonneg 3 u)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)).trans (hY3_le 3 (by decide))) (hY.nonneg 3 3)
  have hstart_mono : ∀ s₀ s : ℕ, s₀ ≤ s → intervalStart 1 s₀ ≤ intervalStart 1 s := by
    intro s₀ s hle; rcases s₀ with _ | s₀
    · rw [intervalStart_zero]; exact one_le_intervalStart zero_le_one s
    · rw [intervalStart_succ]; obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      rw [intervalStart_succ, tau_le_tau_iff zero_lt_one]; omega
  rw [aggNPV_def, aggNPV_def, hTI]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have hfpos : 0 < diamondPosInst.revenue j := by dsimp [diamondPosInst]; fin_cases j <;> norm_num
  have hr : 0 ≤ diamondPosInst.discountRate := by dsimp [diamondPosInst]; norm_num
  simp only [hfpos, ↓reduceIte]
  have hlb : ∀ s ∈ Finset.Icc 0 4, Y j s ≠ 0 → diamondPosInterval j ≤ s := fun s _ hne ↦ by
    fin_cases j
    · exact Nat.zero_le s
    · rcases (by omega : s = 0 ∨ s = 1 ∨ 2 ≤ s) with rfl | rfl | hs2 <;>
        first | exact absurd hY1_0 hne | exact absurd hY1_1 hne | exact hs2
    · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ 3 ≤ s) with rfl | rfl | rfl | hs3 <;>
        first | exact absurd hY2_012.1 hne | exact absurd hY2_012.2.1 hne |
          exact absurd hY2_012.2.2 hne | exact hs3
    · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ 4 ≤ s) with
          rfl | rfl | rfl | rfl | hs4 <;>
        first | exact absurd hY3_0 hne | exact absurd hY3_1 hne | exact absurd hY3_2 hne |
          exact absurd hY3_3 hne | exact hs4
  have hsum_le : ∑ s ∈ Finset.Icc 0 4, (diamondPosInst.revenue j /
      (1 + diamondPosInst.discountRate) ^ intervalStart 1 s) * Y j s ≤
      (diamondPosInst.revenue j / (1 + diamondPosInst.discountRate) ^
        intervalStart 1 (diamondPosInterval j)) * ∑ s ∈ Finset.Icc 0 4, Y j s := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
    by_cases h0 : Y j s = 0
    · rw [h0, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hfpos.le
        (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (hstart_mono _ _ (hlb s hs h0)))) (hY.nonneg j s)
  have hRHS_eq : ∑ s ∈ Finset.Icc 0 4, (diamondPosInst.revenue j /
      (1 + diamondPosInst.discountRate) ^ intervalStart 1 s) * diamondPosX j s =
      diamondPosInst.revenue j / (1 + diamondPosInst.discountRate) ^
        intervalStart 1 (diamondPosInterval j) := by
    rw [Finset.sum_eq_single (diamondPosInterval j)
      (fun s _ hne ↦ by simp [diamondPosX, hne])
      (fun hn ↦ by fin_cases j <;> simp [diamondPosInterval] at hn)]
    simp [diamondPosX]
  rw [hRHS_eq]
  have hsum_j := hY.sum_le_one j; rw [hTI] at hsum_j
  exact hsum_le.trans ((mul_le_mul_of_nonneg_left hsum_j
    (div_nonneg hfpos.le (Real.rpow_pos_of_pos (by linarith) _).le)).trans_eq (mul_one _))

private lemma diamondPos_algSort_vals :
    let C := algSort diamondPosInst 1 diamondPosX [0, 1, 2, 3]
    C 0 = WithBot.some 1 ∧ C 1 = WithBot.some 3 ∧ C 2 = WithBot.some 6 ∧ C 3 = WithBot.some 9 := by
  obtain ⟨htau1, htau2, htau3, -, -⟩ := diamondPos_tau_vals
  have hTI := diamondPos_aggHorizon
  have horder : algJobOrder (aggHorizon 1 diamondPosInst.horizon) diamondPosX [0, 1, 2, 3] =
      [(0, 0), (1, 2), (2, 3), (3, 4)] := by
    classical
    rw [algJobOrder_def, hTI, show List.range (4 + 1) = [0, 1, 2, 3, 4] by decide]
    simp [diamondPosX, diamondPosInterval]
  have hres_avail : ∀ (u : ℕ) (k : Fin 2) (lhs : ℝ),
      (k = 0 → lhs ≤ 2 * (u : ℝ)) → (k = 1 → lhs ≤ 5 * (u : ℝ)) → 1 ≤ u →
      lhs ≤ cumResourceAvail diamondPosInst u k := fun u k lhs hk0 hk1 _ ↦ by
    rw [cumResourceAvail_def]; dsimp only [diamondPosInst]
    fin_cases k <;> dsimp
    · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show u + 1 - 1 = u by omega, mul_comm]
      exact hk0 rfl
    · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show u + 1 - 1 = u by omega, mul_comm]
      exact hk1 rfl
  have hest0 : algEarliestStartTime diamondPosInst 1 (fun _ ↦ ⊥) 0 0 = 1 := by
    refine le_antisymm ?_ (procTime_le_algEarliestStartTime diamondPosInst 1 _ 0 0)
    rw [algEarliestStartTime_def]
    refine max_le (max_le (by simp) (by dsimp [diamondPosInst]; rw [diamondProc_vals.1]))
      (Finset.sup_le fun k _ ↦ by split_ifs <;> exact Nat.zero_le _)
  have hres0 : HasCumResourcesFor diamondPosInst (fun _ ↦ ⊥) 0 1 := fun u hu k ↦ by
    rw [cumResourceUsage_bot, schedTerm_bot, sub_zero, zero_add, schedTerm_coe]
    dsimp only [diamondPosInst]; rw [diamondProc_vals.1]
    have hc0 := card_Icc_inter_le_len 1 1 u
    refine hres_avail u k _ (fun hk0 ↦ ?_) (fun hk1 ↦ ?_) hu
    · rw [hk0]; norm_num; exact_mod_cast (hc0.trans (by omega : 1 ≤ 2 * u))
    · rw [hk1]; norm_num; exact_mod_cast (hc0.trans (by omega : 1 ≤ 5 * u))
  have hstep0 := algStep_eq_update_of_earliest hest0 hres0
  let C1 := Function.update (fun _ : Fin 4 ↦ (⊥ : WithBot ℕ)) 0 (1 : ℕ)
  have hC1_0 : C1 0 = WithBot.some 1 := by dsimp only [C1]; rw [Function.update_self]; rfl
  have hest1 : algEarliestStartTime diamondPosInst 1 C1 1 2 = 3 := by
    refine le_antisymm ?_ (by
      have h := prec_add_le_algEarliestStartTime diamondPosInst 1 C1
        ((diamondDag_adj_iff 1 0).mpr (.inr ⟨.inl rfl, rfl⟩)) hC1_0 2
      simpa [diamondPosInst, diamondProc_vals] using h)
    rw [algEarliestStartTime_def]
    refine max_le (max_le (by rw [intervalFirstPeriod_succ, htau1]; norm_num)
      (by dsimp [diamondPosInst]; rw [diamondProc_vals.2.1]; decide)) (Finset.sup_le fun k _ ↦ ?_)
    fin_cases k <;> simp [C1, diamondPosInst, diamondDag_adj_iff, diamondProc_vals,
      Function.update_self]
  have hres1 : HasCumResourcesFor diamondPosInst C1 1 3 := fun u hu k ↦ by
    rw [cumResourceUsage_def, Fin.sum_univ_four]
    simp only [C1, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), schedTerm_bot, schedTerm_coe,
      add_zero, sub_zero]
    dsimp only [diamondPosInst]; rw [diamondProc_vals.1, diamondProc_vals.2.1]
    simp only [Nat.reduceAdd, Nat.reduceSub]
    have hc0 := card_Icc_inter_le_len 1 1 u
    have hc1 := card_Icc_inter_le_len 2 3 u
    have hc1_u := card_Icc_inter_le_sub 2 3 u (by decide)
    refine hres_avail u k _ (fun hk0 ↦ ?_) (fun hk1 ↦ ?_) hu
    · rw [hk0]; simp only [↓reduceIte, one_mul]; norm_cast; omega
    · rw [hk1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [show ((0 : Fin 4) : ℝ) + 1 = 1 by norm_num,
        show ((1 : Fin 4) : ℝ) + 1 = 2 by norm_num, one_mul]
      rcases eq_or_lt_of_le hu with rfl | hu2
      · rw [card_Icc_inter_eq_zero_of_lt (by decide : 1 < 2)]; norm_cast
      · norm_cast; omega
  have hstep1 := algStep_eq_update_of_earliest hest1 hres1
  let C2 := Function.update C1 1 (3 : ℕ)
  have hC2_0 : C2 0 = WithBot.some 1 := by
    dsimp only [C2]; rw [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1), hC1_0]
  have hest2 : algEarliestStartTime diamondPosInst 1 C2 2 3 = 6 := by
    refine le_antisymm ?_ (by
      have h := prec_add_le_algEarliestStartTime diamondPosInst 1 C2
        ((diamondDag_adj_iff 2 0).mpr (.inr ⟨.inr rfl, rfl⟩)) hC2_0 3
      simpa [diamondPosInst, diamondProc_vals] using h)
    rw [algEarliestStartTime_def]
    refine max_le (max_le (by rw [intervalFirstPeriod_succ, htau2]; norm_num)
      (by dsimp [diamondPosInst]; rw [diamondProc_vals.2.2.1]; decide)) (Finset.sup_le fun k _ ↦ ?_)
    fin_cases k <;> simp [C2, C1, diamondPosInst, diamondDag_adj_iff, diamondProc_vals,
      Function.update_self, Function.update_of_ne]
  have hres2 : HasCumResourcesFor diamondPosInst C2 2 6 := fun u hu k ↦ by
    rw [cumResourceUsage_def, Fin.sum_univ_four]
    simp only [C2, C1, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0),
      schedTerm_bot, schedTerm_coe, add_zero, sub_zero]
    dsimp only [diamondPosInst]
    rw [diamondProc_vals.1, diamondProc_vals.2.1, diamondProc_vals.2.2.1]
    simp only [Nat.reduceAdd, Nat.reduceSub]
    have hc0 := card_Icc_inter_le_len 1 1 u
    have hc1 := card_Icc_inter_le_len 2 3 u; have hc1_u := card_Icc_inter_le_sub 2 3 u (by decide)
    have hc2 := card_Icc_inter_le_len 2 6 u; have hc2_u := card_Icc_inter_le_sub 2 6 u (by decide)
    refine hres_avail u k _ (fun hk0 ↦ ?_) (fun hk1 ↦ ?_) hu
    · rw [hk0]; simp only [↓reduceIte, one_mul]; norm_cast; omega
    · rw [hk1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [show ((0 : Fin 4) : ℝ) + 1 = 1 by norm_num,
        show ((1 : Fin 4) : ℝ) + 1 = 2 by norm_num,
        show ((2 : Fin 4) : ℝ) + 1 = 3 by norm_num, one_mul]
      norm_cast; omega
  have hstep2 := algStep_eq_update_of_earliest hest2 hres2
  let C3 := Function.update C2 2 (6 : ℕ)
  have hC3_1 : C3 1 = WithBot.some 3 := by
    dsimp only [C3, C2]
    rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), Function.update_self]; rfl
  have hC3_2 : C3 2 = WithBot.some 6 := by dsimp only [C3]; rw [Function.update_self]; rfl
  have hest3 : algEarliestStartTime diamondPosInst 1 C3 3 4 = 9 := by
    refine le_antisymm ?_ (by
      have h := prec_add_le_algEarliestStartTime diamondPosInst 1 C3
        ((diamondDag_adj_iff 3 2).mpr (.inl ⟨rfl, .inr rfl⟩)) hC3_2 4
      simpa [diamondPosInst, diamondProc_vals] using h)
    rw [algEarliestStartTime_def]
    refine max_le (max_le (by rw [intervalFirstPeriod_succ, htau3]; norm_num)
      (by dsimp [diamondPosInst]; rw [diamondProc_vals.2.2.2]; decide)) (Finset.sup_le fun k _ ↦ ?_)
    fin_cases k <;> simp [C3, C2, C1, diamondPosInst, diamondDag_adj_iff, diamondProc_vals,
      Function.update_self, Function.update_of_ne]
  have hres3 : HasCumResourcesFor diamondPosInst C3 3 9 := fun u hu k ↦ by
    rw [cumResourceUsage_def, Fin.sum_univ_four]
    simp only [C3, C2, C1, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0),
      schedTerm_bot, schedTerm_coe, add_zero, sub_zero]
    dsimp only [diamondPosInst]
    rw [diamondProc_vals.1, diamondProc_vals.2.1, diamondProc_vals.2.2.1, diamondProc_vals.2.2.2]
    simp only [Nat.reduceAdd, Nat.reduceSub]
    have hc0 := card_Icc_inter_le_len 1 1 u
    have hc1 := card_Icc_inter_le_len 2 3 u; have hc1_u := card_Icc_inter_le_sub 2 3 u (by decide)
    have hc2 := card_Icc_inter_le_len 2 6 u; have hc2_u := card_Icc_inter_le_sub 2 6 u (by decide)
    have hc3 := card_Icc_inter_le_len 7 9 u
    refine hres_avail u k _ (fun hk0 ↦ ?_) (fun hk1 ↦ ?_) hu
    · rw [hk0]; simp only [↓reduceIte, one_mul]
      rcases le_or_gt u 6 with hu6 | hu7
      · rw [card_Icc_inter_eq_zero_of_lt (a := 7) (b := 9) (by omega)]; norm_cast; omega
      · norm_cast; omega
    · rw [hk1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [show ((0 : Fin 4) : ℝ) + 1 = 1 by norm_num,
        show ((1 : Fin 4) : ℝ) + 1 = 2 by norm_num,
        show ((2 : Fin 4) : ℝ) + 1 = 3 by norm_num,
        show ((3 : Fin 4) : ℝ) + 1 = 4 by norm_num, one_mul]
      rcases le_or_gt u 6 with hu6 | hu7
      · rw [card_Icc_inter_eq_zero_of_lt (a := 7) (b := 9) (by omega)]; norm_cast; omega
      · norm_cast; omega
  have hstep3 := algStep_eq_update_of_earliest hest3 hres3
  let C := algSort diamondPosInst 1 diamondPosX [0, 1, 2, 3]
  have halg_eq : C = Function.update C3 3 (9 : ℕ) := by
    change algSort diamondPosInst 1 diamondPosX [0, 1, 2, 3] = _
    rw [algSort_def, horder]; dsimp only [List.foldl]
    rw [hstep0, show algStep diamondPosInst 1 C1 1 2 = C2 from hstep1,
      show algStep diamondPosInst 1 C2 2 3 = C3 from hstep2, hstep3]
  have hC0 : C 0 = WithBot.some 1 := by
    rw [halg_eq, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3)]
    dsimp only [C3]; rw [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2)]
    dsimp only [C2]; rw [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1), hC1_0]
  have hC1 : C 1 = WithBot.some 3 := by
    rw [halg_eq, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3), hC3_1]
  have hC2 : C 2 = WithBot.some 6 := by
    rw [halg_eq, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3), hC3_2]
  have hC3 : C 3 = WithBot.some 9 := by rw [halg_eq, Function.update_self]; rfl
  exact ⟨hC0, hC1, hC2, hC3⟩

/-- End-to-end joint intended-domain witness on `diamondPosInst` (`Fin 4` diamond DAG, `Fin 2`
resources, `ε = 1`): exercises `kahnPrioritySort` with `profitPriorityKey`, proves `diamondPosX`
is `IsAggOptimal`, proves `algSort` returns `(↑1, ↑3, ↑6, ↑9) ≤ 16`, verifies all hypotheses of
repaired Theorem 1 (`algSort_approx_two_eps`), confirms `IsOrigOptimal`, `0 < optimalityGap`,
`origNPV_ge_inv_one_add_optimalityGap`, and `aggAtEquivBy`. -/
theorem diamondPos_endToEnd :
    HasPosProcTime diamondPosInst ∧ HasNonnegDemand diamondPosInst ∧
    HasNonnegAvail diamondPosInst ∧ diamondPosInst.prec.IsAcyclic ∧
    (∀ j : Fin 4, 0 ≤ diamondPosInst.revenue j) ∧
    kahnPrioritySort diamondPosInst.prec diamondPosInst_isAcyclic
        (profitPriorityKey diamondPosInterval diamondPosInst.revenue) Finset.univ = [0, 1, 2, 3] ∧
    IsAggOptimal diamondPosInst diamondPosInst_isAcyclic 1 diamondPosX ∧
    let C := algSort diamondPosInst 1 diamondPosX [0, 1, 2, 3]
    (C 0 = WithBot.some 1 ∧ C 1 = WithBot.some 3 ∧ C 2 = WithBot.some 6 ∧ C 3 = WithBot.some 9) ∧
    IsScheduleFeasible diamondPosInst diamondPosInst.horizon C ∧
    IsOrigOptimal diamondPosInst (scheduleToBin C) ∧
    0 < origOptValue diamondPosInst ∧
    0 < optimalityGap diamondPosInst 1 diamondPosX (scheduleToBin C) ∧
    gammaPaper diamondPosInst.discountRate diamondPosInst.horizon 1 * origOptValue diamondPosInst ≤
      origNPV diamondPosInst (scheduleToBin C) ∧
    origOptValue diamondPosInst /
        (1 + optimalityGap diamondPosInst 1 diamondPosX (scheduleToBin C)) ≤
      origNPV diamondPosInst (scheduleToBin C) ∧
    (∃ hfeas : IsAggFeasible diamondPosInst diamondPosInst_isAcyclic 1 diamondPosX,
      IsAggByFeasible diamondPosInst diamondPosInst_isAcyclic 1
        (aggAtEquivBy diamondPosInst diamondPosInst_isAcyclic 1 ⟨diamondPosX, hfeas⟩).1) := by
  have hhp : HasPosProcTime diamondPosInst := fun j ↦ by
    dsimp [diamondPosInst]; fin_cases j <;> simp [diamondProc_vals]
  have hhq : HasNonnegDemand diamondPosInst := fun j k ↦ by
    dsimp [diamondPosInst]; fin_cases j <;> fin_cases k <;> norm_num
  have hhR : HasNonnegAvail diamondPosInst := fun _ k ↦ by
    dsimp [diamondPosInst]; fin_cases k <;> norm_num
  have hf : ∀ j : Fin 4, 0 ≤ diamondPosInst.revenue j := fun j ↦ by
    dsimp [diamondPosInst]; fin_cases j <;> norm_num
  have hr : 0 ≤ diamondPosInst.discountRate := by dsimp [diamondPosInst]; norm_num
  obtain ⟨htau1, htau2, htau3, htau4, -⟩ := diamondPos_tau_vals
  have hTI := diamondPos_aggHorizon
  obtain ⟨hΔ10, hΔ20, -, -, hΔ30⟩ := diamondPos_deltas
  have hkahn := diamondPos_kahn
  have hσ : IsTopologicalOrder diamondPosInst.prec Finset.univ [0, 1, 2, 3] := by
    rw [← hkahn]
    exact isTopologicalOrder_profitPriority diamondDag_isAcyclic diamondPosInterval
      diamondPosInst.revenue Finset.univ
  have hXfeas := diamondPos_isAggFeasible
  have hXopt := diamondPos_isAggOptimal
  let C := algSort diamondPosInst 1 diamondPosX [0, 1, 2, 3]
  have hC0 : C 0 = WithBot.some 1 := diamondPos_algSort_vals.1
  have hC1 : C 1 = WithBot.some 3 := diamondPos_algSort_vals.2.1
  have hC2 : C 2 = WithBot.some 6 := diamondPos_algSort_vals.2.2.1
  have hC3 : C 3 = WithBot.some 9 := diamondPos_algSort_vals.2.2.2
  have hbound : ∀ j : Fin 4, ∀ s ∈ Finset.Icc 0 (aggHorizon 1 diamondPosInst.horizon),
      diamondPosX j s = 1 → ∀ t : ℕ, C j = ↑t →
        (t : ℝ) ≤ ((1 + 2 * (1 : ℝ)) / (1 + 1)) * tau 1 s := by
    intro j s _ hXjs t hCt
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with
      rfl | rfl | rfl | rfl <;> simp only [diamondPosX, diamondPosInterval] at hXjs
    · have hs : s = 0 := by by_contra hne; simp [hne] at hXjs
      subst hs; rw [hC0] at hCt; obtain rfl : t = 1 := (WithBot.coe_inj.mp hCt).symm
      rw [tau_zero]; norm_num
    · have hs : s = 2 := by by_contra hne; simp [hne] at hXjs
      subst hs; rw [hC1] at hCt; obtain rfl : t = 3 := (WithBot.coe_inj.mp hCt).symm
      rw [htau2]; norm_num
    · have hs : s = 3 := by by_contra hne; simp [hne] at hXjs
      subst hs; rw [hC2] at hCt; obtain rfl : t = 6 := (WithBot.coe_inj.mp hCt).symm
      rw [htau3]; norm_num
    · have hs : s = 4 := by by_contra hne; simp [hne] at hXjs
      subst hs; rw [hC3] at hCt; obtain rfl : t = 9 := (WithBot.coe_inj.mp hCt).symm
      rw [htau4]; norm_num
  have hle_T : ∀ j : Fin 4, ∀ t : ℕ, C j = ↑t → t ≤ diamondPosInst.horizon := fun j t hCt ↦ by
    dsimp [diamondPosInst]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with
      rfl | rfl | rfl | rfl
    · rw [hC0] at hCt; obtain rfl := WithBot.coe_inj.mp hCt; decide
    · rw [hC1] at hCt; obtain rfl := WithBot.coe_inj.mp hCt; decide
    · rw [hC2] at hCt; obtain rfl := WithBot.coe_inj.mp hCt; decide
    · rw [hC3] at hCt; obtain rfl := WithBot.coe_inj.mp hCt; decide
  obtain ⟨_, _, htau_approx, hgamma_approx⟩ :=
    algSort_approx_two_eps zero_lt_one hhq hhR hr hf hXopt hσ hbound
  obtain ⟨hfeas', horig_feas', _⟩ := hgamma_approx hle_T
  change IsScheduleFeasible diamondPosInst diamondPosInst.horizon C at hfeas'
  have hgamma_eq : gammaPaper diamondPosInst.discountRate diamondPosInst.horizon 1 *
      origOptValue diamondPosInst ≤ origNPV diamondPosInst (scheduleToBin C) := by
    rw [gammaPaper_def, neg_mul]
    refine (htau_approx (by rw [hTI, htau4]; rfl)).trans_eq ?_
    change scheduleNPV diamondPosInst C =
      origNPVAt diamondPosInst diamondPosInst.horizon (scheduleToBin C)
    exact (origNPVAt_scheduleToBin_of_feasible hfeas').symm
  have horig_pos : 0 < origNPV diamondPosInst (scheduleToBin C) := by
    change 0 < origNPVAt diamondPosInst diamondPosInst.horizon (scheduleToBin C)
    rw [origNPVAt_scheduleToBin_of_feasible hfeas', scheduleNPV_def, Fin.sum_univ_four,
      hC0, hC1, hC2, hC3]
    dsimp only [diamondPosInst]; positivity
  have horig_opt : IsOrigOptimal diamondPosInst (scheduleToBin C) := by
    refine ⟨horig_feas', fun y hy ↦ ?_⟩
    rw [← scheduleNPV_binToSchedule hy]
    rw [origNPVAt_scheduleToBin_of_feasible hfeas']
    have hCy := isScheduleFeasible_binToSchedule_of_isOrigFeasibleAt hy
    have hterm_le : ∀ j : Fin 4, ∀ cj : ℕ, C j = WithBot.some cj →
        (match binToSchedule diamondPosInst.horizon y j with
          | ⊥ => 0
          | (t : ℕ) => diamondPosInst.revenue j / (1 + diamondPosInst.discountRate) ^ t) ≤
          (match C j with
          | ⊥ => 0
          | (t : ℕ) => diamondPosInst.revenue j / (1 + diamondPosInst.discountRate) ^ t) := by
      intro j cj hCj; rw [hCj]; dsimp only
      cases hCyj : binToSchedule diamondPosInst.horizon y j with
      | bot => exact div_nonneg (hf j) (pow_nonneg (by linarith) _)
      | coe t =>
        have hec : earliestCompletion diamondPosInst diamondPosInst_isAcyclic j ≤ t :=
          earliestCompletion_le_of_isScheduleFeasible diamondPosInst_isAcyclic hCy hCyj
        have hcj_eq : cj = earliestCompletion diamondPosInst diamondPosInst_isAcyclic j := by
          have hec' : earliestCompletion diamondPosInst diamondPosInst_isAcyclic j ≤ cj :=
            earliestCompletion_le_of_isScheduleFeasible diamondPosInst_isAcyclic hfeas' hCj
          have hle_ec : cj ≤ earliestCompletion diamondPosInst diamondPosInst_isAcyclic j := by
            rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with
              rfl | rfl | rfl | rfl
            · rw [hC0] at hCj; obtain rfl := WithBot.coe_inj.mp hCj
              exact procTime_le_earliestCompletion diamondPosInst diamondPosInst_isAcyclic 0
            · rw [hC1] at hCj; obtain rfl := WithBot.coe_inj.mp hCj
              have h := add_longestPathDuration_le_earliestCompletion diamondPosInst
                diamondPosInst_isAcyclic (TransGen.single ((diamondDag_adj_iff 1 0).mpr
                  (.inr ⟨.inl rfl, rfl⟩))).to_reflTransGen
              rw [hΔ10] at h; simpa [diamondPosInst, diamondProc_vals] using h
            · rw [hC2] at hCj; obtain rfl := WithBot.coe_inj.mp hCj
              have h := add_longestPathDuration_le_earliestCompletion diamondPosInst
                diamondPosInst_isAcyclic (TransGen.single ((diamondDag_adj_iff 2 0).mpr
                  (.inr ⟨.inr rfl, rfl⟩))).to_reflTransGen
              rw [hΔ20] at h; simpa [diamondPosInst, diamondProc_vals] using h
            · rw [hC3] at hCj; obtain rfl := WithBot.coe_inj.mp hCj
              have htr : ReflTransGen diamondPosInst.prec.Adj 3 0 :=
                ((TransGen.single ((diamondDag_adj_iff 3 1).mpr (.inl ⟨rfl, .inl rfl⟩))).tail
                  ((diamondDag_adj_iff 1 0).mpr (.inr ⟨.inl rfl, rfl⟩))).to_reflTransGen
              have h := add_longestPathDuration_le_earliestCompletion diamondPosInst
                diamondPosInst_isAcyclic htr
              rw [hΔ30] at h; simpa [diamondPosInst, diamondProc_vals] using h
          exact le_antisymm hle_ec hec'
        refine div_le_div_of_nonneg_left (hf j) (pow_pos (by linarith) _)
          (pow_le_pow_right₀ (by linarith) (hcj_eq ▸ hec))
    have hC_some : ∀ j : Fin 4, ∃ cj : ℕ, C j = WithBot.some cj := fun j ↦ by
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with
        rfl | rfl | rfl | rfl
      · exact ⟨1, hC0⟩
      · exact ⟨3, hC1⟩
      · exact ⟨6, hC2⟩
      · exact ⟨9, hC3⟩
    rw [scheduleNPV_def, scheduleNPV_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨cj, hCj⟩ := hC_some j
    exact hterm_le j cj hCj
  have horig_opt_pos : 0 < origOptValue diamondPosInst := by
    change 0 < origOptValueAt diamondPosInst diamondPosInst.horizon
    rw [← horig_opt.origNPVAt_eq_origOptValueAt]
    exact horig_pos
  have hlt_agg :
      origNPV diamondPosInst (scheduleToBin C) < aggNPV diamondPosInst 1 diamondPosX := by
    change origNPVAt diamondPosInst diamondPosInst.horizon (scheduleToBin C) <
      aggNPV diamondPosInst 1 diamondPosX
    rw [origNPVAt_scheduleToBin_of_feasible hfeas', scheduleNPV_def, aggNPV_def, hTI,
      Fin.sum_univ_four, Fin.sum_univ_four, hC0, hC1, hC2, hC3]
    have hrpos : ∀ j : Fin 4, 0 < diamondPosInst.revenue j := fun j ↦ by
      dsimp [diamondPosInst]; fin_cases j <;> norm_num
    simp only [hrpos, ite_true]
    have hsum_x : ∀ j : Fin 4,
        ∑ s ∈ Finset.Icc 0 4, (diamondPosInst.revenue j /
          (1 + diamondPosInst.discountRate) ^ intervalStart 1 s) * diamondPosX j s =
        diamondPosInst.revenue j / (1 + diamondPosInst.discountRate) ^
          intervalStart 1 (diamondPosInterval j) := fun j ↦ by
      rw [Finset.sum_eq_single (diamondPosInterval j)
        (fun s _ hne ↦ by simp [diamondPosX, hne])
        (fun hn ↦ by fin_cases j <;> simp [diamondPosInterval] at hn)]
      simp [diamondPosX]
    simp_rw [hsum_x]
    have hdiv_lt : ∀ (f : ℝ) (a : ℕ) (b : ℝ), 0 < f → b < (a : ℝ) →
        f / (1 + diamondPosInst.discountRate) ^ a <
          f / (1 + diamondPosInst.discountRate) ^ b := fun f a b hf' hba ↦ by
      refine div_lt_div_of_pos_left hf' (by dsimp [diamondPosInst]; positivity) ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_lt_rpow_of_exponent_lt (by dsimp [diamondPosInst]; norm_num) hba
    have h0 : diamondPosInst.revenue 0 / (1 + diamondPosInst.discountRate) ^ (1 : ℕ) =
        diamondPosInst.revenue 0 / (1 + diamondPosInst.discountRate) ^ intervalStart 1 0 := by
      simp [intervalStart_zero]
    have h1 := hdiv_lt (diamondPosInst.revenue 1) 3 (intervalStart 1 2)
      (hrpos 1) (by rw [intervalStart_succ, htau1]; norm_num)
    have h2 := hdiv_lt (diamondPosInst.revenue 2) 6 (intervalStart 1 3)
      (hrpos 2) (by rw [intervalStart_succ, htau2]; norm_num)
    have h3 := hdiv_lt (diamondPosInst.revenue 3) 9 (intervalStart 1 4)
      (hrpos 3) (by rw [intervalStart_succ, htau3]; norm_num)
    dsimp only [diamondPosInterval] at *; linarith
  have hgap_pos : 0 < optimalityGap diamondPosInst 1 diamondPosX (scheduleToBin C) := by
    rw [optimalityGap_def]; exact div_pos (sub_pos.mpr hlt_agg) horig_pos
  exact ⟨hhp, hhq, hhR, diamondPosInst_isAcyclic, hf, hkahn, hXopt, ⟨hC0, hC1, hC2, hC3⟩, hfeas',
    horig_opt, horig_opt_pos, hgap_pos, hgamma_eq,
    origNPV_ge_inv_one_add_optimalityGap zero_lt_one hhq hhR hr hXopt horig_feas' horig_pos,
    hXfeas, (aggAtEquivBy diamondPosInst diamondPosInst_isAcyclic 1 ⟨diamondPosX, hXfeas⟩).2⟩

end DiamondEndToEndWitness

/-! ### 2. Mixed-Profit `Fin 4` `diamondDag` Pruning and Priority Kahn Witness -/

section DiamondMixedWitness

/-- Mixed-profit 4-job, 2-resource instance on `diamondDag` (`horizon = 8`, `revenue = (-2, 6,
-4, 5)`, `procTime = (1, 2, 5, 3)`) exercising Section 5.1 priority Kahn tie-breaking and Section
5.3 earliest-completion horizon pruning (`earliestCompletion 3 = 9 > 8 = horizon`). -/
noncomputable def diamondMixedInst : ProjectInstance (Fin 4) (Fin 2) where
  horizon := 8
  revenue := diamondProfit
  procTime := diamondProc
  demand _ _ := 1
  avail _ _ := 2
  prec := diamondDag
  discountRate := 1 / 10

/-- Acyclicity proof for `diamondMixedInst.prec`. -/
lemma diamondMixedInst_isAcyclic : diamondMixedInst.prec.IsAcyclic := diamondDag_isAcyclic

/-- On `diamondMixedInst`, `profitPriorityKey` breaks the interval-1 tie between jobs `1` and `2`
as `[0, 1, 2, 3]`, `earliestCompletion` at job `3` is `9 > 8 = horizon`, so every feasible
schedule leaves job `3` unscheduled (`C 3 = ⊥` and `x 3 t = 0`). -/
theorem diamondMixed_pruning_and_kahn :
    kahnPrioritySort diamondMixedInst.prec diamondMixedInst_isAcyclic
        (profitPriorityKey diamondInterval diamondMixedInst.revenue) Finset.univ = [0, 1, 2, 3] ∧
    earliestCompletion diamondMixedInst diamondMixedInst_isAcyclic 3 = 9 ∧
    diamondMixedInst.horizon < earliestCompletion diamondMixedInst diamondMixedInst_isAcyclic 3 ∧
    (∀ C : Fin 4 → WithBot ℕ, IsScheduleFeasible diamondMixedInst diamondMixedInst.horizon C →
      C 3 = ⊥) ∧
    (∀ x : Fin 4 → ℕ → ℝ, IsOrigFeasible diamondMixedInst x → ∀ t : ℕ, x 3 t = 0) := by
  have hkahn : kahnPrioritySort diamondMixedInst.prec diamondMixedInst_isAcyclic
      (profitPriorityKey diamondInterval diamondMixedInst.revenue) Finset.univ = [0, 1, 2, 3] :=
    kahnPrioritySort_diamondDag_eq.1
  have hΔ31 : longestPathDuration diamondMixedInst.prec diamondMixedInst_isAcyclic
      diamondMixedInst.procTime 3 1 = 3 :=
    (diamondDag_longestPath_edge ((diamondDag_adj_iff 3 1).mpr (.inl ⟨rfl, .inl rfl⟩))).trans rfl
  have hΔ32 : longestPathDuration diamondMixedInst.prec diamondMixedInst_isAcyclic
      diamondMixedInst.procTime 3 2 = 3 :=
    (diamondDag_longestPath_edge ((diamondDag_adj_iff 3 2).mpr (.inl ⟨rfl, .inr rfl⟩))).trans rfl
  have hec3 : earliestCompletion diamondMixedInst diamondMixedInst_isAcyclic 3 = 9 := by
    have htr : ReflTransGen diamondMixedInst.prec.Adj 3 0 :=
      ((TransGen.single ((diamondDag_adj_iff 3 1).mpr (.inl ⟨rfl, .inl rfl⟩))).tail
        ((diamondDag_adj_iff 1 0).mpr (.inr ⟨.inl rfl, rfl⟩))).to_reflTransGen
    have hge := add_longestPathDuration_le_earliestCompletion diamondMixedInst
      diamondMixedInst_isAcyclic htr
    rw [show longestPathDuration diamondMixedInst.prec diamondMixedInst_isAcyclic
      diamondMixedInst.procTime 3 0 = 8 from longestPathDuration_diamondDag_three_zero] at hge
    dsimp [diamondMixedInst] at hge; rw [diamondProc_vals.1] at hge
    refine le_antisymm ?_ hge
    classical
    rw [earliestCompletion_def]; refine Finset.sup_le fun k _ ↦ ?_; split_ifs with h3k
    · rcases reflTransGen_iff_eq_or_transGen.mp h3k with rfl | htg
      · rw [longestPathDuration_self, zero_add]; dsimp [diamondMixedInst]
        rw [diamondProc_vals.2.2.2]; decide
      · have htc := (transClosure_adj diamondDag 3 k).mpr htg
        rw [transClosure_diamondDag] at htc
        fin_cases k
        · change longestPathDuration diamondMixedInst.prec diamondMixedInst_isAcyclic
            diamondMixedInst.procTime 3 0 + diamondMixedInst.procTime 0 ≤ 9
          rw [show longestPathDuration diamondMixedInst.prec diamondMixedInst_isAcyclic
            diamondMixedInst.procTime 3 0 = 8 from longestPathDuration_diamondDag_three_zero]
          dsimp [diamondMixedInst]; rw [diamondProc_vals.1]
        · change longestPathDuration diamondMixedInst.prec diamondMixedInst_isAcyclic
            diamondMixedInst.procTime 3 1 + diamondMixedInst.procTime 1 ≤ 9
          rw [hΔ31]; dsimp [diamondMixedInst]; rw [diamondProc_vals.2.1]; decide
        · change longestPathDuration diamondMixedInst.prec diamondMixedInst_isAcyclic
            diamondMixedInst.procTime 3 2 + diamondMixedInst.procTime 2 ≤ 9
          rw [hΔ32]; dsimp [diamondMixedInst]; rw [diamondProc_vals.2.2.1]; decide
        · exfalso
          change diamondDag.Adj 3 3 ∨ (3 : Fin 4) = 3 ∧ (3 : Fin 4) = 0 at htc
          simp [diamondDag_adj_iff] at htc
    · exact Nat.zero_le _
  have hlt : diamondMixedInst.horizon <
      earliestCompletion diamondMixedInst diamondMixedInst_isAcyclic 3 := by
    rw [hec3]; dsimp [diamondMixedInst]; decide
  exact ⟨hkahn, hec3, hlt,
    fun C hC ↦ eq_bot_of_horizon_lt_earliestCompletion diamondMixedInst_isAcyclic hC hlt,
    fun x hx t ↦ eq_zero_of_horizon_lt_earliestCompletion diamondMixedInst_isAcyclic hx hlt t⟩

end DiamondMixedWitness

end Papers.arxiv_2209_02029
