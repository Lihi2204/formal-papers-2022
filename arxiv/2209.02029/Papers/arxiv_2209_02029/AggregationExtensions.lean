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

public import Papers.arxiv_2209_02029.GeometricAggregation
public import Papers.arxiv_2209_02029.PrecedenceEquivalence

/-!
# Aggregation Extensions, Modified Transitive Reduction, and "By" Formulation

Formalization of the structural properties, source discrepancies, Section 5.1 modified transitive
reduction, and Appendix A "by" formulation from Carrasco, Fuentes, and Moreno
(`main_arXiv.tex`, `arXiv:2209.02029`, lines 179, 201–202,
237–239, 388, and 526–544):

1. **Interval precedence non-transitivity (Section 3, lines 201–202)**: `nontransProc`,
   `nontransAssign`, and `exists_interval_precedence_nontransitive`.
2. **Literal interval range discrepancy (Section 3, line 179 & `\label{prop:UB}`)**:
   `IsPaperAggFeasible`, `paperAggNPV`, `paperAggMap`, `paperRangeInst`, and
   `not_prop_ub_paper_interval_range`.
3. **Modified transitive reduction (Section 5.1, line 388)**: `aggPrecWeight`,
   `aggPrecWeight_anti`, `aggPrecBound_le_of_aggPrecWeight_lt`,
   `modifiedTransitiveReduction_sound`, and recursive reduction chain soundness
   `modifiedTransitiveReduction_chain_sound`.
4. **Appendix A "By" reformulation (`\label{sec:by}`, lines 526–544)**: `atToBy`, `byToAt`,
   `aggByPrecBound`, `IsAggByFeasible`, `aggByNPV`, exact bijection `aggAtEquivBy`, and
   literal-subscript counterexample `not_by_formulation_literal_subscript_j`.

## Main declarations

- `Papers.arxiv_2209_02029.nontransProc`, `Papers.arxiv_2209_02029.nontransAssign`,
  `Papers.arxiv_2209_02029.exists_interval_precedence_nontransitive`.
- `Papers.arxiv_2209_02029.IsPaperAggFeasible`, `Papers.arxiv_2209_02029.paperAggNPV`,
  `Papers.arxiv_2209_02029.paperAggMap`, `Papers.arxiv_2209_02029.paperRangeInst`,
  `Papers.arxiv_2209_02029.paperRangeInst_isAcyclic`,
  `Papers.arxiv_2209_02029.paperRangeSched`,
  `Papers.arxiv_2209_02029.not_prop_ub_paper_interval_range`.
- `Papers.arxiv_2209_02029.aggPrecWeight`, `Papers.arxiv_2209_02029.aggPrecWeight_anti`,
  `Papers.arxiv_2209_02029.aggPrecBound_le_of_aggPrecWeight_lt`,
  `Papers.arxiv_2209_02029.modifiedTransitiveReduction_sound`,
  `Papers.arxiv_2209_02029.modifiedTransitiveReduction_chain_sound`.
- `Papers.arxiv_2209_02029.atToBy`, `Papers.arxiv_2209_02029.byToAt`,
  `Papers.arxiv_2209_02029.aggByPrecBound`, `Papers.arxiv_2209_02029.IsAggByFeasible`,
  `Papers.arxiv_2209_02029.aggByNPV`, `Papers.arxiv_2209_02029.aggAtEquivBy`,
  `Papers.arxiv_2209_02029.aggByNPV_atToBy`,
  `Papers.arxiv_2209_02029.not_by_formulation_literal_subscript_j`.

## Source correspondence

- `main_arXiv.tex` (`arXiv:2209.02029`):
  - Section 3 (lines 179, 201–202, 237–239): interval non-transitivity and literal range.
  - Section 5.1 (line 388): modified transitive reduction.
  - Appendix A (`\label{sec:by}`, lines 526–544): cumulative "by" formulation.

## Formalization Notes

- **Section 3, line 179 & `\label{prop:UB}`**: Line 177 sets `I_0 = [1]` (`\mathcal{I}(1) = 0`),
  while line 179 sets `\mathcal{T}_I = \{1, \dots, T_I\}`, causing jobs finishing at `t = 1` to
  drop out of Proposition 1 (`not_prop_ub_paper_interval_range`).
- **Appendix A, line 532**: The displayed inequality writes
  `Y_{jt} \le Y_{j, \mathcal{I}(\tau_t - \Delta_{jk})}` with right-hand subscript `j` (line 543
  writes `Y_{jt} \le Y_{ks}`), violating precedence feasibility when `\Delta_{jk} > 0`
  (`not_by_formulation_literal_subscript_j`).
-/

@[expose] public section

namespace Papers.arxiv_2209_02029

open Finset Relation

/-! ### 1. Interval Precedence Non-Transitivity (Section 3, lines 201–202) -/

section IntervalNonTransitivity

/-- Processing times `(1, 3, 3)` on the 3-job chain `witnessPrec` (`2 → 1 → 0`). -/
def nontransProc : Fin 3 → ℕ | 0 => 1 | 1 => 3 | 2 => 3

/-- Interval assignment placing all three jobs `0, 1, 2` in interval `s = 3`. -/
def nontransAssign (_ : Fin 3) (t : ℕ) : ℝ := if t = 3 then 1 else 0

private lemma longestPath_nontransProc_two_zero :
    longestPathDuration witnessPrec witnessPrec_isAcyclic.1 nontransProc 2 0 = 6 := by
  have hadj21 : witnessPrec.Adj 2 1 := Or.inr ⟨rfl, rfl⟩
  have hadj10 : witnessPrec.Adj 1 0 := Or.inl ⟨rfl, rfl⟩
  have hge : 6 ≤ longestPathDuration witnessPrec witnessPrec_isAcyclic.1 nontransProc 2 0 := by
    have h1 := le_longestPathDuration_of_adj witnessPrec_isAcyclic.1 nontransProc hadj10
    have h2 := add_longestPathDuration_le_of_adj witnessPrec_isAcyclic.1 nontransProc hadj21
      (TransGen.single hadj10).to_reflTransGen
    change 3 ≤ _ at h1; change 3 + _ ≤ _ at h2; omega
  obtain ⟨k, hk_adj, -, heq⟩ := exists_adj_longestPathDuration_eq_add witnessPrec_isAcyclic.1
    nontransProc ((TransGen.single hadj21).tail hadj10)
  obtain rfl : k = 1 := by
    fin_cases k <;> [exact hk_adj.elim (fun h ↦ by cases h.1) (fun h ↦ by cases h.2); rfl;
      exact hk_adj.elim (fun h ↦ by cases h.1) (fun h ↦ by cases h.2)]
  obtain ⟨m, hm_adj, -, heq1⟩ := exists_adj_longestPathDuration_eq_add witnessPrec_isAcyclic.1
    nontransProc (TransGen.single hadj10)
  obtain rfl : m = 0 := by
    fin_cases m <;> [rfl; exact hm_adj.elim (fun h ↦ by cases h.2) (fun h ↦ by cases h.1);
      exact hm_adj.elim (fun h ↦ by cases h.2) (fun h ↦ by cases h.1)]
  rw [longestPathDuration_self, Nat.add_zero] at heq1
  rw [heq1] at heq; change _ = 3 + 3 at heq; omega

/-- **Non-transitivity of direct-arc interval precedences** (Section 3, lines 201–202): on the
3-job chain `2 → 1 → 0` (`witnessPrec`) at `\varepsilon = 1` and interval `s = 3` (`I_3 = (4, 8]`,
width `4`) with processing times `(1, 3, 3)`, both `p_2 = 3 < 4` and `p_1 = 3 < 4` hold so placing
all three jobs in `s = 3` satisfies every direct-arc precedence inequality using `p_j`, while
`p_2 + p_1 = 6` violates `\eqref{eq:Aggprec_at}` for `(2, 0)`. -/
theorem exists_interval_precedence_nontransitive :
    (nontransProc 2 : ℝ) < tau 1 3 - tau 1 2 ∧ (nontransProc 1 : ℝ) < tau 1 3 - tau 1 2 ∧
    tau 1 3 - tau 1 2 < (nontransProc 2 + nontransProc 1 : ℝ) ∧
    (∀ j k : Fin 3, witnessPrec.Adj j k → ∀ t ∈ Finset.Icc 0 3,
      ∑ u ∈ Finset.Icc 0 t, nontransAssign j u ≤
        aggPrecBound 1 t (nontransProc j) (nontransAssign k)) ∧
    ¬ (∑ u ∈ Finset.Icc 0 3, nontransAssign 2 u ≤
        aggPrecBound 1 3 (longestPathDuration witnessPrec witnessPrec_isAcyclic.1 nontransProc 2 0)
          (nontransAssign 0)) := by
  have htau2 : tau 1 2 = 4 := by norm_num [tau_def]
  have htau3 : tau 1 3 = 8 := by norm_num [tau_def]
  have hidx5 : intervalIdx 1 5 = 3 :=
    intervalIdx_eq_of_bounds zero_lt_one 3 (by decide) (by rw [htau2]; norm_num)
      (by rw [htau3]; norm_num)
  have hidx2 : intervalIdx 1 2 = 1 := by
    rw [show (2 : ℝ) = tau 1 1 by norm_num [tau_def], intervalIdx_tau zero_lt_one]
  refine ⟨by rw [htau2, htau3]; norm_num [nontransProc],
    by rw [htau2, htau3]; norm_num [nontransProc],
    by rw [htau2, htau3]; norm_num [nontransProc], ?_, ?_⟩
  · intro j k hjk t ht
    have hpj : nontransProc j = 3 := by rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rw [hpj]; rw [Finset.mem_Icc] at ht
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
    · rw [show Finset.Icc 0 0 = {0} by decide, aggPrecBound_of_lt_one (by norm_num [tau_def])]
      norm_num [nontransAssign]
    · rw [show Finset.Icc 0 1 = {0, 1} by decide, aggPrecBound_of_lt_one (by norm_num [tau_def])]
      norm_num [nontransAssign]
    · rw [aggPrecBound_of_one_le (by rw [htau2]; norm_num)]
      have h0 : ∑ u ∈ Finset.Icc 0 2, nontransAssign j u = 0 := by
        rw [show Finset.Icc 0 2 = {0, 1, 2} by decide]; norm_num [nontransAssign]
      rw [h0]; exact Finset.sum_nonneg fun u _ ↦ by dsimp [nontransAssign]; split_ifs <;> norm_num
    · rw [aggPrecBound_of_one_le (by rw [htau3]; norm_num),
        show tau 1 3 - ((3 : ℕ) : ℝ) = 5 by rw [htau3]; norm_num, hidx5,
        show Finset.Icc 0 3 = {0, 1, 2, 3} by decide]
      norm_num [nontransAssign]
  · rw [longestPath_nontransProc_two_zero, aggPrecBound_of_one_le (by rw [htau3]; norm_num),
      show tau 1 3 - ((6 : ℕ) : ℝ) = 2 by rw [htau3]; norm_num, hidx2,
      show Finset.Icc 0 3 = {0, 1, 2, 3} by decide, show Finset.Icc 0 1 = {0, 1} by decide]
    norm_num [nontransAssign]

end IntervalNonTransitivity

/-! ### 2. Literal Interval Range Discrepancy (Section 3, line 179 & `\label{prop:UB}`) -/

section PaperIntervalRange
variable {J K : Type*}

/-- Literal formulation of `\eqref{eq:Agg}` using the paper's interval set
`\mathcal{T}_I = \{1, \dots, T_I\}` (lines 179, 220–226), summing over `Finset.Icc 1 T_I`. -/
def IsPaperAggFeasible [Fintype J] (inst : ProjectInstance J K)
    (hacyc : inst.prec.IsAcyclic) (ε : ℝ) (X : J → ℕ → ℝ) : Prop :=
  (∀ j : J, ∀ t : ℕ, Optimization.IsBinary (X j t)) ∧
  (∀ j : J, ∀ t : ℕ, t ∉ Finset.Icc 1 (aggHorizon ε inst.horizon) → X j t = 0) ∧
  (∀ j : J, ∀ t ∈ Finset.Icc 1 (aggHorizon ε inst.horizon),
    t < intervalIdx ε (inst.procTime j : ℝ) → X j t = 0) ∧
  (∀ j : J, ∑ t ∈ Finset.Icc 1 (aggHorizon ε inst.horizon), X j t ≤ 1) ∧
  (∀ j k : J, TransGen inst.prec.Adj j k → ∀ t ∈ Finset.Icc 1 (aggHorizon ε inst.horizon),
    ∑ u ∈ Finset.Icc 1 t, X j u ≤ ∑ u ∈ Finset.Icc 1
      (intervalIdx ε (tau ε t - longestPathDuration inst.prec hacyc inst.procTime j k)), X k u) ∧
  (∀ t ∈ Finset.Icc 1 (aggHorizon ε inst.horizon), ∀ k : K,
    ∑ j : J, ∑ u ∈ Finset.Icc 1 (intervalIdx ε (tau ε t + inst.procTime j) - 1),
      inst.demand j k * ((inst.procTime j : ℝ) - max 0 (tau ε u - tau ε t)) * X j u ≤
        ∑ s ∈ Finset.Icc 1 (Nat.ceil (tau ε t)), inst.avail s k)

lemma isPaperAggFeasible_def [Fintype J] (i : ProjectInstance J K)
    (h : i.prec.IsAcyclic) (ε : ℝ) (X : J → ℕ → ℝ) : IsPaperAggFeasible i h ε X =
      ((∀ j t, Optimization.IsBinary (X j t)) ∧
        (∀ j t, t ∉ Finset.Icc 1 (aggHorizon ε i.horizon) → X j t = 0) ∧
        (∀ j, ∀ t ∈ Finset.Icc 1 (aggHorizon ε i.horizon),
          t < intervalIdx ε (i.procTime j : ℝ) → X j t = 0) ∧
        (∀ j, ∑ t ∈ Finset.Icc 1 (aggHorizon ε i.horizon), X j t ≤ 1) ∧
        (∀ j k, TransGen i.prec.Adj j k → ∀ t ∈ Finset.Icc 1 (aggHorizon ε i.horizon),
          ∑ u ∈ Finset.Icc 1 t, X j u ≤ ∑ u ∈ Finset.Icc 1
            (intervalIdx ε (tau ε t - longestPathDuration i.prec h i.procTime j k)), X k u) ∧
        (∀ t ∈ Finset.Icc 1 (aggHorizon ε i.horizon), ∀ k,
          ∑ j : J, ∑ u ∈ Finset.Icc 1 (intervalIdx ε (tau ε t + i.procTime j) - 1),
            i.demand j k * ((i.procTime j : ℝ) - max 0 (tau ε u - tau ε t)) * X j u ≤
              ∑ s ∈ Finset.Icc 1 (Nat.ceil (tau ε t)), i.avail s k)) := rfl

/-- Literal objective `\widehat{\mathrm{NPV}}(X)` from line 210 summed over
`\mathcal{T}_I = \{1, \dots, T_I\}`. -/
noncomputable def paperAggNPV [Fintype J] (inst : ProjectInstance J K) (ε : ℝ)
    (X : J → ℕ → ℝ) : ℝ :=
  ∑ j : J, if 0 < inst.revenue j then
      ∑ s ∈ Finset.Icc 1 (aggHorizon ε inst.horizon),
        (inst.revenue j / (1 + inst.discountRate) ^ tau ε (s - 1)) * X j s
    else if inst.revenue j < 0 then
      ∑ s ∈ Finset.Icc 1 (aggHorizon ε inst.horizon),
        (inst.revenue j / (1 + inst.discountRate) ^ tau ε s) * X j s
    else 0

lemma paperAggNPV_def [Fintype J] (inst : ProjectInstance J K) (ε : ℝ) (X : J → ℕ → ℝ) :
    paperAggNPV inst ε X = ∑ j : J, if 0 < inst.revenue j then
        ∑ s ∈ Finset.Icc 1 (aggHorizon ε inst.horizon),
          (inst.revenue j / (1 + inst.discountRate) ^ tau ε (s - 1)) * X j s
      else if inst.revenue j < 0 then
        ∑ s ∈ Finset.Icc 1 (aggHorizon ε inst.horizon),
          (inst.revenue j / (1 + inst.discountRate) ^ tau ε s) * X j s
      else 0 := rfl

/-- Restriction of `aggMap T ε x` to the literal interval set `\mathcal{T}_I = \{1, \dots, T_I\}`.
-/
noncomputable def paperAggMap (T : ℕ) (ε : ℝ) (x : J → ℕ → ℝ) (j : J) (s : ℕ) : ℝ :=
  if s ∈ Finset.Icc 1 (aggHorizon ε T) then aggMap T ε x j s else 0

lemma paperAggMap_def (T : ℕ) (ε : ℝ) (x : J → ℕ → ℝ) (j : J) (s : ℕ) : paperAggMap T ε x j s =
    if s ∈ Finset.Icc 1 (aggHorizon ε T) then aggMap T ε x j s else 0 := rfl

/-- Genuine 2-job, 1-resource instance (`T = 2`, `1 → 0`, `p = (1, 1)`, `f = (2, 2)`, `r = 1`). -/
def paperRangeInst : ProjectInstance (Fin 2) (Fin 1) where
  horizon := 2; revenue := fun _ ↦ 2; procTime := fun _ ↦ 1; demand := fun _ _ ↦ 1
  avail := fun _ _ ↦ 1; prec := ⟨fun j k ↦ j = 1 ∧ k = 0⟩; discountRate := 1

theorem paperRangeInst_isAcyclic : paperRangeInst.prec.IsAcyclic :=
  Digraph.isAcyclic_reverse_iff.mp (Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ ⟨h1, h0⟩ ↦ by subst h1 h0; decide⟩)

/-- Feasible completion schedule `C = (1, 2)` for `paperRangeInst`. -/
def paperRangeSched : Fin 2 → WithBot ℕ | 0 => (1 : ℕ) | 1 => (2 : ℕ)

theorem paperRangeInst_standing_and_sched :
    HasPosProcTime paperRangeInst ∧ HasNonnegDemand paperRangeInst ∧
    HasNonnegAvail paperRangeInst ∧ 0 < paperRangeInst.discountRate ∧
    IsScheduleFeasible paperRangeInst 2 paperRangeSched ∧
    longestPathDuration paperRangeInst.prec paperRangeInst_isAcyclic
      paperRangeInst.procTime 1 0 = 1 := by
  refine ⟨fun j ↦ by fin_cases j <;> decide,
    fun j k ↦ by fin_cases j <;> fin_cases k <;> norm_num [paperRangeInst],
    fun _ k ↦ by fin_cases k; norm_num [paperRangeInst], by norm_num [paperRangeInst], ?_, ?_⟩
  · rw [isScheduleFeasible_iff]; refine ⟨fun j t h ↦ by
        fin_cases j <;>
          (have heq := (WithBot.coe_eq_coe.mp h).symm; subst heq; simp [paperRangeInst]),
      fun j k tj h hjk ↦ by
        obtain ⟨rfl, rfl⟩ := hjk; obtain rfl : tj = 2 := (WithBot.coe_eq_coe.mp h).symm
        exact ⟨1, rfl, by decide⟩,
      fun t ht k ↦ by
        fin_cases k; rw [Finset.mem_Icc] at ht
        rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;>
        · simp only [Fin.sum_univ_two, paperRangeSched, paperRangeInst]
          rw [card_Icc_inter_eq_min (by decide), card_Icc_inter_eq_min (by decide)]
          norm_num [Finset.sum_Icc_succ_top]⟩
  · obtain ⟨m, ⟨_, rfl⟩, -, heq⟩ := exists_adj_longestPathDuration_eq_add
      paperRangeInst_isAcyclic paperRangeInst.procTime (TransGen.single ⟨rfl, rfl⟩)
    rw [longestPathDuration_self, Nat.add_zero] at heq; exact heq

/-- **Counterexample to Proposition 1 under literal `\mathcal{T}_I = \{1, \dots, T_I\}`**:
`paperRangeInst` satisfies all standing assumptions, and `x* = scheduleToBin paperRangeSched` is
`IsOrigFeasible`; yet for `\varepsilon = 1` (`T_I = 1`, `\mathcal{T}_I = \{1\}`),
`X* = paperAggMap 2 1 x*` violates BOTH `IsPaperAggFeasible` and `origNPV ≤ paperAggNPV`
(`\mathcal{I}(1) = 0 \notin \{1\}`). -/
theorem not_prop_ub_paper_interval_range :
    HasPosProcTime paperRangeInst ∧ HasNonnegDemand paperRangeInst ∧
    HasNonnegAvail paperRangeInst ∧ 0 < paperRangeInst.discountRate ∧ (0 : ℝ) < 1 ∧
    IsOrigFeasible paperRangeInst (scheduleToBin paperRangeSched) ∧
    ¬ IsPaperAggFeasible paperRangeInst paperRangeInst_isAcyclic 1
        (paperAggMap paperRangeInst.horizon 1 (scheduleToBin paperRangeSched)) ∧
    ¬ (origNPV paperRangeInst (scheduleToBin paperRangeSched) ≤
        paperAggNPV paperRangeInst 1
          (paperAggMap paperRangeInst.horizon 1 (scheduleToBin paperRangeSched))) := by
  obtain ⟨hp, hq, hR, hr, hsched, hΔ⟩ := paperRangeInst_standing_and_sched
  have hidx1 : intervalIdx 1 (1 : ℝ) = 0 := (intervalIdx_eq_zero_iff zero_lt_one).mpr le_rfl
  have hidx2 : intervalIdx 1 (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = tau 1 1 by norm_num [tau_def], intervalIdx_tau zero_lt_one]
  have hTI : aggHorizon 1 paperRangeInst.horizon = 1 := hidx2
  have hfil : (Finset.Icc 1 2).filter (fun t : ℕ ↦ intervalIdx 1 (t : ℝ) = 1) = {2} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨ht, hi⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [Finset.mem_Icc] at ht
      rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;> [simp [hidx1] at hi; rfl]
    · subst h; exact ⟨by decide, hidx2⟩
  have hX01 : paperAggMap 2 1 (scheduleToBin paperRangeSched) 0 1 = 0 := by
    rw [paperAggMap_def, show aggHorizon 1 2 = 1 from hidx2, aggMap_def, hfil,
      Finset.sum_singleton, scheduleToBin_of_ne (by decide)]; simp
  have hX11 : paperAggMap 2 1 (scheduleToBin paperRangeSched) 1 1 = 1 := by
    rw [paperAggMap_def, show aggHorizon 1 2 = 1 from hidx2, aggMap_def, hfil,
      Finset.sum_singleton, scheduleToBin_of_eq (C := paperRangeSched) (j := 1) (t := 2) rfl]; simp
  refine ⟨hp, hq, hR, hr, zero_lt_one, isOrigFeasibleAt_scheduleToBin_iff.mpr hsched, ?_, ?_⟩
  · intro hfeas
    have hprec := hfeas.2.2.2.2.1 1 0 (TransGen.single ⟨rfl, rfl⟩) 1 (by rw [hTI]; decide)
    rw [hΔ, show tau 1 1 - ((1 : ℕ) : ℝ) = 1 by norm_num [tau_def], hidx1,
      show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty,
      show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton] at hprec
    change paperAggMap 2 1 (scheduleToBin paperRangeSched) 1 1 ≤ 0 at hprec; linarith
  · intro hle
    have horig_val : origNPV paperRangeInst (scheduleToBin paperRangeSched) = 3 / 2 := by
      change origNPVAt paperRangeInst 2 (scheduleToBin paperRangeSched) = 3 / 2
      rw [origNPVAt_scheduleToBin_of_feasible hsched, scheduleNPV_def, Fin.sum_univ_two]
      norm_num [paperRangeSched, paperRangeInst]
    have hpap_val : paperAggNPV paperRangeInst 1
        (paperAggMap paperRangeInst.horizon 1 (scheduleToBin paperRangeSched)) = 1 := by
      rw [paperAggNPV_def, hTI, show Finset.Icc 1 1 = {1} by decide, Fin.sum_univ_two]
      change (if (0 : ℝ) < 2 then ∑ s ∈ ({1} : Finset ℕ), ((2 : ℝ) / (1 + 1) ^ tau 1 (s - 1)) *
            paperAggMap 2 1 (scheduleToBin paperRangeSched) 0 s else _) +
        (if (0 : ℝ) < 2 then ∑ s ∈ ({1} : Finset ℕ), ((2 : ℝ) / (1 + 1) ^ tau 1 (s - 1)) *
            paperAggMap 2 1 (scheduleToBin paperRangeSched) 1 s else _) = 1
      simp only [Finset.sum_singleton, hX01, hX11, Nat.sub_self, tau_zero, Real.rpow_one]; norm_num
    linarith

end PaperIntervalRange

/-! ### 3. Modified Transitive Reduction (Section 5.1, line 388) -/

section ModifiedTransitiveReduction

/-- Interval-lag arc weight `w_{ij} = t - \mathcal{I}(\tau_t - \Delta_{ij})` (Section 5.1). -/
noncomputable def aggPrecWeight (ε : ℝ) (t Δ : ℕ) : ℤ :=
  (t : ℤ) - (intervalIdx ε (tau ε t - (Δ : ℝ)) : ℤ)

lemma aggPrecWeight_def (ε : ℝ) (t Δ : ℕ) :
    aggPrecWeight ε t Δ = (t : ℤ) - (intervalIdx ε (tau ε t - (Δ : ℝ)) : ℤ) := rfl

/-- Antitonicity of `aggPrecWeight` in `t` when `\varepsilon > 0`, `t_1 \le t_2`, and
`1 \le \tau_{t_1} - \Delta`. -/
theorem aggPrecWeight_anti {ε : ℝ} {t₁ t₂ : ℕ} (Δ : ℕ) (hε : 0 < ε) (ht : t₁ ≤ t₂)
    (h1 : 1 ≤ tau ε t₁ - (Δ : ℝ)) : aggPrecWeight ε t₂ Δ ≤ aggPrecWeight ε t₁ Δ := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact le_rfl
  · let d := t₂ - t₁; have hd : 1 ≤ d := by omega
    have ht₂ : t₂ = t₁ + d := (Nat.add_sub_of_le ht).symm
    let u₁ := intervalIdx ε (tau ε t₁ - (Δ : ℝ))
    let u₂ := intervalIdx ε (tau ε t₂ - (Δ : ℝ))
    suffices hu_le : u₁ + d ≤ u₂ by
      rw [aggPrecWeight_def, aggPrecWeight_def]
      change (t₂ : ℤ) - (u₂ : ℤ) ≤ (t₁ : ℤ) - (u₁ : ℤ); omega
    suffices hu_lt : u₁ + d - 1 < u₂ by omega
    rw [lt_intervalIdx_iff_tau_lt hε]
    have htau_add : tau ε t₁ * tau ε d = tau ε t₂ := by
      rw [ht₂, tau_def, tau_def, tau_def, pow_add]
    have hΔ_nn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
    have hΔ_le : (Δ : ℝ) ≤ (Δ : ℝ) * tau ε d :=
      le_mul_of_one_le_right hΔ_nn (one_le_tau hε.le d)
    have hmul_le : (tau ε t₁ - (Δ : ℝ)) * tau ε d ≤ tau ε t₂ - (Δ : ℝ) := by linarith
    rcases Nat.eq_zero_or_pos u₁ with hu0 | hu_pos
    · rw [show u₁ + d - 1 = d - 1 by omega]
      linarith [(tau_lt_tau_iff hε).mpr (by omega : d - 1 < d),
        le_mul_of_one_le_left (tau_pos hε d).le h1]
    · rw [show u₁ + d - 1 = (u₁ - 1) + d by omega, tau_def, pow_add, ← tau_def, ← tau_def]
      exact (mul_lt_mul_of_pos_right (tau_sub_one_lt_of_intervalIdx_eq hε hu_pos rfl)
        (tau_pos hε d)).trans_le hmul_le

/-- Direct two-step redundancy lemma: if `aggPrecWeight ε t Δij < aggPrecWeight ε t Δik +
aggPrecWeight ε t Δkj`, then the `(i, k)` bound at `t` and `(k, j)` bounds at `t' ≤ t` imply the
`(i, j)` bound at `t`. -/
theorem aggPrecBound_le_of_aggPrecWeight_lt {ε : ℝ} (hε : 0 < ε) {t Δij Δik Δkj : ℕ}
    {fi fk fj : ℕ → ℝ} (hfj : ∀ u : ℕ, 0 ≤ fj u)
    (hw : aggPrecWeight ε t Δij < aggPrecWeight ε t Δik + aggPrecWeight ε t Δkj)
    (hik : ∑ u ∈ Finset.Icc 0 t, fi u ≤ aggPrecBound ε t Δik fk)
    (hkj : ∀ t' ≤ t, ∑ u ∈ Finset.Icc 0 t', fk u ≤ aggPrecBound ε t' Δkj fj) :
    ∑ u ∈ Finset.Icc 0 t, fi u ≤ aggPrecBound ε t Δij fj := by
  by_cases hik1 : tau ε t - (Δik : ℝ) < 1
  · exact hik.trans ((aggPrecBound_of_lt_one hik1 fk).trans_le
      (aggPrecBound_nonneg fun u _ ↦ hfj u))
  · have hik_ge1 : 1 ≤ tau ε t - (Δik : ℝ) := not_lt.mp hik1
    let sik := intervalIdx ε (tau ε t - (Δik : ℝ))
    have hΔik_nn : (0 : ℝ) ≤ (Δik : ℝ) := Nat.cast_nonneg Δik
    have hsik_le : sik ≤ t := (intervalIdx_mono hε (by linarith)).trans_eq (intervalIdx_tau hε t)
    have step1 : ∑ u ∈ Finset.Icc 0 t, fi u ≤ aggPrecBound ε sik Δkj fj :=
      hik.trans ((aggPrecBound_of_one_le hik_ge1 fk).trans_le (hkj sik hsik_le))
    by_cases hkj1 : tau ε sik - (Δkj : ℝ) < 1
    · exact step1.trans ((aggPrecBound_of_lt_one hkj1 fj).trans_le
        (aggPrecBound_nonneg fun u _ ↦ hfj u))
    · have hkj_ge1 : 1 ≤ tau ε sik - (Δkj : ℝ) := not_lt.mp hkj1
      have hanti := aggPrecWeight_anti Δkj hε hsik_le hkj_ge1
      let sij := intervalIdx ε (tau ε t - (Δij : ℝ))
      let s' := intervalIdx ε (tau ε sik - (Δkj : ℝ))
      have hs'_lt_sij : s' < sij := by
        rw [aggPrecWeight_def, aggPrecWeight_def, aggPrecWeight_def] at hw
        rw [aggPrecWeight_def, aggPrecWeight_def] at hanti
        change (t : ℤ) - (sij : ℤ) <
          (t : ℤ) - (sik : ℤ) + ((t : ℤ) - (intervalIdx ε (tau ε t - (Δkj : ℝ)) : ℤ)) at hw
        change (t : ℤ) - (intervalIdx ε (tau ε t - (Δkj : ℝ)) : ℤ) ≤ (sik : ℤ) - (s' : ℤ) at hanti
        omega
      have hij_gt1 : 1 < tau ε t - (Δij : ℝ) := by
        simpa [tau_zero] using (lt_intervalIdx_iff_tau_lt hε).mp (Nat.zero_lt_of_lt hs'_lt_sij)
      rw [aggPrecBound_of_one_le hkj_ge1] at step1; rw [aggPrecBound_of_one_le hij_gt1.le]
      exact step1.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right hs'_lt_sij.le) fun u _ _ ↦ hfj u)

/-- **Soundness of Modified Transitive Reduction** (Section 5.1, line 388): if `i →+ k →+ j` in an
acyclic precedence digraph and `w_{ij} < w_{ik} + w_{kj}` at interval `t ∈ Icc 0 T_I`, then any
assignment `X` with `0 ≤ X j` satisfying all remaining transitive-closure precedence constraints
`(a, b) ≠ (i, j)` on `Icc 0 T_I` automatically satisfies the `(i, j)` constraint at `t`. -/
theorem modifiedTransitiveReduction_sound {J K : Type*} (inst : ProjectInstance J K)
    (hacyc : inst.prec.IsAcyclic) {ε : ℝ} (hε : 0 < ε) {X : J → ℕ → ℝ} {i k j : J}
    (hX_nonneg : ∀ u : ℕ, 0 ≤ X j u)
    (hik : TransGen inst.prec.Adj i k) (hkj : TransGen inst.prec.Adj k j)
    {t : ℕ} (ht : t ∈ Finset.Icc 0 (aggHorizon ε inst.horizon))
    (hw : aggPrecWeight ε t (longestPathDuration inst.prec hacyc inst.procTime i j) <
      aggPrecWeight ε t (longestPathDuration inst.prec hacyc inst.procTime i k) +
        aggPrecWeight ε t (longestPathDuration inst.prec hacyc inst.procTime k j))
    (hrem : ∀ a b : J, TransGen inst.prec.Adj a b → (a, b) ≠ (i, j) →
      ∀ t' ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
        ∑ u ∈ Finset.Icc 0 t', X a u ≤
          aggPrecBound ε t' (longestPathDuration inst.prec hacyc inst.procTime a b) (X b)) :
    ∑ u ∈ Finset.Icc 0 t, X i u ≤
      aggPrecBound ε t (longestPathDuration inst.prec hacyc inst.procTime i j) (X j) :=
  aggPrecBound_le_of_aggPrecWeight_lt hε hX_nonneg hw
    (hrem i k hik (fun heq ↦ hacyc.ne_of_transGen hkj (Prod.mk.inj heq).2) t ht)
    fun t' ht' ↦ hrem k j hkj (fun heq ↦ hacyc.ne_of_transGen hik (Prod.mk.inj heq).1.symm) t'
      (Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht'.trans (Finset.mem_Icc.mp ht).2⟩)

/-- **Recursive Soundness of Modified Transitive Reduction** (Section 5.1, line 388): if at each
interval `t ∈ Icc 0 T_I`, a reduced digraph `H t` keeps every transitive-closure arc `(i, j)`
except those witnessing `w_{ij}(t) < w_{ik}(t) + w_{kj}(t)` for some `i →+ k →+ j`, then any
nonnegative `X` satisfying every surviving `(a, b)` precedence of `H t` for all `t ∈ Icc 0 T_I`
satisfies all `\eqref{eq:Aggprec_at}` constraints of `transClosure inst.prec`. -/
theorem modifiedTransitiveReduction_chain_sound {J K : Type*} [Finite J]
    (inst : ProjectInstance J K) (hacyc : inst.prec.IsAcyclic) {ε : ℝ} (hε : 0 < ε)
    {X : J → ℕ → ℝ} (hX_nonneg : ∀ j : J, ∀ u : ℕ, 0 ≤ X j u) (H : ℕ → Digraph J)
    (hred : ∀ t ∈ Finset.Icc 0 (aggHorizon ε inst.horizon), ∀ i j : J,
      TransGen inst.prec.Adj i j → (H t).Adj i j ∨
        ∃ k : J, TransGen inst.prec.Adj i k ∧ TransGen inst.prec.Adj k j ∧
          aggPrecWeight ε t (longestPathDuration inst.prec hacyc inst.procTime i j) <
            aggPrecWeight ε t (longestPathDuration inst.prec hacyc inst.procTime i k) +
              aggPrecWeight ε t (longestPathDuration inst.prec hacyc inst.procTime k j))
    (hsat : ∀ t ∈ Finset.Icc 0 (aggHorizon ε inst.horizon), ∀ a b : J, (H t).Adj a b →
      ∑ u ∈ Finset.Icc 0 t, X a u ≤
        aggPrecBound ε t (longestPathDuration inst.prec hacyc inst.procTime a b) (X b)) :
    ∀ t ∈ Finset.Icc 0 (aggHorizon ε inst.horizon), ∀ i j : J,
      TransGen inst.prec.Adj i j →
        ∑ u ∈ Finset.Icc 0 t, X i u ≤
          aggPrecBound ε t (longestPathDuration inst.prec hacyc inst.procTime i j) (X j) := by
  let _ : Fintype J := Fintype.ofFinite J
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  have hlt : ∀ ⦃a b : J⦄, TransGen inst.prec.Adj a b → (σ a : ℕ) < (σ b : ℕ) := by
    intro a b hab
    induction hab with
    | single h => exact hσ h
    | tail _ hbc ih => exact ih.trans (hσ hbc)
  have hmain : ∀ t : ℕ, t ≤ aggHorizon ε inst.horizon → ∀ i j : J,
      TransGen inst.prec.Adj i j →
        ∑ u ∈ Finset.Icc 0 t, X i u ≤
          aggPrecBound ε t (longestPathDuration inst.prec hacyc inst.procTime i j) (X j) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t iht =>
      intro ht
      have hspan : ∀ d : ℕ, ∀ i j : J, (σ j : ℕ) - (σ i : ℕ) = d →
          TransGen inst.prec.Adj i j →
          ∑ u ∈ Finset.Icc 0 t, X i u ≤
            aggPrecBound ε t (longestPathDuration inst.prec hacyc inst.procTime i j) (X j) := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ihd =>
          intro i j hd hij
          have ht_mem : t ∈ Finset.Icc 0 (aggHorizon ε inst.horizon) :=
            Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht⟩
          rcases hred t ht_mem i j hij with hH | ⟨k, hik, hkj, hw⟩
          · exact hsat t ht_mem i j hH
          · have hk1 : (σ i : ℕ) < (σ k : ℕ) := hlt hik
            have hk2 : (σ k : ℕ) < (σ j : ℕ) := hlt hkj
            have hik_bnd := ihd ((σ k : ℕ) - (σ i : ℕ)) (by omega) i k rfl hik
            have hkj_t := ihd ((σ j : ℕ) - (σ k : ℕ)) (by omega) k j rfl hkj
            have hkj_le : ∀ t' ≤ t, ∑ u ∈ Finset.Icc 0 t', X k u ≤ aggPrecBound ε t'
                (longestPathDuration inst.prec hacyc inst.procTime k j) (X j) := by
              intro t' ht'
              rcases eq_or_lt_of_le ht' with rfl | hlt_t
              · exact hkj_t
              · exact iht t' hlt_t (hlt_t.le.trans ht) k j hkj
            exact aggPrecBound_le_of_aggPrecWeight_lt hε (hX_nonneg j) hw hik_bnd hkj_le
      intro i j hij
      exact hspan ((σ j : ℕ) - (σ i : ℕ)) i j rfl hij
  intro t ht i j hij
  exact hmain t (Finset.mem_Icc.mp ht).2 i j hij

end ModifiedTransitiveReduction

/-! ### 4. Appendix A "By" Formulation (`\label{sec:by}`, lines 526–544) -/

section ByFormulation
variable {J K : Type*}

/-- Cumulative "by" transformation `Y_{jt} = \sum_{u=0}^t X_{ju}` (Appendix A, line 528). -/
def atToBy (X : J → ℕ → ℝ) (j : J) (t : ℕ) : ℝ := ∑ u ∈ Finset.Icc 0 t, X j u

lemma atToBy_def (X : J → ℕ → ℝ) (j : J) (t : ℕ) :
    atToBy X j t = ∑ u ∈ Finset.Icc 0 t, X j u := rfl

@[simp] theorem atToBy_zero_idx (X : J → ℕ → ℝ) (j : J) : atToBy X j 0 = X j 0 := by
  simp [atToBy_def]

theorem atToBy_succ (X : J → ℕ → ℝ) (j : J) (t : ℕ) :
    atToBy X j (t + 1) = atToBy X j t + X j (t + 1) := by
  rw [atToBy_def, atToBy_def, Finset.sum_Icc_succ_top (Nat.zero_le (t + 1))]

/-- Inverse differencing map `X_{j0} = Y_{j0}` and `X_{jt} = Y_{jt} - Y_{j, t-1}` for `t \ge 1`. -/
def byToAt (Y : J → ℕ → ℝ) (j : J) (t : ℕ) : ℝ :=
  if t = 0 then Y j 0 else Y j t - Y j (t - 1)

lemma byToAt_def (Y : J → ℕ → ℝ) (j : J) (t : ℕ) :
    byToAt Y j t = if t = 0 then Y j 0 else Y j t - Y j (t - 1) := rfl

@[simp] theorem byToAt_zero_idx (Y : J → ℕ → ℝ) (j : J) : byToAt Y j 0 = Y j 0 := rfl

@[simp] theorem byToAt_succ (Y : J → ℕ → ℝ) (j : J) (t : ℕ) :
    byToAt Y j (t + 1) = Y j (t + 1) - Y j t := by simp [byToAt_def]

/-- Two-sided inverse identity `byToAt (atToBy X) = X`. -/
@[simp] theorem byToAt_atToBy (X : J → ℕ → ℝ) : byToAt (atToBy X) = X := by
  ext j t; rcases t with _ | t <;> [simp; (rw [byToAt_succ, atToBy_succ]; ring)]

/-- Two-sided inverse identity `atToBy (byToAt Y) = Y`. -/
@[simp] theorem atToBy_byToAt (Y : J → ℕ → ℝ) : atToBy (byToAt Y) = Y := by
  ext j t; induction t with | zero => simp | succ t ih => rw [atToBy_succ, ih, byToAt_succ]; ring

/-- Repaired right-hand side of the "by" precedence inequality: `0` when `\tau_t - \Delta < 1`,
and `Y_{k, \mathcal{I}(\tau_t - \Delta)}` otherwise. -/
noncomputable def aggByPrecBound (ε : ℝ) (t Δ : ℕ) (f : ℕ → ℝ) : ℝ :=
  if tau ε t - (Δ : ℝ) < 1 then 0 else f (intervalIdx ε (tau ε t - (Δ : ℝ)))

lemma aggByPrecBound_def (ε : ℝ) (t Δ : ℕ) (f : ℕ → ℝ) : aggByPrecBound ε t Δ f =
    if tau ε t - (Δ : ℝ) < 1 then 0 else f (intervalIdx ε (tau ε t - (Δ : ℝ))) := rfl

@[simp] theorem aggPrecBound_byToAt (ε : ℝ) (t Δ : ℕ) (Y : J → ℕ → ℝ) (k : J) :
    aggPrecBound ε t Δ (byToAt Y k) = aggByPrecBound ε t Δ (Y k) := by
  rw [aggPrecBound_def, aggByPrecBound_def]; split_ifs <;>
    [rfl; exact congr_fun (congr_fun (atToBy_byToAt Y) k) _]

/-- Repaired cumulative "by" feasibility predicate for `\eqref{eq:Agg}` (Appendix A, lines
528–538, with right-hand subscript `k` in the precedence constraint). -/
def IsAggByFeasible [Fintype J] (inst : ProjectInstance J K) (hacyc : inst.prec.IsAcyclic)
    (ε : ℝ) (Y : J → ℕ → ℝ) : Prop :=
  (∀ j : J, ∀ t : ℕ, Optimization.IsBinary (Y j t)) ∧ (∀ j : J, ∀ t : ℕ, Y j t ≤ Y j (t + 1)) ∧
  (∀ j : J, ∀ t : ℕ, aggHorizon ε inst.horizon < t → Y j t = Y j (aggHorizon ε inst.horizon)) ∧
  (∀ j : J, ∀ t : ℕ, t < intervalIdx ε (inst.procTime j : ℝ) → Y j t = 0) ∧
  (∀ j k : J, TransGen inst.prec.Adj j k → ∀ t ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
    Y j t ≤ aggByPrecBound ε t (longestPathDuration inst.prec hacyc inst.procTime j k) (Y k)) ∧
  (∀ t ∈ Finset.Icc 0 (aggHorizon ε inst.horizon), ∀ k : K,
    ∑ j : J, ∑ u ∈ Finset.Icc 0 (intervalIdx ε (tau ε t + inst.procTime j) - 1),
      inst.demand j k * ((inst.procTime j : ℝ) - max 0 (tau ε u - tau ε t)) * byToAt Y j u ≤
        ∑ s ∈ Finset.Icc 1 (Nat.ceil (tau ε t)), inst.avail s k)

lemma isAggByFeasible_def [Fintype J] (i : ProjectInstance J K) (h : i.prec.IsAcyclic)
    (ε : ℝ) (Y : J → ℕ → ℝ) : IsAggByFeasible i h ε Y =
      ((∀ j t, Optimization.IsBinary (Y j t)) ∧ (∀ j t, Y j t ≤ Y j (t + 1)) ∧
        (∀ j t, aggHorizon ε i.horizon < t → Y j t = Y j (aggHorizon ε i.horizon)) ∧
        (∀ j t, t < intervalIdx ε (i.procTime j : ℝ) → Y j t = 0) ∧
        (∀ j k, TransGen i.prec.Adj j k → ∀ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon),
          Y j t ≤ aggByPrecBound ε t (longestPathDuration i.prec h i.procTime j k) (Y k)) ∧
        (∀ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon), ∀ k,
          ∑ j : J, ∑ u ∈ Finset.Icc 0 (intervalIdx ε (tau ε t + i.procTime j) - 1),
            i.demand j k * ((i.procTime j : ℝ) - max 0 (tau ε u - tau ε t)) * byToAt Y j u ≤
              ∑ s ∈ Finset.Icc 1 (Nat.ceil (tau ε t)), i.avail s k)) := rfl

@[simp, grind =] theorem isAggByFeasible_iff [Fintype J] (i : ProjectInstance J K)
    (h : i.prec.IsAcyclic) (ε : ℝ) (Y : J → ℕ → ℝ) : IsAggByFeasible i h ε Y ↔
      (∀ j t, Optimization.IsBinary (Y j t)) ∧ (∀ j t, Y j t ≤ Y j (t + 1)) ∧
      (∀ j t, aggHorizon ε i.horizon < t → Y j t = Y j (aggHorizon ε i.horizon)) ∧
      (∀ j t, t < intervalIdx ε (i.procTime j : ℝ) → Y j t = 0) ∧
      (∀ j k, TransGen i.prec.Adj j k → ∀ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon),
        Y j t ≤ aggByPrecBound ε t (longestPathDuration i.prec h i.procTime j k) (Y k)) ∧
      (∀ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon), ∀ k,
        ∑ j : J, ∑ u ∈ Finset.Icc 0 (intervalIdx ε (tau ε t + i.procTime j) - 1),
          i.demand j k * ((i.procTime j : ℝ) - max 0 (tau ε u - tau ε t)) * byToAt Y j u ≤
            ∑ s ∈ Finset.Icc 1 (Nat.ceil (tau ε t)), i.avail s k) := .rfl

/-- Objective function of the cumulative "by" formulation (Appendix A, lines 540–541). -/
noncomputable def aggByNPV [Fintype J] (inst : ProjectInstance J K) (ε : ℝ) (Y : J → ℕ → ℝ) : ℝ :=
  aggNPV inst ε (byToAt Y)

lemma aggByNPV_def [Fintype J] (inst : ProjectInstance J K) (ε : ℝ) (Y : J → ℕ → ℝ) :
    aggByNPV inst ε Y = aggNPV inst ε (byToAt Y) := rfl

/-- Objective preservation: `aggByNPV inst ε (atToBy X) = aggNPV inst ε X`. -/
@[simp] theorem aggByNPV_atToBy [Fintype J] (inst : ProjectInstance J K) (ε : ℝ)
    (X : J → ℕ → ℝ) : aggByNPV inst ε (atToBy X) = aggNPV inst ε X := by
  rw [aggByNPV_def, byToAt_atToBy]

/-- Equivalence between `IsAggByFeasible` on `Y` and `IsAggFeasible` on `byToAt Y`. -/
theorem isAggByFeasible_iff_isAggFeasible_byToAt [Fintype J] {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε : ℝ} {Y : J → ℕ → ℝ} :
    IsAggByFeasible inst hacyc ε Y ↔ IsAggFeasible inst hacyc ε (byToAt Y) := by
  let T_I := aggHorizon ε inst.horizon; constructor
  · rintro ⟨hbin, hmono, hconst, helim, hprec, hres⟩; refine ⟨?_, ?_, ?_, ?_, ?_, hres⟩
    · intro j t; rcases t with _ | t
      · simpa using hbin j 0
      · rw [byToAt_succ]; have hm := hmono j t
        rcases hbin j t with h0 | h1 <;> rcases hbin j (t + 1) with k0 | k1
        · rw [h0, k0, sub_self]; exact Optimization.isBinary_zero
        · rw [h0, k1, sub_zero]; exact Optimization.isBinary_one
        · linarith
        · rw [h1, k1, sub_self]; exact Optimization.isBinary_zero
    · intro j t ht; rcases t with _ | t <;> [omega; rw [byToAt_succ, hconst j (t + 1) ht]]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt <;>
        [exact sub_self _; rw [hconst j t hlt, sub_self]]
    · intro j t ht; rcases t with _ | t
      · simpa using helim j 0 ht
      · rw [byToAt_succ, helim j (t + 1) ht, helim j t (Nat.lt_of_succ_lt ht), sub_self]
    · intro j; have heq := congr_fun (congr_fun (atToBy_byToAt Y) j) T_I
      rw [atToBy_def] at heq; rw [heq]; exact (hbin j T_I).le_one
    · intro j k hjk t ht; have heq := congr_fun (congr_fun (atToBy_byToAt Y) j) t
      rw [atToBy_def] at heq; rw [heq, aggPrecBound_byToAt]; exact hprec j k hjk t ht
  · intro hX
    have hsum_le1 : ∀ j : J, ∀ t : ℕ, atToBy (byToAt Y) j t ≤ 1 := by
      intro j t; rw [atToBy_def]; rcases le_or_gt t T_I with hle | hgt
      · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hle)
          fun u _ _ ↦ hX.nonneg j u).trans (hX.sum_le_one j)
      · refine ((Finset.sum_subset (Finset.Icc_subset_Icc_right hgt.le) fun u _ hnot ↦ ?_).symm)
          |>.trans_le (hX.sum_le_one j)
        exact hX.eq_zero_of_gt_aggHorizon j (by rw [Finset.mem_Icc] at hnot; omega)
    have hY_eq : ∀ j t, Y j t = atToBy (byToAt Y) j t :=
      fun j t ↦ (congr_fun (congr_fun (atToBy_byToAt Y) j) t).symm
    refine ⟨?_, ?_, ?_, ?_, ?_, hX.2.2.2.2.2⟩
    · intro j t; rw [hY_eq j t, Optimization.isBinary_iff]
      by_cases hex : ∃ u ∈ Finset.Icc 0 t, byToAt Y j u ≠ 0
      · obtain ⟨u₀, hu₀, hne⟩ := hex
        have h1 : byToAt Y j u₀ = 1 := (hX.binary j u₀).eq_one_of_ne_zero hne
        have hge1 : 1 ≤ atToBy (byToAt Y) j t := by
          rw [atToBy_def, ← h1]; exact Finset.single_le_sum (fun u _ ↦ hX.nonneg j u) hu₀
        exact .inr (le_antisymm (hsum_le1 j t) hge1)
      · push Not at hex; rw [atToBy_def, Finset.sum_eq_zero hex]; exact .inl rfl
    · intro j t; have hnn := hX.nonneg j (t + 1); rw [byToAt_succ] at hnn; linarith
    · intro j t ht; rw [hY_eq j t, hY_eq j T_I, atToBy_def, atToBy_def]
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right ht.le) fun u _ hnot ↦ ?_).symm
      exact hX.eq_zero_of_gt_aggHorizon j (by rw [Finset.mem_Icc] at hnot; omega)
    · intro j t ht; rw [hY_eq j t, atToBy_def]
      exact Finset.sum_eq_zero fun u hu ↦
        hX.eq_zero_of_lt_intervalIdx j ((Finset.mem_Icc.mp hu).2.trans_lt ht)
    · intro j k hjk t ht; rw [hY_eq j t, atToBy_def, ← aggPrecBound_byToAt]
      exact hX.prec_le hjk ht

/-- Equivalence between `IsAggFeasible` on `X` and `IsAggByFeasible` on `atToBy X`. -/
theorem isAggFeasible_iff_isAggByFeasible_atToBy [Fintype J] {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε : ℝ} {X : J → ℕ → ℝ} :
    IsAggFeasible inst hacyc ε X ↔ IsAggByFeasible inst hacyc ε (atToBy X) := by
  rw [isAggByFeasible_iff_isAggFeasible_byToAt, byToAt_atToBy]

/-- Explicit bijection between feasible "at" solutions of `\eqref{eq:Agg}` and feasible cumulative
"by" solutions of Appendix A. -/
noncomputable def aggAtEquivBy [Fintype J] (inst : ProjectInstance J K)
    (hacyc : inst.prec.IsAcyclic) (ε : ℝ) :
    { X : J → ℕ → ℝ // IsAggFeasible inst hacyc ε X } ≃
      { Y : J → ℕ → ℝ // IsAggByFeasible inst hacyc ε Y } where
  toFun X := ⟨atToBy X.1, isAggFeasible_iff_isAggByFeasible_atToBy.mp X.2⟩
  invFun Y := ⟨byToAt Y.1, isAggByFeasible_iff_isAggFeasible_byToAt.mp Y.2⟩
  left_inv X := Subtype.ext (byToAt_atToBy X.1)
  right_inv Y := Subtype.ext (atToBy_byToAt Y.1)

@[simp] theorem aggAtEquivBy_apply [Fintype J] (inst : ProjectInstance J K)
    (hacyc : inst.prec.IsAcyclic) (ε : ℝ)
    (X : { X : J → ℕ → ℝ // IsAggFeasible inst hacyc ε X }) :
    (aggAtEquivBy inst hacyc ε X).1 = atToBy X.1 := rfl

@[simp] theorem aggAtEquivBy_symm_apply [Fintype J] (inst : ProjectInstance J K)
    (hacyc : inst.prec.IsAcyclic) (ε : ℝ)
    (Y : { Y : J → ℕ → ℝ // IsAggByFeasible inst hacyc ε Y }) :
    ((aggAtEquivBy inst hacyc ε).symm Y).1 = byToAt Y.1 := rfl

/-- **Counterexample to the literal subscript `j` in Appendix A, line 532**: on the 2-job DAG
`paperRangeInst` (`1 → 0`), `Y* = atToBy (aggMap 2 1 (scheduleToBin paperRangeSched))` satisfies
`IsAggByFeasible` with `Y* 1 1 = 1` and `Y* 1 0 = 0`, refuting the literal line 532 inequality
`Y_{jt} ≤ Y_{j, I(\tau_t - \Delta_{jk})}` at `(j, k, t) = (1, 0, 1)`. -/
theorem not_by_formulation_literal_subscript_j :
    HasPosProcTime paperRangeInst ∧ HasNonnegDemand paperRangeInst ∧
    HasNonnegAvail paperRangeInst ∧ 0 < paperRangeInst.discountRate ∧ (0 : ℝ) < 1 ∧
    let Ystar := atToBy (aggMap paperRangeInst.horizon 1 (scheduleToBin paperRangeSched))
    IsAggByFeasible paperRangeInst paperRangeInst_isAcyclic 1 Ystar ∧
    ¬ (∀ j k : Fin 2, TransGen paperRangeInst.prec.Adj j k →
        ∀ t ∈ Finset.Icc 1 (aggHorizon 1 paperRangeInst.horizon),
          Ystar j t ≤ Ystar j (intervalIdx 1 (tau 1 t -
            longestPathDuration paperRangeInst.prec paperRangeInst_isAcyclic
              paperRangeInst.procTime j k))) := by
  obtain ⟨hp, hq, hR, hr, hsched, hΔ⟩ := paperRangeInst_standing_and_sched
  have hidx1 : intervalIdx 1 (1 : ℝ) = 0 := (intervalIdx_eq_zero_iff zero_lt_one).mpr le_rfl
  have hTI : aggHorizon 1 paperRangeInst.horizon = 1 := by
    rw [aggHorizon_def]; change intervalIdx 1 (2 : ℝ) = 1
    rw [show (2 : ℝ) = tau 1 1 by norm_num [tau_def], intervalIdx_tau zero_lt_one]
  refine ⟨hp, hq, hR, hr, zero_lt_one, isAggFeasible_iff_isAggByFeasible_atToBy.mp
    (aggMap_isAggFeasible hq hR zero_lt_one paperRangeInst_isAcyclic
      (isOrigFeasibleAt_scheduleToBin_iff.mpr hsched)), fun hlit ↦ ?_⟩
  have h1 := hlit 1 0 (TransGen.single ⟨rfl, rfl⟩) 1 (by rw [hTI]; decide)
  rw [hΔ, show tau 1 1 - ((1 : ℕ) : ℝ) = 1 by norm_num [tau_def], hidx1] at h1
  have hY10 : atToBy (aggMap 2 1 (scheduleToBin paperRangeSched)) 1 0 = 0 := by
    rw [atToBy_zero_idx, aggMap_def]; refine Finset.sum_eq_zero fun t ht ↦ ?_
    obtain ⟨htI, hi⟩ := Finset.mem_filter.mp ht; rw [Finset.mem_Icc] at htI
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · exact scheduleToBin_of_ne (by decide)
    · have hidx2 : intervalIdx 1 ((2 : ℕ) : ℝ) = 1 := hTI
      rw [hidx2] at hi; exact absurd hi (by decide)
  have hsum := sum_Icc_mul_aggMap zero_lt_one (fun _ ↦ (1 : ℝ))
    (scheduleToBin paperRangeSched) 1 (T := 2)
  change ∑ s ∈ Finset.Icc 0 (aggHorizon 1 2),
      1 * aggMap 2 1 (scheduleToBin paperRangeSched) 1 s =
    ∑ t ∈ Finset.Icc 1 2, 1 * scheduleToBin paperRangeSched 1 t at hsum
  simp only [one_mul] at hsum; have hTI2 : aggHorizon 1 2 = 1 := hTI; rw [hTI2] at hsum
  have hY11 : atToBy (aggMap 2 1 (scheduleToBin paperRangeSched)) 1 1 = 1 := by
    rw [atToBy_def, hsum, show Finset.Icc 1 2 = {1, 2} by decide]
    have hs1 : scheduleToBin paperRangeSched 1 1 = 0 := scheduleToBin_of_ne (by decide)
    have hs2 : scheduleToBin paperRangeSched 1 2 = 1 :=
      scheduleToBin_of_eq (C := paperRangeSched) (j := 1) (t := 2) rfl
    norm_num [hs1, hs2]
  change atToBy (aggMap 2 1 (scheduleToBin paperRangeSched)) 1 1 ≤
    atToBy (aggMap 2 1 (scheduleToBin paperRangeSched)) 1 0 at h1
  linarith

end ByFormulation

end Papers.arxiv_2209_02029
