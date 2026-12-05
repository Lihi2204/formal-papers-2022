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

public import Papers.arxiv_2209_02029.ProblemFormulation

/-!
# Precedence Graph Equivalence, LP Strengthening, and `Fin 3` Optimal Witness

Formalization of the structural properties of Section 2 of Carrasco, Fuentes, and Moreno
(`main_arXiv.tex`, `arXiv:2209.02029`, lines 128, 154, and 164):

1. **Precedence graph equivalences (Section 2.1, line 128)**: invariance of `\eqref{eq:Orig}` and
   schedule feasibility under replacing `inst.prec` with `transClosure inst.prec` or
   `transReduction inst.prec`.
2. **Strengthened vs. disaggregated precedence (Section 2.2, line 164)**: equivalence of
   `\eqref{eq:OrigPrec}` with its disaggregated counterpart on binary vectors satisfying
   `\eqref{eq:OrigOnce}`, and strict LP relaxation separation (`witnessLP_separates_prec`).
3. **Non-degenerate `Fin 3` RCPSP-DC witness**: optimal schedule verification on `witnessInst`
   (`2 → 1 → 0`, `Fin 2` resources, mixed revenues `(-4, 8, 32)`).

## Main declarations

- `Papers.arxiv_2209_02029.isOrigFeasibleAt_iff_of_transGen_iff`,
  `Papers.arxiv_2209_02029.isOrigFeasibleAt_iff_transClosure`,
  `Papers.arxiv_2209_02029.isOrigFeasibleAt_iff_transReduction`,
  `Papers.arxiv_2209_02029.isScheduleFeasible_iff_transClosure`,
  `Papers.arxiv_2209_02029.isScheduleFeasible_iff_transReduction`.
- `Papers.arxiv_2209_02029.disaggregated_of_isOrigPrec_nonneg`,
  `Papers.arxiv_2209_02029.isOrigPrec_iff_disaggregated`,
  `Papers.arxiv_2209_02029.witnessLPInst`, `Papers.arxiv_2209_02029.witnessLPx`,
  `Papers.arxiv_2209_02029.witnessLP_separates_prec`.
- `Papers.arxiv_2209_02029.witnessPrec`, `Papers.arxiv_2209_02029.witnessPrec_isAcyclic`,
  `Papers.arxiv_2209_02029.witnessInst`, `Papers.arxiv_2209_02029.witnessSchedule`,
  `Papers.arxiv_2209_02029.witnessSchedule_isScheduleFeasible`,
  `Papers.arxiv_2209_02029.witnessSchedule_npv`,
  `Papers.arxiv_2209_02029.witnessSchedule_isOrigOptimal`.

## Source correspondence

- `main_arXiv.tex`, Section 2 (lines 128, 154, and 164).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_02029

open Finset Relation

/-! ### 1. Precedence Graph Equivalences (Section 2.1, line 128) -/

section PrecedenceEquivalences
variable {J K : Type*}

/-- Enlarging the precedence digraph shrinks the feasible set of `\eqref{eq:Orig}`. -/
theorem isOrigFeasibleAt_of_prec_le [Fintype J] {inst : ProjectInstance J K} {T : ℕ}
    {D₁ D₂ : Digraph J} (hle : D₁ ≤ D₂) {x : J → ℕ → ℝ}
    (hx : IsOrigFeasibleAt (inst.withPrec D₂) T x) : IsOrigFeasibleAt (inst.withPrec D₁) T x :=
  ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, fun _ _ hjk _ ht ↦ hx.prec_le (hle hjk) ht, hx.2.2.2.2.2⟩

private lemma prec_le_of_transGen {J : Type*} {D₁ D₂ : Digraph J} {p : J → ℕ} {T : ℕ}
    {x : J → ℕ → ℝ} (hx_nonneg : ∀ j : J, ∀ t ∈ Finset.Icc 1 T, 0 ≤ x j t)
    (hreach : ∀ ⦃j k : J⦄, D₁.Adj j k → TransGen D₂.Adj j k)
    (hprec : ∀ j k : J, D₂.Adj j k → ∀ t ∈ Finset.Icc 1 T,
      ∑ u ∈ Finset.Icc 1 t, x j u ≤ ∑ u ∈ Finset.Icc 1 (t - p j), x k u) :
    ∀ j k : J, D₁.Adj j k → ∀ t ∈ Finset.Icc 1 T,
      ∑ u ∈ Finset.Icc 1 t, x j u ≤ ∑ u ∈ Finset.Icc 1 (t - p j), x k u := by
  have htrans : ∀ ⦃j k : J⦄, TransGen D₂.Adj j k → ∀ t ∈ Finset.Icc 1 T,
      ∑ u ∈ Finset.Icc 1 t, x j u ≤ ∑ u ∈ Finset.Icc 1 (t - p j), x k u := by
    intro j k hjk; induction hjk with
    | single hadj => exact hprec j _ hadj
    | @tail b c _ hbc ih =>
      intro t ht; refine (ih t ht).trans ?_
      by_cases ht' : 1 ≤ t - p j
      · refine (hprec b c hbc (t - p j) (Finset.mem_Icc.mpr
          ⟨ht', (Nat.sub_le t (p j)).trans (Finset.mem_Icc.mp ht).2⟩)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le _ _))
            fun u hu _ ↦ hx_nonneg c u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1,
              (Finset.mem_Icc.mp hu).2.trans ((Nat.sub_le t (p j)).trans
                (Finset.mem_Icc.mp ht).2)⟩))
      · simp [show t - p j = 0 by omega]
  exact fun _ _ hjk ↦ htrans (hreach hjk)

/-- Any two precedence digraphs with the same positive-length reachability induce the exact same
feasible set for `\eqref{eq:Orig}`. -/
theorem isOrigFeasibleAt_iff_of_transGen_iff [Fintype J] (inst : ProjectInstance J K) (T : ℕ)
    {D₁ D₂ : Digraph J} (h : ∀ u v : J, TransGen D₁.Adj u v ↔ TransGen D₂.Adj u v)
    (x : J → ℕ → ℝ) :
    IsOrigFeasibleAt (inst.withPrec D₁) T x ↔ IsOrigFeasibleAt (inst.withPrec D₂) T x := by
  constructor <;> intro hx <;>
    exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, prec_le_of_transGen (fun j t _ ↦ hx.nonneg j t)
      (fun _ _ hadj ↦ by first | exact (h _ _).mpr (.single hadj) | exact (h _ _).mp (.single hadj))
      hx.2.2.2.2.1, hx.2.2.2.2.2⟩

/-- Equivalence of `\eqref{eq:Orig}` under replacing `inst.prec` by `transClosure inst.prec`. -/
theorem isOrigFeasibleAt_iff_transClosure [Fintype J] (inst : ProjectInstance J K) (T : ℕ)
    (x : J → ℕ → ℝ) :
    IsOrigFeasibleAt inst T x ↔ IsOrigFeasibleAt (inst.withPrec (transClosure inst.prec)) T x := by
  simpa using isOrigFeasibleAt_iff_of_transGen_iff inst T
    (fun _ _ ↦ (transGen_transClosure_iff inst.prec).symm) x

/-- Equivalence of `\eqref{eq:Orig}` under replacing an acyclic `inst.prec` on a finite job set
by `transReduction inst.prec`. -/
theorem isOrigFeasibleAt_iff_transReduction [Fintype J] (inst : ProjectInstance J K) (T : ℕ)
    (hacyc : inst.prec.IsAcyclic) (x : J → ℕ → ℝ) :
    IsOrigFeasibleAt inst T x ↔
      IsOrigFeasibleAt (inst.withPrec (transReduction inst.prec)) T x := by
  simpa using isOrigFeasibleAt_iff_of_transGen_iff inst T
    (fun _ _ ↦ (transGen_transReduction_iff hacyc).symm) x

/-- Schedule feasibility is invariant under replacing `inst.prec` by `transClosure inst.prec`. -/
theorem isScheduleFeasible_iff_transClosure [Fintype J] (inst : ProjectInstance J K) (T : ℕ)
    (C : J → WithBot ℕ) :
    IsScheduleFeasible inst T C ↔ IsScheduleFeasible (inst.withPrec (transClosure inst.prec)) T C :=
  (isOrigFeasibleAt_scheduleToBin_iff).symm.trans
    ((isOrigFeasibleAt_iff_transClosure inst T _).trans isOrigFeasibleAt_scheduleToBin_iff)

/-- Schedule feasibility is invariant under replacing an acyclic `inst.prec` by
`transReduction inst.prec`. -/
theorem isScheduleFeasible_iff_transReduction [Fintype J] (inst : ProjectInstance J K) (T : ℕ)
    (hacyc : inst.prec.IsAcyclic) (C : J → WithBot ℕ) :
    IsScheduleFeasible inst T C ↔
      IsScheduleFeasible (inst.withPrec (transReduction inst.prec)) T C :=
  (isOrigFeasibleAt_scheduleToBin_iff).symm.trans
    ((isOrigFeasibleAt_iff_transReduction inst T hacyc _).trans isOrigFeasibleAt_scheduleToBin_iff)

end PrecedenceEquivalences

/-! ### 2. Strengthened vs. Disaggregated Precedence (Section 2.2, line 164) -/

section PrecedenceStrengthening
variable {J K : Type*}

/-- For any nonnegative assignment `x` on `Finset.Icc 1 T`, `\eqref{eq:OrigPrec}` implies the
disaggregated precedence inequality. -/
theorem disaggregated_of_isOrigPrec_nonneg (inst : ProjectInstance J K) {T : ℕ}
    {x : J → ℕ → ℝ} (hx : ∀ j : J, ∀ t ∈ Finset.Icc 1 T, 0 ≤ x j t)
    (hprec : ∀ j k : J, inst.prec.Adj j k → ∀ t ∈ Finset.Icc 1 T,
      ∑ u ∈ Finset.Icc 1 t, x j u ≤ ∑ u ∈ Finset.Icc 1 (t - inst.procTime j), x k u) :
    ∀ j k : J, inst.prec.Adj j k → ∀ t ∈ Finset.Icc 1 T,
      x j t ≤ ∑ u ∈ Finset.Icc 1 (t - inst.procTime j), x k u := fun j k hjk t ht ↦
  (Finset.single_le_sum (fun u hu ↦ hx j u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1,
    (Finset.mem_Icc.mp hu).2.trans (Finset.mem_Icc.mp ht).2⟩))
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, le_rfl⟩)).trans (hprec j k hjk t ht)

/-- For binary assignments `x` on `Finset.Icc 1 T` satisfying `\eqref{eq:OrigOnce}`,
`\eqref{eq:OrigPrec}` is equivalent to the disaggregated precedence constraint. -/
theorem isOrigPrec_iff_disaggregated (inst : ProjectInstance J K) {T : ℕ}
    {x : J → ℕ → ℝ} (hbin : ∀ j : J, ∀ t ∈ Finset.Icc 1 T, Optimization.IsBinary (x j t))
    (honce : ∀ j : J, ∑ t ∈ Finset.Icc 1 T, x j t ≤ 1) :
    (∀ j k : J, inst.prec.Adj j k → ∀ t ∈ Finset.Icc 1 T,
      ∑ u ∈ Finset.Icc 1 t, x j u ≤ ∑ u ∈ Finset.Icc 1 (t - inst.procTime j), x k u) ↔
    (∀ j k : J, inst.prec.Adj j k → ∀ t ∈ Finset.Icc 1 T,
      x j t ≤ ∑ u ∈ Finset.Icc 1 (t - inst.procTime j), x k u) := by
  refine ⟨disaggregated_of_isOrigPrec_nonneg inst fun j t ht ↦ (hbin j t ht).nonneg, ?_⟩
  intro hdis j k hjk t ht; classical
  have hk0 : ∀ v ∈ Finset.Icc 1 (t - inst.procTime j), 0 ≤ x k v := fun v hv ↦
    (hbin k v (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hv).1,
      (Finset.mem_Icc.mp hv).2.trans ((Nat.sub_le t _).trans (Finset.mem_Icc.mp ht).2)⟩)).nonneg
  by_cases hex : ∃ u₀ ∈ Finset.Icc 1 t, x j u₀ ≠ 0
  · obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := hex
    have hu₀_T : u₀ ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hu₀_mem).1, (Finset.mem_Icc.mp hu₀_mem).2.trans (Finset.mem_Icc.mp ht).2⟩
    have hu₀_eq : x j u₀ = 1 := (hbin j u₀ hu₀_T).eq_one_of_ne_zero hu₀_ne
    have hsum : ∑ u ∈ Finset.Icc 1 t, x j u = 1 :=
      (Finset.sum_eq_single u₀ (fun u hu hne ↦ by
        by_contra hn
        have hu_T : u ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans (Finset.mem_Icc.mp ht).2⟩
        exact hne (unique_one_of_sum_le_one (fun v hv ↦ hbin j v hv) (honce j) hu_T hu₀_T
          ((hbin j u hu_T).eq_one_of_ne_zero hn) hu₀_eq))
        (fun hn ↦ (hn hu₀_mem).elim)).trans hu₀_eq
    rw [hsum]; have hdis_u₀ := hdis j k hjk u₀ hu₀_T; rw [hu₀_eq] at hdis_u₀
    exact hdis_u₀.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.sub_le_sub_right (Finset.mem_Icc.mp hu₀_mem).2 _))
      fun v hv _ ↦ hk0 v hv)
  · push Not at hex; rw [Finset.sum_eq_zero hex]; exact Finset.sum_nonneg hk0

/-- Concrete 2-job, 1-resource LP relaxation instance with `T = 3`, `p = (1, 1)`, and `1 → 0`. -/
noncomputable def witnessLPInst : ProjectInstance (Fin 2) (Fin 1) where
  horizon := 3; revenue := fun j ↦ if j = 0 then 1 else 2; procTime := fun _ ↦ 1
  demand := fun _ _ ↦ 1; avail := fun _ _ ↦ 2
  prec := ⟨fun j k ↦ j = 1 ∧ k = 0⟩; discountRate := 1 / 10

/-- Fractional LP relaxation vector `x_{0,1} = 1/2`, `x_{1,2} = 1/2`, `x_{1,3} = 1/2`. -/
noncomputable def witnessLPx : Fin 2 → ℕ → ℝ
  | 0, 1 => 1 / 2 | 1, 2 => 1 / 2 | 1, 3 => 1 / 2 | _, _ => 0

/-- Strict LP separation on `Fin 2`: `witnessLPx` satisfies `0 ≤ x ≤ 1`, support on `Icc 1 3`,
`\eqref{eq:Orig1}`, `\eqref{eq:OrigOnce}`, cumulative resources, and disaggregated precedence,
while violating `\eqref{eq:OrigPrec}` at `t = 3`. -/
theorem witnessLP_separates_prec :
    HasPosProcTime witnessLPInst ∧ HasNonnegDemand witnessLPInst ∧
    HasNonnegAvail witnessLPInst ∧ witnessLPInst.prec.IsAcyclic ∧
    (∀ j : Fin 2, ∀ t : ℕ, 0 ≤ witnessLPx j t ∧ witnessLPx j t ≤ 1) ∧
    (∀ j : Fin 2, ∀ t : ℕ, t ∉ Finset.Icc 1 witnessLPInst.horizon → witnessLPx j t = 0) ∧
    (∀ j : Fin 2, ∀ t : ℕ, t < witnessLPInst.procTime j → witnessLPx j t = 0) ∧
    (∀ j : Fin 2, ∑ t ∈ Finset.Icc 1 witnessLPInst.horizon, witnessLPx j t ≤ 1) ∧
    (∀ t ∈ Finset.Icc 1 witnessLPInst.horizon, ∀ k : Fin 1,
      ∑ j : Fin 2, ∑ u ∈ Finset.Icc 1 (t + witnessLPInst.procTime j - 1),
        witnessLPInst.demand j k * activePeriodsUpTo (witnessLPInst.procTime j) u t *
          witnessLPx j u ≤ ∑ u ∈ Finset.Icc 1 t, witnessLPInst.avail u k) ∧
    (∀ j k : Fin 2, witnessLPInst.prec.Adj j k → ∀ t ∈ Finset.Icc 1 witnessLPInst.horizon,
      witnessLPx j t ≤ ∑ u ∈ Finset.Icc 1 (t - witnessLPInst.procTime j), witnessLPx k u) ∧
    ¬ (∀ j k : Fin 2, witnessLPInst.prec.Adj j k → ∀ t ∈ Finset.Icc 1 witnessLPInst.horizon,
      ∑ u ∈ Finset.Icc 1 t, witnessLPx j u ≤
        ∑ u ∈ Finset.Icc 1 (t - witnessLPInst.procTime j), witnessLPx k u) := by
  have hacyc : witnessLPInst.prec.IsAcyclic := Digraph.isAcyclic_reverse_iff.mp
    (Digraph.isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun _ _ ⟨h1, h0⟩ ↦ by subst h1 h0; decide⟩)
  refine ⟨fun _ ↦ by dsimp [witnessLPInst]; decide, fun _ _ ↦ by dsimp [witnessLPInst]; norm_num,
    fun _ _ ↦ by dsimp [witnessLPInst]; norm_num, hacyc,
    fun j t ↦ by fin_cases j <;> rcases t with _ | _ | _ | _ | t <;> norm_num [witnessLPx],
    fun j t ht ↦ by change t ∉ Finset.Icc 1 3 at ht
                    fin_cases j <;> rcases t with _ | _ | _ | _ | t <;> simp_all [witnessLPx],
    fun j t ht ↦ by change t < 1 at ht
                    obtain rfl : t = 0 := by omega
                    fin_cases j <;> simp [witnessLPx],
    fun j ↦ by rw [show Finset.Icc 1 witnessLPInst.horizon = {1, 2, 3} by decide]
               fin_cases j <;> norm_num [witnessLPx],
    fun t ht k ↦ by
      fin_cases k; change t ∈ Finset.Icc 1 3 at ht; rw [Finset.mem_Icc] at ht
      rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl <;>
      · simp only [Fin.sum_univ_two, witnessLPInst, activePeriodsUpTo_def]
        try rw [show Finset.Icc 1 2 = {1, 2} by decide]
        try rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
        norm_num [witnessLPx],
    by rintro j k ⟨rfl, rfl⟩ t ht; change t ∈ Finset.Icc 1 3 at ht; rw [Finset.mem_Icc] at ht
       rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl <;>
       · simp only [witnessLPInst, show Finset.Icc 1 2 = {1, 2} by decide]; norm_num [witnessLPx],
    fun h ↦ by
      have h3 := h 1 0 ⟨rfl, rfl⟩ 3 (by change 3 ∈ Finset.Icc 1 3; decide)
      rw [show Finset.Icc 1 3 = {1, 2, 3} by decide,
        show Finset.Icc 1 (3 - witnessLPInst.procTime 1) = {1, 2} by
          change Finset.Icc 1 (3 - 1) = {1, 2}; decide] at h3
      norm_num [witnessLPx] at h3⟩

end PrecedenceStrengthening

/-! ### 3. Concrete `Fin 3` RCPSP-DC Instantiation and Optimal Schedule Witness -/

section ConcreteWitness

/-- Precedence DAG `2 → 1 → 0` on `Fin 3` (`0` precedes `1`, and `1` precedes `2`). -/
def witnessPrec : Digraph (Fin 3) where Adj j k := (j = 1 ∧ k = 0) ∨ (j = 2 ∧ k = 1)

/-- `witnessPrec` is acyclic and nontrivial (`≠ ⊥`). -/
theorem witnessPrec_isAcyclic : witnessPrec.IsAcyclic ∧ witnessPrec ≠ ⊥ := by
  refine ⟨Digraph.isAcyclic_reverse_iff.mp (Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide⟩), ?_⟩
  intro heq; have hadj : witnessPrec.Adj 1 0 := Or.inl ⟨rfl, rfl⟩; rw [heq] at hadj; exact hadj

/-- Non-degenerate 3-job, 2-resource RCPSP-DC instance (`T = 4`, DAG `2 → 1 → 0`, mixed revenues
`(-4, 8, 32)`, processing times `(1, 2, 1)`, discount rate `r = 1`, cumulative carryover). -/
def witnessInst : ProjectInstance (Fin 3) (Fin 2) where
  horizon := 4; revenue | 0 => -4 | 1 => 8 | 2 => 32
  procTime | 0 => 1 | 1 => 2 | 2 => 1; demand | 0, _ => 1 | 1, _ => 1 | 2, _ => 2
  avail | _, 0 => 2 | 3, 1 => 2 | _, 1 => 1; prec := witnessPrec; discountRate := 1

/-- Completion-time schedule `C = (1, 3, 4)` completing all three jobs within `T = 4`. -/
def witnessSchedule : Fin 3 → WithBot ℕ | 0 => (1 : ℕ) | 1 => (3 : ℕ) | 2 => (4 : ℕ)

/-- Standing hypotheses hold for `witnessInst`. -/
theorem witnessInst_standing :
    HasPosProcTime witnessInst ∧ HasNonnegDemand witnessInst ∧ HasNonnegAvail witnessInst ∧
      witnessInst.prec.IsAcyclic := by
  refine ⟨fun j ↦ by fin_cases j <;> decide,
    fun j k ↦ by fin_cases j <;> fin_cases k <;> norm_num [witnessInst], fun t k ↦ ?_,
    witnessPrec_isAcyclic.1⟩
  fin_cases k <;> [norm_num [witnessInst];
    rcases t with _ | _ | _ | _ | t <;> norm_num [witnessInst]]

/-- `witnessSchedule` is schedule-feasible for `witnessInst`, and `scheduleToBin witnessSchedule`
is MIP-feasible via `scheduleEquivOrigFeasibleAt`. -/
theorem witnessSchedule_isScheduleFeasible :
    IsScheduleFeasible witnessInst 4 witnessSchedule ∧
      IsOrigFeasible witnessInst (scheduleToBin witnessSchedule) := by
  have hsched : IsScheduleFeasible witnessInst 4 witnessSchedule := by
    refine ⟨fun j t h ↦ by fin_cases j <;>
        (have heq : t = _ := (WithBot.coe_eq_coe.mp h).symm; subst heq; simp [witnessInst]),
      fun j k tj h hjk ↦ by
        rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain rfl : tj = 3 := (WithBot.coe_eq_coe.mp h).symm; exact ⟨1, rfl, by decide⟩
        · obtain rfl : tj = 4 := (WithBot.coe_eq_coe.mp h).symm; exact ⟨3, rfl, by decide⟩,
      fun t ht k ↦ by
        rw [Finset.mem_Icc] at ht
        rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl <;>
          fin_cases k
        all_goals
          simp only [Fin.sum_univ_three]; dsimp only [witnessSchedule, witnessInst]
          rw [card_Icc_inter_eq_min (by decide), card_Icc_inter_eq_min (by decide),
            card_Icc_inter_eq_min (by decide)]
          norm_num [Finset.sum_Icc_succ_top]⟩
  exact ⟨hsched, (scheduleEquivOrigFeasibleAt witnessInst 4 ⟨witnessSchedule, hsched⟩).2⟩

/-- Both `scheduleNPV` and `origNPV` evaluate to `1` on `witnessSchedule`. -/
theorem witnessSchedule_npv :
    scheduleNPV witnessInst witnessSchedule = 1 ∧
      origNPV witnessInst (scheduleToBin witnessSchedule) = 1 := by
  have hs : scheduleNPV witnessInst witnessSchedule = 1 := by
    rw [scheduleNPV_def, Fin.sum_univ_three]; norm_num [witnessSchedule, witnessInst]
  refine ⟨hs, ?_⟩; change origNPVAt witnessInst 4 (scheduleToBin witnessSchedule) = 1
  rw [origNPVAt_scheduleToBin_of_feasible witnessSchedule_isScheduleFeasible.1, hs]

private lemma witnessInst_scheduleNPV_le_one {C : Fin 3 → WithBot ℕ}
    (hC : IsScheduleFeasible witnessInst 4 C) : scheduleNPV witnessInst C ≤ 1 := by
  rw [scheduleNPV_def, Fin.sum_univ_three]
  cases hC2 : C 2 with
  | bot => cases hC1 : C 1 with
    | bot => cases hC0 : C 0 with
      | bot => norm_num
      | coe t0 =>
        have hle0 : witnessInst.revenue 0 / (1 + witnessInst.discountRate) ^ t0 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by norm_num [witnessInst])
            (pow_nonneg (by norm_num [witnessInst]) _)
        dsimp only; linarith
    | coe t1 =>
      have ht1b := hC.bounds hC1; obtain ⟨t0, hC0, ht0_le⟩ := hC.prec_le hC1 (Or.inl ⟨rfl, rfl⟩)
      have ht0b := hC.bounds hC0; change 2 ≤ t1 ∧ 1 ≤ t1 ∧ t1 ≤ 4 at ht1b
      change t0 + 2 ≤ t1 at ht0_le; change 1 ≤ t0 ∧ 1 ≤ t0 ∧ t0 ≤ 4 at ht0b
      have ht0 : witnessInst.revenue 0 / (1 + witnessInst.discountRate) ^ t0 ≤ -1 := by
        have hp0 : (0 : ℝ) < (2 : ℝ) ^ t0 := by positivity
        have := (pow_le_pow_right₀ (by norm_num) (by omega : t0 ≤ 2)).trans
          (by norm_num : (2 : ℝ) ^ 2 ≤ 4)
        change (-4 : ℝ) / (1 + 1) ^ t0 ≤ -1
        rw [show (1 + 1 : ℝ) = 2 by norm_num, div_le_iff₀ hp0]; linarith
      have ht1 : witnessInst.revenue 1 / (1 + witnessInst.discountRate) ^ t1 ≤ 1 := by
        have hp1 : (0 : ℝ) < (2 : ℝ) ^ t1 := by positivity
        have := (by norm_num : (8 : ℝ) = 2 ^ 3).le.trans
          (pow_le_pow_right₀ (by norm_num) (by omega : 3 ≤ t1))
        change (8 : ℝ) / (1 + 1) ^ t1 ≤ 1
        rw [show (1 + 1 : ℝ) = 2 by norm_num, div_le_iff₀ hp1]; linarith
      rw [hC0]; simp only [Nat.cast_id]; linarith
  | coe t2 =>
    have ht2b := hC.bounds hC2; obtain ⟨t1, hC1, ht1_le⟩ := hC.prec_le hC2 (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨t0, hC0, ht0_le⟩ := hC.prec_le hC1 (Or.inl ⟨rfl, rfl⟩); have ht0b := hC.bounds hC0
    change 1 ≤ t2 ∧ 1 ≤ t2 ∧ t2 ≤ 4 at ht2b; change t1 + 1 ≤ t2 at ht1_le
    change t0 + 2 ≤ t1 at ht0_le; change 1 ≤ t0 ∧ 1 ≤ t0 ∧ t0 ≤ 4 at ht0b
    obtain ⟨rfl, rfl, rfl⟩ : t0 = 1 ∧ t1 = 3 ∧ t2 = 4 := by omega
    rw [hC0, hC1]; simp only [Nat.cast_id]; norm_num [witnessInst]

/-- `scheduleToBin witnessSchedule` is optimal for `IsOrigOptimal witnessInst` and attains
`origOptValue witnessInst = 1`. -/
theorem witnessSchedule_isOrigOptimal :
    IsOrigOptimal witnessInst (scheduleToBin witnessSchedule) ∧ origOptValue witnessInst = 1 := by
  have hopt : IsOrigOptimal witnessInst (scheduleToBin witnessSchedule) :=
    ⟨witnessSchedule_isScheduleFeasible.2, fun y hy ↦ by
      rw [← scheduleNPV_binToSchedule hy]
      change scheduleNPV witnessInst (binToSchedule 4 y) ≤
        origNPV witnessInst (scheduleToBin witnessSchedule)
      rw [witnessSchedule_npv.2]
      exact witnessInst_scheduleNPV_le_one
        (isScheduleFeasible_binToSchedule_of_isOrigFeasibleAt hy)⟩
  exact ⟨hopt, hopt.origNPVAt_eq_origOptValueAt.symm.trans witnessSchedule_npv.2⟩

end ConcreteWitness

end Papers.arxiv_2209_02029
