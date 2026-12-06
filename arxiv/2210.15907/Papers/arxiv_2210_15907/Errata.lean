module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Jessica Lazarus, Alexandre
   Bayen, Marco Pavone, "Credit-Based Congestion Pricing: Equilibrium Properties and Optimal
   Scheme Design", arXiv:2210.15907 (v1), https://arxiv.org/abs/2210.15907v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15907.EdgeUniqueness

import Mathlib.Analysis.Convex.Function

/-!
# Source Statement Discrepancies and Counterexamples

This module records formalized Lean 4 counterexamples under standard Lean axioms clarifying three
statement discrepancies in Jalota, Lazarus, Bayen, and Pavone (`arXiv:2210.15907v1`,
`Jalota.ea.Arxiv_Oct27_2022.tex`):

1. **Definition 2 literal support condition**:
   Compiled Definition 2 omits an explicit feasibility hypothesis `y ∈ feasibleFlows` and requires
   only support overlap (`0 < y_{e,t}^g → ∃ z*, IsOptimalEligible ... z* ∧ 0 < z*_{e,t}`) rather
   than optimality of the group flow `y^g` itself (`IsCBCPEquilibrium`). On a completely regular
   two-period BPR instance (`bprLatency`), `literalCBCPEquilibrium_counterexample` constructs a
   feasible flow `y` satisfying `IsLiteralCBCPEquilibrium` that is neither a repaired
   `IsCBCPEquilibrium` nor a solution to the variational inequality of Lemma 2, and whose
   aggregate edge flow differs from the genuine
   CBCP equilibrium `yEq` (which also satisfies `IsLiteralCBCPEquilibrium`, refuting Lemma 4
   edge-flow uniqueness for `IsLiteralCBCPEquilibrium` via
   `literalCBCPEquilibrium_not_unique_edgeFlow`). Additionally,
   `literalSupport_without_feasibility_witness` records that without an implicit feasibility
   condition, even an infeasible over-budget flow satisfies the raw support clauses.
2. **Section 3.1 weak monotonicity/convexity vs Lemmas 4, 5, and 6**:
   Section 3.1 states only that each latency `l e` is
   differentiable, convex, and weakly monotonically increasing on `Set.Ici 0`, whereas the
   discussion of Lemma 4 invokes strict convexity and the proofs
   of Lemmas 4 (Appendix C.3), 5 (Appendix C.5), and 6 (Appendix C.7) require strict
   monotonicity (`StrictMonoOn (l e) (Set.Ici 0)`, which follows from `StrictConvexOn` and
   `MonotoneOn` via `strictMonoOn_of_strictConvexOn_monotoneOn`). On a single-period
   constant-latency instance satisfying every literal hypothesis of Section 3.1,
   `weakMonotonicity_refutes_edgeUniqueness_and_monotonicity` refutes the conclusions of
   Lemmas 4, 5, and 6.
3. **Section 3.1 omitted strict positivity of VoTs vs Section 4.2 and Appendix C**:
   Section 3.1 does not explicitly state `v_{t,g} > 0`, whereas
   Section 4.2 (line 434) states `v_{t,g} > 0` and the proofs of Lemmas 4, 5, and 6 in Appendices
   C.3, C.5, and C.7 require strict positivity `v_{t,g} > 0`. On a single-period instance with
   strictly increasing, strictly convex, differentiable, nonnegative BPR latencies
   (`bprLatency 1 1 2 2`), `zeroVoT_refutes_edgeUniqueness` shows that permitting `v_{t,g} = 0`
   yields two CBCP equilibria with distinct aggregate edge flows.

## Main declarations

- `Papers.arxiv_2210_15907.literalSupport_without_feasibility_witness`: infeasible flow
  satisfying the literal support-overlap implications when `y ∈ feasibleFlows` is omitted.
- `Papers.arxiv_2210_15907.literalCBCPEquilibrium_instance_regular`: verification of all standing
  positivity, differentiability, strict monotonicity, and strict convexity assumptions on the
  two-period BPR instance.
- `Papers.arxiv_2210_15907.literalCBCPEquilibrium_counterexample`: feasible counterexample
  separating `IsLiteralCBCPEquilibrium` from `IsCBCPEquilibrium`, Lemma 2's variational inequality,
  and Lemma 4's aggregate edge-flow uniqueness.
- `Papers.arxiv_2210_15907.literalCBCPEquilibrium_not_unique_edgeFlow`: existential corollary
  exhibiting two `IsLiteralCBCPEquilibrium` flows with distinct aggregate edge flows.
- `Papers.arxiv_2210_15907.weakMonotonicity_refutes_edgeUniqueness_and_monotonicity`:
  counterexample under constant nonnegative latencies refuting Lemmas 4, 5, and 6 without strict
  monotonicity.
- `Papers.arxiv_2210_15907.zeroVoT_refutes_edgeUniqueness`: counterexample under strictly
  increasing, strictly convex BPR latencies (`bprLatency 1 1 2 2`) showing that zero VoT
  (`v t g = 0`) refutes Lemma 4's aggregate edge-flow uniqueness.

## Source correspondence

- Compiled Definition 2 (Section 3.3, Appendix A), Lemma
  2, and Lemma 4:
  `literalSupport_without_feasibility_witness`, `literalCBCPEquilibrium_instance_regular`,
  `literalCBCPEquilibrium_counterexample`, `literalCBCPEquilibrium_not_unique_edgeFlow`.
- Section 3.1 vs Lemma 4 (Appendix C.3), Lemma 5 (Appendix C.5), and Lemma 6 (Appendix C.7):
  `weakMonotonicity_refutes_edgeUniqueness_and_monotonicity`.
- Section 3.1 vs Section 4.2 and Appendices C.3, C.5, and C.7
  (`v_{t,g} > 0`): `zeroVoT_refutes_edgeUniqueness`.
-/

public section

namespace Papers.arxiv_2210_15907

open Filter Set

/-! ### Literal Support-Overlap Statement Discrepancies -/

section LiteralSupportErrata

/-- Without an implicit feasibility requirement `y ∈ feasibleFlows`, the literal support-overlap
implications can hold for an infeasible flow violating the credit budget. -/
theorem literalSupport_without_feasibility_witness :
    let v : Fin 2 → Fin 2 ⊕ Fin 2 → ℝ := fun _ _ ↦ 1
    let l : Fin 2 → ℝ → ℝ :=
      fun e x ↦ if e = 0 then bprLatency 1 1 4 2 x else bprLatency 4 1 4 2 x
    let τ : Fin 2 → ℝ := fun _ ↦ 1
    let B : ℝ := 1
    let yBad : Flow (Fin 2) (Fin 2) 2 := WithLp.toLp 2 (fun p ↦ if p.2.2 = 0 then 1 else 0)
    (∀ g : Fin 2, ∀ t : Fin 2, ∀ e : Fin 2, 0 < yBad (.inr g, t, e) →
      ∀ e' : Fin 2,
        ineligibleEdgeCost v l τ (edgeFlow yBad) g e t ≤
          ineligibleEdgeCost v l τ (edgeFlow yBad) g e' t) ∧
    (∀ g : Fin 2, ∀ t : Fin 2, ∀ e : Fin 2, 0 < yBad (.inl g, t, e) →
      ∃ z : UserFlow 2, IsOptimalEligible v l τ B (edgeFlow yBad) g z ∧ 0 < z (t, e)) ∧
    yBad ∉ feasibleFlows (Fin 2) (Fin 2) τ B := by
  intro v l τ B yBad
  have hx0 : ∀ s : Fin 2, edgeFlow yBad (0, s) = 4 := fun s ↦ by
    rw [edgeFlow_apply]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, yBad, ↓reduceIte]
    norm_num
  have hx1 : ∀ s : Fin 2, edgeFlow yBad (1, s) = 0 := fun s ↦ by
    rw [edgeFlow_apply]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, yBad, one_ne_zero, ↓reduceIte]
    norm_num
  have hl0 : ∀ s : Fin 2, l 0 (edgeFlow yBad (0, s)) = 2 := fun s ↦ by
    rw [hx0 s]; simp only [l, ↓reduceIte, bprLatency_def]; norm_num
  have hl1 : ∀ s : Fin 2, l 1 (edgeFlow yBad (1, s)) = 4 := fun s ↦ by
    rw [hx1 s]; simp only [l, one_ne_zero, ↓reduceIte, bprLatency_def]; norm_num
  refine ⟨fun g t e he e' ↦ ?_, fun g t e he ↦ ?_, fun hfeas ↦ ?_⟩
  · have he0 : e = 0 := by
      fin_cases e
      · rfl
      · simp [yBad] at he
    subst he0
    fin_cases e'
    · exact le_rfl
    · change ineligibleEdgeCost v l τ (edgeFlow yBad) g 0 t ≤
        ineligibleEdgeCost v l τ (edgeFlow yBad) g 1 t
      rw [ineligibleEdgeCost_def, ineligibleEdgeCost_def, hl0 t, hl1 t]
      dsimp only [v, τ]
      norm_num
  · have he0 : e = 0 := by
      fin_cases e
      · rfl
      · simp [yBad] at he
    subst he0
    let zStar : UserFlow 2 := WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦
      if (p.1 = t ∧ p.2 = 0) ∨ (p.1 ≠ t ∧ p.2 = 1) then 1 else 0
    have hz_mem : zStar ∈ eligibleGroupSet τ B := by
      rw [mem_eligibleGroupSet_iff]
      refine ⟨⟨fun ⟨s, f⟩ ↦ ?_, fun s ↦ ?_⟩, ?_⟩
      · fin_cases s <;> fin_cases f <;> fin_cases t <;> simp [zStar]
      · fin_cases s <;> fin_cases t <;> simp [zStar]
      · rw [Fin.sum_univ_two]; fin_cases t <;> (dsimp only [zStar, τ, B]; simp)
    have hzStar : IsOptimalEligible v l τ B (edgeFlow yBad) g zStar := by
      rw [isOptimalEligible_iff_threshold (fun _ ↦ zero_le_one) zero_le_one]
      refine ⟨hz_mem, 2, zero_le_two, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · rw [Fin.sum_univ_two]; fin_cases t <;> simp [zStar]
      · rw [hl0 s, hl1 s]; dsimp only [v, τ]; norm_num
      · rw [hl0 s, hl1 s]; dsimp only [v, τ]; norm_num
    refine ⟨zStar, hzStar, ?_⟩
    simp [zStar]
  · rw [mem_feasibleFlows_iff] at hfeas
    have hbud := hfeas.2.2 0
    rw [Fin.sum_univ_two] at hbud
    simp [yBad] at hbud
    norm_num at hbud

/-- Verification that the two-period BPR instance used in `literalCBCPEquilibrium_counterexample`
satisfies positive time-invariant VoTs, differentiable strictly increasing and strictly convex
nonnegative latencies on `Set.Ici 0`, positive tolls, and a positive credit budget. -/
theorem literalCBCPEquilibrium_instance_regular :
    let v : Fin 2 → Unit ⊕ Empty → ℝ := fun _ _ ↦ 1
    let l : Fin 2 → ℝ → ℝ :=
      fun e x ↦ if e = 0 then bprLatency 1 1 2 2 x else bprLatency 3 1 2 2 x
    let τ : Fin 2 → ℝ := fun _ ↦ 1
    let B : ℝ := 1
    (∀ t g, 0 < v t g) ∧ (∀ t₁ t₂ g, v t₁ g = v t₂ g) ∧
      (∀ e, Differentiable ℝ (l e) ∧ StrictMonoOn (l e) (Set.Ici 0) ∧
        StrictConvexOn ℝ (Set.Ici 0) (l e) ∧ ∀ x ∈ Set.Ici 0, 0 ≤ l e x) ∧
      (∀ t, 0 < τ t) ∧ 0 < B := by
  intro v l τ B
  refine ⟨fun _ _ ↦ zero_lt_one, fun _ _ _ ↦ rfl, fun e ↦ ?_,
    fun _ ↦ zero_lt_one, zero_lt_one⟩
  fin_cases e
  · rw [show l ⟨0, by decide⟩ = bprLatency 1 1 2 2 from funext fun x ↦ by simp [l]]
    exact ⟨differentiable_bprLatency 1 1 2 2,
      strictMonoOn_bprLatency zero_lt_one zero_lt_one zero_lt_two (by decide),
      strictConvexOn_bprLatency zero_lt_one zero_lt_one zero_lt_two (by decide),
      fun _ hx ↦ bprLatency_nonneg zero_le_one zero_le_one zero_le_two 2 hx⟩
  · rw [show l ⟨1, by decide⟩ = bprLatency 3 1 2 2 from funext fun x ↦ by simp [l]]
    exact ⟨differentiable_bprLatency 3 1 2 2,
      strictMonoOn_bprLatency (by norm_num) zero_lt_one zero_lt_two (by decide),
      strictConvexOn_bprLatency (by norm_num) zero_lt_one zero_lt_two (by decide),
      fun _ hx ↦ bprLatency_nonneg (by norm_num) zero_le_one zero_le_two 2 hx⟩

/-- Counterexample showing that `IsLiteralCBCPEquilibrium` differs strictly from
`IsCBCPEquilibrium`, fails equivalence with the variational inequality
`GameTheory.IsVariationalInequalitySol`, and violates aggregate edge-flow uniqueness.

On a two-period BPR instance with a single eligible group (`Unit`), unit VoTs, `τ ≡ 1`, and
`B = 1`, the feasible GP-only flow `y` satisfies `IsLiteralCBCPEquilibrium` (witnessed by the two
optimal bang-per-buck allocations `z₀*` and `z₁*` with KKT multiplier `μ = 11 / 4`), yet is
strictly suboptimal (`eligibleCost` `30 / 4` vs `19 / 4`), fails `IsCBCPEquilibrium` and
`GameTheory.IsVariationalInequalitySol`, and differs in edge flow from the genuine symmetric CBCP
equilibrium `yEq` (`edgeFlow yEq (0, 0) = 1 / 2 ≠ 0 = edgeFlow y (0, 0)`). -/
theorem literalCBCPEquilibrium_counterexample :
    let v : Fin 2 → Unit ⊕ Empty → ℝ := fun _ _ ↦ 1
    let l : Fin 2 → ℝ → ℝ :=
      fun e x ↦ if e = 0 then bprLatency 1 1 2 2 x else bprLatency 3 1 2 2 x
    let τ : Fin 2 → ℝ := fun _ ↦ 1
    let B : ℝ := 1
    let y : Flow Unit Empty 2 := WithLp.toLp 2 (fun p ↦ if p.2.2 = 1 then 1 else 0)
    let yEq : Flow Unit Empty 2 := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    y ∈ feasibleFlows Unit Empty τ B ∧
      IsLiteralCBCPEquilibrium v l τ B y ∧
      ¬ IsCBCPEquilibrium v l τ B y ∧
      ¬ GameTheory.IsVariationalInequalitySol (feasibleFlows Unit Empty τ B)
          (cbcpVIOperator v l τ) y ∧
      IsCBCPEquilibrium v l τ B yEq ∧
      IsLiteralCBCPEquilibrium v l τ B yEq ∧
      edgeFlow yEq ≠ edgeFlow y := by
  intro v l τ B y yEq
  have hy_feas : y ∈ feasibleFlows Unit Empty τ B := by
    rw [mem_feasibleFlows_iff]
    refine ⟨fun ⟨g, t, e⟩ ↦ ?_, fun g t ↦ ?_, fun ⟨⟩ ↦ by simp [τ, B, y]⟩
    · rcases g with ⟨⟩ | g
      · fin_cases e <;> simp [y]
      · exact Empty.elim g
    · rcases g with ⟨⟩ | g
      · simp [y]
      · exact Empty.elim g
  have hx_y0 : ∀ t : Fin 2, edgeFlow y (0, t) = 0 := fun t ↦ by
    rw [edgeFlow_apply]; simp [y]
  have hx_y1 : ∀ t : Fin 2, edgeFlow y (1, t) = 1 := fun t ↦ by
    rw [edgeFlow_apply]; simp [y]
  have hl0_y : ∀ t : Fin 2, l 0 (edgeFlow y (0, t)) = 1 := fun t ↦ by
    rw [hx_y0 t]; simp only [l, ↓reduceIte, bprLatency_def]; norm_num
  have hl1_y : ∀ t : Fin 2, l 1 (edgeFlow y (1, t)) = 15 / 4 := fun t ↦ by
    rw [hx_y1 t]; simp only [l, one_ne_zero, ↓reduceIte, bprLatency_def]; norm_num
  let z₀ : UserFlow 2 := WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦
    if (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 1 ∧ p.2 = 1) then 1 else 0
  let z₁ : UserFlow 2 := WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦
    if (p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 1) then 1 else 0
  have hz₀_mem : z₀ ∈ eligibleGroupSet τ B := by
    rw [mem_eligibleGroupSet_iff]
    refine ⟨⟨fun ⟨t, e⟩ ↦ ?_, fun t ↦ ?_⟩, ?_⟩
    · fin_cases t <;> fin_cases e <;> simp [z₀]
    · fin_cases t <;> simp [z₀]
    · simp [z₀]; dsimp only [τ, B]; norm_num
  have hz₀_opt : IsOptimalEligible v l τ B (edgeFlow y) () z₀ := by
    rw [isOptimalEligible_iff_threshold (fun _ ↦ zero_le_one) zero_le_one]
    refine ⟨hz₀_mem, 11 / 4, by norm_num, by simp [z₀], fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · simp only [v, hl0_y t, hl1_y t, mul_one, one_mul]; norm_num
    · simp only [v, hl0_y t, hl1_y t, mul_one, one_mul]; norm_num
  have hz₁_mem : z₁ ∈ eligibleGroupSet τ B := by
    rw [mem_eligibleGroupSet_iff]
    refine ⟨⟨fun ⟨t, e⟩ ↦ ?_, fun t ↦ ?_⟩, ?_⟩
    · fin_cases t <;> fin_cases e <;> simp [z₁]
    · fin_cases t <;> simp [z₁]
    · simp [z₁]; dsimp only [τ, B]; norm_num
  have hz₁_opt : IsOptimalEligible v l τ B (edgeFlow y) () z₁ := by
    rw [isOptimalEligible_iff_threshold (fun _ ↦ zero_le_one) zero_le_one]
    refine ⟨hz₁_mem, 11 / 4, by norm_num, by simp [z₁], fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · simp only [v, hl0_y t, hl1_y t, mul_one, one_mul]; norm_num
    · simp only [v, hl0_y t, hl1_y t, mul_one, one_mul]; norm_num
  have hy_lit : IsLiteralCBCPEquilibrium v l τ B y := by
    rw [isLiteralCBCPEquilibrium_def]
    refine ⟨hy_feas, fun g ↦ Empty.elim g, fun ⟨⟩ t e he ↦ ?_⟩
    fin_cases t <;> fin_cases e
    · simp [y] at he
    · exact ⟨z₁, hz₁_opt, by simp [z₁]⟩
    · simp [y] at he
    · exact ⟨z₀, hz₀_opt, by simp [z₀]⟩
  have hy_not_eq : ¬ IsCBCPEquilibrium v l τ B y := by
    intro h
    rw [isCBCPEquilibrium_def] at h
    have hmin := isMinOn_iff.mp (isOptimalEligible_iff.mp (h.2.2 ())).2 z₀ hz₀_mem
    have hcost_y : eligibleCost v l (edgeFlow y) () (GameTheory.blockSlice y (.inl ())) =
        30 / 4 := by
      rw [eligibleCost_def]
      simp only [Fin.sum_univ_two, GameTheory.blockSlice_apply, hl0_y, hl1_y, v]
      simp only [y]
      norm_num
    have hcost_z₀ : eligibleCost v l (edgeFlow y) () z₀ = 19 / 4 := by
      rw [eligibleCost_def]
      simp only [Fin.sum_univ_two, hl0_y, hl1_y, v]
      simp only [z₀]
      norm_num
    change eligibleCost v l (edgeFlow y) () (GameTheory.blockSlice y (.inl ())) ≤
      eligibleCost v l (edgeFlow y) () z₀ at hmin
    linarith
  have hy_not_vi : ¬ GameTheory.IsVariationalInequalitySol (feasibleFlows Unit Empty τ B)
      (cbcpVIOperator v l τ) y :=
    mt isCBCPEquilibrium_iff_isVariationalInequalitySol.mpr hy_not_eq
  have hyEq_feas : yEq ∈ feasibleFlows Unit Empty τ B := by
    rw [mem_feasibleFlows_iff]
    refine ⟨fun ⟨g, t, e⟩ ↦ ?_, fun g t ↦ ?_, fun ⟨⟩ ↦ ?_⟩
    · rcases g with ⟨⟩ | g
      · simp [yEq]
      · exact Empty.elim g
    · rcases g with ⟨⟩ | g
      · simp [yEq]; norm_num
      · exact Empty.elim g
    · simp [yEq]; dsimp only [τ, B]; norm_num
  have hyEq_eq : IsCBCPEquilibrium v l τ B yEq := by
    rw [isCBCPEquilibrium_def]
    refine ⟨hyEq_feas, fun g ↦ Empty.elim g, fun ⟨⟩ ↦ ?_⟩
    rw [isOptimalEligible_iff_threshold (fun _ ↦ zero_le_one) zero_le_one]
    have hmem : GameTheory.blockSlice yEq (.inl ()) ∈ eligibleGroupSet τ B := by
      rw [feasibleFlows_def, GameTheory.mem_blockProductSet_iff] at hyEq_feas
      simpa only [groupFeasibleSet_inl] using hyEq_feas (.inl ())
    have hx_eq : ∀ e t : Fin 2, edgeFlow yEq (e, t) = 1 / 2 := fun e t ↦ by
      rw [edgeFlow_apply]; simp [yEq]
    have hl0_eq : ∀ t : Fin 2, l 0 (edgeFlow yEq (0, t)) = 17 / 16 := fun t ↦ by
      rw [hx_eq 0 t]; simp only [l, ↓reduceIte, bprLatency_def]; norm_num
    have hl1_eq : ∀ t : Fin 2, l 1 (edgeFlow yEq (1, t)) = 51 / 16 := fun t ↦ by
      rw [hx_eq 1 t]; simp only [l, one_ne_zero, ↓reduceIte, bprLatency_def]; norm_num
    refine ⟨hmem, 17 / 8, by norm_num, ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · simp only [Fin.sum_univ_two, GameTheory.blockSlice_apply, yEq]
      norm_num
    · simp only [v, hl0_eq t, hl1_eq t, mul_one, one_mul]; norm_num
    · simp only [v, hl0_eq t, hl1_eq t, mul_one, one_mul]; norm_num
  have hne : edgeFlow yEq ≠ edgeFlow y := by
    intro h
    have h00 := congrArg (fun x : EdgeFlow 2 ↦ x (0, 0)) h
    have hleft : edgeFlow yEq (0, 0) = 1 / 2 := by rw [edgeFlow_apply]; simp [yEq]
    have hright : edgeFlow y (0, 0) = 0 := hx_y0 0
    linarith
  exact ⟨hy_feas, hy_lit, hy_not_eq, hy_not_vi, hyEq_eq, hyEq_eq.isLiteral, hne⟩

/-- Aggregate edge flows are not unique under `IsLiteralCBCPEquilibrium`, even on the regular
two-period BPR instance of `literalCBCPEquilibrium_instance_regular`. -/
theorem literalCBCPEquilibrium_not_unique_edgeFlow :
    let v : Fin 2 → Unit ⊕ Empty → ℝ := fun _ _ ↦ 1
    let l : Fin 2 → ℝ → ℝ :=
      fun e x ↦ if e = 0 then bprLatency 1 1 2 2 x else bprLatency 3 1 2 2 x
    let τ : Fin 2 → ℝ := fun _ ↦ 1
    let B : ℝ := 1
    ∃ y yEq : Flow Unit Empty 2,
      IsLiteralCBCPEquilibrium v l τ B y ∧
        IsLiteralCBCPEquilibrium v l τ B yEq ∧
        edgeFlow yEq ≠ edgeFlow y := by
  obtain ⟨_, hy_lit, _, _, _, hyEq_lit, hne⟩ := literalCBCPEquilibrium_counterexample
  exact ⟨_, _, hy_lit, hyEq_lit, hne⟩

end LiteralSupportErrata

/-! ### Weak Latency Monotonicity Counterexamples -/

section WeakMonotonicityErrata

private lemma constLatency_isCBCPEquilibrium_of_mem {τ : Fin 1 → ℝ} (hτ : ∀ t, 0 ≤ τ t)
    {B : ℝ} (hB : 0 ≤ B) {y : Flow Unit Empty 1}
    (hy : y ∈ feasibleFlows Unit Empty τ B) :
    IsCBCPEquilibrium (GE := Unit) (GI := Empty) (fun _ _ ↦ 1) (fun _ _ ↦ 1) τ B y := by
  rw [isCBCPEquilibrium_def]
  refine ⟨hy, fun g ↦ Empty.elim g, fun ⟨⟩ ↦ ?_⟩
  rw [isOptimalEligible_iff_threshold hτ hB]
  have hmem : GameTheory.blockSlice y (.inl ()) ∈ eligibleGroupSet τ B := by
    rw [feasibleFlows_def, GameTheory.mem_blockProductSet_iff] at hy
    simpa only [groupFeasibleSet_inl] using hy (.inl ())
  refine ⟨hmem, 0, le_rfl, by ring, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Counterexample showing that differentiability, convexity, weak monotonicity, and
nonnegativity of each latency `l e` on `Set.Ici 0` are not sufficient for aggregate edge-flow
uniqueness, single-period toll monotonicity, or budget monotonicity, whose proofs rely on strict
monotonicity (`StrictMonoOn (l e) (Set.Ici 0)`). -/
theorem weakMonotonicity_refutes_edgeUniqueness_and_monotonicity :
    let v : Fin 1 → Unit ⊕ Empty → ℝ := fun _ _ ↦ 1
    let l : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
    (∀ e, Differentiable ℝ (l e) ∧ ConvexOn ℝ (Set.Ici 0) (l e) ∧
      MonotoneOn (l e) (Set.Ici 0) ∧ ∀ x ∈ Set.Ici 0, 0 ≤ l e x) ∧
    (let τ : Fin 1 → ℝ := fun _ ↦ 1
      let B : ℝ := 1
      ∃ y₀ y₁ : Flow Unit Empty 1,
        IsCBCPEquilibrium v l τ B y₀ ∧ IsCBCPEquilibrium v l τ B y₁ ∧
          edgeFlow y₀ ≠ edgeFlow y₁) ∧
    (let τ : Fin 1 → ℝ := fun _ ↦ 1
      let τ' : Fin 1 → ℝ := fun _ ↦ 2
      let B : ℝ := 1
      τ 0 < τ' 0 ∧ ∃ y y' : Flow Unit Empty 1,
        IsCBCPEquilibrium v l τ B y ∧ IsCBCPEquilibrium v l τ' B y' ∧
          edgeFlow y (0, 0) < edgeFlow y' (0, 0)) ∧
    (let τ : Fin 1 → ℝ := fun _ ↦ 1
      let B : ℝ := 1
      let B' : ℝ := 2
      B < B' ∧ ∃ y y' : Flow Unit Empty 1,
        IsCBCPEquilibrium v l τ B y ∧ IsCBCPEquilibrium v l τ B' y' ∧
          edgeFlow y' (0, 0) < edgeFlow y (0, 0)) := by
  intro v l
  let yGP : Flow Unit Empty 1 := WithLp.toLp 2 (fun p ↦ if p.2.2 = 1 then 1 else 0)
  let yExp : Flow Unit Empty 1 := WithLp.toLp 2 (fun p ↦ if p.2.2 = 0 then 1 else 0)
  let yHalf : Flow Unit Empty 1 := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  have hyGP_mem : ∀ {τ : Fin 1 → ℝ} {B : ℝ}, 0 ≤ B →
      yGP ∈ feasibleFlows Unit Empty τ B := by
    intro τ B hB
    rw [mem_feasibleFlows_iff]
    refine ⟨fun ⟨g, t, e⟩ ↦ ?_, fun g t ↦ ?_, fun ⟨⟩ ↦ by simp [yGP, hB]⟩
    · rcases g with ⟨⟩ | g
      · fin_cases e <;> simp [yGP]
      · exact Empty.elim g
    · rcases g with ⟨⟩ | g
      · simp [yGP]
      · exact Empty.elim g
  have hyExp_mem : yExp ∈ feasibleFlows Unit Empty (fun _ ↦ (1 : ℝ)) 1 := by
    rw [mem_feasibleFlows_iff]
    refine ⟨fun ⟨g, t, e⟩ ↦ ?_, fun g t ↦ ?_, fun ⟨⟩ ↦ by simp [yExp]⟩
    · rcases g with ⟨⟩ | g
      · fin_cases e <;> simp [yExp]
      · exact Empty.elim g
    · rcases g with ⟨⟩ | g
      · simp [yExp]
      · exact Empty.elim g
  have hyHalf_mem : yHalf ∈ feasibleFlows Unit Empty (fun _ ↦ (2 : ℝ)) 1 := by
    rw [mem_feasibleFlows_iff]
    refine ⟨fun ⟨g, t, e⟩ ↦ ?_, fun g t ↦ ?_, fun ⟨⟩ ↦ ?_⟩
    · rcases g with ⟨⟩ | g
      · simp [yHalf]
      · exact Empty.elim g
    · rcases g with ⟨⟩ | g
      · simp [yHalf]; norm_num
      · exact Empty.elim g
    · simp [yHalf]
  have hxGP : edgeFlow yGP (0, 0) = 0 := by rw [edgeFlow_apply]; simp [yGP]
  have hxExp : edgeFlow yExp (0, 0) = 1 := by rw [edgeFlow_apply]; simp [yExp]
  have hxHalf : edgeFlow yHalf (0, 0) = 1 / 2 := by rw [edgeFlow_apply]; simp [yHalf]
  refine ⟨fun _ ↦ ⟨differentiable_const 1, convexOn_const 1 (convex_Ici 0),
      fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ zero_le_one⟩, ?_, ?_, ?_⟩
  · refine ⟨yGP, yExp,
      constLatency_isCBCPEquilibrium_of_mem (fun _ ↦ zero_le_one) zero_le_one
        (hyGP_mem zero_le_one),
      constLatency_isCBCPEquilibrium_of_mem (fun _ ↦ zero_le_one) zero_le_one hyExp_mem, ?_⟩
    intro h
    have h00 := congrArg (fun x : EdgeFlow 1 ↦ x (0, 0)) h
    linarith
  · refine ⟨by norm_num, yGP, yHalf,
      constLatency_isCBCPEquilibrium_of_mem (fun _ ↦ zero_le_one) zero_le_one
        (hyGP_mem zero_le_one),
      constLatency_isCBCPEquilibrium_of_mem (fun _ ↦ by norm_num) zero_le_one hyHalf_mem, ?_⟩
    linarith
  · refine ⟨by norm_num, yExp, yGP,
      constLatency_isCBCPEquilibrium_of_mem (fun _ ↦ zero_le_one) zero_le_one hyExp_mem,
      constLatency_isCBCPEquilibrium_of_mem (fun _ ↦ zero_le_one) (by norm_num)
        (hyGP_mem (by norm_num)), ?_⟩
    linarith

end WeakMonotonicityErrata

/-! ### Zero Value-of-Time Counterexample -/

section ZeroVoTErrata

private lemma zeroVoT_isCBCPEquilibrium_of_mem {l : Fin 2 → ℝ → ℝ} {τ : Fin 1 → ℝ}
    (hτ : ∀ t, 0 ≤ τ t) {B : ℝ} (hB : 0 ≤ B) {y : Flow Unit Empty 1}
    (hy : y ∈ feasibleFlows Unit Empty τ B) :
    IsCBCPEquilibrium (GE := Unit) (GI := Empty) (fun _ _ ↦ 0) l τ B y := by
  rw [isCBCPEquilibrium_def]
  refine ⟨hy, fun g ↦ Empty.elim g, fun ⟨⟩ ↦ ?_⟩
  rw [isOptimalEligible_iff_threshold hτ hB]
  have hmem : GameTheory.blockSlice y (.inl ()) ∈ eligibleGroupSet τ B := by
    rw [feasibleFlows_def, GameTheory.mem_blockProductSet_iff] at hy
    simpa only [groupFeasibleSet_inl] using hy (.inl ())
  refine ⟨hmem, 0, le_rfl, by ring, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Counterexample showing that if zero value of time (`v t g = 0`) is permitted, then even on
strictly increasing, strictly convex, differentiable, nonnegative BPR latencies
(`bprLatency 1 1 2 2`) with positive tolls and budget, two CBCP equilibria can have distinct
aggregate edge flows. -/
theorem zeroVoT_refutes_edgeUniqueness :
    let v : Fin 1 → Unit ⊕ Empty → ℝ := fun _ _ ↦ 0
    let l : Fin 2 → ℝ → ℝ := fun _ x ↦ bprLatency 1 1 2 2 x
    let τ : Fin 1 → ℝ := fun _ ↦ 1
    let B : ℝ := 1
    (∀ t g, 0 ≤ v t g) ∧ (∀ t₁ t₂ g, v t₁ g = v t₂ g) ∧
      (∀ e, Differentiable ℝ (l e) ∧ StrictMonoOn (l e) (Set.Ici 0) ∧
        StrictConvexOn ℝ (Set.Ici 0) (l e) ∧ ∀ x ∈ Set.Ici 0, 0 ≤ l e x) ∧
      (∀ t, 0 < τ t) ∧ 0 < B ∧
      ∃ y₀ y₁ : Flow Unit Empty 1,
        IsCBCPEquilibrium v l τ B y₀ ∧ IsCBCPEquilibrium v l τ B y₁ ∧
          edgeFlow y₀ ≠ edgeFlow y₁ := by
  intro v l τ B
  let yGP : Flow Unit Empty 1 := WithLp.toLp 2 (fun p ↦ if p.2.2 = 1 then 1 else 0)
  let yExp : Flow Unit Empty 1 := WithLp.toLp 2 (fun p ↦ if p.2.2 = 0 then 1 else 0)
  have hyGP_mem : yGP ∈ feasibleFlows Unit Empty τ B := by
    rw [mem_feasibleFlows_iff]
    refine ⟨fun ⟨g, t, e⟩ ↦ ?_, fun g t ↦ ?_, fun ⟨⟩ ↦ by simp [yGP, B]⟩
    · rcases g with ⟨⟩ | g
      · fin_cases e <;> simp [yGP]
      · exact Empty.elim g
    · rcases g with ⟨⟩ | g
      · simp [yGP]
      · exact Empty.elim g
  have hyExp_mem : yExp ∈ feasibleFlows Unit Empty τ B := by
    rw [mem_feasibleFlows_iff]
    refine ⟨fun ⟨g, t, e⟩ ↦ ?_, fun g t ↦ ?_, fun ⟨⟩ ↦ by simp [yExp, τ, B]⟩
    · rcases g with ⟨⟩ | g
      · fin_cases e <;> simp [yExp]
      · exact Empty.elim g
    · rcases g with ⟨⟩ | g
      · simp [yExp]
      · exact Empty.elim g
  have hxGP : edgeFlow yGP (0, 0) = 0 := by rw [edgeFlow_apply]; simp [yGP]
  have hxExp : edgeFlow yExp (0, 0) = 1 := by rw [edgeFlow_apply]; simp [yExp]
  refine ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl, fun _ ↦ ?_, fun _ ↦ zero_lt_one, zero_lt_one,
    yGP, yExp,
    zeroVoT_isCBCPEquilibrium_of_mem (fun _ ↦ zero_le_one) zero_le_one hyGP_mem,
    zeroVoT_isCBCPEquilibrium_of_mem (fun _ ↦ zero_le_one) zero_le_one hyExp_mem, ?_⟩
  · exact ⟨differentiable_bprLatency 1 1 2 2,
      strictMonoOn_bprLatency zero_lt_one zero_lt_one zero_lt_two (by decide),
      strictConvexOn_bprLatency zero_lt_one zero_lt_one zero_lt_two (by decide),
      fun _ hx ↦ bprLatency_nonneg zero_le_one zero_le_one zero_le_two 2 hx⟩
  · intro h
    have h00 := congrArg (fun x : EdgeFlow 1 ↦ x (0, 0)) h
    linarith

end ZeroVoTErrata

end Papers.arxiv_2210_15907
