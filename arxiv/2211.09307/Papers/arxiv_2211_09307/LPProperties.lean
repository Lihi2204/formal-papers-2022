module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Gokce Dogan, Martina Cardone,
   Christina Fragouli, "Proactive Resilient Transmission and Scheduling Mechanisms for mmWave
   Networks", arXiv:2211.09307 (v1), https://arxiv.org/abs/2211.09307. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2211_09307.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# LP Polytope Compactness, Optimal Packet Rates, and Rate Moments

Topological and probabilistic foundations for `arXiv:2211.09307v1` (Sections II.A and III):
compactness of the feasible schedule polytope of LP P1, continuity and attainment of the optimal
approximate capacity, worst-case packet rate, and average packet rate, canonical optimal values
with zero-loss / zero-failure equivalence, and the first and second moments of the delivered packet
rate under independent permanent link blockages.

## Main declarations

- `Papers.arxiv_2211_09307.isCompact_feasibleSchedule`: compactness of the feasible schedule
  polytope of LP P1.
- `Papers.arxiv_2211_09307.exists_isOptimalApproxCap`,
  `Papers.arxiv_2211_09307.exists_isOptimalAvgRate`,
  `Papers.arxiv_2211_09307.exists_isOptimalWorstCaseRate`: existence of optimal schedules for
  objectives (1), (5), and (4).
- `Papers.arxiv_2211_09307.optimalApproxCap`,
  `Papers.arxiv_2211_09307.optimalAvgRate`,
  `Papers.arxiv_2211_09307.optimalWorstCaseRate`: optimal packet rates (Definition 1).
- `Papers.arxiv_2211_09307.expectedDeliveredRate`,
  `Papers.arxiv_2211_09307.varianceDeliveredRate`: mean and variance of delivered rate under
  independent permanent link blockages.
- `Papers.arxiv_2211_09307.expectedDeliveredRate_eq_avgRateObj`,
  `Papers.arxiv_2211_09307.secondMomentDeliveredRate_eq_double_sum`: closed-form mean (Eq. 5)
  and second moment over link-failure realizations.

## Source correspondence

Compiled source `bare_jrnl_new_sample4.tex` (`arXiv:2211.09307v1`):
- `bare_jrnl_new_sample4.tex:142` (, LP P1): `isCompact_feasibleSchedule`,
  `continuous_approxCapObj`, `exists_isOptimalApproxCap`, `optimalApproxCap`.
- `bare_jrnl_new_sample4.tex:171-176` (Definition 1 and Remark 2): `optimalAvgRate`,
  `optimalWorstCaseRate`, `optimalAvgRate_eq_optimalApproxCap_of_zero_blockProb`,
  `optimalWorstCaseRate_zero_eq_optimalApproxCap`.
- `bare_jrnl_new_sample4.tex:226`: `continuous_unblockedRate`,
  `continuous_worstCaseRateObj`, `exists_isOptimalWorstCaseRate`.
- `bare_jrnl_new_sample4.tex:236,304` (, proof of Lemma 1 boundedness):
  `continuous_avgRateObj`, `exists_isOptimalAvgRate`, `expectedDeliveredRate_eq_avgRateObj`.
- `bare_jrnl_new_sample4.tex:370-375` (Section III variance discussion):
  `failurePatternProb`, `sum_failurePatternProb`, `secondMomentDeliveredRate`,
  `varianceDeliveredRate`, `secondMomentDeliveredRate_eq_double_sum`.

## Formalization notes

None in this module (source notes are logged in `README.md` under `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2211_09307

open scoped BigOperators Papers.arxiv_2211_09307
open TauCeti

universe u

section LPProperties

variable {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u} [∀ u v, Finite (Q u v)]

/-! ### Compactness of LP P1 feasible set and attainment of optima -/

/-- The feasible polytope of LP P1 is compact in `SimplePath Q → ℝ`. -/
theorem isCompact_feasibleSchedule (G : FD121Network Q) :
    IsCompact {x : SimplePath Q → ℝ | IsFeasibleSchedule G x} := by
  let B : Set (SimplePath Q → ℝ) :=
    Set.pi Set.univ fun p ↦ Set.Icc (0 : ℝ) (txCoeff G (sourceNode N) p)⁻¹
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {x : SimplePath Q → ℝ | IsFeasibleSchedule G x} ⊆ B := by
    intro x hx p _
    exact ⟨hx.1 p, coord_le_inv_txCoeff_source hx p⟩
  have hclosed : IsClosed {x : SimplePath Q → ℝ | IsFeasibleSchedule G x} := by
    have h1 : IsClosed {x : SimplePath Q → ℝ | ∀ p, 0 ≤ x p} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)
    have h2 : IsClosed {x : SimplePath Q → ℝ |
        ∀ i : Fin (N + 2), i ≠ destNode N → ∑ p : SimplePath Q, x p * txCoeff G i p ≤ 1} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ ?_
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun _ ↦ ?_
      refine isClosed_le ?_ continuous_const
      exact continuous_finsetSum _ fun p _ ↦ (continuous_apply p).mul continuous_const
    have h3 : IsClosed {x : SimplePath Q → ℝ |
        ∀ i : Fin (N + 2), i ≠ sourceNode N → ∑ p : SimplePath Q, x p * rxCoeff G i p ≤ 1} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ ?_
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun _ ↦ ?_
      refine isClosed_le ?_ continuous_const
      exact continuous_finsetSum _ fun p _ ↦ (continuous_apply p).mul continuous_const
    have heq : {x : SimplePath Q → ℝ | IsFeasibleSchedule G x} =
        {x | ∀ p, 0 ≤ x p} ∩
          ({x | ∀ i : Fin (N + 2), i ≠ destNode N → ∑ p : SimplePath Q, x p * txCoeff G i p ≤ 1} ∩
           {x | ∀ i : Fin (N + 2), i ≠ sourceNode N →
             ∑ p : SimplePath Q, x p * rxCoeff G i p ≤ 1}) :=
      rfl
    rw [heq]
    exact h1.inter (h2.inter h3)
  exact hB.of_isClosed_subset hclosed hsub

/-- Continuity of the LP P1 approximate capacity objective. -/
theorem continuous_approxCapObj (G : FD121Network Q) : Continuous (approxCapObj G) := by
  have heq : approxCapObj G = fun x ↦ ∑ p : SimplePath Q, x p * pathCap G p := by
    ext x
    exact approxCapObj_def G x
  rw [heq]
  exact continuous_finsetSum _ fun p _ ↦ (continuous_apply p).mul continuous_const

/-- Continuity of the average packet rate objective (Eq. 5). -/
theorem continuous_avgRateObj (G : FD121Network Q) : Continuous (avgRateObj G) := by
  have heq : avgRateObj G =
      fun x ↦ ∑ p : SimplePath Q, x p * pathCap G p * pathSuccessProb G p := by
    ext x
    exact avgRateObj_def G x
  rw [heq]
  exact continuous_finsetSum _ fun p _ ↦
    ((continuous_apply p).mul continuous_const).mul continuous_const

/-- Continuity of the surviving rate under a fixed failure pattern `a`. -/
theorem continuous_unblockedRate (G : FD121Network Q) (a : Finset (Edge Q)) :
    Continuous (unblockedRate G a) := by
  have heq : unblockedRate G a = fun x ↦ ∑ p : SimplePath Q,
      @ite ℝ (∀ e ∈ p.walk.arrows, e ∉ a) (Classical.propDecidable _) (x p * pathCap G p) 0 := by
    ext x
    exact unblockedRate_def G a x
  rw [heq]
  refine continuous_finsetSum _ fun p _ ↦ ?_
  by_cases h : ∀ e ∈ p.walk.arrows, e ∉ a
  · have hcon : (fun x : SimplePath Q → ℝ ↦
        @ite ℝ (∀ e ∈ p.walk.arrows, e ∉ a) (Classical.propDecidable _) (x p * pathCap G p) 0) =
        fun x ↦ x p * pathCap G p := by
      ext x
      exact ite_eq_left h
    rw [hcon]
    exact (continuous_apply p).mul continuous_const
  · have hcon : (fun x : SimplePath Q → ℝ ↦
        @ite ℝ (∀ e ∈ p.walk.arrows, e ∉ a) (Classical.propDecidable _) (x p * pathCap G p) 0) =
        fun _ ↦ (0 : ℝ) := by
      ext x
      exact ite_eq_right h
    rw [hcon]
    exact continuous_const

private theorem continuous_inf_unblockedRate (G : FD121Network Q)
    (S : Finset (Finset (Edge Q))) (hS : S.Nonempty) :
    Continuous (fun x ↦ S.inf' hS fun a ↦ unblockedRate G a x) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using continuous_unblockedRate G a
  | cons a s has hs ih =>
    have hmin : (fun x ↦ (Finset.cons a s has).inf' (Finset.cons_nonempty has)
        (fun b ↦ unblockedRate G b x)) =
        fun x ↦ min (unblockedRate G a x) (s.inf' hs fun b ↦ unblockedRate G b x) := by
      ext x
      exact Finset.inf'_cons hs (fun b ↦ unblockedRate G b x)
    rw [hmin]
    exact (continuous_unblockedRate G a).min ih

/-- Continuity of the worst-case packet rate objective (Eq. 4). -/
theorem continuous_worstCaseRateObj (G : FD121Network Q) (k : ℕ) :
    Continuous (worstCaseRateObj G k) := by
  by_cases h : (failurePatterns Q k).Nonempty
  · have heq : worstCaseRateObj G k =
        fun x ↦ (failurePatterns Q k).inf' h fun a ↦ unblockedRate G a x := by
      ext x
      rw [worstCaseRateObj_def, dite_eq_left h]
    rw [heq]
    exact continuous_inf_unblockedRate G (failurePatterns Q k) h
  · have heq : worstCaseRateObj G k = fun _ ↦ (0 : ℝ) := by
      ext x
      rw [worstCaseRateObj_def, dite_eq_right h]
    rw [heq]
    exact continuous_const

/-- Existence of a schedule attaining the optimal approximate capacity (Eq. 1). -/
theorem exists_isOptimalApproxCap (G : FD121Network Q) :
    ∃ x : SimplePath Q → ℝ, IsOptimalApproxCap G x := by
  have hne : {x : SimplePath Q → ℝ | IsFeasibleSchedule G x}.Nonempty :=
    ⟨0, isFeasibleSchedule_zero G⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_feasibleSchedule G).exists_isMaxOn hne
    (continuous_approxCapObj G).continuousOn
  exact ⟨x, hx, fun y hy ↦ hmax hy⟩

/-- Existence of a schedule attaining the optimal average packet rate (Eq. 5). -/
theorem exists_isOptimalAvgRate (G : FD121Network Q) :
    ∃ x : SimplePath Q → ℝ, IsOptimalAvgRate G x := by
  have hne : {x : SimplePath Q → ℝ | IsFeasibleSchedule G x}.Nonempty :=
    ⟨0, isFeasibleSchedule_zero G⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_feasibleSchedule G).exists_isMaxOn hne
    (continuous_avgRateObj G).continuousOn
  exact ⟨x, hx, fun y hy ↦ hmax hy⟩

/-- Existence of a schedule attaining the optimal worst-case packet rate (Eq. 4). -/
theorem exists_isOptimalWorstCaseRate (G : FD121Network Q) (k : ℕ) :
    ∃ x : SimplePath Q → ℝ, IsOptimalWorstCaseRate G k x := by
  have hne : {x : SimplePath Q → ℝ | IsFeasibleSchedule G x}.Nonempty :=
    ⟨0, isFeasibleSchedule_zero G⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_feasibleSchedule G).exists_isMaxOn hne
    (continuous_worstCaseRateObj G k).continuousOn
  exact ⟨x, hx, fun y hy ↦ hmax hy⟩

/-- Optimal approximate capacity `\widebar{C}` of LP P1 (Eq. 1). -/
noncomputable def optimalApproxCap (G : FD121Network Q) : ℝ :=
  approxCapObj G (exists_isOptimalApproxCap G).choose

/-- Any optimal LP P1 schedule achieves `optimalApproxCap`. -/
theorem approxCapObj_eq_optimalApproxCap {G : FD121Network Q} {x : SimplePath Q → ℝ}
    (hx : IsOptimalApproxCap G x) : approxCapObj G x = optimalApproxCap G := by
  have hchoose := (exists_isOptimalApproxCap G).choose_spec
  exact le_antisymm (hchoose.2 x hx.1) (hx.2 _ hchoose.1)

/-- Optimal average packet rate (Definition 1 and Eq. 5). -/
noncomputable def optimalAvgRate (G : FD121Network Q) : ℝ :=
  avgRateObj G (exists_isOptimalAvgRate G).choose

/-- Any optimal average-rate schedule achieves `optimalAvgRate`. -/
theorem avgRateObj_eq_optimalAvgRate {G : FD121Network Q} {x : SimplePath Q → ℝ}
    (hx : IsOptimalAvgRate G x) : avgRateObj G x = optimalAvgRate G := by
  have hchoose := (exists_isOptimalAvgRate G).choose_spec
  exact le_antisymm (hchoose.2 x hx.1) (hx.2 _ hchoose.1)

/-- Optimal worst-case packet rate under `k` link failures (Definition 1 and Eq. 4). -/
noncomputable def optimalWorstCaseRate (G : FD121Network Q) (k : ℕ) : ℝ :=
  worstCaseRateObj G k (exists_isOptimalWorstCaseRate G k).choose

/-- Any optimal `k`-failure worst-case schedule achieves `optimalWorstCaseRate`. -/
theorem worstCaseRateObj_eq_optimalWorstCaseRate {G : FD121Network Q} {k : ℕ}
    {x : SimplePath Q → ℝ} (hx : IsOptimalWorstCaseRate G k x) :
    worstCaseRateObj G k x = optimalWorstCaseRate G k := by
  have hchoose := (exists_isOptimalWorstCaseRate G k).choose_spec
  exact le_antisymm (hchoose.2 x hx.1) (hx.2 _ hchoose.1)

/-- Remark 2 (average case at optimality): when all blockage probabilities vanish, the optimal
average packet rate equals the approximate capacity `optimalApproxCap G`. -/
theorem optimalAvgRate_eq_optimalApproxCap_of_zero_blockProb (G : FD121Network Q)
    (h0 : ∀ ⦃u v⦄ (e : Q u v), G.blockProb e = 0) :
    optimalAvgRate G = optimalApproxCap G := by
  have havg := (exists_isOptimalAvgRate G).choose_spec
  have hcap := (exists_isOptimalApproxCap G).choose_spec
  apply le_antisymm
  · rw [optimalAvgRate, avgRateObj_eq_approxCapObj_of_zero_blockProb G h0]
    exact hcap.2 _ havg.1
  · rw [optimalApproxCap, ← avgRateObj_eq_approxCapObj_of_zero_blockProb G h0]
    exact havg.2 _ hcap.1

/-- Remark 2 (worst case at optimality): when `k = 0`, the optimal worst-case packet rate equals
the approximate capacity `optimalApproxCap G`. -/
theorem optimalWorstCaseRate_zero_eq_optimalApproxCap (G : FD121Network Q) :
    optimalWorstCaseRate G 0 = optimalApproxCap G := by
  have hwc := (exists_isOptimalWorstCaseRate G 0).choose_spec
  have hcap := (exists_isOptimalApproxCap G).choose_spec
  apply le_antisymm
  · rw [optimalWorstCaseRate, worstCaseRateObj_zero_eq_approxCapObj]
    exact hcap.2 _ hwc.1
  · rw [optimalApproxCap, ← worstCaseRateObj_zero_eq_approxCapObj]
    exact hwc.2 _ hcap.1

/-! ### Independent permanent link blockage probability space and rate moments -/

/-- Probability that the exact set `a` of links is permanently blocked while all remaining links
are unblocked, under independent link blockage probabilities `G.blockProb`. -/
@[expose] noncomputable def failurePatternProb (G : FD121Network Q) (a : Finset (Edge Q)) : ℝ :=
  ∏ e ∈ (@Finset.univ (Edge Q) (Fintype.ofFinite (Edge Q))),
    @ite ℝ (e ∈ a) (Classical.propDecidable _) (G.blockProb e.2.2) (1 - G.blockProb e.2.2)

/-- Definitional formula for `failurePatternProb`. -/
theorem failurePatternProb_def (G : FD121Network Q) (a : Finset (Edge Q)) :
    failurePatternProb G a =
      ∏ e ∈ (@Finset.univ (Edge Q) (Fintype.ofFinite (Edge Q))),
        @ite ℝ (e ∈ a) (Classical.propDecidable _) (G.blockProb e.2.2) (1 - G.blockProb e.2.2) :=
  rfl

/-- Every link failure pattern has nonnegative probability. -/
theorem failurePatternProb_nonneg (G : FD121Network Q) (a : Finset (Edge Q)) :
    0 ≤ failurePatternProb G a := by
  rw [failurePatternProb_def]
  refine Finset.prod_nonneg fun e _ ↦ ?_
  split_ifs
  · exact G.blockProb_nonneg e.2.2
  · linarith [G.blockProb_le_one e.2.2]

private theorem sum_failurePatternProb_indicator (G : FD121Network Q) (P : Edge Q → Prop) :
    (∑ a ∈ (@Finset.univ (Edge Q) (Fintype.ofFinite (Edge Q))).powerset,
      @ite ℝ (∀ e, P e → e ∉ a) (Classical.propDecidable _) (failurePatternProb G a) 0) =
      ∏ e ∈ (@Finset.univ (Edge Q) (Fintype.ofFinite (Edge Q))),
        @ite ℝ (P e) (Classical.propDecidable _) (1 - G.blockProb e.2.2) 1 := by
  classical
  let inst : Fintype (Edge Q) := Fintype.ofFinite (Edge Q)
  let U : Finset (Edge Q) := @Finset.univ (Edge Q) inst
  let u : Edge Q → ℝ := fun e ↦ if P e then 0 else G.blockProb e.2.2
  let v : Edge Q → ℝ := fun e ↦ 1 - G.blockProb e.2.2
  have hprod : (∏ e ∈ U, @ite ℝ (P e) (Classical.propDecidable _) (1 - G.blockProb e.2.2) 1) =
      ∏ e ∈ U, (u e + v e) := by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    by_cases hP : P e <;> simp [u, v, hP]
  rw [hprod, Finset.prod_add]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haU : a ⊆ U := Finset.mem_powerset.1 ha
  by_cases hAll : ∀ e, P e → e ∉ a
  · rw [ite_eq_left hAll]
    have hprod_eq : (∏ e ∈ a, u e) * (∏ e ∈ U \ a, v e) = failurePatternProb G a := by
      have h1 : ∏ e ∈ a, u e = ∏ e ∈ a, G.blockProb e.2.2 := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hnotP : ¬ P e := fun hP ↦ hAll e hP he
        simp [u, hnotP]
      rw [h1, failurePatternProb_def]
      have hsplit : (∏ e ∈ U,
          @ite ℝ (e ∈ a) (Classical.propDecidable _) (G.blockProb e.2.2) (1 - G.blockProb e.2.2)) =
          (∏ e ∈ a,
            @ite ℝ (e ∈ a) (Classical.propDecidable _)
              (G.blockProb e.2.2) (1 - G.blockProb e.2.2)) *
          (∏ e ∈ U \ a,
            @ite ℝ (e ∈ a) (Classical.propDecidable _)
              (G.blockProb e.2.2) (1 - G.blockProb e.2.2)) := by
        have hunion : a ∪ (U \ a) = U := Finset.union_sdiff_of_subset haU
        have hdisj : Disjoint a (U \ a) := disjoint_sdiff_self_right
        conv_lhs => rw [← hunion]
        exact Finset.prod_union hdisj
      rw [hsplit]
      congr 1
      · refine Finset.prod_congr rfl fun e he ↦ (ite_eq_left he).symm
      · refine Finset.prod_congr rfl fun e he ↦ ?_
        dsimp [v]
        exact (ite_eq_right (Finset.mem_sdiff.1 he).2).symm
    exact hprod_eq.symm
  · rw [ite_eq_right hAll]
    push Not at hAll
    rcases hAll with ⟨e0, hPe0, he0a⟩
    have hzero : ∏ e ∈ a, u e = 0 :=
      Finset.prod_eq_zero he0a (by simp [u, hPe0])
    rw [hzero, zero_mul]

/-- The failure-pattern probabilities sum to `1`. -/
theorem sum_failurePatternProb (G : FD121Network Q) :
    ∑ a ∈ (@Finset.univ (Edge Q) (Fintype.ofFinite (Edge Q))).powerset,
      failurePatternProb G a = 1 := by
  have h := sum_failurePatternProb_indicator G (fun _ ↦ False)
  simpa using h

/-- Expected delivered packet rate `E[R]` under independent permanent link blockages. -/
@[expose] noncomputable def expectedDeliveredRate (G : FD121Network Q)
    (x : SimplePath Q → ℝ) : ℝ :=
  ∑ a ∈ (@Finset.univ (Edge Q) (Fintype.ofFinite (Edge Q))).powerset,
    failurePatternProb G a * unblockedRate G a x

/-- Definitional formula for `expectedDeliveredRate`. -/
theorem expectedDeliveredRate_def (G : FD121Network Q) (x : SimplePath Q → ℝ) :
    expectedDeliveredRate G x =
      ∑ a ∈ (@Finset.univ (Edge Q) (Fintype.ofFinite (Edge Q))).powerset,
        failurePatternProb G a * unblockedRate G a x := rfl

/-- Second moment `E[R^2]` of the delivered packet rate under independent link blockages. -/
@[expose] noncomputable def secondMomentDeliveredRate (G : FD121Network Q)
    (x : SimplePath Q → ℝ) : ℝ :=
  ∑ a ∈ (@Finset.univ (Edge Q) (Fintype.ofFinite (Edge Q))).powerset,
    failurePatternProb G a * (unblockedRate G a x) ^ 2

/-- Definitional formula for `secondMomentDeliveredRate`. -/
theorem secondMomentDeliveredRate_def (G : FD121Network Q) (x : SimplePath Q → ℝ) :
    secondMomentDeliveredRate G x =
      ∑ a ∈ (@Finset.univ (Edge Q) (Fintype.ofFinite (Edge Q))).powerset,
        failurePatternProb G a * (unblockedRate G a x) ^ 2 := rfl

/-- Variance `V(R) = E[R^2] - E[R]^2` of the delivered packet rate. -/
@[expose] noncomputable def varianceDeliveredRate (G : FD121Network Q)
    (x : SimplePath Q → ℝ) : ℝ :=
  secondMomentDeliveredRate G x - (expectedDeliveredRate G x) ^ 2

/-- Definitional formula for `varianceDeliveredRate`. -/
theorem varianceDeliveredRate_def (G : FD121Network Q) (x : SimplePath Q → ℝ) :
    varianceDeliveredRate G x =
      secondMomentDeliveredRate G x - (expectedDeliveredRate G x) ^ 2 := rfl

/-- Under independent permanent link blockages, the expected delivered packet rate equals the
average packet rate objective in Eq. (5). -/
theorem expectedDeliveredRate_eq_avgRateObj (G : FD121Network Q) (x : SimplePath Q → ℝ) :
    expectedDeliveredRate G x = avgRateObj G x := by
  rw [expectedDeliveredRate_def, avgRateObj_def]
  simp_rw [unblockedRate_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hrewrite :
      (∑ a ∈ (@Finset.univ (Edge Q) (Fintype.ofFinite (Edge Q))).powerset,
        failurePatternProb G a *
          @ite ℝ (∀ e ∈ p.walk.arrows, e ∉ a) (Classical.propDecidable _)
            (x p * pathCap G p) 0) =
      (x p * pathCap G p) *
        ∑ a ∈ (@Finset.univ (Edge Q) (Fintype.ofFinite (Edge Q))).powerset,
          @ite ℝ (∀ e, e ∈ p.walk.arrows → e ∉ a) (Classical.propDecidable _)
            (failurePatternProb G a) 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hp : ∀ e ∈ p.walk.arrows, e ∉ a
    · simp only [ite_eq_left hp]
      ring
    · simp only [ite_eq_right hp]
      ring
  rw [hrewrite, sum_failurePatternProb_indicator G (fun e ↦ e ∈ p.walk.arrows)]
  congr 1
  classical
  let inst : Fintype (Edge Q) := Fintype.ofFinite (Edge Q)
  let U : Finset (Edge Q) := @Finset.univ (Edge Q) inst
  have hnodup : p.walk.arrows.Nodup := p.isPath.nodup_arrows
  have hfilt : (∏ e ∈ U, @ite ℝ (e ∈ p.walk.arrows) (Classical.propDecidable _)
      (1 - G.blockProb e.2.2) 1) =
      ∏ e ∈ U.filter (fun e ↦ e ∈ p.walk.arrows), (1 - G.blockProb e.2.2) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ p.walk.arrows
    · rw [ite_eq_left he, ite_eq_left he]
    · rw [ite_eq_right he, ite_eq_right he]
  rw [hfilt, pathSuccessProb_def, ← List.prod_toFinset _ hnodup]
  congr 1
  ext e
  simp [U]

/-- Closed form for the second moment `E[R^2]` as a double sum over path pairs, weighting `(p, q)`
by the survival probability of the union of links `E_p ∪ E_q`. -/
theorem secondMomentDeliveredRate_eq_double_sum (G : FD121Network Q) (x : SimplePath Q → ℝ) :
    secondMomentDeliveredRate G x =
      ∑ p : SimplePath Q, ∑ q : SimplePath Q,
        (x p * pathCap G p) * (x q * pathCap G q) *
          ∏ e ∈ (@Finset.univ (Edge Q) (Fintype.ofFinite (Edge Q))),
            @ite ℝ (e ∈ p.walk.arrows ∨ e ∈ q.walk.arrows) (Classical.propDecidable _)
              (1 - G.blockProb e.2.2) 1 := by
  rw [secondMomentDeliveredRate_def]
  have hsq : ∀ a : Finset (Edge Q), (unblockedRate G a x) ^ 2 =
      ∑ p : SimplePath Q, ∑ q : SimplePath Q,
        @ite ℝ (∀ e, (e ∈ p.walk.arrows ∨ e ∈ q.walk.arrows) → e ∉ a)
          (Classical.propDecidable _) ((x p * pathCap G p) * (x q * pathCap G q)) 0 := by
    intro a
    rw [sq, unblockedRate_def, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hp : ∀ e ∈ p.walk.arrows, e ∉ a <;>
      by_cases hq : ∀ e ∈ q.walk.arrows, e ∉ a
    · have hpq : ∀ e, (e ∈ p.walk.arrows ∨ e ∈ q.walk.arrows) → e ∉ a :=
        fun e he ↦ he.elim (hp e) (hq e)
      rw [ite_eq_left hp, ite_eq_left hq, ite_eq_left hpq]
    · have hnot : ¬ ∀ e, (e ∈ p.walk.arrows ∨ e ∈ q.walk.arrows) → e ∉ a :=
        fun h ↦ hq fun e he ↦ h e (Or.inr he)
      rw [ite_eq_left hp, ite_eq_right hq, mul_zero, ite_eq_right hnot]
    · have hnot : ¬ ∀ e, (e ∈ p.walk.arrows ∨ e ∈ q.walk.arrows) → e ∉ a :=
        fun h ↦ hp fun e he ↦ h e (Or.inl he)
      rw [ite_eq_right hp, zero_mul, ite_eq_right hnot]
    · have hnot : ¬ ∀ e, (e ∈ p.walk.arrows ∨ e ∈ q.walk.arrows) → e ∉ a :=
        fun h ↦ hp fun e he ↦ h e (Or.inl he)
      rw [ite_eq_right hp, zero_mul, ite_eq_right hnot]
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hrewrite :
      (∑ a ∈ (@Finset.univ (Edge Q) (Fintype.ofFinite (Edge Q))).powerset,
        failurePatternProb G a *
          @ite ℝ (∀ e, (e ∈ p.walk.arrows ∨ e ∈ q.walk.arrows) → e ∉ a)
            (Classical.propDecidable _) ((x p * pathCap G p) * (x q * pathCap G q)) 0) =
      ((x p * pathCap G p) * (x q * pathCap G q)) *
        ∑ a ∈ (@Finset.univ (Edge Q) (Fintype.ofFinite (Edge Q))).powerset,
          @ite ℝ (∀ e, (e ∈ p.walk.arrows ∨ e ∈ q.walk.arrows) → e ∉ a)
            (Classical.propDecidable _) (failurePatternProb G a) 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hpq : ∀ e, (e ∈ p.walk.arrows ∨ e ∈ q.walk.arrows) → e ∉ a
    · simp only [ite_eq_left hpq]
      ring
    · simp only [ite_eq_right hpq]
      ring
  rw [hrewrite, sum_failurePatternProb_indicator G (fun e ↦ e ∈ p.walk.arrows ∨ e ∈ q.walk.arrows)]

end LPProperties

end Papers.arxiv_2211_09307
