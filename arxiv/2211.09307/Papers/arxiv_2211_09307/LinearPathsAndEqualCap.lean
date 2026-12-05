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

public import Papers.arxiv_2211_09307.Defs
public import Papers.arxiv_2211_09307.LPProperties

import PaperLib.Optimization.LinearProgramming.DantzigWolfe.BasicFeasible
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.Menger.Edge

/-!
# Linear Path Sparsity, Equal-Capacity Optimality, and Algorithm 2 Counterexample

Formalization of `arXiv:2211.09307v1` (Section III and Appendix A):
the epigraph LP reformulation of the worst-case packet rate, linear path sparsity (`≤ 2N + 2`
active paths) for the optimal average packet rate via extreme-point sparsity, the worst-case
separation from `2N + 2` sparsity on a `(2N + 3)`-link parallel network, edge-disjoint optimality
for arbitrary equal-capacity networks in both average and worst-case regimes, and the counterexample
refuting Appendix A's Algorithm 2 (`L2_alg`).

## Main declarations

- `Papers.arxiv_2211_09307.worstCase_epigraph_iff`,
  `Papers.arxiv_2211_09307.isOptimalWorstCaseRate_iff_epigraph`: epigraph LP characterization of
  `worstCaseRateObj`.
- `Papers.arxiv_2211_09307.exists_isOptimalAvgRate_card_activePaths_le`: Lemma 1 (`≤ 2N + 2`
  active paths at an optimal average-rate schedule).
- `Papers.arxiv_2211_09307.worstCaseRateObj_eq_zero_of_card_activePaths_le`,
  `Papers.arxiv_2211_09307.parallelTwoNPlusThreeQ`,
  `Papers.arxiv_2211_09307.parallelTwoNPlusThreeNet`: Remark 5 worst-case separation from
  `2N + 2` sparsity.
- `Papers.arxiv_2211_09307.exists_isOptimalAvgRate_isEdgeDisjoint_of_const_cap`,
  `Papers.arxiv_2211_09307.exists_isOptimalWorstCaseRate_isEdgeDisjoint_of_const_cap`:
  Theorem 1 `(P1)` edge-disjoint optimality under equal link capacities.
- `Papers.arxiv_2211_09307.erratum1Q`, `Papers.arxiv_2211_09307.erratum1Net`,
  `Papers.arxiv_2211_09307.erratum1OptimalSchedule`,
  `Papers.arxiv_2211_09307.erratum1_algorithm2_fails_k2`,
  `Papers.arxiv_2211_09307.erratum1_algorithm2_fails_k1`: `N = 12` unit-capacity network
  witnessing the failure of Appendix A's Algorithm 2 (`L2_alg`).

## Source correspondence

Compiled source `bare_jrnl_new_sample4.tex` (`arXiv:2211.09307v1`):
- `bare_jrnl_new_sample4.tex:243-246` (Remark 3): `card_failurePatterns`,
  `worstCase_epigraph_iff`, `isOptimalWorstCaseRate_iff_epigraph`.
- `bare_jrnl_new_sample4.tex:299-306` (, Lemma 1):
  `exists_isOptimalAvgRate_card_activePaths_le`.
- `bare_jrnl_new_sample4.tex:307-310` (Remark 5): `worstCaseRateObj_eq_zero_of_card_activePaths_le`,
  `parallelTwoNPlusThreeQ`, `parallelTwoNPlusThreeNet`,
  `parallelTwoNPlusThreeNet_uniform_isOptimalWorstCaseRate`,
  `parallelTwoNPlusThreeNet_not_isOptimalWorstCaseRate_of_card_activePaths_le`.
- `bare_jrnl_new_sample4.tex:329-336` and `686-750` (, Theorem 1 `(P1)` and
  Appendix A): `exists_isOptimalAvgRate_isEdgeDisjoint_of_const_cap`,
  `exists_isOptimalWorstCaseRate_isEdgeDisjoint_of_const_cap`.

## Formalization note

- **Appendix A, Algorithm 2 `L2_alg` (`bare_jrnl_new_sample4.tex:693-737`)**:
  While Theorem 1 `(P1)` itself holds unconditionally (proved here via Menger's edge-disjoint
  path / min-cut theorem), Appendix A's constructive proof via Algorithm 2 (`L2_alg`) is false.
  Algorithm 2 attempts to extract an edge-disjoint schedule `S'` purely as a subset of the
  active paths `S = activePaths x^*` of an arbitrary optimal solution `x^*`, asserting at line 715
  that `|S'| - k_ℓ > 0` and assigning `x_p = t^* / (m * (|S'| - k_ℓ))` at line 709, with
  `∑ p, x_p = 1` claimed at lines 731 and 735. On the 12-relay unit-capacity network `erratum1Net`
  (`M = 3` edge-disjoint paths in `erratum1Q`), the schedule `erratum1OptimalSchedule` activating
  6 paths `{p_1, ..., p_6}` for `1/6` each is optimal for `k_ℓ ∈ {1, 2}` with optimal rates
  `2/3` and `1/3`, yet every edge-disjoint subset `S' ⊆ activePaths x^*` satisfies `S'.card ≤ 2`.
  At `k_ℓ = 2`, `|S'| - k_ℓ ≤ 0` refutes line 715 and makes the denominator in line 709 nonpositive
  (vanishing when `|S'| = 2`); at `k_ℓ = 1`, `|S'| = 2` produces `x_p = 2/3` and total activation
  `∑ p ∈ S', x_p = 4/3 > 1`, refuting lines 731 and 735. Disproofs: `erratum1_algorithm2_fails_k2`
  and `erratum1_algorithm2_fails_k1` (with standing non-vacuity `erratum1_nonvacuous`).
-/

public section

set_option linter.style.longFile 1700

namespace Papers.arxiv_2211_09307

open scoped BigOperators Matrix Papers.arxiv_2211_09307
open TauCeti

universe u

/-! ### 1. Worst-case epigraph reformulation (Remark 3) -/

section Epigraph

variable {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u} [∀ u v, Finite (Q u v)]

/-- The cardinality of the `k`-link failure-pattern collection `failurePatterns Q k` equals
`(Nat.card (Edge Q)).choose k`. -/
theorem card_failurePatterns (Q : Fin (N + 2) → Fin (N + 2) → Type u) [∀ u v, Finite (Q u v)]
    (k : ℕ) : (failurePatterns Q k).card = (Nat.card (Edge Q)).choose k := by
  let inst : Fintype (Edge Q) := Fintype.ofFinite (Edge Q)
  have heq : failurePatterns Q k = (@Finset.univ (Edge Q) inst).powersetCard k := by
    ext a
    rw [mem_failurePatterns, Finset.mem_powersetCard]
    exact (and_iff_right (@Finset.subset_univ _ inst a)).symm
  rw [heq, Finset.card_powersetCard, Finset.card_univ, ← @Nat.card_eq_fintype_card (Edge Q) inst]

/-- Linear epigraph reformulation of the worst-case packet rate objective: for
`k ≤ Nat.card (Edge Q)`, `(x, t)` satisfies the LP P1 constraints together with the
`failurePatterns Q k` epigraph cuts `t ≤ unblockedRate G a x` iff `x` is feasible for LP P1 and
`t ≤ worstCaseRateObj G k x`. When `|B| = Nat.choose |E| k` is polynomial in `N`, this together
with `O(|E|)` flow variables (as in Example 1's warning against replacing link capacities by their
expectations) yields a polynomial-size LP for the worst-case rate. -/
theorem worstCase_epigraph_iff (G : FD121Network Q) {k : ℕ} (hk : k ≤ Nat.card (Edge Q))
    (x : SimplePath Q → ℝ) (t : ℝ) :
    (IsFeasibleSchedule G x ∧ ∀ a ∈ failurePatterns Q k, t ≤ unblockedRate G a x) ↔
      IsFeasibleSchedule G x ∧ t ≤ worstCaseRateObj G k x := by
  refine and_congr_right fun _ ↦ ?_
  rw [le_worstCaseRateObj_iff hk]
  exact ⟨fun h a ha ↦ h a (mem_failurePatterns.2 ha),
    fun h a ha ↦ h a (mem_failurePatterns.1 ha)⟩

/-- Optimality equivalence for the epigraph LP: `(x, t)` maximizes `t` subject to
`IsFeasibleSchedule G x` and the `failurePatterns Q k` cuts iff `IsOptimalWorstCaseRate G k x` and
`t = worstCaseRateObj G k x`. -/
theorem isOptimalWorstCaseRate_iff_epigraph (G : FD121Network Q) {k : ℕ}
    (hk : k ≤ Nat.card (Edge Q)) (x : SimplePath Q → ℝ) (t : ℝ) :
    ((IsFeasibleSchedule G x ∧ ∀ a ∈ failurePatterns Q k, t ≤ unblockedRate G a x) ∧
      ∀ y s, IsFeasibleSchedule G y → (∀ a ∈ failurePatterns Q k, s ≤ unblockedRate G a y) →
        s ≤ t) ↔
      IsOptimalWorstCaseRate G k x ∧ t = worstCaseRateObj G k x := by
  constructor
  · rintro ⟨hxt, hmax⟩
    obtain ⟨hx, htle⟩ := (worstCase_epigraph_iff G hk x t).1 hxt
    have hwc_cuts : ∀ a ∈ failurePatterns Q k,
        worstCaseRateObj G k x ≤ unblockedRate G a x :=
      ((worstCase_epigraph_iff G hk x (worstCaseRateObj G k x)).2 ⟨hx, le_rfl⟩).2
    have hteq : t = worstCaseRateObj G k x := le_antisymm htle (hmax x _ hx hwc_cuts)
    refine ⟨⟨hx, fun y hy ↦ ?_⟩, hteq⟩
    have hy_cuts : ∀ a ∈ failurePatterns Q k,
        worstCaseRateObj G k y ≤ unblockedRate G a y :=
      ((worstCase_epigraph_iff G hk y (worstCaseRateObj G k y)).2 ⟨hy, le_rfl⟩).2
    exact (hmax y _ hy hy_cuts).trans_eq hteq
  · rintro ⟨⟨hx, hopt⟩, rfl⟩
    refine ⟨(worstCase_epigraph_iff G hk x (worstCaseRateObj G k x)).2 ⟨hx, le_rfl⟩, ?_⟩
    intro y s hy hcuts
    exact ((worstCase_epigraph_iff G hk y s).1 ⟨hy, hcuts⟩).2.trans (hopt y hy)

end Epigraph

/-! ### 2. Linear active-path bound for optimal average packet rate -/

section LinearPaths

private theorem card_subtype_ne_fin (N : ℕ) (a : Fin (N + 2)) :
    Fintype.card {i : Fin (N + 2) // i ≠ a} = N + 1 := by
  have h : (Finset.univ.filter fun i : Fin (N + 2) ↦ i ≠ a) = Finset.univ.erase a := by
    ext i
    simp [and_comm]
  rw [Fintype.card_subtype, h, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- For any `N`-relay Gaussian FD 1-2-1 network, the optimal average packet rate can always be
achieved by a schedule activating at most `2 * N + 2` simple paths. -/
theorem exists_isOptimalAvgRate_card_activePaths_le {N : ℕ}
    {Q : Fin (N + 2) → Fin (N + 2) → Type u} [∀ u v, Finite (Q u v)] (G : FD121Network Q) :
    ∃ x : SimplePath Q → ℝ, IsOptimalAvgRate G x ∧ (activePaths x).card ≤ 2 * N + 2 := by
  classical
  let m₂ := {i : Fin (N + 2) // i ≠ destNode N} ⊕ {i : Fin (N + 2) // i ≠ sourceNode N}
  let coeff : m₂ → SimplePath Q → ℝ := fun r p ↦
    match r with
    | .inl i => txCoeff G i.1 p
    | .inr i => rxCoeff G i.1 p
  let A : Matrix m₂ (SimplePath Q ⊕ m₂) ℝ := Matrix.of fun r j ↦
    match j with
    | .inl p => coeff r p
    | .inr s => if r = s then 1 else 0
  let b : m₂ → ℝ := fun _ ↦ 1
  let c : SimplePath Q ⊕ m₂ → ℝ := fun j ↦
    match j with
    | .inl p => -(pathCap G p * pathSuccessProb G p)
    | .inr _ => 0
  have hmulVec : ∀ (y : SimplePath Q ⊕ m₂ → ℝ) (r : m₂),
      (A *ᵥ y) r = (∑ p : SimplePath Q, coeff r p * y (.inl p)) + y (.inr r) := by
    intro y r
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hfeas_of : ∀ y : SimplePath Q ⊕ m₂ → ℝ,
      LinearProgramming.IsPrimalFeasible A b y →
      IsFeasibleSchedule G (fun p ↦ y (.inl p)) := by
    intro y ⟨hEq, hnn⟩
    refine ⟨fun p ↦ hnn (.inl p), fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hrow := congrFun hEq (.inl ⟨i, hi⟩)
      rw [hmulVec] at hrow
      have hs : 0 ≤ y (.inr (.inl ⟨i, hi⟩)) := hnn (.inr (.inl ⟨i, hi⟩))
      have hsum : ∑ p : SimplePath Q, y (.inl p) * txCoeff G i p =
          ∑ p : SimplePath Q, coeff (.inl ⟨i, hi⟩) p * y (.inl p) :=
        Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      rw [hsum]
      dsimp [b] at hrow
      linarith
    · have hrow := congrFun hEq (.inr ⟨i, hi⟩)
      rw [hmulVec] at hrow
      have hs : 0 ≤ y (.inr (.inr ⟨i, hi⟩)) := hnn (.inr (.inr ⟨i, hi⟩))
      have hsum : ∑ p : SimplePath Q, y (.inl p) * rxCoeff G i p =
          ∑ p : SimplePath Q, coeff (.inr ⟨i, hi⟩) p * y (.inl p) :=
        Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      rw [hsum]
      dsimp [b] at hrow
      linarith
  let lift : (SimplePath Q → ℝ) → (SimplePath Q ⊕ m₂ → ℝ) := fun x j ↦
    match j with
    | .inl p => x p
    | .inr r => 1 - ∑ p : SimplePath Q, coeff r p * x p
  have hlift_feas : ∀ x, IsFeasibleSchedule G x →
      LinearProgramming.IsPrimalFeasible A b (lift x) := by
    intro x ⟨hnn, htx, hrx⟩
    refine ⟨funext fun r ↦ ?_, fun j ↦ ?_⟩
    · rw [hmulVec]
      dsimp [lift, b]
      ring
    · rcases j with p | r
      · exact hnn p
      · rcases r with i | i
        · have hle := htx i.1 i.2
          have hsum : ∑ p : SimplePath Q, coeff (.inl i) p * x p =
              ∑ p : SimplePath Q, x p * txCoeff G i.1 p :=
            Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
          dsimp [lift]
          linarith
        · have hle := hrx i.1 i.2
          have hsum : ∑ p : SimplePath Q, coeff (.inr i) p * x p =
              ∑ p : SimplePath Q, x p * rxCoeff G i.1 p :=
            Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
          dsimp [lift]
          linarith
  have hdot : ∀ y : SimplePath Q ⊕ m₂ → ℝ,
      c ⬝ᵥ y = -avgRateObj G (fun p ↦ y (.inl p)) := by
    intro y
    rw [avgRateObj_def]
    simp only [c, dotProduct, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero,
      neg_mul, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  obtain ⟨xOpt, hxOpt⟩ := exists_isOptimalAvgRate G
  have hx0 : LinearProgramming.IsPrimalFeasible A b (lift xOpt) := hlift_feas xOpt hxOpt.1
  have hbdd : ∃ L : ℝ, ∀ y' : SimplePath Q ⊕ m₂ → ℝ,
      LinearProgramming.IsPrimalFeasible A b y' → L ≤ c ⬝ᵥ y' := by
    refine ⟨-avgRateObj G xOpt, fun y' hy' ↦ ?_⟩
    rw [hdot, neg_le_neg_iff]
    exact hxOpt.2 (fun p ↦ y' (.inl p)) (hfeas_of y' hy')
  obtain ⟨yStar, hyStar_bf, _, hyStar_min⟩ :=
    PaperLib.LinearProgramming.exists_isBasicFeasible_subset_of_bddBelow hx0 hbdd
  let xStar : SimplePath Q → ℝ := fun p ↦ yStar (.inl p)
  refine ⟨xStar, ⟨hfeas_of yStar hyStar_bf.isPrimalFeasible, fun y hy ↦ ?_⟩, ?_⟩
  · have hmin : c ⬝ᵥ yStar ≤ c ⬝ᵥ lift xOpt := hyStar_min
    rw [hdot, hdot, neg_le_neg_iff] at hmin
    exact (hxOpt.2 y hy).trans hmin
  · obtain ⟨_, hyStar_nn⟩ := hyStar_bf.isPrimalFeasible
    have hsub : (activePaths xStar).image (Sum.inl : SimplePath Q → SimplePath Q ⊕ m₂) ⊆
        PaperLib.LinearProgramming.posCoords yStar := by
      intro j hj
      rcases Finset.mem_image.1 hj with ⟨p, hp, rfl⟩
      rw [mem_activePaths] at hp
      rw [PaperLib.LinearProgramming.mem_posCoords_iff_ne_zero_of_nonneg hyStar_nn]
      exact hp.ne'
    have hcard_le : (activePaths xStar).card ≤
        (PaperLib.LinearProgramming.posCoords yStar).card := by
      rw [← Finset.card_image_of_injective (activePaths xStar) (Sum.inl_injective (β := m₂))]
      exact Finset.card_le_card hsub
    have hcard_m2 : Fintype.card m₂ = 2 * N + 2 := by
      dsimp [m₂]
      rw [Fintype.card_sum, card_subtype_ne_fin, card_subtype_ne_fin]
      omega
    exact hcard_le.trans (hyStar_bf.card_posCoords_le.trans_eq hcard_m2)

end LinearPaths

/-! ### 3. Worst-case sparsity separation on `(2N + 3)` parallel links -/

section WorstCaseSeparation

/-- Any nonnegative schedule activating at most `k` simple paths (`k ≤ Nat.card (Edge Q)`)
achieves zero worst-case packet rate under `k` link failures. -/
theorem worstCaseRateObj_eq_zero_of_card_activePaths_le {N : ℕ}
    {Q : Fin (N + 2) → Fin (N + 2) → Type u} [∀ u v, Finite (Q u v)] (G : FD121Network Q)
    {x : SimplePath Q → ℝ} (hx : ∀ p, 0 ≤ x p) {k : ℕ} (hk : k ≤ Nat.card (Edge Q))
    (hcard : (activePaths x).card ≤ k) : worstCaseRateObj G k x = 0 := by
  classical
  have hpick : ∀ p : SimplePath Q, ∃ e : Edge Q, e ∈ p.walk.arrows :=
    fun p ↦ List.exists_mem_of_ne_nil _ p.arrows_ne_nil
  choose pick hpick_mem using hpick
  let a₀ : Finset (Edge Q) := (activePaths x).image pick
  have ha₀_card : a₀.card ≤ k := (Finset.card_image_le).trans hcard
  let _ : Fintype (Edge Q) := Fintype.ofFinite (Edge Q)
  have hle_univ : k ≤ Fintype.card (Edge Q) := by
    rw [← Nat.card_eq_fintype_card]
    exact hk
  obtain ⟨a, ha₀_sub, ha_card⟩ := Finset.exists_superset_card_eq ha₀_card hle_univ
  have hub_zero : unblockedRate G a x = 0 := by
    rw [unblockedRate_def]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : p ∈ activePaths x
    · have hhit : ¬ ∀ e ∈ p.walk.arrows, e ∉ a := fun h ↦
        h (pick p) (hpick_mem p) (ha₀_sub (Finset.mem_image_of_mem pick hp))
      exact ite_eq_right hhit
    · have hxp : x p = 0 := le_antisymm (not_lt.1 (mt mem_activePaths.2 hp)) (hx p)
      split_ifs <;> simp [hxp]
  exact le_antisymm ((worstCaseRateObj_le ha_card).trans_eq hub_zero)
    (worstCaseRateObj_nonneg G k hx)

/-- Arrow family on `Fin (N + 2)` having `2 * N + 3` parallel directed links from `sourceNode N`
to `destNode N`, and no other arrows. -/
@[expose] def parallelTwoNPlusThreeQ (N : ℕ) (u v : Fin (N + 2)) : Type :=
  {_i : Fin (2 * N + 3) // u = sourceNode N ∧ v = destNode N}

/-- Definitional characterization of `parallelTwoNPlusThreeQ`. -/
theorem parallelTwoNPlusThreeQ_def (N : ℕ) (u v : Fin (N + 2)) :
    parallelTwoNPlusThreeQ N u v =
      {_i : Fin (2 * N + 3) // u = sourceNode N ∧ v = destNode N} :=
  rfl

scoped instance instFiniteParallelTwoNPlusThreeQ (N : ℕ) (u v : Fin (N + 2)) :
    Finite (parallelTwoNPlusThreeQ N u v) :=
  Subtype.finite

/-- Unit-blockage-free equal-capacity `FD121Network` on `parallelTwoNPlusThreeQ N` with all link
capacities equal to `m > 0`. -/
@[expose] def parallelTwoNPlusThreeNet (N : ℕ) {m : ℝ} (hm : 0 < m) :
    FD121Network (parallelTwoNPlusThreeQ N) where
  cap := fun _ _ _ ↦ m
  cap_pos := fun _ _ _ ↦ hm
  blockProb := fun _ _ _ ↦ 0
  blockProb_nonneg := fun _ _ _ ↦ le_rfl
  blockProb_le_one := fun _ _ _ ↦ zero_le_one

/-- Definitional formula for `parallelTwoNPlusThreeNet`. -/
theorem parallelTwoNPlusThreeNet_def (N : ℕ) {m : ℝ} (hm : 0 < m) :
    parallelTwoNPlusThreeNet N hm =
      { cap := fun _ _ _ ↦ m
        cap_pos := fun _ _ _ ↦ hm
        blockProb := fun _ _ _ ↦ 0
        blockProb_nonneg := fun _ _ _ ↦ le_rfl
        blockProb_le_one := fun _ _ _ ↦ zero_le_one } := rfl

private def mkParallelEdge (N : ℕ) (i : Fin (2 * N + 3)) :
    parallelTwoNPlusThreeQ N (sourceNode N) (destNode N) :=
  ⟨i, rfl, rfl⟩

private def parallelEdgeEquiv (N : ℕ) : Edge (parallelTwoNPlusThreeQ N) ≃ Fin (2 * N + 3) where
  toFun e := e.2.2.1
  invFun i := ⟨sourceNode N, destNode N, mkParallelEdge N i⟩
  left_inv e := by
    rcases e with ⟨u, v, ⟨i, rfl, rfl⟩⟩
    rfl
  right_inv _ := rfl

private def parallelPathOfFin (N : ℕ) (i : Fin (2 * N + 3)) :
    SimplePath (parallelTwoNPlusThreeQ N) where
  walk := (ArrowWalk.nil (sourceNode N)).cons (mkParallelEdge N i)
  isPath := by
    rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil,
      List.concat_eq_append, List.singleton_append]
    simp [sourceNode_ne_destNode N]

private def parallelPathEquiv (N : ℕ) :
    SimplePath (parallelTwoNPlusThreeQ N) ≃ Fin (2 * N + 3) where
  toFun p := (p.walk.arrows.head p.arrows_ne_nil).2.2.1
  invFun := parallelPathOfFin N
  left_inv p := by
    have hmem : p.walk.arrows.head p.arrows_ne_nil ∈ p.walk.arrows :=
      List.head_mem p.arrows_ne_nil
    rcases hhead : p.walk.arrows.head p.arrows_ne_nil with ⟨u, v, e⟩
    have hu : u = sourceNode N := e.2.1
    have hv : v = destNode N := e.2.2
    subst hu hv
    have hmem' : (⟨sourceNode N, destNode N, e⟩ : Edge (parallelTwoNPlusThreeQ N)) ∈
        p.walk.arrows := hhead ▸ hmem
    have hwalk : p.walk = (ArrowWalk.nil (sourceNode N)).cons e :=
      ArrowWalk.IsPath.eq_cons_of_mem_arrows p.isPath hmem'
    have he_eq : mkParallelEdge N e.1 = e := Subtype.ext rfl
    ext1
    change (parallelPathOfFin N (p.walk.arrows.head p.arrows_ne_nil).2.2.1).walk = p.walk
    rw [hhead, parallelPathOfFin]
    dsimp only
    rw [he_eq]
    exact hwalk.symm
  right_inv i := by
    have hlist : (parallelPathOfFin N i).walk.arrows =
        [⟨sourceNode N, destNode N, mkParallelEdge N i⟩] := by
      simp only [parallelPathOfFin, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append]
    have hhead : (parallelPathOfFin N i).walk.arrows.head (parallelPathOfFin N i).arrows_ne_nil =
        ⟨sourceNode N, destNode N, mkParallelEdge N i⟩ := by
      rw [← List.mem_singleton, ← hlist]
      exact List.head_mem _
    exact congrArg (fun a : Edge (parallelTwoNPlusThreeQ N) ↦ a.2.2.1) hhead

/-- The `(2 * N + 3)`-link parallel network has `2 * N + 3` directed edges. -/
theorem parallelTwoNPlusThreeQ_edge_card (N : ℕ) :
    Nat.card (Edge (parallelTwoNPlusThreeQ N)) = 2 * N + 3 := by
  rw [Nat.card_congr (parallelEdgeEquiv N), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- On `parallelTwoNPlusThreeNet N hm`, the uniform schedule `1 / (2 * N + 3)` is optimal for the
worst-case packet rate with `2 * N + 2` link failures and achieves positive rate `m / (2 * N + 3)`.
-/
theorem parallelTwoNPlusThreeNet_uniform_isOptimalWorstCaseRate (N : ℕ) {m : ℝ} (hm : 0 < m) :
    let G := parallelTwoNPlusThreeNet N hm
    let x : SimplePath (parallelTwoNPlusThreeQ N) → ℝ := fun _ ↦ 1 / (2 * N + 3 : ℝ)
    IsOptimalWorstCaseRate G (2 * N + 2) x ∧
      worstCaseRateObj G (2 * N + 2) x = m / (2 * N + 3 : ℝ) := by
  classical
  dsimp only
  let _ : Fintype (Edge (parallelTwoNPlusThreeQ N)) := Fintype.ofFinite _
  let G := parallelTwoNPlusThreeNet N hm
  let x : SimplePath (parallelTwoNPlusThreeQ N) → ℝ := fun _ ↦ 1 / (2 * N + 3 : ℝ)
  have hcap : ∀ ⦃u v⦄ (e : parallelTwoNPlusThreeQ N u v), G.cap e = m := fun _ _ _ ↦ rfl
  have hcardP : Fintype.card (SimplePath (parallelTwoNPlusThreeQ N)) = 2 * N + 3 := by
    rw [Fintype.card_congr (parallelPathEquiv N), Fintype.card_fin]
  have hposN : (0 : ℝ) < (2 * N + 3 : ℝ) := by positivity
  have hx_nonneg : ∀ p, 0 ≤ x p := fun _ ↦ by positivity
  have hx_sum : ∑ p : SimplePath (parallelTwoNPlusThreeQ N), x p = 1 := by
    simp only [x, Finset.sum_const, Finset.card_univ, hcardP, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel hposN.ne'
  have hx_feas : IsFeasibleSchedule G x :=
    (isFeasibleSchedule_iff_sum_le_one_of_const_cap G hcap x).2 ⟨hx_nonneg, hx_sum.le⟩
  have hk_edge : 2 * N + 2 ≤ Nat.card (Edge (parallelTwoNPlusThreeQ N)) := by
    rw [parallelTwoNPlusThreeQ_edge_card]
    omega
  have hub_single : ∀ (y : SimplePath (parallelTwoNPlusThreeQ N) → ℝ)
      (p : SimplePath (parallelTwoNPlusThreeQ N)),
      let e_p : Edge (parallelTwoNPlusThreeQ N) :=
        ⟨sourceNode N, destNode N, mkParallelEdge N (parallelPathEquiv N p)⟩
      let a_p : Finset (Edge (parallelTwoNPlusThreeQ N)) := Finset.univ.erase e_p
      a_p.card = 2 * N + 2 ∧ unblockedRate G a_p y = y p * m := by
    intro y p e_p a_p
    have hcardE : (Finset.univ : Finset (Edge (parallelTwoNPlusThreeQ N))).card = 2 * N + 3 := by
      rw [Finset.card_univ, Fintype.card_congr (parallelEdgeEquiv N), Fintype.card_fin]
    have ha_card : a_p.card = 2 * N + 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ e_p), hcardE]
      omega
    refine ⟨ha_card, ?_⟩
    rw [unblockedRate_def, Finset.sum_eq_single p]
    · have hp_unb : ∀ e ∈ p.walk.arrows, e ∉ a_p := by
        intro e he hmem
        have hp_eq : p = parallelPathOfFin N (parallelPathEquiv N p) :=
          ((parallelPathEquiv N).left_inv p).symm
        have he_eq : e = e_p := by
          rw [hp_eq] at he
          simpa [parallelPathOfFin, e_p] using he
        exact (Finset.mem_erase.1 hmem).1 he_eq
      rw [ite_eq_left hp_unb, pathCap_eq_const G hcap]
    · intro q _ hqp
      have hne_idx : parallelPathEquiv N q ≠ parallelPathEquiv N p :=
        fun h ↦ hqp ((parallelPathEquiv N).injective h)
      let e_q : Edge (parallelTwoNPlusThreeQ N) :=
        ⟨sourceNode N, destNode N, mkParallelEdge N (parallelPathEquiv N q)⟩
      have heq_mem : e_q ∈ q.walk.arrows := by
        have hq_eq : q = parallelPathOfFin N (parallelPathEquiv N q) :=
          ((parallelPathEquiv N).left_inv q).symm
        rw [hq_eq]
        simp [parallelPathOfFin, e_q]
      have heq_in_a : e_q ∈ a_p := Finset.mem_erase.2
        ⟨fun h ↦ hne_idx (congrArg (fun a ↦ a.2.2.1) h), Finset.mem_univ _⟩
      exact ite_eq_right (fun h ↦ h e_q heq_mem heq_in_a)
    · intro hp_mem
      exact absurd (Finset.mem_univ p) hp_mem
  have hx_lb : m / (2 * N + 3 : ℝ) ≤ worstCaseRateObj G (2 * N + 2) x := by
    rw [le_worstCaseRateObj_iff hk_edge]
    intro a ha_card
    have hcardE : (Finset.univ : Finset (Edge (parallelTwoNPlusThreeQ N))).card = 2 * N + 3 := by
      rw [Finset.card_univ, Fintype.card_congr (parallelEdgeEquiv N), Fintype.card_fin]
    have hsdiff : (Finset.univ \ a).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff]
      have hsub : a ∩ Finset.univ = a := Finset.inter_univ a
      rw [hsub, hcardE, ha_card]
      omega
    obtain ⟨eStar, heStar⟩ := hsdiff
    have heStar_not : eStar ∉ a := (Finset.mem_sdiff.1 heStar).2
    let pStar := parallelPathOfFin N (parallelEdgeEquiv N eStar)
    have hpStar_unb : ∀ e ∈ pStar.walk.arrows, e ∉ a := by
      intro e he
      have he_eq : e = eStar := by
        have he' : e = ⟨sourceNode N, destNode N,
            mkParallelEdge N (parallelEdgeEquiv N eStar)⟩ := by
          simpa [pStar, parallelPathOfFin] using he
        exact he'.trans ((parallelEdgeEquiv N).left_inv eStar)
      exact he_eq ▸ heStar_not
    have hterm_nonneg : ∀ p : SimplePath (parallelTwoNPlusThreeQ N),
        0 ≤ @ite ℝ (∀ e ∈ p.walk.arrows, e ∉ a) (Classical.propDecidable _)
          (x p * pathCap G p) 0 := by
      intro p
      split_ifs
      · exact mul_nonneg (hx_nonneg p) (pathCap_pos G p).le
      · exact le_rfl
    have hsingle := Finset.single_le_sum (fun p _ ↦ hterm_nonneg p) (Finset.mem_univ pStar)
    rw [ite_eq_left hpStar_unb, pathCap_eq_const G hcap] at hsingle
    have hval : x pStar * m = m / (2 * N + 3 : ℝ) := by
      dsimp [x]
      ring
    rw [unblockedRate_def]
    exact hval.symm.trans_le hsingle
  have hy_ub : ∀ y, IsFeasibleSchedule G y → worstCaseRateObj G (2 * N + 2) y ≤
      m / (2 * N + 3 : ℝ) := by
    intro y hy
    have hy_sum := ((isFeasibleSchedule_iff_sum_le_one_of_const_cap G hcap y).1 hy).2
    have hpt : ∀ p : SimplePath (parallelTwoNPlusThreeQ N),
        worstCaseRateObj G (2 * N + 2) y ≤ y p * m := by
      intro p
      obtain ⟨ha_card, hub_eq⟩ := hub_single y p
      exact (worstCaseRateObj_le ha_card).trans_eq hub_eq
    have hsum_le : ∑ _p : SimplePath (parallelTwoNPlusThreeQ N),
        worstCaseRateObj G (2 * N + 2) y ≤
        ∑ p : SimplePath (parallelTwoNPlusThreeQ N), y p * m :=
      Finset.sum_le_sum fun p _ ↦ hpt p
    simp only [Finset.sum_const, Finset.card_univ, hcardP, nsmul_eq_mul, ← Finset.sum_mul]
      at hsum_le
    have hmul : (2 * N + 3 : ℝ) * worstCaseRateObj G (2 * N + 2) y ≤ m := by
      calc (2 * N + 3 : ℝ) * worstCaseRateObj G (2 * N + 2) y
          ≤ (∑ p, y p) * m := by simpa [Nat.cast_add, Nat.cast_mul] using hsum_le
        _ ≤ 1 * m := mul_le_mul_of_nonneg_right hy_sum hm.le
        _ = m := one_mul m
    exact (le_div_iff₀ hposN).2 (by linarith)
  have hx_eq : worstCaseRateObj G (2 * N + 2) x = m / (2 * N + 3 : ℝ) :=
    le_antisymm (hy_ub x hx_feas) hx_lb
  exact ⟨⟨hx_feas, fun y hy ↦ (hy_ub y hy).trans_eq hx_eq.symm⟩, hx_eq⟩

/-- The optimal worst-case packet rate of `parallelTwoNPlusThreeNet N hm` with `2 * N + 2` link
failures equals `m / (2 * N + 3)` and is strictly positive. -/
theorem parallelTwoNPlusThreeNet_optimalWorstCaseRate_eq (N : ℕ) {m : ℝ} (hm : 0 < m) :
    optimalWorstCaseRate (parallelTwoNPlusThreeNet N hm) (2 * N + 2) = m / (2 * N + 3 : ℝ) ∧
      0 < optimalWorstCaseRate (parallelTwoNPlusThreeNet N hm) (2 * N + 2) := by
  obtain ⟨hopt, hval⟩ := parallelTwoNPlusThreeNet_uniform_isOptimalWorstCaseRate N hm
  rw [← worstCaseRateObj_eq_optimalWorstCaseRate hopt, hval]
  exact ⟨rfl, by positivity⟩

/-- Remark 5 separation from Lemma 1: on `parallelTwoNPlusThreeNet N hm`, no schedule activating
at most `2 * N + 2` paths can achieve the optimal worst-case packet rate under `2 * N + 2` link
failures. -/
theorem parallelTwoNPlusThreeNet_not_isOptimalWorstCaseRate_of_card_activePaths_le (N : ℕ)
    {m : ℝ} (hm : 0 < m) {y : SimplePath (parallelTwoNPlusThreeQ N) → ℝ}
    (hcard : (activePaths y).card ≤ 2 * N + 2) :
    ¬ IsOptimalWorstCaseRate (parallelTwoNPlusThreeNet N hm) (2 * N + 2) y := by
  intro hy
  have hzero : worstCaseRateObj (parallelTwoNPlusThreeNet N hm) (2 * N + 2) y = 0 := by
    refine worstCaseRateObj_eq_zero_of_card_activePaths_le (parallelTwoNPlusThreeNet N hm)
      hy.1.1 ?_ hcard
    rw [parallelTwoNPlusThreeQ_edge_card]
    omega
  obtain ⟨hopt, hpos⟩ := parallelTwoNPlusThreeNet_optimalWorstCaseRate_eq N hm
  rw [← worstCaseRateObj_eq_optimalWorstCaseRate hy, hzero] at hpos
  exact lt_irrefl 0 hpos

end WorstCaseSeparation

/-! ### 4. Edge-disjoint optimality under equal link capacities (Theorem 1 (P1)) -/

section EqualCapTheorem

variable {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u} [∀ u v, Finite (Q u v)]

/-- Theorem 1 `(P1)` (average case): when all directed links have equal capacity `m`, the optimal
average packet rate is achieved by activating at most a single simple path, hence by an
edge-disjoint schedule. -/
theorem exists_isOptimalAvgRate_isEdgeDisjoint_of_const_cap (G : FD121Network Q) {m : ℝ}
    (hm : ∀ ⦃u v⦄ (e : Q u v), G.cap e = m) :
    ∃ x : SimplePath Q → ℝ, IsOptimalAvgRate G x ∧ IsEdgeDisjointSchedule x := by
  classical
  by_cases hne : (Finset.univ : Finset (SimplePath Q)).Nonempty
  · obtain ⟨pStar, -, hpStar_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (SimplePath Q))
        (fun p ↦ pathCap G p * pathSuccessProb G p) hne
    let x : SimplePath Q → ℝ := Pi.single pStar 1
    have hx_nonneg : ∀ p, 0 ≤ x p := fun p ↦ by
      by_cases hp : p = pStar
      · subst hp; simp [x]
      · simp [x, hp]
    have hx_sum : ∑ p : SimplePath Q, x p = 1 := by
      simp [x]
    have hx_feas : IsFeasibleSchedule G x :=
      (isFeasibleSchedule_iff_sum_le_one_of_const_cap G hm x).2 ⟨hx_nonneg, hx_sum.le⟩
    have hx_disj : IsEdgeDisjointSchedule x := by
      rw [isEdgeDisjointSchedule_iff]
      intro p q hp hq hpq
      have hpp : p = pStar := by
        by_contra hne_p
        simp [x, hne_p] at hp
      have hqp : q = pStar := by
        by_contra hne_q
        simp [x, hne_q] at hq
      exact absurd (hpp.trans hqp.symm) hpq
    have hcoeff_nonneg : 0 ≤ pathCap G pStar * pathSuccessProb G pStar :=
      mul_nonneg (pathCap_pos G pStar).le (pathSuccessProb_nonneg G pStar)
    refine ⟨x, ⟨hx_feas, fun y hy ↦ ?_⟩, hx_disj⟩
    have hy_sum := (isFeasibleSchedule_iff_sum_le_one_of_const_cap G hm y).1 hy
    rw [avgRateObj_def, avgRateObj_def]
    calc ∑ p : SimplePath Q, y p * pathCap G p * pathSuccessProb G p
        = ∑ p : SimplePath Q, y p * (pathCap G p * pathSuccessProb G p) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            ring
      _ ≤ ∑ p : SimplePath Q, y p * (pathCap G pStar * pathSuccessProb G pStar) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hpStar_max p (Finset.mem_univ p)) (hy_sum.1 p)
      _ = (∑ p : SimplePath Q, y p) * (pathCap G pStar * pathSuccessProb G pStar) := by
            rw [← Finset.sum_mul]
      _ ≤ 1 * (pathCap G pStar * pathSuccessProb G pStar) :=
            mul_le_mul_of_nonneg_right hy_sum.2 hcoeff_nonneg
      _ = ∑ p : SimplePath Q, x p * pathCap G p * pathSuccessProb G p := by
            rw [Finset.sum_eq_single pStar]
            · simp [x]
            · intro p _ hpp
              simp [x, hpp]
            · intro hmem
              exact absurd (Finset.mem_univ pStar) hmem
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, ⟨isFeasibleSchedule_zero G, fun y _ ↦ ?_⟩, ?_⟩
    · simp [avgRateObj_def, hne]
    · rw [isEdgeDisjointSchedule_iff]
      intro p _ hp
      exact absurd hp (lt_irrefl 0)

private lemma nat_sub_mul_choose_eq_mul_choose_pred {M k : ℕ} (hkM : k < M) :
    (M - k) * M.choose k = M * (M - 1).choose k := by
  cases M with
  | zero => omega
  | succ n =>
    have hk_le_n : k ≤ n := by omega
    have hsymm1 : (n + 1).choose k = (n + 1).choose (n + 1 - k) :=
      (Nat.choose_symm (by omega : k ≤ n + 1)).symm
    have hsymm2 : n.choose k = n.choose (n - k) := (Nat.choose_symm hk_le_n).symm
    have hstep : n + 1 - k = (n - k) + 1 := by omega
    change (n + 1 - k) * (n + 1).choose k = (n + 1) * n.choose k
    rw [hsymm1, hsymm2, hstep, mul_comm (n - k + 1)]
    exact (Nat.add_one_mul_choose_eq n (n - k)).symm

private lemma sum_ite_const_zero_eq {α : Type*} (S : Finset α) (P : α → Prop)
    (d : ∀ a, Decidable (P a)) (v : ℝ) :
    ∃ S' : Finset α, (∀ a, a ∈ S' ↔ a ∈ S ∧ P a) ∧
      (∑ a ∈ S, @ite ℝ (P a) (d a) v 0) = (S'.card : ℝ) * v := by
  classical
  refine ⟨S.filter P, fun a ↦ Finset.mem_filter, ?_⟩
  have hcon : (∑ a ∈ S, @ite ℝ (P a) (d a) v 0) = ∑ a ∈ S, if P a then v else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : P a <;> simp [ha]
  rw [hcon, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem worstCaseRateObj_le_of_separator {N : ℕ}
    {Q : Fin (N + 2) → Fin (N + 2) → Type u} [∀ u v, Finite (Q u v)] (G : FD121Network Q)
    {m : ℝ} (hm : ∀ ⦃u v⦄ (e : Q u v), G.cap e = m) {M k : ℕ} (hkM : k < M)
    {F : Finset (Edge Q)} (hF_card : F.card = M)
    (hF_sep : ¬ ReachableWithout (F : Set (Edge Q)) (sourceNode N) (destNode N))
    {y : SimplePath Q → ℝ} (hy : IsFeasibleSchedule G y) :
    worstCaseRateObj G k y ≤ m * ((M : ℝ) - k) / M := by
  classical
  have hF_ne : F.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨e₀, he₀⟩ := hF_ne
  have hm_pos : 0 < m := hm e₀.2.2 ▸ G.cap_pos e₀.2.2
  let S : Finset (Finset (Edge Q)) := F.powersetCard k
  have hS_card : S.card = M.choose k := by
    rw [Finset.card_powersetCard, hF_card]
  have hS_lb : (M.choose k : ℝ) * worstCaseRateObj G k y ≤ ∑ a ∈ S, unblockedRate G a y := by
    have hpt : ∀ a ∈ S, worstCaseRateObj G k y ≤ unblockedRate G a y := fun a ha ↦
      worstCaseRateObj_le (Finset.mem_powersetCard.1 ha).2
    calc (M.choose k : ℝ) * worstCaseRateObj G k y
        = ∑ _a ∈ S, worstCaseRateObj G k y := by
            simp [hS_card, nsmul_eq_mul]
      _ ≤ ∑ a ∈ S, unblockedRate G a y := Finset.sum_le_sum hpt
  have hhit_F : ∀ p : SimplePath Q, ∃ e ∈ p.walk.arrows, e ∈ F := by
    intro p
    by_contra! hno
    exact hF_sep (reachableWithout_def.2 ⟨p.walk, fun e he hmem ↦ hno e he hmem⟩)
  have hy_sum := (isFeasibleSchedule_iff_sum_le_one_of_const_cap G hm y).1 hy
  have hS_ub : ∑ a ∈ S, unblockedRate G a y ≤ ((M - 1).choose k : ℝ) * m := by
    simp_rw [unblockedRate_def]
    rw [Finset.sum_comm]
    calc ∑ p : SimplePath Q, ∑ a ∈ S,
          @ite ℝ (∀ e ∈ p.walk.arrows, e ∉ a) (Classical.propDecidable _) (y p * pathCap G p) 0
        ≤ ∑ p : SimplePath Q, ((M - 1).choose k : ℝ) * (y p * m) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          obtain ⟨e_p, hep_arr, hep_F⟩ := hhit_F p
          obtain ⟨S_p, hS_p_mem, hsum_p⟩ := sum_ite_const_zero_eq S
            (fun a ↦ ∀ e ∈ p.walk.arrows, e ∉ a) (fun _ ↦ Classical.propDecidable _)
            (y p * pathCap G p)
          have hS_p_sub : S_p ⊆ (F.erase e_p).powersetCard k := by
            intro a ha
            obtain ⟨haS_mem, ha_unb⟩ := (hS_p_mem a).1 ha
            have haS := Finset.mem_powersetCard.1 haS_mem
            refine Finset.mem_powersetCard.2 ⟨fun e he ↦ ?_, haS.2⟩
            exact Finset.mem_erase.2
              ⟨fun heq ↦ ha_unb e_p hep_arr (heq ▸ he), haS.1 he⟩
          have hS_p_card : S_p.card ≤ (M - 1).choose k := by
            have h1 := Finset.card_le_card hS_p_sub
            rw [Finset.card_powersetCard, Finset.card_erase_of_mem hep_F, hF_card] at h1
            exact h1
          rw [hsum_p, pathCap_eq_const G hm]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hS_p_card)
            (mul_nonneg (hy_sum.1 p) hm_pos.le)
      _ = ((M - 1).choose k : ℝ) * m * ∑ p : SimplePath Q, y p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          ring
      _ ≤ ((M - 1).choose k : ℝ) * m * 1 :=
          mul_le_mul_of_nonneg_left hy_sum.2 (mul_nonneg (Nat.cast_nonneg _) hm_pos.le)
      _ = ((M - 1).choose k : ℝ) * m := mul_one _
  have hcomb : (M.choose k : ℝ) * worstCaseRateObj G k y ≤ ((M - 1).choose k : ℝ) * m :=
    hS_lb.trans hS_ub
  have hchoose_pos : (0 : ℝ) < (M.choose k : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos hkM.le)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
  have hid : ((M : ℝ) - k) * (M.choose k : ℝ) = (M : ℝ) * ((M - 1).choose k : ℝ) := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (nat_sub_mul_choose_eq_mul_choose_pred hkM)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkM.le] at hnat
    exact hnat
  have hmul : (M.choose k : ℝ) * (M : ℝ) * worstCaseRateObj G k y ≤
      (M.choose k : ℝ) * (M : ℝ) * (m * ((M : ℝ) - k) / M) := by
    calc (M.choose k : ℝ) * (M : ℝ) * worstCaseRateObj G k y
        = (M : ℝ) * ((M.choose k : ℝ) * worstCaseRateObj G k y) := by ring
      _ ≤ (M : ℝ) * (((M - 1).choose k : ℝ) * m) :=
          mul_le_mul_of_nonneg_left hcomb hM_pos.le
      _ = m * ((M : ℝ) * ((M - 1).choose k : ℝ)) := by ring
      _ = m * (((M : ℝ) - k) * (M.choose k : ℝ)) := by rw [← hid]
      _ = (M.choose k : ℝ) * (M : ℝ) * (m * ((M : ℝ) - k) / M) := by
          field_simp [hM_pos.ne']
  exact le_of_mul_le_mul_left hmul (mul_pos hchoose_pos hM_pos)

/-- Theorem 1 `(P1)` (worst-case): when all directed links have equal capacity `m`, for every
link-failure count `k` there exists an optimal worst-case schedule activating only pairwise
edge-disjoint simple paths. -/
theorem exists_isOptimalWorstCaseRate_isEdgeDisjoint_of_const_cap (G : FD121Network Q) {m : ℝ}
    (hm : ∀ ⦃u v⦄ (e : Q u v), G.cap e = m) (k : ℕ) :
    ∃ x : SimplePath Q → ℝ, IsOptimalWorstCaseRate G k x ∧ IsEdgeDisjointSchedule x := by
  classical
  have hzero_disj : IsEdgeDisjointSchedule (0 : SimplePath Q → ℝ) := by
    rw [isEdgeDisjointSchedule_iff]
    intro p _ hp
    exact absurd hp (lt_irrefl 0)
  by_cases hk : k ≤ Nat.card (Edge Q)
  swap
  · have hfp_empty : ¬ (failurePatterns Q k).Nonempty := by
      rintro ⟨a, ha⟩
      have ha_card := mem_failurePatterns.1 ha
      let inst : Fintype (Edge Q) := Fintype.ofFinite (Edge Q)
      have hle : a.card ≤ (@Finset.univ (Edge Q) inst).card := Finset.card_le_univ a
      rw [Finset.card_univ, ← @Nat.card_eq_fintype_card (Edge Q) inst, ha_card] at hle
      exact hk hle
    have hwc_zero : ∀ y, worstCaseRateObj G k y = 0 := fun y ↦ by
      rw [worstCaseRateObj_def, dite_eq_right hfp_empty]
    refine ⟨0, ⟨isFeasibleSchedule_zero G, fun y _ ↦ ?_⟩, hzero_disj⟩
    rw [hwc_zero, hwc_zero]
  obtain ⟨M, P, F, hP_path, hP_disj, hF_sep, hF_card⟩ :=
    TauCeti.exists_paths_arrowSeparator_card_eq (Q := Q) (sourceNode_ne_destNode N)
  let sp : Fin M → SimplePath Q := fun i ↦ ⟨P i, hP_path i⟩
  have hsp_inj : Function.Injective sp := fun i j hij ↦
    TauCeti.injective_of_pairwise_disjoint_arrows (sourceNode_ne_destNode N) hP_disj
      (congrArg SimplePath.walk hij)
  rcases le_or_gt M k with hMk | hkM
  · let _ : Fintype (Edge Q) := Fintype.ofFinite (Edge Q)
    have hle_univ : k ≤ Fintype.card (Edge Q) := by
      rw [← Nat.card_eq_fintype_card]
      exact hk
    obtain ⟨a, hFa, ha_card⟩ := Finset.exists_superset_card_eq (hF_card.symm ▸ hMk) hle_univ
    have hub_zero : ∀ y, unblockedRate G a y = 0 := fun y ↦ by
      rw [unblockedRate_def]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hhit : ¬ ∀ e ∈ p.walk.arrows, e ∉ a := fun h ↦
        hF_sep (reachableWithout_def.2 ⟨p.walk, fun e he heF ↦ h e he (hFa heF)⟩)
      exact ite_eq_right hhit
    refine ⟨0, ⟨isFeasibleSchedule_zero G, fun y _ ↦ ?_⟩, hzero_disj⟩
    have hy_le : worstCaseRateObj G k y ≤ 0 := (worstCaseRateObj_le ha_card).trans_eq (hub_zero y)
    exact hy_le.trans (worstCaseRateObj_nonneg G k fun _ ↦ le_rfl)
  · have hM_pos : 0 < M := by omega
    have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM_pos
    let i₀ : Fin M := ⟨0, hM_pos⟩
    obtain ⟨⟨u₀, v₀, e₀⟩, _⟩ := List.exists_mem_of_ne_nil _ (sp i₀).arrows_ne_nil
    have hm_pos : 0 < m := hm e₀ ▸ G.cap_pos e₀
    let x : SimplePath Q → ℝ := fun p ↦ if ∃ i : Fin M, sp i = p then (1 : ℝ) / M else 0
    have hx_nonneg : ∀ p, 0 ≤ x p := fun p ↦ by
      dsimp [x]
      split_ifs <;> positivity
    have hx_at : ∀ i : Fin M, x (sp i) = 1 / (M : ℝ) := fun i ↦ by
      dsimp [x]
      exact ite_eq_left ⟨i, rfl⟩
    have hx_sum : ∑ p : SimplePath Q, x p = 1 := by
      have hsub : Finset.univ.image sp ⊆ (Finset.univ : Finset (SimplePath Q)) :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun i _ j _ hij ↦ hsp_inj hij)]
        simp only [hx_at, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, one_div]
        exact mul_inv_cancel₀ hM_real_pos.ne'
      · intro p _ hp
        dsimp [x]
        exact ite_eq_right fun ⟨i, hi⟩ ↦ hp (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)
    have hx_feas : IsFeasibleSchedule G x :=
      (isFeasibleSchedule_iff_sum_le_one_of_const_cap G hm x).2 ⟨hx_nonneg, hx_sum.le⟩
    have hx_disj : IsEdgeDisjointSchedule x := by
      rw [isEdgeDisjointSchedule_iff]
      intro p q hp hq hpq
      dsimp [x] at hp hq
      have hp_ex : ∃ i : Fin M, sp i = p := by
        by_contra h
        rw [ite_eq_right h] at hp
        exact lt_irrefl 0 hp
      have hq_ex : ∃ j : Fin M, sp j = q := by
        by_contra h
        rw [ite_eq_right h] at hq
        exact lt_irrefl 0 hq
      obtain ⟨i, rfl⟩ := hp_ex
      obtain ⟨j, rfl⟩ := hq_ex
      exact hP_disj (fun hij ↦ hpq (congrArg sp hij))
    have hx_lb : m * ((M : ℝ) - k) / M ≤ worstCaseRateObj G k x := by
      rw [le_worstCaseRateObj_iff hk]
      intro a ha_card
      let B : Finset (Fin M) := Finset.univ.filter fun i ↦ ∀ e ∈ (sp i).walk.arrows, e ∉ a
      have hBc_le : Bᶜ.card ≤ k := by
        have hhit : ∀ i ∈ Bᶜ, ∃ e ∈ (sp i).walk.arrows, e ∈ a := by
          intro i hi
          have hi_not : i ∉ B := Finset.mem_compl.1 hi
          have hnot : ¬ ∀ e ∈ (sp i).walk.arrows, e ∉ a :=
            fun h ↦ hi_not (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
          push Not at hnot
          exact hnot
        choose g hg_arr hg_a using fun i : ↥Bᶜ ↦ hhit i.1 i.2
        have hcard_le : (Finset.univ : Finset ↥Bᶜ).card ≤ a.card := by
          refine Finset.card_le_card_of_injOn (fun i ↦ g i) (fun i _ ↦ hg_a i) ?_
          intro i _ j _ hij
          dsimp only at hij
          by_contra hne
          have hdisj := hP_disj (fun h ↦ hne (Subtype.ext h))
          exact hdisj (hg_arr i) (hij ▸ hg_arr j)
        rw [Finset.card_univ, Fintype.card_coe] at hcard_le
        exact hcard_le.trans_eq ha_card
      have hB_lb : (M : ℝ) - k ≤ B.card := by
        have hsumB := Finset.card_add_card_compl B
        rw [Fintype.card_fin] at hsumB
        have hnat : M - k ≤ B.card := by omega
        have hle := Nat.cast_le (α := ℝ).2 hnat
        rw [Nat.cast_sub hkM.le] at hle
        exact hle
      have hub_eq : unblockedRate G a x = (B.card : ℝ) * (m / M) := by
        rw [unblockedRate_def]
        have hsub : Finset.univ.image sp ⊆ (Finset.univ : Finset (SimplePath Q)) :=
          Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun i _ j _ hij ↦ hsp_inj hij)]
          have hsimp : (∑ i : Fin M, @ite ℝ (∀ e ∈ (sp i).walk.arrows, e ∉ a)
              (Classical.propDecidable _) (x (sp i) * pathCap G (sp i)) 0) =
              ∑ i : Fin M, @ite ℝ (i ∈ B) (Classical.propDecidable _) (m / M) 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : ∀ e ∈ (sp i).walk.arrows, e ∉ a
            · have hiB : i ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
              rw [ite_eq_left hi, ite_eq_left hiB, hx_at i, pathCap_eq_const G hm]
              ring
            · have hiB : i ∉ B := fun h ↦ hi (Finset.mem_filter.1 h).2
              rw [ite_eq_right hi, ite_eq_right hiB]
          obtain ⟨B', hB'_mem, hsum_B'⟩ := sum_ite_const_zero_eq Finset.univ
            (fun i : Fin M ↦ i ∈ B) (fun _ ↦ Classical.propDecidable _) (m / M)
          have hB'_eq : B' = B := by
            ext i
            simp [hB'_mem]
          rw [hsimp, hsum_B', hB'_eq]
        · intro p _ hp
          have hxp : x p = 0 := by
            dsimp [x]
            exact ite_eq_right fun ⟨i, hi⟩ ↦ hp (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)
          split_ifs <;> simp [hxp]
      rw [hub_eq]
      calc m * ((M : ℝ) - k) / M = ((M : ℝ) - k) * (m / M) := by ring
        _ ≤ (B.card : ℝ) * (m / M) :=
          mul_le_mul_of_nonneg_right hB_lb (div_nonneg hm_pos.le hM_real_pos.le)
    refine ⟨x, ⟨hx_feas, fun y hy ↦ ?_⟩, hx_disj⟩
    exact (worstCaseRateObj_le_of_separator G hm hkM hF_card hF_sep hy).trans hx_lb

end EqualCapTheorem

/-! ### 5. Erratum 1: concrete `N = 12` counterexample to Appendix A's Algorithm 2 (`L2_alg`) -/

section Erratum1

/-- Directed adjacency indicator for the 12-relay (`Fin 14`), 21-edge unit-capacity network
refuting Appendix A's Algorithm 2 (`L2_alg`). -/
@[expose] def erratum1Adj (u v : Fin 14) : Bool :=
  match u.val, v.val with
  | 0, 1 | 0, 2 | 0, 3 => true
  | 1, 4 | 1, 6 | 2, 4 | 2, 5 | 3, 5 | 3, 6 => true
  | 4, 7 | 5, 8 | 6, 9 => true
  | 7, 10 | 7, 11 | 8, 11 | 8, 12 | 9, 12 | 9, 10 => true
  | 10, 13 | 11, 13 | 12, 13 => true
  | _, _ => false

/-- Definitional formula for `erratum1Adj`. -/
theorem erratum1Adj_def (u v : Fin 14) :
    erratum1Adj u v =
      match u.val, v.val with
      | 0, 1 | 0, 2 | 0, 3 => true
      | 1, 4 | 1, 6 | 2, 4 | 2, 5 | 3, 5 | 3, 6 => true
      | 4, 7 | 5, 8 | 6, 9 => true
      | 7, 10 | 7, 11 | 8, 11 | 8, 12 | 9, 12 | 9, 10 => true
      | 10, 13 | 11, 13 | 12, 13 => true
      | _, _ => false := rfl

/-- Arrow family on `Fin 14` (`N = 12`) for the Algorithm 2 counterexample, with at most one
directed edge between any pair of vertices. -/
@[expose] def erratum1Q (u v : Fin 14) : Type :=
  PLift (erratum1Adj u v = true)

/-- Definitional formula for `erratum1Q`. -/
theorem erratum1Q_def (u v : Fin 14) : erratum1Q u v = PLift (erratum1Adj u v = true) := rfl

scoped instance instSubsingletonErratum1Q (u v : Fin 14) : Subsingleton (erratum1Q u v) :=
  ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

scoped instance instFiniteErratum1Q (u v : Fin 14) : Finite (erratum1Q u v) :=
  Finite.of_subsingleton

/-- Unit-capacity, zero-blockage-probability `FD121Network` over `erratum1Q`. -/
@[expose] def erratum1Net : FD121Network erratum1Q where
  cap := fun _ _ _ ↦ 1
  cap_pos := fun _ _ _ ↦ zero_lt_one
  blockProb := fun _ _ _ ↦ 0
  blockProb_nonneg := fun _ _ _ ↦ le_rfl
  blockProb_le_one := fun _ _ _ ↦ zero_le_one

/-- Definitional formula for `erratum1Net`. -/
theorem erratum1Net_def :
    erratum1Net =
      { cap := fun _ _ _ ↦ 1
        cap_pos := fun _ _ _ ↦ zero_lt_one
        blockProb := fun _ _ _ ↦ 0
        blockProb_nonneg := fun _ _ _ ↦ le_rfl
        blockProb_le_one := fun _ _ _ ↦ zero_le_one } := rfl

private def mkErratum1Edge {u v : Fin 14} (h : erratum1Adj u v = true) : erratum1Q u v := ⟨h⟩

private def mkErratum1EdgeSrc {v : Fin 14} (h : erratum1Adj 0 v = true) :
    erratum1Q (sourceNode 12) v := ⟨h⟩

private def mkErratum1EdgeDst {u : Fin 14} (h : erratum1Adj u 13 = true) :
    erratum1Q u (destNode 12) := ⟨h⟩

private def mkErratum1Path5 {a b c d : Fin 14}
    (h1 : erratum1Adj 0 a = true := by decide)
    (h2 : erratum1Adj a b = true := by decide)
    (h3 : erratum1Adj b c = true := by decide)
    (h4 : erratum1Adj c d = true := by decide)
    (h5 : erratum1Adj d 13 = true := by decide)
    (hnodup : ([0, a, b, c, d, 13] : List (Fin 14)).Nodup := by decide) :
    SimplePath erratum1Q where
  walk := (((((ArrowWalk.nil (sourceNode 12)).cons (mkErratum1EdgeSrc h1)).cons
    (mkErratum1Edge h2)).cons (mkErratum1Edge h3)).cons (mkErratum1Edge h4)).cons
    (mkErratum1EdgeDst h5)
  isPath := by
    rw [ArrowWalk.isPath_def]
    simp only [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
      List.cons_append]
    exact hnodup

private lemma mkErratum1Path5_pairs {a b c d : Fin 14}
    (h1 : erratum1Adj 0 a = true) (h2 : erratum1Adj a b = true)
    (h3 : erratum1Adj b c = true) (h4 : erratum1Adj c d = true)
    (h5 : erratum1Adj d 13 = true)
    (hnodup : ([0, a, b, c, d, 13] : List (Fin 14)).Nodup) :
    (mkErratum1Path5 h1 h2 h3 h4 h5 hnodup).walk.arrows.map (fun e ↦ (e.1, e.2.1)) =
      [(0, a), (a, b), (b, c), (c, d), (d, 13)] := by
  simp only [mkErratum1Path5, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil]
  rfl

/-- First active path `0 → 1 → 6 → 9 → 10 → 13` in `erratum1Q`. -/
def erratum1Path1 : SimplePath erratum1Q :=
  mkErratum1Path5 (a := 1) (b := 6) (c := 9) (d := 10)

/-- Second active path `0 → 1 → 4 → 7 → 11 → 13` in `erratum1Q`. -/
def erratum1Path2 : SimplePath erratum1Q :=
  mkErratum1Path5 (a := 1) (b := 4) (c := 7) (d := 11)

/-- Third active path `0 → 2 → 4 → 7 → 10 → 13` in `erratum1Q`. -/
def erratum1Path3 : SimplePath erratum1Q :=
  mkErratum1Path5 (a := 2) (b := 4) (c := 7) (d := 10)

/-- Fourth active path `0 → 2 → 5 → 8 → 11 → 13` in `erratum1Q`. -/
def erratum1Path4 : SimplePath erratum1Q :=
  mkErratum1Path5 (a := 2) (b := 5) (c := 8) (d := 11)

/-- Fifth active path `0 → 3 → 5 → 8 → 12 → 13` in `erratum1Q`. -/
def erratum1Path5 : SimplePath erratum1Q :=
  mkErratum1Path5 (a := 3) (b := 5) (c := 8) (d := 12)

/-- Sixth active path `0 → 3 → 6 → 9 → 12 → 13` in `erratum1Q`. -/
def erratum1Path6 : SimplePath erratum1Q :=
  mkErratum1Path5 (a := 3) (b := 6) (c := 9) (d := 12)

/-- Optimal fractional schedule `x^*` activating `erratum1Path1` through `erratum1Path6` for `1/6`
each. -/
noncomputable def erratum1OptimalSchedule (p : SimplePath erratum1Q) : ℝ :=
  @ite ℝ (p = erratum1Path1 ∨ p = erratum1Path2 ∨ p = erratum1Path3 ∨
      p = erratum1Path4 ∨ p = erratum1Path5 ∨ p = erratum1Path6)
    (Classical.propDecidable _) (1 / 6) 0

private def erratum1SixPairs : Fin 6 → List (Fin 14 × Fin 14)
  | 0 => [(0, 1), (1, 6), (6, 9), (9, 10), (10, 13)]
  | 1 => [(0, 1), (1, 4), (4, 7), (7, 11), (11, 13)]
  | 2 => [(0, 2), (2, 4), (4, 7), (7, 10), (10, 13)]
  | 3 => [(0, 2), (2, 5), (5, 8), (8, 11), (11, 13)]
  | 4 => [(0, 3), (3, 5), (5, 8), (8, 12), (12, 13)]
  | 5 => [(0, 3), (3, 6), (6, 9), (9, 12), (12, 13)]

private def erratum1SixPath : Fin 6 → SimplePath erratum1Q
  | 0 => erratum1Path1
  | 1 => erratum1Path2
  | 2 => erratum1Path3
  | 3 => erratum1Path4
  | 4 => erratum1Path5
  | 5 => erratum1Path6

private lemma erratum1SixPath_inj : Function.Injective erratum1SixPath := by
  intro i j hij
  have hv := congrArg (fun p ↦ p.walk.vertices) hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd hv (by decide)

private lemma mem_arrows_iff_pair_mem (p : SimplePath erratum1Q) (e : Edge erratum1Q) :
    e ∈ p.walk.arrows ↔ (e.1, e.2.1) ∈ p.walk.arrows.map (fun a ↦ (a.1, a.2.1)) := by
  constructor
  · intro he
    exact List.mem_map.2 ⟨e, he, rfl⟩
  · intro h
    rcases List.mem_map.1 h with ⟨a, ha, heq⟩
    rcases e with ⟨u, v, eu⟩
    rcases a with ⟨u', v', ea⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hsub : ea = eu := Subsingleton.elim _ _
    subst hsub
    exact ha

private lemma erratum1SixPath_pairs (i : Fin 6) :
    (erratum1SixPath i).walk.arrows.map (fun a ↦ (a.1, a.2.1)) = erratum1SixPairs i := by
  fin_cases i <;>
    simp [erratum1SixPath, erratum1Path1, erratum1Path2, erratum1Path3,
      erratum1Path4, erratum1Path5, erratum1Path6, mkErratum1Path5_pairs, erratum1SixPairs]

private lemma erratum1_edge_hits_le_two (e : Edge erratum1Q) :
    (Finset.univ.filter fun i : Fin 6 ↦ e ∈ (erratum1SixPath i).walk.arrows).card ≤ 2 := by
  have hdec : ∀ (u v : Fin 14), erratum1Adj u v = true →
      (Finset.univ.filter fun i : Fin 6 ↦ (u, v) ∈ erratum1SixPairs i).card ≤ 2 := by
    decide
  rcases e with ⟨u, v, ⟨huv⟩⟩
  have hfilt : (Finset.univ.filter fun i : Fin 6 ↦
        (⟨u, v, ⟨huv⟩⟩ : Edge erratum1Q) ∈ (erratum1SixPath i).walk.arrows) =
      Finset.univ.filter fun i : Fin 6 ↦ (u, v) ∈ erratum1SixPairs i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_arrows_iff_pair_mem, erratum1SixPath_pairs]
  rw [hfilt]
  exact hdec u v huv

private def pairsDisjoint (l₁ l₂ : List (Fin 14 × Fin 14)) : Bool :=
  l₁.all fun p ↦ !l₂.contains p

private lemma pairsDisjoint_eq_true_iff (l₁ l₂ : List (Fin 14 × Fin 14)) :
    pairsDisjoint l₁ l₂ = true ↔ List.Disjoint l₁ l₂ := by
  simp [pairsDisjoint, List.Disjoint]

private lemma erratum1_disj_triple_false :
    ∀ i j k : Fin 6, i ≠ j → j ≠ k → i ≠ k →
      ¬ (pairsDisjoint (erratum1SixPairs i) (erratum1SixPairs j) = true ∧
         pairsDisjoint (erratum1SixPairs i) (erratum1SixPairs k) = true ∧
         pairsDisjoint (erratum1SixPairs j) (erratum1SixPairs k) = true) := by
  decide

private lemma erratum1_adj_zero_iff (w : Fin 14) :
    erratum1Adj 0 w = true → w = 1 ∨ w = 2 ∨ w = 3 := by
  decide +revert

private lemma erratum1_three_disj_pairs :
    ∀ a b : Fin 3, a ≠ b →
      let p : Fin 3 → List (Fin 14 × Fin 14) := fun
        | 0 => [(0, 1), (1, 4), (4, 7), (7, 10), (10, 13)]
        | 1 => [(0, 2), (2, 5), (5, 8), (8, 11), (11, 13)]
        | 2 => [(0, 3), (3, 6), (6, 9), (9, 12), (12, 13)]
      pairsDisjoint (p a) (p b) = true := by
  decide

private lemma erratum1_p03_disjoint :
    List.Disjoint (erratum1SixPairs 0) (erratum1SixPairs 3) :=
  (pairsDisjoint_eq_true_iff _ _).1 (by decide)

private lemma erratum1OptimalSchedule_mem_activePaths_iff (p : SimplePath erratum1Q) :
    p ∈ activePaths erratum1OptimalSchedule ↔ ∃ i : Fin 6, erratum1SixPath i = p := by
  rw [mem_activePaths]
  constructor
  · intro hp
    by_contra hnot
    have hfalse : ¬ (p = erratum1Path1 ∨ p = erratum1Path2 ∨ p = erratum1Path3 ∨
        p = erratum1Path4 ∨ p = erratum1Path5 ∨ p = erratum1Path6) := by
      rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hnot ⟨0, rfl⟩
      · exact hnot ⟨1, rfl⟩
      · exact hnot ⟨2, rfl⟩
      · exact hnot ⟨3, rfl⟩
      · exact hnot ⟨4, rfl⟩
      · exact hnot ⟨5, rfl⟩
    have h0 : erratum1OptimalSchedule p = 0 := by
      dsimp [erratum1OptimalSchedule]
      exact ite_eq_right hfalse
    rw [h0] at hp
    exact lt_irrefl 0 hp
  · rintro ⟨i, rfl⟩
    have htrue : erratum1SixPath i = erratum1Path1 ∨ erratum1SixPath i = erratum1Path2 ∨
        erratum1SixPath i = erratum1Path3 ∨ erratum1SixPath i = erratum1Path4 ∨
        erratum1SixPath i = erratum1Path5 ∨ erratum1SixPath i = erratum1Path6 := by
      fin_cases i <;> simp [erratum1SixPath]
    have h16 : erratum1OptimalSchedule (erratum1SixPath i) = 1 / 6 := by
      dsimp [erratum1OptimalSchedule]
      exact ite_eq_left htrue
    rw [h16]
    norm_num

private lemma erratum1OptimalSchedule_feasible :
    IsFeasibleSchedule erratum1Net erratum1OptimalSchedule := by
  have hcap : ∀ ⦃u v⦄ (e : erratum1Q u v), erratum1Net.cap e = 1 := fun _ _ _ ↦ rfl
  rw [isFeasibleSchedule_iff_sum_le_one_of_const_cap erratum1Net hcap]
  constructor
  · intro p
    dsimp [erratum1OptimalSchedule]
    split_ifs <;> norm_num
  · classical
    have hsub : Finset.univ.image erratum1SixPath ⊆
        (Finset.univ : Finset (SimplePath erratum1Q)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun i _ j _ hij ↦ erratum1SixPath_inj hij)]
      have hval : ∀ i : Fin 6, erratum1OptimalSchedule (erratum1SixPath i) = 1 / 6 := fun i ↦ by
        dsimp [erratum1OptimalSchedule]
        have htrue : erratum1SixPath i = erratum1Path1 ∨ erratum1SixPath i = erratum1Path2 ∨
            erratum1SixPath i = erratum1Path3 ∨ erratum1SixPath i = erratum1Path4 ∨
            erratum1SixPath i = erratum1Path5 ∨ erratum1SixPath i = erratum1Path6 := by
          fin_cases i <;> simp [erratum1SixPath]
        exact ite_eq_left htrue
      simp [hval]
    · intro p _ hp
      dsimp [erratum1OptimalSchedule]
      refine ite_eq_right ?_
      rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hp (Finset.mem_image.2 ⟨0, Finset.mem_univ 0, rfl⟩)
      · exact hp (Finset.mem_image.2 ⟨1, Finset.mem_univ 1, rfl⟩)
      · exact hp (Finset.mem_image.2 ⟨2, Finset.mem_univ 2, rfl⟩)
      · exact hp (Finset.mem_image.2 ⟨3, Finset.mem_univ 3, rfl⟩)
      · exact hp (Finset.mem_image.2 ⟨4, Finset.mem_univ 4, rfl⟩)
      · exact hp (Finset.mem_image.2 ⟨5, Finset.mem_univ 5, rfl⟩)

private lemma erratum1_edge_card : Nat.card (Edge erratum1Q) = 21 := by
  let _ : Fintype (Edge erratum1Q) := Fintype.ofFinite (Edge erratum1Q)
  have hbij : Edge erratum1Q ≃ {p : Fin 14 × Fin 14 // erratum1Adj p.1 p.2 = true} :=
    { toFun := fun e ↦ ⟨(e.1, e.2.1), e.2.2.down⟩
      invFun := fun p ↦ ⟨p.1.1, p.1.2, ⟨p.2⟩⟩
      left_inv := fun ⟨_, _, ⟨_⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

private lemma erratum1_cut1_sep :
    let F : Finset (Edge erratum1Q) :=
      {⟨0, 1, (⟨rfl⟩ : erratum1Q 0 1)⟩,
       ⟨0, 2, (⟨rfl⟩ : erratum1Q 0 2)⟩,
       ⟨0, 3, (⟨rfl⟩ : erratum1Q 0 3)⟩}
    F.card = 3 ∧ ¬ ReachableWithout (F : Set (Edge erratum1Q)) (sourceNode 12) (destNode 12) := by
  classical
  dsimp only
  let e1 : Edge erratum1Q := ⟨0, 1, (⟨rfl⟩ : erratum1Q 0 1)⟩
  let e2 : Edge erratum1Q := ⟨0, 2, (⟨rfl⟩ : erratum1Q 0 2)⟩
  let e3 : Edge erratum1Q := ⟨0, 3, (⟨rfl⟩ : erratum1Q 0 3)⟩
  let F : Finset (Edge erratum1Q) := {e1, e2, e3}
  have h12 : e1 ≠ e2 := fun h ↦ by
    have hv : (1 : Fin 14) = 2 := congrArg (fun a : Edge erratum1Q ↦ a.2.1) h
    omega
  have h13 : e1 ≠ e3 := fun h ↦ by
    have hv : (1 : Fin 14) = 3 := congrArg (fun a : Edge erratum1Q ↦ a.2.1) h
    omega
  have h23 : e2 ≠ e3 := fun h ↦ by
    have hv : (2 : Fin 14) = 3 := congrArg (fun a : Edge erratum1Q ↦ a.2.1) h
    omega
  have hF_card : F.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.2 h23
    · simp [h12, h13]
  refine ⟨hF_card, fun hreach ↦ ?_⟩
  have hdest : destNode 12 ∈ ({sourceNode 12} : Set (Fin 14)) := by
    refine hreach.mem_of_mem (Set.mem_singleton _) fun v w e hv he ↦ ?_
    rw [Set.mem_singleton_iff] at hv
    subst hv
    change (⟨0, w, e⟩ : Edge erratum1Q) ∉ (F : Set (Edge erratum1Q)) at he
    rcases erratum1_adj_zero_iff w e.down with rfl | rfl | rfl
    · have hmem : (⟨0, 1, e⟩ : Edge erratum1Q) ∈ F := by
        have hsub : e = (⟨rfl⟩ : erratum1Q 0 1) := Subsingleton.elim _ _
        rw [hsub]
        exact Finset.mem_insert_self _ _
      exact False.elim (he hmem)
    · have hmem : (⟨0, 2, e⟩ : Edge erratum1Q) ∈ F := by
        have hsub : e = (⟨rfl⟩ : erratum1Q 0 2) := Subsingleton.elim _ _
        rw [hsub]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      exact False.elim (he hmem)
    · have hmem : (⟨0, 3, e⟩ : Edge erratum1Q) ∈ F := by
        have hsub : e = (⟨rfl⟩ : erratum1Q 0 3) := Subsingleton.elim _ _
        rw [hsub]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact False.elim (he hmem)
  exact (sourceNode_ne_destNode 12).symm hdest

private lemma erratum1_optimal_of_k (k : ℕ) (hk1 : k = 1 ∨ k = 2) :
    IsOptimalWorstCaseRate erratum1Net k erratum1OptimalSchedule ∧
      optimalWorstCaseRate erratum1Net k = (3 - (k : ℝ)) / 3 := by
  classical
  have hk_le : k ≤ Nat.card (Edge erratum1Q) := by
    rw [erratum1_edge_card]
    rcases hk1 with rfl | rfl <;> omega
  have hcap : ∀ ⦃u v⦄ (e : erratum1Q u v), erratum1Net.cap e = 1 := fun _ _ _ ↦ rfl
  obtain ⟨hF_card, hF_sep⟩ := erratum1_cut1_sep
  have hk3 : k < 3 := by rcases hk1 with rfl | rfl <;> omega
  have hlb : (3 - (k : ℝ)) / 3 ≤ worstCaseRateObj erratum1Net k erratum1OptimalSchedule := by
    rw [le_worstCaseRateObj_iff hk_le]
    intro a ha_card
    let hitSet : Finset (Fin 6) :=
      Finset.univ.filter fun i ↦ ∃ e ∈ (erratum1SixPath i).walk.arrows, e ∈ a
    have hhit_card : hitSet.card ≤ 2 * k := by
      have hsub : hitSet ⊆ a.biUnion
          (fun e ↦ Finset.univ.filter fun i : Fin 6 ↦ e ∈ (erratum1SixPath i).walk.arrows) := by
        intro i hi
        obtain ⟨e, he_arr, he_a⟩ := (Finset.mem_filter.1 hi).2
        exact Finset.mem_biUnion.2 ⟨e, he_a, Finset.mem_filter.2 ⟨Finset.mem_univ i, he_arr⟩⟩
      calc hitSet.card
          ≤ (a.biUnion (fun e ↦ Finset.univ.filter fun i : Fin 6 ↦
              e ∈ (erratum1SixPath i).walk.arrows)).card := Finset.card_le_card hsub
        _ ≤ ∑ e ∈ a, (Finset.univ.filter fun i : Fin 6 ↦
              e ∈ (erratum1SixPath i).walk.arrows).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ a, 2 := Finset.sum_le_sum fun e _ ↦ erratum1_edge_hits_le_two e
        _ = a.card * 2 := by simp
        _ = 2 * k := by rw [ha_card]; ring
    let survSet : Finset (Fin 6) := hitSetᶜ
    have hsurv_lb : 6 - 2 * k ≤ survSet.card := by
      have hsum := Finset.card_add_card_compl hitSet
      rw [Fintype.card_fin] at hsum
      dsimp [survSet]
      omega
    have hsub : Finset.univ.image erratum1SixPath ⊆
        (Finset.univ : Finset (SimplePath erratum1Q)) := Finset.subset_univ _
    have hterm_nonneg : ∀ p : SimplePath erratum1Q,
        0 ≤ @ite ℝ (∀ e ∈ p.walk.arrows, e ∉ a) (Classical.propDecidable _)
          (erratum1OptimalSchedule p * pathCap erratum1Net p) 0 := by
      intro p
      split_ifs
      · exact mul_nonneg (erratum1OptimalSchedule_feasible.1 p) (pathCap_pos erratum1Net p).le
      · exact le_rfl
    have hterm_ge : ∀ i ∈ survSet, (1 / 6 : ℝ) ≤
        @ite ℝ (∀ e ∈ (erratum1SixPath i).walk.arrows, e ∉ a) (Classical.propDecidable _)
          (erratum1OptimalSchedule (erratum1SixPath i) *
            pathCap erratum1Net (erratum1SixPath i)) 0 := by
      intro i hi
      have hi' : ∀ e ∈ (erratum1SixPath i).walk.arrows, e ∉ a := fun e he hea ↦
        (Finset.mem_compl.1 hi) (Finset.mem_filter.2 ⟨Finset.mem_univ i, e, he, hea⟩)
      rw [ite_eq_left hi', pathCap_eq_const erratum1Net hcap]
      have hval : erratum1OptimalSchedule (erratum1SixPath i) = 1 / 6 := by
        dsimp [erratum1OptimalSchedule]
        have htrue : erratum1SixPath i = erratum1Path1 ∨ erratum1SixPath i = erratum1Path2 ∨
            erratum1SixPath i = erratum1Path3 ∨ erratum1SixPath i = erratum1Path4 ∨
            erratum1SixPath i = erratum1Path5 ∨ erratum1SixPath i = erratum1Path6 := by
          fin_cases i <;> simp [erratum1SixPath]
        exact ite_eq_left htrue
      rw [hval]
      norm_num
    rw [unblockedRate_def]
    calc (3 - (k : ℝ)) / 3
        = ((6 - 2 * k : ℕ) : ℝ) * (1 / 6) := by
            rcases hk1 with rfl | rfl <;> norm_num
      _ ≤ (survSet.card : ℝ) * (1 / 6) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 hsurv_lb) (by norm_num)
      _ = ∑ _i ∈ survSet, (1 / 6 : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ survSet, @ite ℝ (∀ e ∈ (erratum1SixPath i).walk.arrows, e ∉ a)
            (Classical.propDecidable _)
            (erratum1OptimalSchedule (erratum1SixPath i) *
              pathCap erratum1Net (erratum1SixPath i)) 0 :=
            Finset.sum_le_sum hterm_ge
      _ ≤ ∑ i : Fin 6, @ite ℝ (∀ e ∈ (erratum1SixPath i).walk.arrows, e ∉ a)
            (Classical.propDecidable _)
            (erratum1OptimalSchedule (erratum1SixPath i) *
              pathCap erratum1Net (erratum1SixPath i)) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ ↦ hterm_nonneg (erratum1SixPath i))
      _ = ∑ p ∈ Finset.univ.image erratum1SixPath,
            @ite ℝ (∀ e ∈ p.walk.arrows, e ∉ a) (Classical.propDecidable _)
              (erratum1OptimalSchedule p * pathCap erratum1Net p) 0 :=
            (Finset.sum_image (f := fun p ↦
              @ite ℝ (∀ e ∈ p.walk.arrows, e ∉ a) (Classical.propDecidable _)
                (erratum1OptimalSchedule p * pathCap erratum1Net p) 0)
              (fun i _ j _ hij ↦ erratum1SixPath_inj hij)).symm
      _ ≤ ∑ p : SimplePath erratum1Q,
            @ite ℝ (∀ e ∈ p.walk.arrows, e ∉ a) (Classical.propDecidable _)
              (erratum1OptimalSchedule p * pathCap erratum1Net p) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ ↦ hterm_nonneg p)
  have hub_all : ∀ y, IsFeasibleSchedule erratum1Net y →
      worstCaseRateObj erratum1Net k y ≤ (3 - (k : ℝ)) / 3 := by
    intro y hy
    simpa using worstCaseRateObj_le_of_separator erratum1Net hcap hk3 hF_card hF_sep hy
  have hopt : IsOptimalWorstCaseRate erratum1Net k erratum1OptimalSchedule :=
    ⟨erratum1OptimalSchedule_feasible, fun y hy ↦ (hub_all y hy).trans hlb⟩
  have hval : worstCaseRateObj erratum1Net k erratum1OptimalSchedule = (3 - (k : ℝ)) / 3 :=
    le_antisymm (hub_all _ erratum1OptimalSchedule_feasible) hlb
  exact ⟨hopt, hval.symm ▸ (worstCaseRateObj_eq_optimalWorstCaseRate hopt).symm⟩

/-- Every edge-disjoint subset `S' ⊆ activePaths erratum1OptimalSchedule` has cardinality at most
`2`. -/
theorem erratum1_card_edgeDisjoint_subset_le_two (S' : Finset (SimplePath erratum1Q))
    (hS' : S' ⊆ activePaths erratum1OptimalSchedule)
    (hdisj : ∀ p ∈ S', ∀ q ∈ S', p ≠ q → p.walk.arrows.Disjoint q.walk.arrows) :
    S'.card ≤ 2 := by
  classical
  by_contra hgt
  have h3 : 3 ≤ S'.card := by omega
  obtain ⟨p, hp, q, hq, r, hr, hpq, hqr, hpr⟩ :
      ∃ p ∈ S', ∃ q ∈ S', ∃ r ∈ S', p ≠ q ∧ q ≠ r ∧ p ≠ r := by
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < S'.card)
    have hcard1 : 2 ≤ (S'.erase p).card := by
      rw [Finset.card_erase_of_mem hp]
      omega
    obtain ⟨q, hq'⟩ := Finset.card_pos.1 (by omega : 0 < (S'.erase p).card)
    have hqp : q ≠ p := (Finset.mem_erase.1 hq').1
    have hq : q ∈ S' := (Finset.mem_erase.1 hq').2
    have hcard2 : 1 ≤ ((S'.erase p).erase q).card := by
      rw [Finset.card_erase_of_mem hq']
      omega
    obtain ⟨r, hr''⟩ := Finset.card_pos.1 (by omega : 0 < ((S'.erase p).erase q).card)
    have hrq : r ≠ q := (Finset.mem_erase.1 hr'').1
    have hr' := Finset.mem_erase.1 hr''
    have hrp : r ≠ p := (Finset.mem_erase.1 hr'.2).1
    have hr : r ∈ S' := (Finset.mem_erase.1 hr'.2).2
    exact ⟨p, hp, q, hq, r, hr, hqp.symm, hrq.symm, hrp.symm⟩
  obtain ⟨i, rfl⟩ := (erratum1OptimalSchedule_mem_activePaths_iff p).1 (hS' hp)
  obtain ⟨j, rfl⟩ := (erratum1OptimalSchedule_mem_activePaths_iff q).1 (hS' hq)
  obtain ⟨l, rfl⟩ := (erratum1OptimalSchedule_mem_activePaths_iff r).1 (hS' hr)
  have hij : i ≠ j := fun h ↦ hpq (congrArg erratum1SixPath h)
  have hjl : j ≠ l := fun h ↦ hqr (congrArg erratum1SixPath h)
  have hil : i ≠ l := fun h ↦ hpr (congrArg erratum1SixPath h)
  have hdisj_pairs : ∀ a b : Fin 6,
      (erratum1SixPath a).walk.arrows.Disjoint (erratum1SixPath b).walk.arrows →
      List.Disjoint (erratum1SixPairs a) (erratum1SixPairs b) := by
    intro a b hab x hxa hxb
    rw [← erratum1SixPath_pairs a] at hxa
    rw [← erratum1SixPath_pairs b] at hxb
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hxa
    exact hab he ((mem_arrows_iff_pair_mem _ e).2 hxb)
  exact erratum1_disj_triple_false i j l hij hjl hil
    ⟨(pairsDisjoint_eq_true_iff _ _).2 (hdisj_pairs i j (hdisj _ hp _ hq hpq)),
     (pairsDisjoint_eq_true_iff _ _).2 (hdisj_pairs i l (hdisj _ hp _ hr hpr)),
     (pairsDisjoint_eq_true_iff _ _).2 (hdisj_pairs j l (hdisj _ hq _ hr hqr))⟩

/-- Non-vacuity witness for `erratum1Net`: unit capacities, zero blockages, `21` edges, `6`
active paths in `erratum1OptimalSchedule`, existence of `3` pairwise edge-disjoint simple paths in
`erratum1Q` (attaining the `3`-edge cut `{0 → 1, 0 → 2, 0 → 3}`), and optimality of
`erratum1OptimalSchedule` for both `k = 1` (`2/3`) and `k = 2` (`1/3`). -/
theorem erratum1_nonvacuous :
    (∀ ⦃u v⦄ (e : erratum1Q u v), erratum1Net.cap e = 1) ∧
    (∀ ⦃u v⦄ (e : erratum1Q u v), erratum1Net.blockProb e = 0) ∧
    Nat.card (Edge erratum1Q) = 21 ∧
    (activePaths erratum1OptimalSchedule).card = 6 ∧
    (∃ P : Fin 3 → SimplePath erratum1Q,
      Pairwise fun i j ↦ (P i).walk.arrows.Disjoint (P j).walk.arrows) ∧
    IsOptimalWorstCaseRate erratum1Net 1 erratum1OptimalSchedule ∧
    optimalWorstCaseRate erratum1Net 1 = 2 / 3 ∧
    IsOptimalWorstCaseRate erratum1Net 2 erratum1OptimalSchedule ∧
    optimalWorstCaseRate erratum1Net 2 = 1 / 3 := by
  classical
  have hact_card : (activePaths erratum1OptimalSchedule).card = 6 := by
    have heq : activePaths erratum1OptimalSchedule = Finset.univ.image erratum1SixPath := by
      ext p
      rw [erratum1OptimalSchedule_mem_activePaths_iff, Finset.mem_image]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
    rw [heq, Finset.card_image_of_injective _ erratum1SixPath_inj, Finset.card_univ,
      Fintype.card_fin]
  let q1 : SimplePath erratum1Q := mkErratum1Path5 (a := 1) (b := 4) (c := 7) (d := 10)
  let q2 : SimplePath erratum1Q := erratum1Path4
  let q3 : SimplePath erratum1Q := erratum1Path6
  have h3disj : ∃ P : Fin 3 → SimplePath erratum1Q,
      Pairwise fun i j ↦ (P i).walk.arrows.Disjoint (P j).walk.arrows := by
    let P : Fin 3 → SimplePath erratum1Q
      | 0 => q1
      | 1 => q2
      | 2 => q3
    refine ⟨P, fun i j hij e hei hej ↦ ?_⟩
    rw [mem_arrows_iff_pair_mem] at hei hej
    let p : Fin 3 → List (Fin 14 × Fin 14) := fun
      | 0 => [(0, 1), (1, 4), (4, 7), (7, 10), (10, 13)]
      | 1 => [(0, 2), (2, 5), (5, 8), (8, 11), (11, 13)]
      | 2 => [(0, 3), (3, 6), (6, 9), (9, 12), (12, 13)]
    have hmap : ∀ c : Fin 3, (P c).walk.arrows.map (fun a ↦ (a.1, a.2.1)) = p c := by
      intro c
      fin_cases c <;>
        simp [P, q1, q2, q3, erratum1Path4, erratum1Path6, mkErratum1Path5_pairs, p]
    rw [hmap i] at hei
    rw [hmap j] at hej
    exact (pairsDisjoint_eq_true_iff _ _).1 (erratum1_three_disj_pairs i j hij) hei hej
  obtain ⟨hopt1, hval1⟩ := erratum1_optimal_of_k 1 (Or.inl rfl)
  obtain ⟨hopt2, hval2⟩ := erratum1_optimal_of_k 2 (Or.inr rfl)
  norm_num at hval1 hval2
  exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, erratum1_edge_card, hact_card, h3disj,
    hopt1, hval1, hopt2, hval2⟩

private lemma erratum1_not_isEdgeDisjoint : ¬ IsEdgeDisjointSchedule erratum1OptimalSchedule := by
  rw [isEdgeDisjointSchedule_iff]
  intro h
  have h12 : erratum1Path1 ≠ erratum1Path2 := fun heq ↦ by
    have h01 : (0 : Fin 6) = 1 := erratum1SixPath_inj heq
    exact absurd h01 (by decide)
  have h1_pos : 0 < erratum1OptimalSchedule erratum1Path1 :=
    mem_activePaths.1 ((erratum1OptimalSchedule_mem_activePaths_iff _).2 ⟨0, rfl⟩)
  have h2_pos : 0 < erratum1OptimalSchedule erratum1Path2 :=
    mem_activePaths.1 ((erratum1OptimalSchedule_mem_activePaths_iff _).2 ⟨1, rfl⟩)
  have hdisj := h erratum1Path1 erratum1Path2 h1_pos h2_pos h12
  let e01 : Edge erratum1Q := ⟨0, 1, (⟨rfl⟩ : erratum1Q 0 1)⟩
  have he1 : e01 ∈ erratum1Path1.walk.arrows := by
    rw [mem_arrows_iff_pair_mem]
    change (0, 1) ∈ (erratum1SixPath 0).walk.arrows.map (fun a ↦ (a.1, a.2.1))
    rw [erratum1SixPath_pairs]
    decide
  have he2 : e01 ∈ erratum1Path2.walk.arrows := by
    rw [mem_arrows_iff_pair_mem]
    change (0, 1) ∈ (erratum1SixPath 1).walk.arrows.map (fun a ↦ (a.1, a.2.1))
    rw [erratum1SixPath_pairs]
    decide
  exact hdisj he1 he2

/-- Disproof of Appendix A's Algorithm 2 (`L2_alg`) at `k_ℓ = 2` on `erratum1Net`: the optimal
worst-case rate is `1/3 > 0`, attained by `erratum1OptimalSchedule`, which activates overlapping
paths, yet every edge-disjoint subset `S' ⊆ activePaths erratum1OptimalSchedule` has `S'.card ≤ 2`,
refuting the paper's claim `|S'| - k_ℓ > 0` and forcing the denominator `m * (|S'| - k_ℓ)` to be
nonpositive (and zero when `|S'| = 2`). -/
theorem erratum1_algorithm2_fails_k2 :
    0 < optimalWorstCaseRate erratum1Net 2 ∧
    optimalWorstCaseRate erratum1Net 2 = 1 / 3 ∧
    IsOptimalWorstCaseRate erratum1Net 2 erratum1OptimalSchedule ∧
    ¬ IsEdgeDisjointSchedule erratum1OptimalSchedule ∧
    ∀ S' : Finset (SimplePath erratum1Q),
      S' ⊆ activePaths erratum1OptimalSchedule →
      (∀ p ∈ S', ∀ q ∈ S', p ≠ q → p.walk.arrows.Disjoint q.walk.arrows) →
      S'.card ≤ 2 ∧ (S'.card : ℝ) - 2 ≤ 0 := by
  obtain ⟨hopt2, hval2⟩ := erratum1_optimal_of_k 2 (Or.inr rfl)
  norm_num at hval2
  refine ⟨by linarith, hval2, hopt2, erratum1_not_isEdgeDisjoint, fun S' hS' hdisj ↦ ?_⟩
  have hle2 := erratum1_card_edgeDisjoint_subset_le_two S' hS' hdisj
  have hreal : (S'.card : ℝ) - 2 ≤ 0 := by
    have h : (S'.card : ℝ) ≤ 2 := by exact_mod_cast hle2
    linarith
  exact ⟨hle2, hreal⟩

/-- Disproof of Appendix A's Algorithm 2 (`L2_alg`) at `k_ℓ = 1` on `erratum1Net`: the optimal
worst-case rate is `2/3 > 0`, attained by `erratum1OptimalSchedule`, yet there exists a `2`-path
edge-disjoint subset of `activePaths erratum1OptimalSchedule` (and all such subsets have size
`≤ 2`), and for any such `S'` with `S'.card = 2`, Algorithm 2's assignment
`x_p = t^* / (m * (|S'| - k_ℓ))` evaluates to `2/3` on `S'` and sums to `4/3 > 1`, refuting
LP P1 feasibility. -/
theorem erratum1_algorithm2_fails_k1 :
    0 < optimalWorstCaseRate erratum1Net 1 ∧
    optimalWorstCaseRate erratum1Net 1 = 2 / 3 ∧
    IsOptimalWorstCaseRate erratum1Net 1 erratum1OptimalSchedule ∧
    ¬ IsEdgeDisjointSchedule erratum1OptimalSchedule ∧
    (∃ S' : Finset (SimplePath erratum1Q),
      S' ⊆ activePaths erratum1OptimalSchedule ∧
      (∀ p ∈ S', ∀ q ∈ S', p ≠ q → p.walk.arrows.Disjoint q.walk.arrows) ∧
      S'.card = 2) ∧
    ∀ S' : Finset (SimplePath erratum1Q),
      S' ⊆ activePaths erratum1OptimalSchedule →
      (∀ p ∈ S', ∀ q ∈ S', p ≠ q → p.walk.arrows.Disjoint q.walk.arrows) →
      S'.card = 2 →
      let tStar := optimalWorstCaseRate erratum1Net 1
      let xAlg : SimplePath erratum1Q → ℝ :=
        fun p ↦ @ite ℝ (p ∈ S') (Classical.propDecidable _) (tStar / (1 * ((S'.card : ℝ) - 1))) 0
      (∀ p ∈ S', xAlg p = 2 / 3) ∧
      ∑ p : SimplePath erratum1Q, xAlg p = 4 / 3 ∧
      ¬ IsFeasibleSchedule erratum1Net xAlg := by
  classical
  obtain ⟨hopt1, hval1⟩ := erratum1_optimal_of_k 1 (Or.inl rfl)
  norm_num at hval1
  refine ⟨by linarith, hval1, hopt1, erratum1_not_isEdgeDisjoint, ?_, ?_⟩
  · let S' : Finset (SimplePath erratum1Q) := {erratum1Path1, erratum1Path4}
    have h14 : erratum1Path1 ≠ erratum1Path4 := fun heq ↦ by
      have h03 : (0 : Fin 6) = 3 := erratum1SixPath_inj heq
      exact Fin.ne_of_val_ne (by omega) h03
    have hp03 : erratum1Path1.walk.arrows.Disjoint erratum1Path4.walk.arrows := fun e he1 he4 ↦ by
      rw [mem_arrows_iff_pair_mem] at he1 he4
      exact erratum1_p03_disjoint
        (erratum1SixPath_pairs 0 ▸ (he1 : _ ∈ (erratum1SixPath 0).walk.arrows.map _))
        (erratum1SixPath_pairs 3 ▸ (he4 : _ ∈ (erratum1SixPath 3).walk.arrows.map _))
    refine ⟨S', fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_, Finset.card_pair h14⟩
    · simp only [S', Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact (erratum1OptimalSchedule_mem_activePaths_iff _).2 ⟨0, rfl⟩
      · exact (erratum1OptimalSchedule_mem_activePaths_iff _).2 ⟨3, rfl⟩
    · simp only [S', Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact absurd rfl hpq
      · exact hp03
      · exact hp03.symm
      · exact absurd rfl hpq
  · intro S' _ _ hcard2 tStar xAlg
    have hval_p : ∀ p ∈ S', xAlg p = 2 / 3 := fun p hp ↦ by
      dsimp [xAlg, tStar]
      rw [ite_eq_left hp, hval1, hcard2]
      norm_num
    have hsum : ∑ p : SimplePath erratum1Q, xAlg p = 4 / 3 := by
      rw [← Finset.sum_subset (Finset.subset_univ S')]
      · rw [Finset.sum_congr rfl hval_p, Finset.sum_const, hcard2, nsmul_eq_mul]
        norm_num
      · intro p _ hp
        dsimp [xAlg]
        exact ite_eq_right hp
    have hcap : ∀ ⦃u v⦄ (e : erratum1Q u v), erratum1Net.cap e = 1 := fun _ _ _ ↦ rfl
    refine ⟨hval_p, hsum, fun hfeas ↦ ?_⟩
    have hle1 := ((isFeasibleSchedule_iff_sum_le_one_of_const_cap erratum1Net hcap xAlg).1 hfeas).2
    linarith

end Erratum1

end Papers.arxiv_2211_09307
