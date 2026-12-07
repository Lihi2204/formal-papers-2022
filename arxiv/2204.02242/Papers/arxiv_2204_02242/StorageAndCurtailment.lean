module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eike Cramer, Leonard Paeleke, Alexander
   Mitsos, and Manuel Dahmen, "Normalizing Flow-based Day-Ahead Wind Power Scenario Generation for
   Profitable and Reliable Delivery Commitments by Wind Farm Operators", arXiv:2204.02242 (v2),
   https://arxiv.org/abs/2204.02242. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02242.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Battery Storage Telescoping, Round-Trip Loss, and Curtailment–LP Equivalence

Objective decompositions, exact cross-hour battery state-of-charge telescoping, cyclic round-trip
energy loss, and curtailment–LP equivalence for Problem `(WP)` in Section 5.1 of Eike Cramer,
Leonard Paeleke, Alexander Mitsos, and Manuel Dahmen, *Normalizing Flow-based Day-Ahead Wind Power
Scenario Generation for Profitable and Reliable Delivery Commitments by Wind Farm Operators*
(`arXiv:2204.02242v2`).

All declarations live in `namespace Papers.arxiv_2204_02242` and use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_02242.objective_eq_bidRevenue_sub_expected_penalty`,
  `Papers.arxiv_2204_02242.objective_eq_expected_scenarioProfit`:
  two-stage objective decomposition into day-ahead revenue and expected scenario profit.
- `Papers.arxiv_2204_02242.evolveSoc_recurrence`, `Papers.arxiv_2204_02242.soc_eq_evolveSoc`,
  `Papers.arxiv_2204_02242.evolveSoc_terminal`,
  `Papers.arxiv_2204_02242.terminal_soc_eq_soc0_iff`:
  exact cross-hour state-of-charge recurrence, uniqueness, and cyclic terminal balance.
- `Papers.arxiv_2204_02242.IsSecondStageFeasible.sum_pOut_eq_sq_mul_sum_pIn`,
  `Papers.arxiv_2204_02242.IsSecondStageFeasible.sum_pOut_le_sum_pIn`,
  `Papers.arxiv_2204_02242.IsSecondStageFeasible.sum_pOut_lt_sum_pIn_of_exists_pos`:
  cyclic round-trip efficiency loss (`∑ P^{out} = η^2 ∑ P^{in}` and strict dissipation).
- `Papers.arxiv_2204_02242.curtailment_abs_min_eq_posPart`,
  `Papers.arxiv_2204_02242.tightenImb`, `Papers.arxiv_2204_02242.isFeasible_tightenImb`,
  `Papers.arxiv_2204_02242.objective_le_of_same_bid_negImb_le`,
  `Papers.arxiv_2204_02242.objective_le_tightenImb`,
  `Papers.arxiv_2204_02242.absObjective_curtailment_le_objective_tightenImb`,
  `Papers.arxiv_2204_02242.exists_curtailment_absObjective_eq_objective_tightenImb`:
  equivalence between nonlinear absolute imbalance with free curtailment and the linear `(WP)`
  epigraph formulation.

## Source correspondence

From `ms.tex`:

- Section 5.1, Eq.  (lines 369–377) and Problem
   (`(WP)`, lines 380–404): objective decomposition,
  cross-hour battery energy balance, and curtailment–LP equivalence.
-/

public section

namespace Papers.arxiv_2204_02242

/-! ### Section 1: Objective Decompositions -/

/-- Decomposition of `objective` into first-stage revenue minus expected imbalance penalty. -/
theorem objective_eq_bidRevenue_sub_expected_penalty {nS nT nQ : ℕ}
    (spec : WindProducerSpec nS nT nQ) (x : BiddingPlan nS nT nQ) :
    objective spec x = bidRevenue spec x.bid -
      ∑ s : Fin nS, spec.prob s * scenarioPenalty spec (x.negImb s) := by
  rw [objective_def, bidRevenue_def, Finset.sum_sub_distrib]; congr 1
  simp_rw [scenarioPenalty_def]
  calc ∑ t : Fin nT, spec.ω * |spec.price t| * ∑ s : Fin nS, spec.prob s * x.negImb s t
      = ∑ t : Fin nT, ∑ s : Fin nS, spec.prob s * (spec.ω * |spec.price t| * x.negImb s t) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ s : Fin nS, ∑ t : Fin nT, spec.prob s * (spec.ω * |spec.price t| * x.negImb s t) :=
        Finset.sum_comm
    _ = ∑ s : Fin nS, spec.prob s * ∑ t : Fin nT, spec.ω * |spec.price t| * x.negImb s t :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- When scenario weights sum to `1`, `objective` equals expected `scenarioProfit`. -/
theorem objective_eq_expected_scenarioProfit {nS nT nQ : ℕ}
    (spec : WindProducerSpec nS nT nQ) (hprob : ∑ s : Fin nS, spec.prob s = 1)
    (x : BiddingPlan nS nT nQ) : objective spec x =
      ∑ s : Fin nS, spec.prob s * scenarioProfit spec x.bid (x.scenarioPlan s) := by
  rw [objective_eq_bidRevenue_sub_expected_penalty]
  simp_rw [scenarioProfit_def, BiddingPlan.scenarioPlan_negImb, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hprob, one_mul]

/-! ### Section 2: Exact SOC Telescoping and Cyclic Round-Trip Energy Loss -/

private lemma finProdFinEquiv_val {nT nQ : ℕ} (t : Fin nT) (q : Fin nQ) :
    (finProdFinEquiv (t, q)).val = q.val + nQ * t.val := rfl

private lemma prevSoc_eq_symm_pred {nT nQ : ℕ} (soc0 : ℝ) (soc : Fin nT → Fin nQ → ℝ)
    (t : Fin nT) (q : Fin nQ) (hk : 0 < (finProdFinEquiv (t, q)).val) :
    prevSoc soc0 soc t q =
      let p := finProdFinEquiv.symm ⟨(finProdFinEquiv (t, q)).val - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (finProdFinEquiv (t, q)).isLt⟩
      soc p.1 p.2 := by
  have hkLt : (finProdFinEquiv (t, q)).val < nT * nQ := (finProdFinEquiv (t, q)).isLt
  have hkPred : (finProdFinEquiv (t, q)).val - 1 < nT * nQ := by omega
  have hqLt : q.val < nQ := q.isLt; have htLt : t.val < nT := t.isLt
  rw [prevSoc_def]
  by_cases hq : 0 < q.val
  · rw [dite_eq_left hq]
    have hEq : finProdFinEquiv (t, ⟨q.val - 1, by omega⟩) =
        ⟨(finProdFinEquiv (t, q)).val - 1, hkPred⟩ :=
      Fin.ext (by simp only [finProdFinEquiv_val]; omega)
    dsimp only; rw [← hEq, Equiv.symm_apply_apply]
  · have hq0 : q.val = 0 := by omega
    have ht : 0 < t.val := by
      have hk' : 0 < q.val + nQ * t.val := hk
      by_contra h; have ht0 : t.val = 0 := by omega
      rw [hq0, ht0, mul_zero, add_zero] at hk'; exact Nat.lt_irrefl 0 hk'
    rw [dite_eq_right hq, dite_eq_left ht]
    have hEq : finProdFinEquiv (⟨t.val - 1, by omega⟩, ⟨nQ - 1, by omega⟩) =
        ⟨(finProdFinEquiv (t, q)).val - 1, hkPred⟩ := by
      apply Fin.ext; simp only [finProdFinEquiv_val, hq0]
      have hmul : nQ * (t.val - 1) + nQ = nQ * t.val := by
        calc nQ * (t.val - 1) + nQ = nQ * (t.val - 1 + 1) := by ring
          _ = nQ * t.val := by rw [Nat.sub_add_cancel ht]
      omega
    dsimp only; rw [← hEq, Equiv.symm_apply_apply]

private lemma prevSoc_eq_soc0_of_val_eq_zero {nT nQ : ℕ} (soc0 : ℝ) (soc : Fin nT → Fin nQ → ℝ)
    (t : Fin nT) (q : Fin nQ) (hk : (finProdFinEquiv (t, q)).val = 0) :
    prevSoc soc0 soc t q = soc0 := by
  have hqLt := q.isLt; have hnQ : 0 < nQ := by omega
  have hval : q.val + nQ * t.val = 0 := hk; have hq0 : q.val = 0 := by omega
  have ht0 : t.val = 0 := by
    rcases Nat.mul_eq_zero.mp (by omega : nQ * t.val = 0) with h | h <;> [omega; exact h]
  rw [prevSoc_def]; simp [hq0, ht0]

/-- `evolveSoc` satisfies the exact cross-hour battery state-of-charge recurrence at `(t, q)`. -/
theorem evolveSoc_recurrence {nT nQ : ℕ} (η δq soc0 : ℝ)
    (pIn pOut : Fin nT → Fin nQ → ℝ) (t : Fin nT) (q : Fin nQ) :
    evolveSoc η δq soc0 pIn pOut t q =
      prevSoc soc0 (evolveSoc η δq soc0 pIn pOut) t q + socDelta η δq (pIn t q) (pOut t q) := by
  set k₀ : Fin (nT * nQ) := finProdFinEquiv (t, q); have hk₀Lt := k₀.isLt
  by_cases hk : k₀.val = 0
  · rw [prevSoc_eq_soc0_of_val_eq_zero soc0 _ t q hk, evolveSoc_def]
    have hfilt : (Finset.univ.filter fun k : Fin (nT * nQ) ↦ k ≤ k₀) = {k₀} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff]; omega
    change soc0 + ∑ k ∈ Finset.univ.filter (fun k : Fin (nT * nQ) ↦ k ≤ k₀),
      socDelta η δq (pIn (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
        (pOut (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) = _
    rw [hfilt, Finset.sum_singleton]
    have hsymm : finProdFinEquiv.symm k₀ = (t, q) := Equiv.symm_apply_apply _ _
    simp [hsymm]
  · have hkpos : 0 < k₀.val := by omega
    rw [prevSoc_eq_symm_pred soc0 _ t q hkpos]
    set kPrev : Fin (nT * nQ) := ⟨k₀.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) k₀.isLt⟩
    have hPrevEq :
        finProdFinEquiv ((finProdFinEquiv.symm kPrev).1, (finProdFinEquiv.symm kPrev).2) = kPrev :=
      Equiv.apply_symm_apply finProdFinEquiv kPrev
    have hfilt : (Finset.univ.filter fun k : Fin (nT * nQ) ↦ k ≤ k₀) =
        insert k₀ (Finset.univ.filter fun k : Fin (nT * nQ) ↦ k ≤ kPrev) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff, kPrev]; omega
    have hnotmem : k₀ ∉ Finset.univ.filter (fun k : Fin (nT * nQ) ↦ k ≤ kPrev) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, kPrev]; omega
    rw [evolveSoc_def, evolveSoc_def]
    change soc0 + ∑ k ∈ Finset.univ.filter (fun k : Fin (nT * nQ) ↦ k ≤ k₀),
      socDelta η δq (pIn (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
        (pOut (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
      (soc0 + ∑ k ∈ Finset.univ.filter
        (fun k : Fin (nT * nQ) ↦
          k ≤ finProdFinEquiv ((finProdFinEquiv.symm kPrev).1, (finProdFinEquiv.symm kPrev).2)),
        socDelta η δq (pIn (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
          (pOut (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)) +
      socDelta η δq (pIn t q) (pOut t q)
    rw [hPrevEq, hfilt, Finset.sum_insert hnotmem]
    have hsymm : finProdFinEquiv.symm k₀ = (t, q) := Equiv.symm_apply_apply _ _
    simp only [hsymm]; ring

/-- Uniqueness / telescoping of the SOC recurrence: every trajectory satisfying the recurrence
equals `evolveSoc` identically. -/
theorem soc_eq_evolveSoc {nT nQ : ℕ} (η δq soc0 : ℝ) (pIn pOut soc : Fin nT → Fin nQ → ℝ)
    (hrec : ∀ t q, soc t q = prevSoc soc0 soc t q + socDelta η δq (pIn t q) (pOut t q))
    (t : Fin nT) (q : Fin nQ) : soc t q = evolveSoc η δq soc0 pIn pOut t q := by
  have hmain : ∀ m : ℕ, ∀ (hm : m < nT * nQ),
      soc (finProdFinEquiv.symm ⟨m, hm⟩).1 (finProdFinEquiv.symm ⟨m, hm⟩).2 =
        evolveSoc η δq soc0 pIn pOut
          (finProdFinEquiv.symm ⟨m, hm⟩).1 (finProdFinEquiv.symm ⟨m, hm⟩).2 := by
    intro m; induction m with
    | zero =>
      intro hm; set p := finProdFinEquiv.symm ⟨0, hm⟩
      have hp : (finProdFinEquiv (p.1, p.2)).val = 0 :=
        congrArg Fin.val (Equiv.apply_symm_apply finProdFinEquiv ⟨0, hm⟩)
      rw [hrec p.1 p.2, evolveSoc_recurrence,
        prevSoc_eq_soc0_of_val_eq_zero soc0 soc p.1 p.2 hp,
        prevSoc_eq_soc0_of_val_eq_zero soc0 _ p.1 p.2 hp]
    | succ m ih =>
      intro hm; set p := finProdFinEquiv.symm ⟨m + 1, hm⟩
      have hp : (finProdFinEquiv (p.1, p.2)).val = m + 1 :=
        congrArg Fin.val (Equiv.apply_symm_apply finProdFinEquiv ⟨m + 1, hm⟩)
      rw [hrec p.1 p.2, evolveSoc_recurrence,
        prevSoc_eq_symm_pred soc0 soc p.1 p.2 (by omega),
        prevSoc_eq_symm_pred soc0 _ p.1 p.2 (by omega)]; dsimp only
      have hidx : (⟨(finProdFinEquiv (p.1, p.2)).val - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (finProdFinEquiv (p.1, p.2)).isLt⟩ :
            Fin (nT * nQ)) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx, ih (by omega)]
  have h := hmain (finProdFinEquiv (t, q)).val (finProdFinEquiv (t, q)).isLt
  have hfin : (⟨(finProdFinEquiv (t, q)).val, (finProdFinEquiv (t, q)).isLt⟩ : Fin (nT * nQ)) =
      finProdFinEquiv (t, q) := Fin.ext rfl
  rw [hfin, Equiv.symm_apply_apply] at h; exact h

/-- Terminal state-of-charge formula at `(nT - 1, nQ - 1)`. -/
theorem evolveSoc_terminal {nT nQ : ℕ} (ht : 0 < nT) (hq : 0 < nQ)
    (η δq soc0 : ℝ) (pIn pOut : Fin nT → Fin nQ → ℝ) :
    evolveSoc η δq soc0 pIn pOut
      ⟨nT - 1, Nat.sub_lt ht Nat.one_pos⟩ ⟨nQ - 1, Nat.sub_lt hq Nat.one_pos⟩ =
      soc0 + ∑ t : Fin nT, ∑ q : Fin nQ, socDelta η δq (pIn t q) (pOut t q) := by
  rw [evolveSoc_def]; congr 1
  have hlast : (finProdFinEquiv
      (⟨nT - 1, Nat.sub_lt ht Nat.one_pos⟩, ⟨nQ - 1, Nat.sub_lt hq Nat.one_pos⟩)).val =
      nT * nQ - 1 := by
    rw [finProdFinEquiv_val]; dsimp only
    have hmul : nQ * (nT - 1) + nQ = nT * nQ := by
      calc nQ * (nT - 1) + nQ = (nT - 1 + 1) * nQ := by ring
        _ = nT * nQ := by rw [Nat.sub_add_cancel ht]
    omega
  have hall : (Finset.univ.filter fun k : Fin (nT * nQ) ↦ k ≤ finProdFinEquiv
      (⟨nT - 1, Nat.sub_lt ht Nat.one_pos⟩, ⟨nQ - 1, Nat.sub_lt hq Nat.one_pos⟩)) =
      Finset.univ := by
    ext k; have hkLt := k.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def, hlast]; omega
  rw [hall]
  exact (Equiv.sum_comp finProdFinEquiv.symm
    (fun p : Fin nT × Fin nQ ↦ socDelta η δq (pIn p.1 p.2) (pOut p.1 p.2))).trans
    (Fintype.sum_prod_type _)

/-- The cyclic terminal constraint `SOC_{last} = SOC_0` holds iff efficiency-weighted total
charged and discharged energy coincide. -/
theorem terminal_soc_eq_soc0_iff {nT nQ : ℕ} (ht : 0 < nT) (hq : 0 < nQ)
    (η δq soc0 : ℝ) (pIn pOut soc : Fin nT → Fin nQ → ℝ)
    (hrec : ∀ t q, soc t q = prevSoc soc0 soc t q + socDelta η δq (pIn t q) (pOut t q)) :
    soc ⟨nT - 1, Nat.sub_lt ht Nat.one_pos⟩ ⟨nQ - 1, Nat.sub_lt hq Nat.one_pos⟩ = soc0 ↔
      η * δq * (∑ t : Fin nT, ∑ q : Fin nQ, pIn t q) =
        (1 / η) * δq * (∑ t : Fin nT, ∑ q : Fin nQ, pOut t q) := by
  rw [soc_eq_evolveSoc η δq soc0 pIn pOut soc hrec, evolveSoc_terminal ht hq]
  have hsum : ∑ t : Fin nT, ∑ q : Fin nQ, socDelta η δq (pIn t q) (pOut t q) =
      η * δq * (∑ t : Fin nT, ∑ q : Fin nQ, pIn t q) -
        (1 / η) * δq * (∑ t : Fin nT, ∑ q : Fin nQ, pOut t q) := by
    simp only [socDelta_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum]; constructor <;> intro h <;> linarith

/-- Under cyclic terminal SOC on a nonempty horizon, total discharged power equals `η^2` times
total charged power. -/
theorem IsSecondStageFeasible.sum_pOut_eq_sq_mul_sum_pIn {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    (ht : 0 < nT) (hq : 0 < nQ) {prod_s : Fin nT → Fin nQ → ℝ} {bid : Fin nT → ℝ}
    {y : SecondStagePlan nT nQ} (hy : IsSecondStageFeasible spec prod_s bid y) :
    ∑ t : Fin nT, ∑ q : Fin nQ, y.pOut t q =
      spec.η ^ 2 * ∑ t : Fin nT, ∑ q : Fin nQ, y.pIn t q := by
  have hbal := (terminal_soc_eq_soc0_iff ht hq spec.η spec.δq spec.soc0 y.pIn y.pOut y.soc
    hy.soc_recurrence).mp (hy.soc_terminal ht hq)
  have hη : spec.η ≠ 0 := ne_of_gt hspec.η_pos
  have hcancel : spec.η * (∑ t : Fin nT, ∑ q : Fin nQ, y.pIn t q) =
      (1 / spec.η) * (∑ t : Fin nT, ∑ q : Fin nQ, y.pOut t q) :=
    mul_left_cancel₀ (ne_of_gt hspec.δq_pos) (by linarith)
  calc ∑ t : Fin nT, ∑ q : Fin nQ, y.pOut t q
      = spec.η * ((1 / spec.η) * ∑ t : Fin nT, ∑ q : Fin nQ, y.pOut t q) := by field_simp
    _ = spec.η * (spec.η * ∑ t : Fin nT, ∑ q : Fin nQ, y.pIn t q) := by rw [← hcancel]
    _ = spec.η ^ 2 * ∑ t : Fin nT, ∑ q : Fin nQ, y.pIn t q := by ring

/-- Under cyclic terminal SOC with `0 < η < 1`, total discharged energy never exceeds total
charged energy. -/
theorem IsSecondStageFeasible.sum_pOut_le_sum_pIn {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    (ht : 0 < nT) (hq : 0 < nQ) {prod_s : Fin nT → Fin nQ → ℝ} {bid : Fin nT → ℝ}
    {y : SecondStagePlan nT nQ} (hy : IsSecondStageFeasible spec prod_s bid y) :
    ∑ t : Fin nT, ∑ q : Fin nQ, y.pOut t q ≤ ∑ t : Fin nT, ∑ q : Fin nQ, y.pIn t q := by
  rw [hy.sum_pOut_eq_sq_mul_sum_pIn hspec ht hq]
  have hsum_nonneg : 0 ≤ ∑ t : Fin nT, ∑ q : Fin nQ, y.pIn t q :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun q _ ↦ hy.pIn_nonneg t q
  have hηsq : spec.η ^ 2 ≤ 1 := by nlinarith [hspec.η_pos, hspec.η_lt_one]
  nlinarith

/-- Strict cyclic round-trip energy loss whenever any charging or discharging occurs. -/
theorem IsSecondStageFeasible.sum_pOut_lt_sum_pIn_of_exists_pos {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    (ht : 0 < nT) (hq : 0 < nQ) {prod_s : Fin nT → Fin nQ → ℝ} {bid : Fin nT → ℝ}
    {y : SecondStagePlan nT nQ} (hy : IsSecondStageFeasible spec prod_s bid y)
    (hact : ∃ t q, 0 < y.pIn t q ∨ 0 < y.pOut t q) :
    ∑ t : Fin nT, ∑ q : Fin nQ, y.pOut t q < ∑ t : Fin nT, ∑ q : Fin nQ, y.pIn t q := by
  have heq := hy.sum_pOut_eq_sq_mul_sum_pIn hspec ht hq
  have hηsq_lt : spec.η ^ 2 < 1 := by nlinarith [hspec.η_pos, hspec.η_lt_one]
  have hsum_pIn_pos : 0 < ∑ t : Fin nT, ∑ q : Fin nQ, y.pIn t q := by
    rcases hact with ⟨t₀, q₀, hpos | hpos⟩
    · exact Finset.sum_pos' (fun t _ ↦ Finset.sum_nonneg fun q _ ↦ hy.pIn_nonneg t q)
        ⟨t₀, Finset.mem_univ _, Finset.sum_pos' (fun q _ ↦ hy.pIn_nonneg t₀ q)
          ⟨q₀, Finset.mem_univ _, hpos⟩⟩
    · have hOutPos : 0 < ∑ t : Fin nT, ∑ q : Fin nQ, y.pOut t q :=
        Finset.sum_pos' (fun t _ ↦ Finset.sum_nonneg fun q _ ↦ hy.pOut_nonneg t q)
          ⟨t₀, Finset.mem_univ _, Finset.sum_pos' (fun q _ ↦ hy.pOut_nonneg t₀ q)
            ⟨q₀, Finset.mem_univ _, hpos⟩⟩
      rw [heq] at hOutPos
      exact pos_of_mul_pos_right hOutPos (le_of_lt (sq_pos_of_pos hspec.η_pos))
  rw [heq]; nlinarith

/-! ### Section 3: Curtailment–LP Equivalence and Imbalance Tightening -/

/-- Minimizing `|s + c|` over nonnegative curtailment `c ≥ 0` attains exact minimum `max 0 s`. -/
theorem curtailment_abs_min_eq_posPart (s : ℝ) :
    (∀ c : ℝ, 0 ≤ c → max 0 s ≤ |s + c|) ∧ ∃ c : ℝ, 0 ≤ c ∧ |s + c| = max 0 s := by
  refine ⟨fun c hc ↦ max_le (abs_nonneg _) (le_trans (by linarith) (le_abs_self (s + c))),
    ⟨max 0 (-s), le_max_left _ _, ?_⟩⟩
  rcases le_total 0 s with hs | hs
  · rw [max_eq_left (by linarith : -s ≤ 0), add_zero, abs_of_nonneg hs, max_eq_right hs]
  · rw [max_eq_right (by linarith : 0 ≤ -s), add_neg_cancel, abs_zero, max_eq_left hs]

/-- Tightened bidding plan lowering every `negImb s t` to `max 0 (shortfall ...)`. -/
@[expose] noncomputable def tightenImb {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (x : BiddingPlan nS nT nQ) : BiddingPlan nS nT nQ :=
  ⟨x.bid, x.pIn, x.pOut, x.soc,
    fun s t ↦ max 0 (shortfall spec (spec.prod s) x.bid (x.pIn s) (x.pOut s) t)⟩

@[simp] theorem tightenImb_bid {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (x : BiddingPlan nS nT nQ) : (tightenImb spec x).bid = x.bid := rfl
@[simp] theorem tightenImb_pIn {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (x : BiddingPlan nS nT nQ) : (tightenImb spec x).pIn = x.pIn := rfl
@[simp] theorem tightenImb_pOut {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (x : BiddingPlan nS nT nQ) : (tightenImb spec x).pOut = x.pOut := rfl
@[simp] theorem tightenImb_soc {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (x : BiddingPlan nS nT nQ) : (tightenImb spec x).soc = x.soc := rfl
@[simp] theorem tightenImb_negImb {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (x : BiddingPlan nS nT nQ) (s : Fin nS) (t : Fin nT) :
    (tightenImb spec x).negImb s t =
      max 0 (shortfall spec (spec.prod s) x.bid (x.pIn s) (x.pOut s) t) := rfl

/-- Imbalance tightening preserves feasibility in Problem `(WP)`. -/
theorem isFeasible_tightenImb {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    {x : BiddingPlan nS nT nQ} (hx : IsFeasible spec x) : IsFeasible spec (tightenImb spec x) :=
  ⟨hx.bid_nonneg, hx.bid_le_bidMax, fun s ↦
    ⟨(hx.stage2 s).soc_recurrence, (hx.stage2 s).soc_terminal, fun _ ↦ le_max_right _ _,
      fun _ ↦ le_max_left _ _, (hx.stage2 s).pIn_nonneg, (hx.stage2 s).pIn_le_rateMax,
      (hx.stage2 s).pOut_nonneg, (hx.stage2 s).pOut_le_rateMax, (hx.stage2 s).soc_nonneg,
      (hx.stage2 s).soc_le_socMax⟩⟩

/-- Objective monotonicity when two plans share the same bid and one has pointwise smaller
negative imbalances. -/
theorem objective_le_of_same_bid_negImb_le {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    {x y : BiddingPlan nS nT nQ} (hbid : x.bid = y.bid)
    (himb : ∀ s t, y.negImb s t ≤ x.negImb s t) : objective spec x ≤ objective spec y := by
  rw [objective_def, objective_def, hbid]; refine Finset.sum_le_sum fun t _ ↦ ?_
  have hcoef : 0 ≤ spec.ω * |spec.price t| := mul_nonneg (le_of_lt hspec.ω_pos) (abs_nonneg _)
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (himb s t) (hspec.prob_nonneg s)
  linarith [mul_le_mul_of_nonneg_left hsum hcoef]

/-- Tightening `negImb` to `max 0 shortfall` never decreases the `(WP)` objective. -/
theorem objective_le_tightenImb {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) {x : BiddingPlan nS nT nQ} (hx : IsFeasible spec x) :
    objective spec x ≤ objective spec (tightenImb spec x) :=
  objective_le_of_same_bid_negImb_le hspec rfl fun s t ↦
    max_le ((hx.stage2 s).negImb_nonneg t) ((hx.stage2 s).shortfall_le_negImb t)

/-- Any nonnegative curtailment applied to `absObjective` achieves at most
`objective spec (tightenImb spec x)`. -/
theorem absObjective_curtailment_le_objective_tightenImb {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    (x : BiddingPlan nS nT nQ) (curt : Fin nS → Fin nT → ℝ) (hcurt : ∀ s t, 0 ≤ curt s t) :
    absObjective spec x.bid
      (fun s t ↦ shortfall spec (spec.prod s) x.bid (x.pIn s) (x.pOut s) t + curt s t) ≤
      objective spec (tightenImb spec x) := by
  rw [absObjective_def, objective_def]; refine Finset.sum_le_sum fun t _ ↦ ?_
  simp only [tightenImb_bid, tightenImb_negImb]
  have hcoef : 0 ≤ spec.ω * |spec.price t| := mul_nonneg (le_of_lt hspec.ω_pos) (abs_nonneg _)
  have hsum : ∑ s : Fin nS, spec.prob s *
      max 0 (shortfall spec (spec.prod s) x.bid (x.pIn s) (x.pOut s) t) ≤
      ∑ s : Fin nS, spec.prob s *
        |shortfall spec (spec.prod s) x.bid (x.pIn s) (x.pOut s) t + curt s t| :=
    Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      ((curtailment_abs_min_eq_posPart
        (shortfall spec (spec.prod s) x.bid (x.pIn s) (x.pOut s) t)).1 (curt s t) (hcurt s t))
      (hspec.prob_nonneg s)
  linarith [mul_le_mul_of_nonneg_left hsum hcoef]

/-- Exact curtailment attainment: `curt s t = max 0 (-shortfall ...)` matches
`objective spec (tightenImb spec x)`. -/
theorem exists_curtailment_absObjective_eq_objective_tightenImb {nS nT nQ : ℕ}
    (spec : WindProducerSpec nS nT nQ) (x : BiddingPlan nS nT nQ) :
    ∃ curt : Fin nS → Fin nT → ℝ, (∀ s t, 0 ≤ curt s t) ∧
      absObjective spec x.bid
        (fun s t ↦ shortfall spec (spec.prod s) x.bid (x.pIn s) (x.pOut s) t + curt s t) =
        objective spec (tightenImb spec x) := by
  refine ⟨fun s t ↦ max 0 (-shortfall spec (spec.prod s) x.bid (x.pIn s) (x.pOut s) t),
    fun _ _ ↦ le_max_left _ _, ?_⟩
  rw [absObjective_def, objective_def]
  simp only [tightenImb_bid, tightenImb_negImb]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; congr 2; refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1; set v := shortfall spec (spec.prod s) x.bid (x.pIn s) (x.pOut s) t
  rcases le_total 0 v with hv | hv
  · rw [max_eq_left (by linarith : -v ≤ 0), add_zero, abs_of_nonneg hv, max_eq_right hv]
  · rw [max_eq_right (by linarith : 0 ≤ -v), add_neg_cancel, abs_zero, max_eq_left hv]

end Papers.arxiv_2204_02242
