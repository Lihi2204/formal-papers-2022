module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, "Strong XOR Lemma for
   Communication with Bounded Rounds", arXiv:2208.11152, https://arxiv.org/abs/2208.11152.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11152.Compression
public import Papers.arxiv_2208_11152.HighCost
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Cost Case and Main Induction Step (`low_cost.tex`, `proof_induction.tex`)

This module completes Section 6 of Huacheng Yu, *Strong XOR Lemma for Communication with Bounded
Rounds* (`arXiv:2208.11152`):

* `phiCost_good_drop`: Equation `(eqn_cost_low_cost)` (`low_cost.tex:16-29`).
* `expectCond_lt_of_good_resolved`: conditional `Y_k`-distribution invariance on resolved
  sub-events of `S_good ∩ U` (`low_cost.tex:166-186`).
* `compBudget_le_of_cMain`: compression communication budget fits inside `C_A, C_B`
  (`low_cost.tex:188-195`).
* `cl_low_cost` and `lem_low_cost` (`low_cost.tex:32-263`).
* `evProbCond_lowProb_lt`: Markov + Jensen bound `π(S_lowprob | U) < 1 / 9`
  (`proof_induction.tex:34-61`).
* `lem_induction`: main potential-decrement induction lemma (`setup.tex:136-144`,
  `proof_induction.tex:8-70`).
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Low-Cost Potential Drop and Conditional `Y_k`-Distribution Invariance -/

section LowCostHelpers

variable {X Y : Type*} [Fintype X] [Fintype Y] {r k : ℕ} {Msg : Fin (r + 1) → Type*}
  [∀ i, Fintype (Msg i)]

/-- Equation `(eqn_cost_low_cost)` (`low_cost.tex:16-29`): on `S_good ∩ U`,
`φ_{k-1}^cost(π_{<k} | S_good ∩ U)` is at most
`φ_k^cost(π | U) + 3 log₂(1 / π(S_good ∩ U)) + (3 / 32) log₂(1 / α)`. -/
theorem phiCost_good_drop (hr : 2 ≤ r) {C_A C_B α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ))))
    (hCA : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_A)
    (hCB : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_B)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (hrect : HasRectProp π (prodDist μ (k + 1)))
    {U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hU : IsPartialRectEvent U)
    (hSUpos : 0 < evProb π (liftMid (goodMid C_A C_B α π μ U) ∩ U)) :
    phiCost C_A C_B α cMain (piLtView π) μ (liftMid (goodMid C_A C_B α π μ U) ∩ U) ≤
      phiCost C_A C_B α cMain π.toView μ U +
        3 * Real.logb 2 (1 / evProb π (liftMid (goodMid C_A C_B α π μ U) ∩ U)) +
        (3 / 32) * Real.logb 2 (1 / α) := by
  have hr1 : 1 ≤ r := by omega
  set GM := goodMid C_A C_B α π μ U
  have hUpos : 0 < evProb π U := lt_of_lt_of_le hSUpos (evProb_mono π Set.inter_subset_right)
  have hlogα_pos : 0 < Real.logb 2 (1 / α) :=
    lt_trans (by norm_num) (cMain_log_alpha_gt_const hr hα0 hα_ub)
  have hCA_sub := (cMain_budget_sub_ge hr hα0 hα_ub hCA).2
  have hCB_sub := (cMain_budget_sub_ge hr hα0 hα_ub hCB).2
  have hCA_pos : 0 < C_A - cMain * Real.logb 2 ((r : ℝ) / α) := lt_of_lt_of_le hlogα_pos hCA_sub
  have hCB_pos : 0 < C_B - cMain * Real.logb 2 ((r : ℝ) / α) := lt_of_lt_of_le hlogα_pos hCB_sub
  have hwA0 : 0 ≤ Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) :=
    div_nonneg hlogα_pos.le hCA_pos.le
  have hwA1 : Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) ≤ 1 :=
    (div_le_one hCA_pos).mpr hCA_sub
  have hwB0 : 0 ≤ Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) :=
    div_nonneg hlogα_pos.le hCB_pos.le
  have hwB1 : Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) ≤ 1 :=
    (div_le_one hCB_pos).mpr hCB_sub
  have hcond_pos : 0 < evProbCond π (liftMid GM) U := by
    rw [evProbCond_eq_div]; exact div_pos hSUpos hUpos
  have hlog_cond_nn : 0 ≤ Real.logb 2 (1 / evProbCond π (liftMid GM) U) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hcond_pos).mpr (evProbCond_le_one ..))
  have hlog_U_nn : 0 ≤ Real.logb 2 (1 / evProb π U) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hUpos).mpr (evProb_le_one ..))
  have hlog_SU_eq : Real.logb 2 (1 / evProb π (liftMid GM ∩ U)) =
      Real.logb 2 (1 / evProbCond π (liftMid GM) U) + Real.logb 2 (1 / evProb π U) := by
    rw [evProbCond_eq_div, one_div_div,
      show 1 / evProb π (liftMid GM ∩ U) =
        (evProb π U / evProb π (liftMid GM ∩ U)) * (1 / evProb π U) by
          field_simp [hUpos.ne', hSUpos.ne'],
      Real.logb_mul (div_pos hUpos hSUpos).ne' (one_div_pos.mpr hUpos).ne']
  have hlog_a_lo : Real.logb 2 (α ^ ((1 / 32 : ℝ)) * evProb π U) =
      -(1 / 32) * Real.logb 2 (1 / α) - Real.logb 2 (1 / evProb π U) := by
    rw [Real.logb_mul (Real.rpow_pos_of_pos hα0 _).ne' hUpos.ne',
      Real.logb_rpow_eq_mul_logb_of_pos hα0, Real.logb_div one_ne_zero hα0.ne',
      Real.logb_div one_ne_zero hUpos.ne', Real.logb_one, zero_sub, zero_sub]
    ring
  have hlog_A_lo :
      Real.logb 2 ((2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
          evProb π U) =
        -(1 / 32) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) -
          Real.logb 2 (1 / evProb π U) := by
    rw [Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' hUpos.ne',
      Real.logb_rpow (by norm_num) (by norm_num), Real.logb_div one_ne_zero hUpos.ne',
      Real.logb_one, zero_sub]
    ring
  have hlog_B_lo :
      Real.logb 2 ((2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
          evProb π U) =
        -(1 / 32) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) -
          Real.logb 2 (1 / evProb π U) := by
    rw [Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' hUpos.ne',
      Real.logb_rpow (by norm_num) (by norm_num), Real.logb_div one_ne_zero hUpos.ne',
      Real.logb_one, zero_sub]
    ring
  have hth : Real.logb 2 (thetaCostView (piLtView π) (prodDist μ k) (liftMid GM ∩ U)) ≤
      Real.logb 2 (thetaCostView π.toView (prodDist μ (k + 1)) U) +
        Real.logb 2 (1 / evProbCond π (liftMid GM) U) -
        Real.logb 2 (α ^ ((1 / 32 : ℝ)) * evProb π U) :=
    lem_cost_drop_thec hr1 π μ hrect hU GM hSUpos
      (mul_pos (Real.rpow_pos_of_pos hα0 _) hUpos) (fun _ _ _ hm => hm.1)
  have hA : Real.logb 2 (chiSqCostAView (piLtView π) (prodDist μ k) (liftMid GM ∩ U)) ≤
      Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
        Real.logb 2 (1 / evProbCond π (liftMid GM) U) -
        Real.logb 2
          ((2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
            evProb π U) :=
    lem_cost_drop_chis_A hr1 π μ hrect hU GM hSUpos
      (mul_pos (Real.rpow_pos_of_pos two_pos _) hUpos) (fun _ _ _ hm => hm.2.2.1)
  have hB : Real.logb 2 (chiSqCostBView (piLtView π) (prodDist μ k) (liftMid GM ∩ U)) ≤
      Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
        Real.logb 2 (1 / evProbCond π (liftMid GM) U) -
        Real.logb 2
          ((2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
            evProb π U) :=
    lem_cost_drop_chis_B hr1 π μ hrect hU GM hSUpos
      (mul_pos (Real.rpow_pos_of_pos two_pos _) hUpos) (fun _ _ _ hm => hm.2.2.2.2.1)
  rw [hlog_a_lo] at hth
  rw [hlog_A_lo] at hA
  rw [hlog_B_lo] at hB
  have hA_w : (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
      Real.logb 2 (chiSqCostAView (piLtView π) (prodDist μ k) (liftMid GM ∩ U)) ≤
      (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
        Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
      Real.logb 2 (1 / evProbCond π (liftMid GM) U) +
      (1 / 32) * Real.logb 2 (1 / α) + Real.logb 2 (1 / evProb π U) := by
    have hcancel : (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
        ((1 / 32) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) =
        (1 / 32) * Real.logb 2 (1 / α) := by field_simp [hCA_pos.ne']
    calc
      _ ≤ (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
            (Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
              Real.logb 2 (1 / evProbCond π (liftMid GM) U) +
              (1 / 32) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) +
              Real.logb 2 (1 / evProb π U)) :=
          mul_le_mul_of_nonneg_left (by linarith) hwA0
      _ = (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
            Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
          (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
            Real.logb 2 (1 / evProbCond π (liftMid GM) U) +
          (1 / 32) * Real.logb 2 (1 / α) +
          (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
            Real.logb 2 (1 / evProb π U) := by
          rw [mul_add, mul_add, mul_add, hcancel]
      _ ≤ _ := by
          linarith [mul_le_of_le_one_left hlog_cond_nn hwA1,
            mul_le_of_le_one_left hlog_U_nn hwA1]
  have hB_w : (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
      Real.logb 2 (chiSqCostBView (piLtView π) (prodDist μ k) (liftMid GM ∩ U)) ≤
      (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
        Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
      Real.logb 2 (1 / evProbCond π (liftMid GM) U) +
      (1 / 32) * Real.logb 2 (1 / α) + Real.logb 2 (1 / evProb π U) := by
    have hcancel : (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
        ((1 / 32) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) =
        (1 / 32) * Real.logb 2 (1 / α) := by field_simp [hCB_pos.ne']
    calc
      _ ≤ (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
            (Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
              Real.logb 2 (1 / evProbCond π (liftMid GM) U) +
              (1 / 32) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) +
              Real.logb 2 (1 / evProb π U)) :=
          mul_le_mul_of_nonneg_left (by linarith) hwB0
      _ = (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
            Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
          (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
            Real.logb 2 (1 / evProbCond π (liftMid GM) U) +
          (1 / 32) * Real.logb 2 (1 / α) +
          (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
            Real.logb 2 (1 / evProb π U) := by
          rw [mul_add, mul_add, mul_add, hcancel]
      _ ≤ _ := by
          linarith [mul_le_of_le_one_left hlog_cond_nn hwB1,
            mul_le_of_le_one_left hlog_U_nn hwB1]
  rw [phiCost_eq, phiCost_eq, hlog_SU_eq]
  linarith

/-- Five-step conditional `Y_k`-distribution invariance (`low_cost.tex:166-186`): if `Gb` is the
intersection of `liftMid SMid ∩ U` with a `Y_k`-independent event `S_lt` (in particular, any
resolved sub-event `res.G ∩ E_b` of `π_{<k}`), and `condExpectMid π U g xk ylt m < B` on `SMid`,
then `expectCond π Gb (fun p => g (lastCoord p.1) (lastCoord p.2.1) (initVec p.2.1) p.2.2) < B`. -/
theorem expectCond_lt_of_good_resolved
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (hrect : HasPartialRectProp π μ)
    {U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hU : IsPartialRectEvent U)
    (SMid : Set (X × (Fin k → Y) × Transcript r Msg))
    (PLt : Set ((Fin (k + 1) → X) × (Fin k → Y) × Transcript r Msg))
    (hGb_pos : 0 < evProb π
      ((liftMid SMid ∩ U) ∩ {p | (p.1, initVec p.2.1, p.2.2) ∈ PLt}))
    (g : X → Y → (Fin k → Y) → Transcript r Msg → ℝ)
    {B : ℝ}
    (hB : ∀ xk ylt m, (xk, ylt, m) ∈ SMid → condExpectMid π U g xk ylt m < B) :
    expectCond π ((liftMid SMid ∩ U) ∩ {p | (p.1, initVec p.2.1, p.2.2) ∈ PLt})
      (fun p => g (lastCoord p.1) (lastCoord p.2.1) (initVec p.2.1) p.2.2) < B := by
  classical
  let obsFull (p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
    (p.1, initVec p.2.1, p.2.2)
  let obsMid (p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
    (lastCoord p.1, initVec p.2.1, p.2.2)
  set SU := liftMid SMid ∩ U
  set Gb := SU ∩ {p | obsFull p ∈ PLt}
  have hSUpos : 0 < evProb π SU := lt_of_lt_of_le hGb_pos (evProb_mono π Set.inter_subset_left)
  have hSUpt : IsPartialRectEvent SU := prop_cs_partial_iv_pt (isPartialRectEvent_of_mid SMid) hU
  have hSUrect : HasPartialRectPropOn π μ SU := prop_cs_partial_ii hrect hSUpt hSUpos
  -- Steps 1–5: whenever `probEqOn π Gb obsFull (x, ylt, m) > 0`, the conditional `Y_k`-law
  -- on `Gb` given `(x, ylt, m)` matches the conditional `Y_k`-law on `U` given `(x_k, ylt, m)`.
  have hcond_eq : ∀ (x : Fin (k + 1) → X) (ylt : Fin k → Y) (m : Transcript r Msg),
      0 < probEqOn π Gb obsFull (x, ylt, m) →
      (lastCoord x, ylt, m) ∈ SMid ∧
      ∀ yk : Y,
        condProbEqOn π Gb (fun p => lastCoord p.2.1) obsFull yk (x, ylt, m) =
          condProbEqOn π U (fun p => lastCoord p.2.1) obsMid yk (lastCoord x, ylt, m) := by
    intro x ylt m hpos
    obtain ⟨p₀, ⟨⟨⟨hp₀S, _⟩, hp₀Lt⟩, hp₀eq⟩, _⟩ :=
      (evProb_pos_iff π _).mp (by rwa [← probEqOn_eq_evProb])
    have hxym_S : (lastCoord x, ylt, m) ∈ SMid := by
      have h1 : lastCoord p₀.1 = lastCoord x := congrArg (fun q => lastCoord q.1) hp₀eq
      have h2 : initVec p₀.2.1 = ylt := congrArg (fun q => q.2.1) hp₀eq
      have h3 : p₀.2.2 = m := congrArg (fun q => q.2.2) hp₀eq
      simpa only [mem_liftMid_iff, h1, h2, h3] using hp₀S
    have hxym_Lt : (x, ylt, m) ∈ PLt := by rwa [← hp₀eq]
    refine ⟨hxym_S, fun yk => ?_⟩
    -- Steps 1–2: drop `PLt` since `(x, ylt, m) ∈ PLt`.
    have hstep12 : condProbEqOn π Gb (fun p => lastCoord p.2.1) obsFull yk (x, ylt, m) =
        condProbEqOn π SU (fun p => lastCoord p.2.1) obsFull yk (x, ylt, m) := by
      rw [condProbEqOn_eq_div, condProbEqOn_eq_div]
      congr 1
      · refine probEqOn_congr π fun p => ?_
        simp only [Gb, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hSU, _⟩, h1, h2⟩ => ⟨hSU, h1, h2⟩,
          fun ⟨hSU, h1, h2⟩ => ⟨⟨hSU, h2.symm ▸ hxym_Lt⟩, h1, h2⟩⟩
      · refine probEqOn_congr π fun p => ?_
        simp only [Gb, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨hSU, _⟩, h1⟩ => ⟨hSU, h1⟩,
          fun ⟨hSU, h1⟩ => ⟨⟨hSU, h1.symm ▸ hxym_Lt⟩, h1⟩⟩
    -- Step 3: drop `X_{<k}` via `prop_independent_x_lt_k_y_k` on `SU`.
    have hstep3 : condProbEqOn π SU (fun p => lastCoord p.2.1) obsFull yk (x, ylt, m) =
        condProbEqOn π SU (fun p => lastCoord p.2.1) obsMid yk (lastCoord x, ylt, m) := by
      have hobs_iff : ∀ p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg,
          obsFull p = (x, ylt, m) ↔
            initVec p.1 = initVec x ∧ obsMid p = (lastCoord x, ylt, m) := fun p => by
        simp only [obsFull, obsMid, Prod.mk.injEq]
        constructor
        · rintro ⟨hx, hy, hm⟩; exact ⟨by rw [hx], by rw [hx], hy, hm⟩
        · rintro ⟨hinit, hlast, hy, hm⟩
          exact ⟨(splitLastEquiv X k).injective (Prod.ext hinit hlast), hy, hm⟩
      have hSU_full_pos : 0 < probEqOn π SU obsFull (x, ylt, m) :=
        lt_of_lt_of_le hpos (by
          rw [probEqOn_eq_evProb, probEqOn_eq_evProb]
          exact evProb_mono π fun p ⟨⟨hSU, _⟩, h⟩ => ⟨hSU, h⟩)
      have hden_eq : probEqOn π SU obsFull (x, ylt, m) =
          probEqOn π SU obsMid (lastCoord x, ylt, m) *
            condProbEqOn π SU (fun p => initVec p.1) obsMid (initVec x) (lastCoord x, ylt, m) := by
        rw [probEqOn_mul_condProbEqOn]
        exact probEqOn_congr π fun p => by simp only [Prod.mk.injEq, hobs_iff]
      have hnum_eq : probEqOn π SU (fun p => (lastCoord p.2.1, obsFull p)) (yk, (x, ylt, m)) =
          probEqOn π SU obsFull (x, ylt, m) *
            condProbEqOn π SU (fun p => lastCoord p.2.1) obsMid yk (lastCoord x, ylt, m) := by
        have hind := prop_independent_x_lt_k_y_k π μ SU hSUrect hSUpos
          (initVec x) yk (lastCoord x) ylt m
        have hmul := congrArg (probEqOn π SU obsMid (lastCoord x, ylt, m) * ·) hind
        rw [probEqOn_mul_condProbEqOn, ← mul_assoc, ← hden_eq] at hmul
        rw [← hmul]
        exact probEqOn_congr π fun p => by
          simp only [Prod.mk.injEq, hobs_iff]; tauto
      rw [condProbEqOn_eq_div, hnum_eq, mul_div_cancel_left₀ _ hSU_full_pos.ne']
    -- Steps 4–5: drop `SMid` since `(lastCoord x, ylt, m) ∈ SMid`.
    have hstep45 : condProbEqOn π SU (fun p => lastCoord p.2.1) obsMid yk (lastCoord x, ylt, m) =
        condProbEqOn π U (fun p => lastCoord p.2.1) obsMid yk (lastCoord x, ylt, m) := by
      rw [condProbEqOn_eq_div, condProbEqOn_eq_div]
      congr 1
      · refine probEqOn_congr π fun p => ?_
        simp only [SU, Set.mem_inter_iff, mem_liftMid_iff, Prod.mk.injEq]
        exact ⟨fun ⟨⟨_, hU'⟩, h1, h2⟩ => ⟨hU', h1, h2⟩, fun ⟨hU', h1, h2⟩ =>
          ⟨⟨by dsimp only [obsMid] at h2; rwa [h2], hU'⟩, h1, h2⟩⟩
      · refine probEqOn_congr π fun p => ?_
        simp only [SU, Set.mem_inter_iff, mem_liftMid_iff]
        exact ⟨fun ⟨⟨_, hU'⟩, h1⟩ => ⟨hU', h1⟩,
          fun ⟨hU', h1⟩ => ⟨⟨by dsimp only [obsMid] at h1; rwa [h1], hU'⟩, h1⟩⟩
    exact hstep12.trans (hstep3.trans hstep45)
  -- Expand `expectCond` by fibers of `obsFull` and compare termwise against `B`.
  rw [expectCond_eq_sum, div_lt_iff₀ hGb_pos]
  let yOf (ylt : Fin k → Y) (yk : Y) : Fin (k + 1) → Y := (splitLastEquiv Y k).symm (ylt, yk)
  have hsum_eq : (∑ p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg,
      if p ∈ Gb then
        (π p).toReal * g (lastCoord p.1) (lastCoord p.2.1) (initVec p.2.1) p.2.2
      else 0) =
      ∑ q : (Fin (k + 1) → X) × (Fin k → Y) × Transcript r Msg,
        probEqOn π Gb obsFull q *
          (∑ yk : Y, condProbEqOn π Gb (fun p => lastCoord p.2.1) obsFull yk q *
            g (lastCoord q.1) yk q.2.1 q.2.2) := by
    have hrhs : ∀ q : (Fin (k + 1) → X) × (Fin k → Y) × Transcript r Msg,
        probEqOn π Gb obsFull q *
          (∑ yk : Y, condProbEqOn π Gb (fun p => lastCoord p.2.1) obsFull yk q *
            g (lastCoord q.1) yk q.2.1 q.2.2) =
        ∑ yk : Y, if (q.1, yOf q.2.1 yk, q.2.2) ∈ Gb then
          (π (q.1, yOf q.2.1 yk, q.2.2)).toReal * g (lastCoord q.1) yk q.2.1 q.2.2 else 0 := by
      intro ⟨x, ylt, m⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun yk _ => ?_
      rw [← mul_assoc, probEqOn_mul_condProbEqOn]
      rw [probEqOn_eq_sum, Finset.sum_eq_single (x, yOf ylt yk, m)]
      · simp [yOf, obsFull, initVec_splitLastEquiv_symm, lastCoord_splitLastEquiv_symm]
      · rintro ⟨x', y', m'⟩ _ hne
        rw [ite_eq_right]
        rintro ⟨-, heq⟩
        simp only [obsFull, Prod.mk.injEq] at heq
        rcases heq with ⟨h1, rfl, h2, rfl⟩
        apply hne
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        exact (splitLastEquiv Y k).injective
          (by rw [(splitLastEquiv Y k).apply_symm_apply]; exact Prod.ext h2 h1)
      · simp
    simp_rw [hrhs]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_equiv (splitLastEquiv Y k) _
      (fun q : (Fin k → Y) × Y => if (x, yOf q.1 q.2, m) ∈ Gb then
        (π (x, yOf q.1 q.2, m)).toReal * g (lastCoord x) q.2 q.1 m else 0)
      (fun y => by
        have hy : yOf ((splitLastEquiv Y k) y).1 ((splitLastEquiv Y k) y).2 = y :=
          (splitLastEquiv Y k).left_inv y
        change (if (x, y, m) ∈ Gb then
          (π (x, y, m)).toReal * g (lastCoord x) (lastCoord y) (initVec y) m else 0) = _
        rw [hy]; rfl)]
    rw [Fintype.sum_prod_type]
  rw [hsum_eq]
  have hsum_B : B * evProb π Gb =
      ∑ q : (Fin (k + 1) → X) × (Fin k → Y) × Transcript r Msg,
        probEqOn π Gb obsFull q * B := by
    rw [← Finset.sum_mul, sum_probEqOn, mul_comm]
  rw [hsum_B]
  obtain ⟨p₀, hp₀Gb, hp₀s⟩ := (evProb_pos_iff π Gb).mp hGb_pos
  have hp₀_pos : 0 < probEqOn π Gb obsFull (obsFull p₀) := by
    rw [probEqOn_eq_evProb, evProb_pos_iff]; exact ⟨p₀, ⟨hp₀Gb, rfl⟩, hp₀s⟩
  refine Finset.sum_lt_sum (fun q _ => ?_) ⟨obsFull p₀, Finset.mem_univ _, ?_⟩
  · by_cases h0 : probEqOn π Gb obsFull q = 0
    · simp [h0]
    · have hpos : 0 < probEqOn π Gb obsFull q :=
        lt_of_le_of_ne (probEqOn_nonneg ..) (Ne.symm h0)
      obtain ⟨hmem, hce⟩ := hcond_eq q.1 q.2.1 q.2.2 hpos
      have hinner : (∑ yk : Y, condProbEqOn π Gb (fun p => lastCoord p.2.1) obsFull yk q *
          g (lastCoord q.1) yk q.2.1 q.2.2) = condExpectMid π U g (lastCoord q.1) q.2.1 q.2.2 := by
        rw [condExpectMid_eq]
        exact Finset.sum_congr rfl fun yk _ => by rw [hce yk]
      rw [hinner]
      exact mul_le_mul_of_nonneg_left (hB _ _ _ hmem).le hpos.le
  · obtain ⟨hmem, hce⟩ :=
      hcond_eq (obsFull p₀).1 (obsFull p₀).2.1 (obsFull p₀).2.2 hp₀_pos
    have hinner :
        (∑ yk : Y, condProbEqOn π Gb (fun p => lastCoord p.2.1) obsFull yk (obsFull p₀) *
          g (lastCoord (obsFull p₀).1) yk (obsFull p₀).2.1 (obsFull p₀).2.2) =
        condExpectMid π U g (lastCoord (obsFull p₀).1)
          (obsFull p₀).2.1 (obsFull p₀).2.2 := by
      rw [condExpectMid_eq]
      exact Finset.sum_congr rfl fun yk _ => by rw [hce yk]
    rw [hinner]
    exact mul_lt_mul_of_pos_left (hB _ _ _ hmem) hp₀_pos

/-- Elementary bound `Real.logb 2 x ≤ 2 * x` for all `x > 0`. -/
private theorem logb_two_le_two_mul {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ 2 * x := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2) < 2 := by
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have h := Real.log_lt_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h
  have hlogx : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx]
  rw [Real.logb]
  by_cases h1 : 0 ≤ Real.log x
  · calc
      Real.log x / Real.log 2 ≤ Real.log x / (1 / 2) :=
        div_le_div_of_nonneg_left h1 (by norm_num) hlog2.le
      _ = 2 * Real.log x := by ring
      _ ≤ 2 * x := by linarith
  · have hneg : Real.log x / Real.log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_le.mp h1).le (lt_trans (by norm_num) hlog2).le
    linarith

/-- Compression communication budget check (`low_cost.tex:188-195`): with `δ₁ = α^(1/4)` and
`δ₂ = α / r`, whenever `χ < 2 ^ (C - cMain * log₂(r / α))` and `θ < α ^ (-1/2)`, we have
`compBudget χ θ r δ₁ δ₂ ≤ C`. -/
theorem compBudget_le_of_cMain {r : ℕ} (hr : 2 ≤ r) {C α χ θ : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ))))
    (hC : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C)
    (hχ : χ < (2 : ℝ) ^ (C - cMain * Real.logb 2 ((r : ℝ) / α)))
    (hθ : θ < α ^ (-(1 / 2 : ℝ))) :
    compBudget χ θ (r : ℝ) (α ^ ((1 / 4 : ℝ))) (α / (r : ℝ)) ≤ C := by
  set L : ℝ := Real.logb 2 ((r : ℝ) / α)
  set Q : ℝ := (r : ℝ) / α
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
  have hα1 : α < 1 := cMain_alpha_lt_one hr hα_ub
  have hlogα_gt : (16384 : ℝ) < Real.logb 2 (1 / α) := cMain_log_alpha_gt_const hr hα0 hα_ub
  have hL_ge : Real.logb 2 (1 / α) ≤ L := (cMain_log_r_div_alpha_bounds hr hα0 hα_ub).1
  have hL_gt : (16384 : ℝ) < L := lt_of_lt_of_le hlogα_gt hL_ge
  have hQ_pos : 0 < Q := div_pos hr0 hα0
  have h1_div_α_gt : (64 : ℝ) < 1 / α := by
    have hlog64 : Real.logb 2 (64 : ℝ) = 6 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    by_contra hle; push Not at hle
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (one_div_pos.mpr hα0) hle
    linarith
  have h1_div_α_le_Q : 1 / α ≤ Q := by
    dsimp only [Q]; rw [div_le_div_iff_of_pos_right hα0]; linarith
  have hQ_gt64 : (64 : ℝ) < Q := lt_of_lt_of_le h1_div_α_gt h1_div_α_le_Q
  have hr_le_Q : (r : ℝ) ≤ Q := by
    dsimp only [Q]; rw [le_div_iff₀ hα0]; nlinarith
  have hα_neg_half_le : α ^ (-(1 / 2 : ℝ)) ≤ 1 / α := by
    rw [Real.rpow_neg hα0.le, one_div α]
    refine inv_anti₀ hα0 ?_
    have := Real.rpow_le_rpow_of_exponent_ge hα0 hα1.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hα_neg_quarter_le : α ^ (-(1 / 4 : ℝ)) ≤ 1 / α := by
    rw [Real.rpow_neg hα0.le, one_div α]
    refine inv_anti₀ hα0 ?_
    have := Real.rpow_le_rpow_of_exponent_ge hα0 hα1.le (by norm_num : (1 / 4 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hmax3_le : max 3 θ ≤ α ^ (-(1 / 2 : ℝ)) := by
    refine max_le ?_ hθ.le
    have hsq : (9 : ℝ) ≤ 1 / α := by linarith
    have h1 : (3 : ℝ) ≤ Real.sqrt (1 / α) := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hsq
    have h2 : Real.sqrt (1 / α) = α ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow hα0.le, ← Real.rpow_neg hα0.le]
    linarith
  have hCsub_pos : 0 < C - cMain * L := by rw [cMain_eq] at hC ⊢; linarith
  -- Term 1: `log₂(max 1 χ) ≤ C - cMain * L`.
  have ht1 : Real.logb 2 (max 1 χ) ≤ C - cMain * L := by
    have hle : max 1 χ ≤ (2 : ℝ) ^ (C - cMain * L) :=
      max_le (Real.one_le_rpow (by norm_num) hCsub_pos.le) hχ.le
    calc
      Real.logb 2 (max 1 χ) ≤ Real.logb 2 ((2 : ℝ) ^ (C - cMain * L)) :=
        Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left 1 χ)) hle
      _ = C - cMain * L := Real.logb_rpow (by norm_num) (by norm_num)
  -- Term 2: `log₂(6 * r / α^(1/4)) ≤ 3 * L`.
  have ht2 : Real.logb 2 (6 * (r : ℝ) / α ^ ((1 / 4 : ℝ))) ≤ 3 * L := by
    have harg : 6 * (r : ℝ) / α ^ ((1 / 4 : ℝ)) ≤ Q ^ (3 : ℕ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hα0.le]
      have h6Q : (6 : ℝ) ≤ Q := by linarith
      have hq3 : α ^ (-(1 / 4 : ℝ)) ≤ Q := hα_neg_quarter_le.trans h1_div_α_le_Q
      calc
        6 * (r : ℝ) * α ^ (-(1 / 4 : ℝ)) ≤ (Q * Q) * Q :=
          mul_le_mul (mul_le_mul h6Q hr_le_Q hr0.le hQ_pos.le) hq3
            (Real.rpow_nonneg hα0.le _) (by positivity)
        _ = Q ^ (3 : ℕ) := by ring
    calc
      Real.logb 2 (6 * (r : ℝ) / α ^ ((1 / 4 : ℝ))) ≤ Real.logb 2 (Q ^ (3 : ℕ)) :=
        Real.logb_le_logb_of_le (by norm_num)
          (div_pos (by positivity) (Real.rpow_pos_of_pos hα0 _)) harg
      _ = 3 * L := by rw [Real.logb_pow]; push_cast; rfl
  -- Term 3: `log₂(1 / (α / r)) = L`.
  have ht3 : Real.logb 2 (1 / (α / (r : ℝ))) = L := by rw [one_div_div]
  -- Term 4: `log₂(log₂(32 * max 3 θ / (α^(1/4))^2) / (α / r) + 1) ≤ 4 * L`.
  have ht4 : Real.logb 2
      (Real.logb 2 (32 * max 3 θ / (α ^ ((1 / 4 : ℝ))) ^ 2) / (α / (r : ℝ)) + 1) ≤
      4 * L := by
    have hsq : (α ^ ((1 / 4 : ℝ))) ^ 2 = α ^ ((1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα0.le]; norm_num
    have hinner_arg : 32 * max 3 θ / (α ^ ((1 / 4 : ℝ))) ^ 2 ≤ Q ^ (3 : ℕ) := by
      rw [hsq, div_eq_mul_inv, ← Real.rpow_neg hα0.le]
      have h32Q : (32 : ℝ) ≤ Q := by linarith
      have hthQ : max 3 θ ≤ Q := hmax3_le.trans (hα_neg_half_le.trans h1_div_α_le_Q)
      have haQ : α ^ (-(1 / 2 : ℝ)) ≤ Q := hα_neg_half_le.trans h1_div_α_le_Q
      have hth_nn : 0 ≤ max 3 θ := le_trans (by norm_num) (le_max_left 3 θ)
      calc
        32 * max 3 θ * α ^ (-(1 / 2 : ℝ)) ≤ (Q * Q) * Q :=
          mul_le_mul (mul_le_mul h32Q hthQ hth_nn hQ_pos.le) haQ
            (Real.rpow_nonneg hα0.le _) (by positivity)
        _ = Q ^ (3 : ℕ) := by ring
    have hinner_pos : 0 < 32 * max 3 θ / (α ^ ((1 / 4 : ℝ))) ^ 2 :=
      div_pos (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (le_max_left 3 θ)))
        (sq_pos_of_pos (Real.rpow_pos_of_pos hα0 _))
    have hinner_log : Real.logb 2 (32 * max 3 θ / (α ^ ((1 / 4 : ℝ))) ^ 2) ≤ 3 * L := by
      calc
        _ ≤ Real.logb 2 (Q ^ (3 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) hinner_pos hinner_arg
        _ = 3 * L := by rw [Real.logb_pow]; push_cast; rfl
    have hL_le_2Q : L ≤ 2 * Q := logb_two_le_two_mul hQ_pos
    have houter_arg :
        Real.logb 2 (32 * max 3 θ / (α ^ ((1 / 4 : ℝ))) ^ 2) / (α / (r : ℝ)) + 1 ≤
          Q ^ (4 : ℕ) := by
      have hdiv_eq : Real.logb 2 (32 * max 3 θ / (α ^ ((1 / 4 : ℝ))) ^ 2) / (α / (r : ℝ)) =
          Real.logb 2 (32 * max 3 θ / (α ^ ((1 / 4 : ℝ))) ^ 2) * Q := by
        dsimp only [Q]; rw [div_div_eq_mul_div, mul_div_assoc]
      rw [hdiv_eq]
      have h1 :
          Real.logb 2 (32 * max 3 θ / (α ^ ((1 / 4 : ℝ))) ^ 2) * Q ≤ 6 * Q ^ (2 : ℕ) := by
        have hle : Real.logb 2 (32 * max 3 θ / (α ^ ((1 / 4 : ℝ))) ^ 2) ≤ 6 * Q := by linarith
        calc
          _ ≤ (6 * Q) * Q := mul_le_mul_of_nonneg_right hle hQ_pos.le
          _ = 6 * Q ^ (2 : ℕ) := by ring
      have h2 : 6 * Q ^ (2 : ℕ) + 1 ≤ Q ^ (4 : ℕ) := by
        have hQ2 : (64 : ℝ) * 64 < Q ^ (2 : ℕ) := by nlinarith
        nlinarith [sq_nonneg Q]
      linarith
    have houter_pos :
        0 < Real.logb 2 (32 * max 3 θ / (α ^ ((1 / 4 : ℝ))) ^ 2) / (α / (r : ℝ)) + 1 := by
      have hinner_ge1 : (1 : ℝ) ≤ 32 * max 3 θ / (α ^ ((1 / 4 : ℝ))) ^ 2 := by
        rw [one_le_div (sq_pos_of_pos (Real.rpow_pos_of_pos hα0 _))]
        have hsq1 : (α ^ ((1 / 4 : ℝ))) ^ 2 ≤ 1 := by
          rw [hsq]; exact (Real.rpow_lt_one hα0.le hα1 (by norm_num)).le
        have hth3 : (3 : ℝ) ≤ max 3 θ := le_max_left 3 θ
        linarith
      have hlog_nn : 0 ≤ Real.logb 2 (32 * max 3 θ / (α ^ ((1 / 4 : ℝ))) ^ 2) :=
        Real.logb_nonneg (by norm_num) hinner_ge1
      have hdiv_nn :
          0 ≤ Real.logb 2 (32 * max 3 θ / (α ^ ((1 / 4 : ℝ))) ^ 2) / (α / (r : ℝ)) :=
        div_nonneg hlog_nn (div_pos hα0 hr0).le
      linarith
    calc
      Real.logb 2 (Real.logb 2 (32 * max 3 θ / (α ^ ((1 / 4 : ℝ))) ^ 2) / (α / (r : ℝ)) + 1)
        ≤ Real.logb 2 (Q ^ (4 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) houter_pos houter_arg
      _ = 4 * L := by rw [Real.logb_pow]; push_cast; rfl
  rw [compBudget_eq, ht3]
  rw [cMain_eq] at ht1
  linarith only [ht1, ht2, ht4, hL_gt]

end LowCostHelpers

/-! ### Claim `cl_low_cost` and Lemma `lem_low_cost` (`low_cost.tex:32-263`) -/

section LowCostMain

variable {X Y : Type*} [Fintype X] [Fintype Y] {r k : ℕ} {Msg : Fin (r + 1) → Type*}
  [∀ i, Fintype (Msg i)]

/-- Claim `cl_low_cost` (`low_cost.tex:70-263`): if a resolved piece `G_{good, b}` of `S_good ∩ U`
carries at least `2⁻⁶` of `U`'s weighted advantage, then `((π_{<k}) | G_good, E_{good, b})`
witnesses `InductionTarget`. -/
theorem cl_low_cost (hr : 2 ≤ r) {C_A C_B α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ))))
    (hCA : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_A)
    (hCB : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_B)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (hsuc_f : maxSuccessProb μ f C_A C_B r ≤ 1 / 2 + α / 2)
    (hrect : HasRectProp π (prodDist μ (k + 1)))
    {V U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hVrect : IsRectEvent π.toView V) (hVpos : (2 : ℝ) ^ (-12 : ℤ) ≤ evProb π V)
    (hVadv : 0 < expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) (fun p => p.2.2) V)
    (hU : IsMaxU π f V U)
    (res : ResolveResult (piLtView π) (liftMid (goodMid C_A C_B α π μ U) ∩ U)
      (prodDist μ k) (xorFun f k) ((2 : ℝ) ^ (-12 : ℤ)))
    (b : Bool)
    (hGb_adv : (2 : ℝ) ^ (-6 : ℤ) *
        weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U ≤
        weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2))
          (res.G ∩ {p | ((piLtView π).yOf p, (piLtView π).mOf p) ∈ res.E b})) :
    InductionTarget C_A C_B α π μ f V := by
  let GM := goodMid C_A C_B α π μ U
  have hS : IsPartialRectEvent (liftMid GM) := isPartialRectEvent_of_mid GM
  have hbridge := resolve_piLt_bridge hr hα0 hα_ub hCA hCB π μ f hrect hVrect hVpos hVadv hU
    hS res b hGb_adv
  set Gb := res.G ∩ {p | ((piLtView π).yOf p, (piLtView π).mOf p) ∈ res.E b}
  set vG := (piLtView π).filterView res.G res.G_supp
  set π_new := vG.toGenProtocol
  set V_new : Set ((Fin k → X) × (Fin k → Y) × Transcript r (MsgLt X r Msg)) :=
    {q | (q.2.1, q.2.2) ∈ res.E b}
  rcases hbridge with ⟨hGb_pt, hGb_sub_SU, hGb_cond_ge, hGb_pos, hπ_new_rect, hV_new_rect,
    hVnew_ge, hphiCost_res, hadv_eq, hmaj⟩
  have hVpos0 : 0 < evProb π V := lt_of_lt_of_le (by norm_num) hVpos
  obtain ⟨hUpos, hUadv⟩ := max_U_pos π f (prop_cs_partial_iii hVrect) hVpos0 hVadv hU
  have hSUpos : 0 < evProb π (liftMid GM ∩ U) :=
    lt_of_lt_of_le hGb_pos (evProb_mono π hGb_sub_SU)
  have hGb_sub_U : Gb ⊆ U := hGb_sub_SU.trans Set.inter_subset_right
  have hGb_inter_U : Gb ∩ U = Gb := Set.inter_eq_left.mpr hGb_sub_U
  have hcost_good := phiCost_good_drop hr hα0 hα_ub hCA hCB π μ hrect hU.1 hSUpos
  have hlog_SU_le_Gb :
      Real.logb 2 (1 / evProb π (liftMid GM ∩ U)) ≤ Real.logb 2 (1 / evProb π Gb) :=
    Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr hSUpos)
      (one_div_le_one_div_of_le hGb_pos (evProb_mono π hGb_sub_SU))
  -- Equation `(eqn_cost_good)` (`low_cost.tex:116`).
  have hcost_tot : phiCost C_A C_B α cMain π_new.toView μ V_new ≤
      phiCost C_A C_B α cMain π.toView μ U + 6 * Real.logb 2 (1 / evProb π Gb) +
        (1 / 8) * Real.logb 2 (1 / α) := by
    linarith
  have hGb_adv_pos : 0 < expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) Gb := by
    have hUw : 0 < weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U := by
      rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn]; exact mul_pos hUpos hUadv
    have hGw : 0 < weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) Gb :=
      lt_of_lt_of_le (mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-6 : ℤ)) hUw) hGb_adv
    rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn] at hGw
    exact (mul_pos_iff_of_pos_left hGb_pos).mp hGw
  have hmaxU := (lem_max_U hα0 (cMain_alpha_lt_one hr hα_ub)
    (cMain_budget_sub_ge hr hα0 hα_ub hCA).2 (cMain_budget_sub_ge hr hα0 hα_ub hCB).2
    π μ f hrect hVrect hVpos0 hVadv hU).2
  have hcond_UV_pos : 0 < evProbCond π U V := by
    rw [evProbCond_eq_div, Set.inter_eq_left.mpr hU.2.1]; exact div_pos hUpos hVpos0
  have hlog_UV_nn : 0 ≤ Real.logb 2 (1 / evProbCond π U V) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hcond_UV_pos).mpr (evProbCond_le_one ..))
  have hlog_UV_eq : Real.logb 2 (1 / evProbCond π U V) =
      Real.logb 2 (1 / evProb π U) - Real.logb 2 (1 / evProb π V) := by
    rw [evProbCond_eq_div, Set.inter_eq_left.mpr hU.2.1, one_div_div,
      show evProb π V / evProb π U = (1 / evProb π U) / (1 / evProb π V) by
        field_simp [hUpos.ne', hVpos0.ne'],
      Real.logb_div (one_div_pos.mpr hUpos).ne' (one_div_pos.mpr hVpos0).ne']
  have hlog_V_le : Real.logb 2 (1 / evProb π V) ≤ 12 := by
    have h1 : 1 / evProb π V ≤ (2 : ℝ) ^ (12 : ℕ) := by
      rw [div_le_iff₀ hVpos0]
      have : (2 : ℝ) ^ (-12 : ℤ) * (2 : ℝ) ^ (12 : ℕ) = 1 := by norm_num
      nlinarith
    calc
      Real.logb 2 (1 / evProb π V) ≤ Real.logb 2 ((2 : ℝ) ^ (12 : ℕ)) :=
        Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr hVpos0) h1
      _ = 12 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have hp2 := prop_max_U_part2 π f hGb_sub_U hUpos hUadv (s := (2 : ℝ) ^ (6 : ℕ)) (t := 6)
    (by norm_num) (by norm_num) (by
      have hmul := mul_le_mul_of_nonneg_left hGb_adv
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ))
      rw [← mul_assoc, show (2 : ℝ) ^ (6 : ℕ) * (2 : ℝ) ^ (-6 : ℤ) = 1 by norm_num,
        one_mul] at hmul
      exact hmul)
  have hlog_s : Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) = 6 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  rw [hlog_s] at hp2
  have hlogα_gt := cMain_log_alpha_gt_const hr hα0 hα_ub
  by_cases hU_small : evProb π U ≤ α ^ ((1 / 8 : ℝ))
  · -- Case 1: `π(U) ≤ α^(1/8)` (`low_cost.tex:123-157`).
    have hadv_decs : expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) Gb ≤
        expectedAdvOn π_new (fun p => xorFun f k p.1 p.2.1) (fun p => p.2.2) V_new := by
      rw [hadv_eq]
      have h1 := lem_cost_decs_adv_part1 π μ f hrect.hasPartialRectProp hGb_pt hU.1
        (by rwa [hGb_inter_U]) b (by simpa only [hGb_inter_U] using hmaj)
      simpa only [hGb_inter_U] using h1
    have hnew_adv_pos : 0 < expectedAdvOn π_new (fun p => xorFun f k p.1 p.2.1)
        (fun p => p.2.2) V_new := lt_of_lt_of_le hGb_adv_pos hadv_decs
    have hphiAdv_le : phiAdv π_new.toView f V_new ≤ phiPtAdv π f Gb := by
      rw [phiAdv_eq, phiPtAdv_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Real.logb_le_logb_of_le (by norm_num) (inv_pos.mpr hnew_adv_pos)
        (inv_anti₀ hGb_adv_pos hadv_decs)
    have hlog_U_ge : (1 / 8 : ℝ) * Real.logb 2 (1 / α) ≤ Real.logb 2 (1 / evProb π U) := by
      have h1 : 1 / α ^ ((1 / 8 : ℝ)) ≤ 1 / evProb π U :=
        one_div_le_one_div_of_le hUpos hU_small
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (one_div_pos.mpr (Real.rpow_pos_of_pos hα0 _)) h1
      have h3 : Real.logb 2 (1 / α ^ ((1 / 8 : ℝ))) = (1 / 8 : ℝ) * Real.logb 2 (1 / α) := by
        rw [Real.logb_div one_ne_zero (Real.rpow_pos_of_pos hα0 _).ne',
          Real.logb_div one_ne_zero hα0.ne', Real.logb_one, zero_sub, zero_sub,
          Real.logb_rpow_eq_mul_logb_of_pos hα0]
        ring
      linarith
    refine ⟨π_new, V_new, hπ_new_rect, hV_new_rect, hVnew_ge, hnew_adv_pos, ?_⟩
    rw [phi_eq]
    rw [phiPt_eq] at hmaxU
    linarith
  · -- Case 2: `α^(1/8) < π(U)` (`low_cost.tex:159-263`).
    push Not at hU_small
    -- Express `Gb = (liftMid GM ∩ U) ∩ {p | (p.1, initVec p.2.1, p.2.2) ∈ PLt}`.
    obtain ⟨SG, hSG_rect, hG_eq⟩ := res.G_rect
    rcases hSG_rect with ⟨AG, BG, hSG_eq⟩
    let PLt : Set ((Fin (k + 1) → X) × (Fin k → Y) × Transcript r Msg) :=
      {q | (initVec q.1, msgToLt (lastCoord q.1) q.2.2) ∈ AG ∧
           (q.2.1, msgToLt (lastCoord q.1) q.2.2) ∈ BG ∧
           (q.2.1, msgToLt (lastCoord q.1) q.2.2) ∈ res.E b}
    have hGb_eq_PLt : Gb = (liftMid GM ∩ U) ∩ {p | (p.1, initVec p.2.1, p.2.2) ∈ PLt} := by
      ext p
      have hpSG : p ∈ SG ↔ (initVec p.1, msgToLt (lastCoord p.1) p.2.2) ∈ AG ∧
          (initVec p.2.1, msgToLt (lastCoord p.1) p.2.2) ∈ BG := by
        rw [hSG_eq]; rfl
      simp only [Gb, hG_eq, PLt, piLtView_yOf, piLtView_mOf, Set.mem_inter_iff,
        Set.mem_ofPred_eq, hpSG]
      tauto
    -- Cost upper bounds on `piLastView π | Gb` via 5-step conditional `Y_k`-invariance.
    have hθ_lt : thetaCostView (piLastView π) μ Gb < α ^ (-(1 / 2 : ℝ)) := by
      rw [thetaCostView_eq, hGb_eq_PLt]
      exact expectCond_lt_of_good_resolved π μ hrect.hasPartialRectProp hU.1 GM PLt
        (by rwa [← hGb_eq_PLt]) _ (fun _ _ _ hm => hm.2.1)
    have hA_lt : chiSqCostAView (piLastView π) μ Gb <
        (2 : ℝ) ^ (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) := by
      rw [chiSqCostAView_eq, hGb_eq_PLt]
      exact expectCond_lt_of_good_resolved π μ hrect.hasPartialRectProp hU.1 GM PLt
        (by rwa [← hGb_eq_PLt]) _ (fun _ _ _ hm => hm.2.2.2.1)
    have hB_lt : chiSqCostBView (piLastView π) μ Gb <
        (2 : ℝ) ^ (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) := by
      rw [chiSqCostBView_eq, hGb_eq_PLt]
      exact expectCond_lt_of_good_resolved π μ hrect.hasPartialRectProp hU.1 GM PLt
        (by rwa [← hGb_eq_PLt]) _ (fun _ _ _ hm => hm.2.2.2.2.2)
    -- Apply `lem_compression_maxSuccessProb` to `piLastView π` on `Gb`.
    obtain ⟨p₀, _, _⟩ := (evProb_pos_iff π Gb).mp hGb_pos
    have : Nonempty Y := ⟨lastCoord p₀.2.1⟩
    have : ∀ i : Fin (r + 1), Nonempty (Msg i) := fun i => ⟨p₀.2.2 i⟩
    have : ∀ i : Fin (r + 1), Nonempty (MsgLast Y k r Msg i) := fun i => by
      cases i with
      | mk t ht =>
        cases t with
        | zero => exact ⟨ULift.up (p₀.2.2 ⟨0, ht⟩)⟩
        | succ n =>
          cases n with
          | zero => exact ⟨(initVec p₀.2.1, p₀.2.2 ⟨1, ht⟩)⟩
          | succ m => exact ⟨ULift.up (p₀.2.2 ⟨m + 2, ht⟩)⟩
    have hα1 : α < 1 := cMain_alpha_lt_one hr hα_ub
    set δ₁ : ℝ := α ^ ((1 / 4 : ℝ))
    set δ₂ : ℝ := α / (r : ℝ)
    have hδ₁0 : 0 < δ₁ := Real.rpow_pos_of_pos hα0 _
    have hδ₁1 : δ₁ < 1 / 2 := by
      have hα16 : α < (1 / 2 : ℝ) ^ (4 : ℕ) := by
        have hlog16 : Real.logb 2 (16 : ℝ) = 4 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]; norm_num
        have h16 : (16 : ℝ) < 1 / α := by
          by_contra hle; push Not at hle
          have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (one_div_pos.mpr hα0) hle
          linarith
        rw [lt_div_iff₀ hα0] at h16; norm_num; linarith
      calc
        δ₁ < ((1 / 2 : ℝ) ^ (4 : ℕ)) ^ ((1 / 4 : ℝ)) :=
          Real.rpow_lt_rpow hα0.le hα16 (by norm_num)
        _ = 1 / 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hδ₂0 : 0 < δ₂ := div_pos hα0 (by positivity)
    have hδ₂1 : δ₂ < 1 / 2 := by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (r : ℝ))]; linarith
    have hlast_rect : HasRectProp
        ((piLastView π).filterView Gb ((evProb_pos_iff π Gb).mp hGb_pos)).toGenProtocol μ :=
      hasRectProp_filterView_toGenProtocol (piLastView π) μ Gb _
        (prop_pi_last_rect (by omega) π μ Gb
          (prop_cs_partial_ii hrect.hasPartialRectProp hGb_pt hGb_pos))
    have hcomp := lem_compression_maxSuccessProb hr (piLastView π) μ Gb f
      ((msgLastLastEquiv hr).trans eLast) hGb_pos hlast_rect hδ₁0 hδ₁1 hδ₂0 hδ₂1
    have hbudA := compBudget_le_of_cMain hr hα0 hα_ub hCA hA_lt hθ_lt
    have hbudB := compBudget_le_of_cMain hr hα0 hα_ub hCB hB_lt hθ_lt
    have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hmono := maxSuccessProb_mono (μ := μ) (f := f) (r := r)
      (compBudget_nonneg hrR hδ₁0 hδ₁1 hδ₂0 hδ₂1)
      (compBudget_nonneg hrR hδ₁0 hδ₁1 hδ₂0 hδ₂1) hbudA hbudB
    have hsuc_le : 1 / 2 + (δ₁ / (32 * max 3 (thetaCostView (piLastView π) μ Gb))) *
        (weightedAdvOn (piLastView π).law
          (fun z => f ((piLastView π).xOf z) ((piLastView π).yOf z))
          (fun z => ((piLastView π).xOf z, (piLastView π).mOf z)) Gb - 3 * δ₁) -
        (r : ℝ) * δ₂ ≤ 1 / 2 + α / 2 :=
      (hcomp.trans hmono).trans hsuc_f
    -- Relate `piLastView` weighted advantage to `mid`-conditioned weighted advantage.
    have hw_eq : weightedAdvOn (piLastView π).law
        (fun z => f ((piLastView π).xOf z) ((piLastView π).yOf z))
        (fun z => ((piLastView π).xOf z, (piLastView π).mOf z)) Gb =
        weightedAdvOn π (fun p => f (lastCoord p.1) (lastCoord p.2.1))
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) Gb := by
      let eMid : (X × (Fin k → Y) × Transcript r Msg) ≃
          (X × Transcript r (MsgLast Y k r Msg)) :=
        { toFun := fun q => (q.1, msgToLast q.2.1 q.2.2)
          invFun := fun q => (q.1, msgFromLast (by omega) q.2)
          left_inv := fun ⟨xk, ylt, m⟩ => by
            refine Prod.ext rfl (Prod.ext rfl ?_)
            funext i
            cases i with | mk t ht => cases t with | zero => rfl | succ n => cases n <;> rfl
          right_inv := fun ⟨xk, m⟩ => by
            refine Prod.ext rfl ?_
            funext i
            cases i with | mk t ht => cases t with | zero => rfl | succ n => cases n <;> rfl }
      have he := expectedAdvOn_comp_equiv π (fun p => f (lastCoord p.1) (lastCoord p.2.1))
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) eMid Gb
      rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn, weightedAdvOn_eq_evProb_mul_expectedAdvOn]
      exact congrArg (evProb π Gb * ·) he
    rw [hw_eq] at hsuc_le
    -- Deduce `weightedAdvOn π (f x_k y_k) mid Gb ≤ 86 * α^(1/4)`.
    have hmax3_le : max 3 (thetaCostView (piLastView π) μ Gb) ≤ α ^ (-(1 / 2 : ℝ)) := by
      refine max_le ?_ hθ_lt.le
      have h9 : (9 : ℝ) ≤ 1 / α := by
        have hlog9 : Real.logb 2 (16 : ℝ) = 4 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]; norm_num
        by_contra hle; push Not at hle
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (one_div_pos.mpr hα0)
          (by linarith : 1 / α ≤ 16)
        linarith
      have h1 : (3 : ℝ) ≤ Real.sqrt (1 / α) := by
        rw [show (3 : ℝ) = Real.sqrt 9 by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt h9
      have h2 : Real.sqrt (1 / α) = α ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow hα0.le, ← Real.rpow_neg hα0.le]
      linarith
    have hmax3_pos : 0 < max 3 (thetaCostView (piLastView π) μ Gb) :=
      lt_of_lt_of_le (by norm_num) (le_max_left 3 _)
    have hrδ₂ : (r : ℝ) * δ₂ = α := mul_div_cancel₀ α (by positivity : (r : ℝ) ≠ 0)
    have hWAdv_le : weightedAdvOn π (fun p => f (lastCoord p.1) (lastCoord p.2.1))
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) Gb ≤ 86 * α ^ ((1 / 4 : ℝ)) := by
      have hstep1 : (δ₁ / (32 * max 3 (thetaCostView (piLastView π) μ Gb))) *
          (weightedAdvOn π (fun p => f (lastCoord p.1) (lastCoord p.2.1))
            (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) Gb - 3 * δ₁) ≤
          (3 / 2 : ℝ) * α := by
        linarith [hrδ₂]
      have hstep2 : weightedAdvOn π (fun p => f (lastCoord p.1) (lastCoord p.2.1))
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) Gb - 3 * δ₁ ≤
          (3 / 2 : ℝ) * α * (32 * max 3 (thetaCostView (piLastView π) μ Gb) / δ₁) := by
        have hpos : 0 < δ₁ / (32 * max 3 (thetaCostView (piLastView π) μ Gb)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hstep1
          (by positivity : 0 ≤ 32 * max 3 (thetaCostView (piLastView π) μ Gb) / δ₁)
        have hcancel : (32 * max 3 (thetaCostView (piLastView π) μ Gb) / δ₁) *
            (δ₁ / (32 * max 3 (thetaCostView (piLastView π) μ Gb))) = 1 := by
          field_simp [hδ₁0.ne', hmax3_pos.ne']
        rw [← mul_assoc, hcancel, one_mul] at hmul
        exact hmul.trans_eq (mul_comm _ _)
      have hstep3 :
          (3 / 2 : ℝ) * α * (32 * max 3 (thetaCostView (piLastView π) μ Gb) / δ₁) ≤
          48 * α ^ ((1 / 4 : ℝ)) := by
        calc
          _ ≤ (3 / 2 : ℝ) * α * (32 * α ^ (-(1 / 2 : ℝ)) / δ₁) := by
              refine mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax3_le (by norm_num))
                  hδ₁0.le) (by positivity)
          _ = 48 * (α * α ^ (-(1 / 2 : ℝ)) / α ^ ((1 / 4 : ℝ))) := by
              dsimp only [δ₁]; ring
          _ = 48 * α ^ ((1 / 4 : ℝ)) := by
              congr 1
              calc
                α * α ^ (-(1 / 2 : ℝ)) / α ^ ((1 / 4 : ℝ))
                  = α ^ (1 : ℝ) * α ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 4 : ℝ)) := by
                    rw [div_eq_mul_inv, ← Real.rpow_neg hα0.le, Real.rpow_one]
                _ = α ^ ((1 : ℝ) + -(1 / 2 : ℝ) + -(1 / 4 : ℝ)) := by
                    rw [← Real.rpow_add hα0, ← Real.rpow_add hα0]
                _ = α ^ ((1 / 4 : ℝ)) := by congr 1; norm_num
      dsimp only [δ₁] at hstep2 hstep3
      linarith only [hstep2, hstep3, Real.rpow_pos_of_pos hα0 (1 / 4 : ℝ)]
    -- Apply `lem_cost_decs_adv_part2` with `η = 86 * α^(1/4) / π(Gb)`.
    set η : ℝ := 86 * α ^ ((1 / 4 : ℝ)) / evProb π Gb
    have hη0 : 0 < η := div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hα0 _)) hGb_pos
    have hη_adv : expectedAdvOn π (fun p => f (lastCoord p.1) (lastCoord p.2.1))
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (Gb ∩ U) ≤ η := by
      rw [hGb_inter_U, expectedAdvOn_eq_div _ _ _ hGb_pos]
      exact div_le_div_of_nonneg_right hWAdv_le hGb_pos.le
    have hGb_lb : (2 : ℝ) ^ (-12 : ℤ) * α ^ ((1 / 8 : ℝ)) ≤ evProb π Gb := by
      have h1 : (2 : ℝ) ^ (-12 : ℤ) * evProb π U ≤ evProb π Gb := by
        rw [evProbCond_eq_div, hGb_inter_U, le_div_iff₀ hUpos] at hGb_cond_ge
        exact hGb_cond_ge
      exact (mul_le_mul_of_nonneg_left hU_small.le (by norm_num)).trans h1
    have hη_ub : η ≤ (2 : ℝ) ^ (20 : ℕ) * α ^ ((1 / 8 : ℝ)) := by
      dsimp only [η]
      rw [div_le_iff₀ hGb_pos]
      calc
        86 * α ^ ((1 / 4 : ℝ))
          ≤ ((2 : ℝ) ^ (20 : ℕ) * (2 : ℝ) ^ (-12 : ℤ)) * α ^ ((1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hα0.le _)
        _ = (2 : ℝ) ^ (20 : ℕ) * α ^ ((1 / 8 : ℝ)) *
              ((2 : ℝ) ^ (-12 : ℤ) * α ^ ((1 / 8 : ℝ))) := by
            have hq : α ^ ((1 / 8 : ℝ)) * α ^ ((1 / 8 : ℝ)) = α ^ ((1 / 4 : ℝ)) := by
              rw [← Real.rpow_add hα0]; norm_num
            calc
              _ = ((2 : ℝ) ^ (20 : ℕ) * (2 : ℝ) ^ (-12 : ℤ)) *
                    (α ^ ((1 / 8 : ℝ)) * α ^ ((1 / 8 : ℝ))) := by rw [hq]
              _ = _ := by ring
        _ ≤ (2 : ℝ) ^ (20 : ℕ) * α ^ ((1 / 8 : ℝ)) * evProb π Gb :=
            mul_le_mul_of_nonneg_left hGb_lb (by positivity)
    have hη_quarter_ub : η ^ ((1 / 4 : ℝ)) ≤ 32 * α ^ ((1 / 32 : ℝ)) := by
      calc
        η ^ ((1 / 4 : ℝ))
          ≤ ((2 : ℝ) ^ (20 : ℕ) * α ^ ((1 / 8 : ℝ))) ^ ((1 / 4 : ℝ)) :=
            Real.rpow_le_rpow hη0.le hη_ub (by norm_num)
        _ = ((2 : ℝ) ^ (20 : ℕ)) ^ ((1 / 4 : ℝ)) * (α ^ ((1 / 8 : ℝ))) ^ ((1 / 4 : ℝ)) :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hα0.le _)
        _ = 32 * α ^ ((1 / 32 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul hα0.le]
            norm_num
    have h32_small : 32 * α ^ ((1 / 32 : ℝ)) ≤ (2 : ℝ) ^ (-7 : ℤ) := by
      have hα_tiny : α ≤ (2 : ℝ) ^ (-16384 : ℤ) := by
        have h1 : (2 : ℝ) ^ (16384 : ℕ) ≤ 1 / α := by
          by_contra hlt; push Not at hlt
          have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (one_div_pos.mpr hα0) hlt
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
          linarith only [hlog, hlogα_gt]
        rw [le_div_iff₀ hα0] at h1
        have h2 : (2 : ℝ) ^ (-16384 : ℤ) * (2 : ℝ) ^ (16384 : ℕ) = 1 := by
          rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_add two_pos]; norm_num
        have hmul := mul_le_mul_of_nonneg_left h1
          (zpow_pos (two_pos : (0 : ℝ) < 2) (-16384 : ℤ)).le
        rwa [← mul_assoc, h2, one_mul, mul_one] at hmul
      have hrp : α ^ ((1 / 32 : ℝ)) ≤ (2 : ℝ) ^ (-512 : ℤ) := by
        calc
          α ^ ((1 / 32 : ℝ)) ≤ ((2 : ℝ) ^ (-16384 : ℤ)) ^ ((1 / 32 : ℝ)) :=
            Real.rpow_le_rpow hα0.le hα_tiny (by norm_num)
          _ = (2 : ℝ) ^ (-512 : ℤ) := by
            rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le]
            norm_num
      have hpow : 32 * (2 : ℝ) ^ (-512 : ℤ) ≤ (2 : ℝ) ^ (-7 : ℤ) := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℤ) by norm_num,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact (mul_le_mul_of_nonneg_left hrp (by norm_num)).trans hpow
    have hη_small :
        η ^ ((1 / 4 : ℝ)) * maxUScore π f U ≤ (1 / 2) * maxUScore π f (Gb ∩ U) := by
      rw [hGb_inter_U]
      have hscore_ge : (2 : ℝ) ^ (-6 : ℤ) * maxUScore π f U ≤ maxUScore π f Gb := by
        have hsqrt_le : Real.sqrt (evProb π Gb) ≤ Real.sqrt (evProb π U) :=
          Real.sqrt_le_sqrt (evProb_mono π hGb_sub_U)
        have hsqrt_pos : 0 < Real.sqrt (evProb π Gb) := Real.sqrt_pos.mpr hGb_pos
        have h1 : Real.sqrt (evProb π Gb) * ((2 : ℝ) ^ (-6 : ℤ) * maxUScore π f U) ≤
            Real.sqrt (evProb π Gb) * maxUScore π f Gb := by
          have hGw : Real.sqrt (evProb π Gb) * maxUScore π f Gb =
              weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
                (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) Gb := by
            rw [maxUScore_eq, weightedAdvOn_eq_evProb_mul_expectedAdvOn, ← mul_assoc,
              Real.mul_self_sqrt hGb_pos.le]
          have hUw : Real.sqrt (evProb π U) * maxUScore π f U =
              weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
                (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U := by
            rw [maxUScore_eq, weightedAdvOn_eq_evProb_mul_expectedAdvOn, ← mul_assoc,
              Real.mul_self_sqrt hUpos.le]
          have hmsU_nn : 0 ≤ maxUScore π f U := by
            rw [maxUScore_eq]; exact mul_nonneg (Real.sqrt_nonneg _) (expectedAdvOn_nonneg ..)
          calc
            Real.sqrt (evProb π Gb) * ((2 : ℝ) ^ (-6 : ℤ) * maxUScore π f U)
              = (2 : ℝ) ^ (-6 : ℤ) * (Real.sqrt (evProb π Gb) * maxUScore π f U) := by ring
            _ ≤ (2 : ℝ) ^ (-6 : ℤ) * (Real.sqrt (evProb π U) * maxUScore π f U) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hsqrt_le hmsU_nn) (by norm_num)
            _ = (2 : ℝ) ^ (-6 : ℤ) * weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
                  (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U := by rw [hUw]
            _ ≤ weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
                  (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) Gb := hGb_adv
            _ = Real.sqrt (evProb π Gb) * maxUScore π f Gb := hGw.symm
        exact le_of_mul_le_mul_left h1 hsqrt_pos
      have hmsU_nn : 0 ≤ maxUScore π f U := by
        rw [maxUScore_eq]; exact mul_nonneg (Real.sqrt_nonneg _) (expectedAdvOn_nonneg ..)
      have hhalf_ge :
          (2 : ℝ) ^ (-7 : ℤ) * maxUScore π f U ≤ (1 / 2) * maxUScore π f Gb := by
        have h2 : (2 : ℝ) ^ (-7 : ℤ) = (1 / 2) * (2 : ℝ) ^ (-6 : ℤ) := by norm_num
        rw [h2, mul_assoc]
        exact mul_le_mul_of_nonneg_left hscore_ge (by norm_num)
      exact (mul_le_mul_of_nonneg_right (hη_quarter_ub.trans h32_small) hmsU_nn).trans hhalf_ge
    have hadv_decs2 := lem_cost_decs_adv_part2 π μ f hrect.hasPartialRectProp hU hGb_pt
      (by rwa [hGb_inter_U]) b (by simpa only [hGb_inter_U] using hmaj) hη0 hη_adv hη_small
    rw [hGb_inter_U, ← hadv_eq] at hadv_decs2
    have hη_neg_half_ge :
        (2 : ℝ) ^ (-10 : ℤ) * α ^ (-(1 / 16 : ℝ)) ≤ η ^ (-(1 / 2 : ℝ)) := by
      have hsq : η ^ ((1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (10 : ℕ) * α ^ ((1 / 16 : ℝ)) := by
        have h1 : (η ^ ((1 / 4 : ℝ))) ^ 2 = η ^ ((1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hη0.le]; norm_num
        have h2 :
            (32 * α ^ ((1 / 32 : ℝ))) ^ 2 = (2 : ℝ) ^ (10 : ℕ) * α ^ ((1 / 16 : ℝ)) := by
          rw [mul_pow, show (32 : ℝ) ^ 2 = (2 : ℝ) ^ (10 : ℕ) by norm_num,
            ← Real.rpow_natCast (α ^ _), ← Real.rpow_mul hα0.le]; norm_num
        rw [← h1, ← h2]
        exact pow_le_pow_left₀ (Real.rpow_nonneg hη0.le _) hη_quarter_ub 2
      rw [Real.rpow_neg hη0.le, Real.rpow_neg hα0.le]
      have h1 := inv_anti₀ (Real.rpow_pos_of_pos hη0 _) hsq
      rw [mul_inv, show ((2 : ℝ) ^ (10 : ℕ))⁻¹ = (2 : ℝ) ^ (-10 : ℤ) by norm_num] at h1
      exact h1
    have hadv_gain : (2 : ℝ) ^ (-11 : ℤ) * α ^ (-(1 / 16 : ℝ)) *
        expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) Gb ≤
        expectedAdvOn π_new (fun p => xorFun f k p.1 p.2.1) (fun p => p.2.2) V_new := by
      have hfac :
          (2 : ℝ) ^ (-11 : ℤ) * α ^ (-(1 / 16 : ℝ)) ≤ (1 / 2) * η ^ (-(1 / 2 : ℝ)) := by
        rw [show (2 : ℝ) ^ (-11 : ℤ) = (1 / 2) * (2 : ℝ) ^ (-10 : ℤ) by norm_num, mul_assoc]
        exact mul_le_mul_of_nonneg_left hη_neg_half_ge (by norm_num)
      exact (mul_le_mul_of_nonneg_right hfac hGb_adv_pos.le).trans hadv_decs2
    have hnew_adv_pos : 0 < expectedAdvOn π_new (fun p => xorFun f k p.1 p.2.1)
        (fun p => p.2.2) V_new :=
      lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hα0 _)) hGb_adv_pos)
        hadv_gain
    -- Equation `(eqn_adv_good_2)` (`low_cost.tex:247`).
    have hphiAdv_le : phiAdv π_new.toView f V_new ≤
        phiPtAdv π f Gb - 2 * Real.logb 2 (1 / α) + 352 := by
      rw [phiAdv_eq, phiPtAdv_eq]
      have hinv := inv_anti₀
        (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hα0 _)) hGb_adv_pos) hadv_gain
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (inv_pos.mpr hnew_adv_pos) hinv
      have hlog_rhs :
          Real.logb 2 (((2 : ℝ) ^ (-11 : ℤ) * α ^ (-(1 / 16 : ℝ)) *
            expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
              (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) Gb)⁻¹) =
          11 - (1 / 16) * Real.logb 2 (1 / α) +
            Real.logb 2 ((expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
              (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) Gb)⁻¹) := by
        rw [mul_inv, mul_inv, Real.logb_mul
            (mul_ne_zero (inv_ne_zero (by norm_num))
              (inv_ne_zero (Real.rpow_pos_of_pos hα0 _).ne'))
            (inv_ne_zero hGb_adv_pos.ne'),
          Real.logb_mul (inv_ne_zero (by norm_num)) (inv_ne_zero (Real.rpow_pos_of_pos hα0 _).ne'),
          Real.logb_inv, Real.logb_inv,
          show Real.logb 2 ((2 : ℝ) ^ (-11 : ℤ)) = -11 by
            rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]; norm_num,
          Real.logb_rpow_eq_mul_logb_of_pos hα0,
          Real.logb_div one_ne_zero hα0.ne', Real.logb_one, zero_sub]
        ring
      rw [hlog_rhs] at hlog
      simp only [GenProtocol.toView_law, GenProtocol.toView_xOf, GenProtocol.toView_yOf,
        GenProtocol.toView_mOf]
      linarith only [hlog]
    refine ⟨π_new, V_new, hπ_new_rect, hV_new_rect, hVnew_ge, hnew_adv_pos, ?_⟩
    rw [phi_eq]
    rw [phiPt_eq] at hmaxU
    linarith only [hcost_tot, hphiAdv_le, hp2, hmaxU, hlog_UV_nn, hlog_UV_eq, hlog_V_le,
      hlogα_gt]

/-- Lemma `lem_low_cost` (`low_cost.tex:32-101`): if `S_good` contributes at least `1 / 3` of
`U`'s weighted advantage, then `InductionTarget` holds. -/
theorem lem_low_cost (hr : 2 ≤ r) {C_A C_B α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ))))
    (hCA : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_A)
    (hCB : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_B)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (hsuc_f : maxSuccessProb μ f C_A C_B r ≤ 1 / 2 + α / 2)
    (hrect : HasRectProp π (prodDist μ (k + 1)))
    {V U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hVrect : IsRectEvent π.toView V) (hVpos : (2 : ℝ) ^ (-12 : ℤ) ≤ evProb π V)
    (hVadv : 0 < expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) (fun p => p.2.2) V)
    (hU : IsMaxU π f V U)
    (hprem : (1 / 3 : ℝ) *
        weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U ≤
      weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2))
        (liftMid (goodMid C_A C_B α π μ U) ∩ U)) :
    InductionTarget C_A C_B α π μ f V := by
  have hVpos0 : 0 < evProb π V := lt_of_lt_of_le (by norm_num) hVpos
  obtain ⟨hUpos, hUadv⟩ := max_U_pos π f (prop_cs_partial_iii hVrect) hVpos0 hVadv hU
  let g := fun p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg =>
    xorFun f (k + 1) p.1 p.2.1
  let R := fun p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg =>
    (lastCoord p.1, initVec p.2.1, p.2.2)
  have hUw_pos : 0 < weightedAdvOn π g R U := by
    rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn]; exact mul_pos hUpos hUadv
  have hSUpos : 0 < evProb π (liftMid (goodMid C_A C_B α π μ U) ∩ U) := by
    by_contra hle
    have h0 : evProb π (liftMid (goodMid C_A C_B α π μ U) ∩ U) = 0 :=
      le_antisymm (not_lt.mp hle) (evProb_nonneg ..)
    have hw0 : weightedAdvOn π g R (liftMid (goodMid C_A C_B α π μ U) ∩ U) = 0 := by
      rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn, h0, zero_mul]
    have hprem' : (1 / 3 : ℝ) * weightedAdvOn π g R U ≤
        weightedAdvOn π g R (liftMid (goodMid C_A C_B α π μ U) ∩ U) := hprem
    linarith
  obtain ⟨res⟩ :=
    lem_resolve_event (piLtView π) (liftMid (goodMid C_A C_B α π μ U) ∩ U) hSUpos
    (prodDist μ k) (xorFun f k) (γ := (2 : ℝ) ^ (-12 : ℤ)) (by norm_num) (by norm_num)
  by_cases hbig : ∃ b : Bool, (2 : ℝ) ^ (-6 : ℤ) * weightedAdvOn π g R U ≤
      weightedAdvOn π g R
        (res.G ∩ {p | ((piLtView π).yOf p, (piLtView π).mOf p) ∈ res.E b})
  · obtain ⟨b, hb⟩ := hbig
    exact cl_low_cost hr hα0 hα_ub hCA hCB π μ f eLast hsuc_f hrect hVrect hVpos hVadv hU
      res b hb
  · exfalso
    push Not at hbig
    have hlt := resolve_weightedAdv_lt_of_small_pieces π μ f hU hUpos
      (isPartialRectEvent_of_mid (goodMid C_A C_B α π μ U)) res hbig
    have hlt' : weightedAdvOn π g R (liftMid (goodMid C_A C_B α π μ U) ∩ U) <
        (2 : ℝ) ^ (-4 : ℤ) * weightedAdvOn π g R U := hlt
    have hprem' : (1 / 3 : ℝ) * weightedAdvOn π g R U ≤
        weightedAdvOn π g R (liftMid (goodMid C_A C_B α π μ U) ∩ U) := hprem
    have hcoeff : (2 : ℝ) ^ (-4 : ℤ) < 1 / 3 := by norm_num
    exact not_lt.mpr hprem' (hlt'.trans (mul_lt_mul_of_pos_right hcoeff hUw_pos))

end LowCostMain

/-! ### Low-Probability Event Bound and Main Lemma `lem_induction` (`proof_induction.tex`) -/

section InductionMain

variable {X Y : Type*} [Fintype X] [Fintype Y] {r k : ℕ} {Msg : Fin (r + 1) → Type*}
  [∀ i, Fintype (Msg i)]

/-- Generic Markov + Jensen bound (`proof_induction.tex:34-57`): if `g ≥ 0` is strictly positive
on `(piLastView π).toGenProtocol.support` with `E[g⁻¹] ≤ 1`, then for any `t > 0`, the
conditional probability given `U` that `condExpectMid π U g < t * π(U)` is at most `t`. -/
private theorem evProbCond_condExpectMid_lt_le
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    {U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hUpos : 0 < evProb π U)
    (g : X × Y × Transcript r (MsgLast Y k r Msg) → ℝ)
    (hg_nn : ∀ q, 0 ≤ g q)
    (hg_pos : ∀ q ∈ (piLastView π).toGenProtocol.support, 0 < g q)
    (hinv_le : expect (piLastView π).toGenProtocol (fun q => (g q)⁻¹) ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    evProbCond π
      {p | condExpectMid π U
            (fun xk yk ylt m => g (xk, yk, msgToLast ylt m))
            (lastCoord p.1) (initVec p.2.1) p.2.2 < t * evProb π U} U ≤ t := by
  classical
  let mid (p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
    (lastCoord p.1, initVec p.2.1, p.2.2)
  let gP (p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) : ℝ :=
    g (lastCoord p.1, lastCoord p.2.1, msgToLast (initVec p.2.1) p.2.2)
  let cMid (q : X × (Fin k → Y) × Transcript r Msg) : ℝ :=
    condExpectMid π U (fun xk yk ylt m => g (xk, yk, msgToLast ylt m)) q.1 q.2.1 q.2.2
  let L : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
    {p | cMid (mid p) < t * evProb π U}
  have hgP_pos : ∀ p ∈ π.support, 0 < gP p := fun p hp =>
    hg_pos _ (by
      change _ ∈ (π.map fun z =>
        (lastCoord z.1, lastCoord z.2.1, msgToLast (initVec z.2.1) z.2.2)).support
      rw [PMF.mem_support_map_iff]; exact ⟨p, hp, rfl⟩)
  -- On each positive-mass fiber `F q := {p ∈ U | mid p = q}`, `cMid q = expectCond π (F q) gP`.
  have hfiber : ∀ q : X × (Fin k → Y) × Transcript r Msg,
      0 < probEqOn π U mid q →
      (cMid q)⁻¹ * probEqOn π U mid q ≤
        ∑ p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg,
          if p ∈ U ∧ mid p = q then (π p).toReal * (gP p)⁻¹ else 0 := by
    intro ⟨xk, ylt, m⟩ hpos
    let F : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
      {p | p ∈ U ∧ mid p = (xk, ylt, m)}
    have hFpos : 0 < evProb π F := by rw [← probEqOn_eq_evProb]; exact hpos
    have hcMid_eq : cMid (xk, ylt, m) = expectCond π F gP := by
      rw [expectCond_eq_sum]
      change condExpectMid π U (fun xk yk ylt m => g (xk, yk, msgToLast ylt m)) xk ylt m = _
      rw [condExpectMid_eq]
      simp_rw [condProbEqOn_eq_div, div_mul_eq_mul_div, ← Finset.sum_div]
      rw [show evProb π F = probEqOn π U mid (xk, ylt, m) from (probEqOn_eq_evProb ..).symm]
      congr 1
      simp_rw [probEqOn_eq_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single (lastCoord p.2.1)]
      · by_cases hF : p ∈ F
        · rcases hF with ⟨hpU, hmid⟩
          rcases Prod.mk.inj hmid with ⟨h1, h23⟩
          rcases Prod.mk.inj h23 with ⟨h2, h3⟩
          simp only [F, gP, mid, Set.mem_ofPred_eq, hpU, h1, h2, h3, Prod.mk.injEq, and_self,
            ↓reduceIte]
        · have hnot :
              ¬ (p ∈ U ∧ (lastCoord p.2.1, (lastCoord p.1, initVec p.2.1, p.2.2)) =
                (lastCoord p.2.1, (xk, ylt, m))) :=
            fun ⟨hpU, heq⟩ => hF ⟨hpU, (Prod.mk.inj heq).2⟩
          rw [ite_eq_right hnot, ite_eq_right hF, zero_mul]
      · intro yk _ hyk
        rw [ite_eq_right, zero_mul]
        rintro ⟨-, heq⟩; exact hyk (Prod.mk.inj heq).1.symm
      · simp
    have hjensen := inv_expectCond_le_expectCond_inv π F hFpos (fun p _ hp => hgP_pos p hp)
    rw [← hcMid_eq] at hjensen
    have hmul := mul_le_mul_of_nonneg_right hjensen hFpos.le
    rw [expectCond_eq_sum, div_mul_cancel₀ _ hFpos.ne'] at hmul
    simpa only [F, Set.mem_ofPred_eq, ← probEqOn_eq_evProb] using hmul
  -- Sum the fiberwise inequality over all `q` with `cMid q < t * evProb π U`.
  have hsum_L : evProb π (L ∩ U) =
      ∑ q : X × (Fin k → Y) × Transcript r Msg,
        if cMid q < t * evProb π U then probEqOn π U mid q else 0 := by
    rw [evProb_eq_sum]
    simp_rw [probEqOn_eq_sum]
    trans ∑ p, ∑ q, if cMid q < t * evProb π U then
        (if p ∈ U ∧ mid p = q then (π p).toReal else 0) else 0
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single (mid p)]
      · by_cases h1 : cMid (mid p) < t * evProb π U <;>
          by_cases h2 : p ∈ U <;> simp [L, h1, h2]
      · intro q _ hq; split_ifs with h1 h2
        · exact absurd h2.2 hq.symm
        · rfl
        · rfl
      · simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
  have hmain : (t * evProb π U)⁻¹ * evProb π (L ∩ U) ≤ 1 := by
    calc
      (t * evProb π U)⁻¹ * evProb π (L ∩ U)
        = ∑ q : X × (Fin k → Y) × Transcript r Msg,
            if cMid q < t * evProb π U then
              (t * evProb π U)⁻¹ * probEqOn π U mid q else 0 := by
          rw [hsum_L, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      _ ≤ ∑ q : X × (Fin k → Y) × Transcript r Msg,
            ∑ p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg,
              if p ∈ U ∧ mid p = q then (π p).toReal * (gP p)⁻¹ else 0 := by
          refine Finset.sum_le_sum fun q _ => ?_
          by_cases hlt : cMid q < t * evProb π U
          · rw [ite_eq_left hlt]
            by_cases h0 : probEqOn π U mid q = 0
            · rw [h0, mul_zero]
              exact Finset.sum_nonneg fun p _ => by
                split_ifs; exacts [mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (hg_nn _)),
                  le_rfl]
            · have hpos : 0 < probEqOn π U mid q :=
                lt_of_le_of_ne (probEqOn_nonneg ..) (Ne.symm h0)
              have hcpos : 0 < cMid q := by
                obtain ⟨p₀, ⟨hp₀U, hp₀m⟩, hp₀s⟩ :=
                  (evProb_pos_iff π _).mp (by rwa [← probEqOn_eq_evProb])
                have hcond_pos : 0 < condProbEqOn π U (fun p => lastCoord p.2.1) mid
                    (lastCoord p₀.2.1) q := by
                  rw [condProbEqOn_eq_div]
                  refine div_pos ?_ hpos
                  rw [probEqOn_eq_evProb, evProb_pos_iff]
                  exact ⟨p₀, ⟨hp₀U, Prod.ext rfl hp₀m⟩, hp₀s⟩
                have hg0 : 0 < g (q.1, lastCoord p₀.2.1, msgToLast q.2.1 q.2.2) := by
                  have h1 : lastCoord p₀.1 = q.1 := congrArg Prod.fst hp₀m
                  have h2 : initVec p₀.2.1 = q.2.1 := congrArg (fun z => z.2.1) hp₀m
                  have h3 : p₀.2.2 = q.2.2 := congrArg (fun z => z.2.2) hp₀m
                  rw [← h1, ← h2, ← h3]; exact hgP_pos p₀ hp₀s
                dsimp only [cMid]
                rw [condExpectMid_eq]
                dsimp only [mid] at hcond_pos
                refine lt_of_lt_of_le (mul_pos hcond_pos hg0) ?_
                exact Finset.single_le_sum (s := Finset.univ)
                  (f := fun yk : Y =>
                    condProbEqOn π U (fun p => lastCoord p.2.1)
                      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) yk (q.1, q.2.1, q.2.2) *
                      g (q.1, yk, msgToLast q.2.1 q.2.2))
                  (fun yk _ => mul_nonneg (condProbEqOn_nonneg ..) (hg_nn _))
                  (Finset.mem_univ (lastCoord p₀.2.1))
              have hinv_le' : (t * evProb π U)⁻¹ ≤ (cMid q)⁻¹ := inv_anti₀ hcpos hlt.le
              exact (mul_le_mul_of_nonneg_right hinv_le' hpos.le).trans (hfiber q hpos)
          · rw [ite_eq_right hlt]
            exact Finset.sum_nonneg fun p _ => by
              split_ifs; exacts [mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (hg_nn _)),
                le_rfl]
      _ = ∑ p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg,
            if p ∈ U then (π p).toReal * (gP p)⁻¹ else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (mid p)]
          · simp
          · intro q _ hq; simp [Ne.symm hq]
          · simp
      _ ≤ expect π (fun p => (gP p)⁻¹) := by
          rw [expect_eq_sum]
          exact Finset.sum_le_sum fun p _ => by
            split_ifs; exacts [le_rfl, mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (hg_nn _))]
      _ = expect (piLastView π).toGenProtocol (fun q => (g q)⁻¹) := by
          rw [ProtocolView.toGenProtocol_eq_map, expect_map]; rfl
      _ ≤ 1 := hinv_le
  rw [evProbCond_eq_div, div_le_iff₀ hUpos]
  have hmul := mul_le_mul_of_nonneg_left hmain (mul_pos ht hUpos).le
  rw [← mul_assoc, mul_inv_cancel₀ (mul_pos ht hUpos).ne', one_mul, mul_one] at hmul
  exact hmul

/-- Conditional probability bound `π(S_lowprob | U) < 1 / 9` (`proof_induction.tex:34-61`). -/
theorem evProbCond_lowProb_lt (hr : 2 ≤ r) {C_A C_B α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ))))
    (hCA : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_A)
    (hCB : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_B)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (hrect : HasRectProp π (prodDist μ (k + 1)))
    {U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hUpos : 0 < evProb π U) :
    evProbCond π (liftMid (lowProbMid C_A C_B α π μ U)) U < 1 / 9 := by
  have hpiLast_rect : HasRectProp (piLastView π).toGenProtocol μ :=
    hasRectProp_toGenProtocol_of_univ (piLastView π) μ
      (prop_pi_last_rect (by omega) π μ Set.univ
        (prop_cs_partial_ii hrect.hasPartialRectProp
          ⟨Set.univ, Set.univ, Set.univ, by ext p; simp⟩
          (by rw [evProb_univ]; exact zero_lt_one)))
  let Lθ : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
    {p | condExpTheta π μ U (lastCoord p.1, initVec p.2.1, p.2.2) <
      α ^ ((1 / 32 : ℝ)) * evProb π U}
  let LA : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
    {p | condExpChiA π μ U (lastCoord p.1, initVec p.2.1, p.2.2) <
      (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) * evProb π U}
  let LB : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
    {p | condExpChiB π μ U (lastCoord p.1, initVec p.2.1, p.2.2) <
      (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) * evProb π U}
  have hEq : liftMid (lowProbMid C_A C_B α π μ U) = Lθ ∪ (LA ∪ LB) := by
    ext p; rfl
  have h1 : evProbCond π Lθ U ≤ α ^ ((1 / 32 : ℝ)) :=
    evProbCond_condExpectMid_lt_le π hUpos
      (fun q => thetaCostAt (piLastView π).toGenProtocol μ q.1 q.2.1 q.2.2)
      (fun _ => thetaCostAt_nonneg ..)
      (fun _ hp => thetaCostAt_pos_of_mem_support hpiLast_rect hp)
      (prop_expect_theta_inv_le (piLastView π).toGenProtocol μ)
      (Real.rpow_pos_of_pos hα0 _)
  have h2 : evProbCond π LA U ≤
      (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) :=
    evProbCond_condExpectMid_lt_le π hUpos
      (fun q => chiSqCostAAt (piLastView π).toGenProtocol μ q.1 q.2.1 q.2.2)
      (fun _ => chiSqCostAAt_nonneg ..)
      (fun _ hp => chiSqCostAAt_pos_of_mem_support hpiLast_rect hp)
      (prop_expect_chis_inv_A_le (piLastView π).toGenProtocol μ)
      (Real.rpow_pos_of_pos two_pos _)
  have h3 : evProbCond π LB U ≤
      (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) :=
    evProbCond_condExpectMid_lt_le π hUpos
      (fun q => chiSqCostBAt (piLastView π).toGenProtocol μ q.1 q.2.1 q.2.2)
      (fun _ => chiSqCostBAt_nonneg ..)
      (fun _ hp => chiSqCostBAt_pos_of_mem_support hpiLast_rect hp)
      (prop_expect_chis_inv_B_le (piLastView π).toGenProtocol μ)
      (Real.rpow_pos_of_pos two_pos _)
  have hlogα_gt : (16384 : ℝ) < Real.logb 2 (1 / α) := cMain_log_alpha_gt_const hr hα0 hα_ub
  have hα_lt : α ^ ((1 / 32 : ℝ)) < 1 / 27 := by
    have hα_le : α ≤ (2 : ℝ) ^ (-16384 : ℤ) := by
      have h16 : (2 : ℝ) ^ (16384 : ℕ) ≤ 1 / α := by
        by_contra hlt; push Not at hlt
        have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (one_div_pos.mpr hα0) hlt
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
        linarith
      rw [le_div_iff₀ hα0] at h16
      have hprod : (2 : ℝ) ^ (-16384 : ℤ) * (2 : ℝ) ^ (16384 : ℕ) = 1 := by
        rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_add two_pos]; norm_num
      have hmul := mul_le_mul_of_nonneg_left h16
        (zpow_pos (two_pos : (0 : ℝ) < 2) (-16384 : ℤ)).le
      rwa [← mul_assoc, hprod, one_mul, mul_one] at hmul
    calc
      α ^ ((1 / 32 : ℝ)) ≤ ((2 : ℝ) ^ (-16384 : ℤ)) ^ ((1 / 32 : ℝ)) :=
        Real.rpow_le_rpow hα0.le hα_le (by norm_num)
      _ = (2 : ℝ) ^ (-512 : ℤ) := by
        rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le]; norm_num
      _ ≤ (2 : ℝ) ^ (-5 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ < 1 / 27 := by norm_num
  have hA_lt :
      (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) < 1 / 27 := by
    have hsub := (cMain_budget_sub_ge hr hα0 hα_ub hCA).2
    calc
      (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α)))
        ≤ (2 : ℝ) ^ (-5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ < 1 / 27 := by
          rw [show (-5 : ℝ) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have hB_lt :
      (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) < 1 / 27 := by
    have hsub := (cMain_budget_sub_ge hr hα0 hα_ub hCB).2
    calc
      (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α)))
        ≤ (2 : ℝ) ^ (-5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ < 1 / 27 := by
          rw [show (-5 : ℝ) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have hunion1 := evProbCond_union_le π Lθ (LA ∪ LB) U
  have hunion2 := evProbCond_union_le π LA LB U
  rw [hEq]
  linarith

/-- Main Induction Lemma `lem_induction` (`setup.tex:136-144`, `proof_induction.tex:8-70`):
for `r ≥ 2`, `k ≥ 1` (`k + 1 ≥ 2` copies), a generalized protocol `π` for `f^{⊕(k+1)}`
with the rectangle property and boolean last message, and a rectangle event `V` with
`π(V) ≥ 2⁻¹²` and positive expected advantage, there exists a `k`-copy generalized protocol
`π_new` and rectangle event `V_new` with `π_new(V_new) ≥ 2⁻¹²`, positive expected advantage,
and `φ_k(π_new | V_new) ≤ φ_{k+1}(π | V) - (1 / 16) log₂(1 / α)`. -/
theorem lem_induction (hr : 2 ≤ r) {C_A C_B α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ))))
    (hCA : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_A)
    (hCB : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_B)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (hsuc_f : maxSuccessProb μ f C_A C_B r ≤ 1 / 2 + α / 2)
    (hrect : HasRectProp π (prodDist μ (k + 1)))
    {V : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hVrect : IsRectEvent π.toView V) (hVpos : (2 : ℝ) ^ (-12 : ℤ) ≤ evProb π V)
    (hVadv : 0 < expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) (fun p => p.2.2) V) :
    InductionTarget C_A C_B α π μ f V := by
  have hVpos0 : 0 < evProb π V := lt_of_lt_of_le (by norm_num) hVpos
  have hVpt : IsPartialRectEvent V := prop_cs_partial_iii hVrect
  obtain ⟨U, hU⟩ := exists_max_U π f hVpt
  obtain ⟨hUpos, hUadv⟩ := max_U_pos π f hVpt hVpos0 hVadv hU
  let g := fun p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg =>
    xorFun f (k + 1) p.1 p.2.1
  let R := fun p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg =>
    (lastCoord p.1, initVec p.2.1, p.2.2)
  have hUw_pos : 0 < weightedAdvOn π g R U := by
    rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn]; exact mul_pos hUpos hUadv
  by_cases hhigh : (1 / 3 : ℝ) * weightedAdvOn π g R U ≤
      weightedAdvOn π g R (highCostEvent C_A C_B α π μ U ∩ U)
  · exact lem_high_cost hr hα0 hα_ub hCA hCB π μ f hrect hVrect hVpos hVadv hU hhigh
  · by_cases hgood : (1 / 3 : ℝ) * weightedAdvOn π g R U ≤
        weightedAdvOn π g R (liftMid (goodMid C_A C_B α π μ U) ∩ U)
    · exact lem_low_cost hr hα0 hα_ub hCA hCB π μ f eLast hsuc_f hrect hVrect hVpos hVadv
        hU hgood
    · exfalso
      push Not at hhigh hgood
      have hlow_prob := evProbCond_lowProb_lt hr hα0 hα_ub hCA hCB π μ hrect hUpos
      have hlow_pt : IsPartialRectEvent (liftMid (lowProbMid C_A C_B α π μ U) ∩ U) :=
        prop_cs_partial_iv_pt (isPartialRectEvent_of_mid _) hU.1
      have hlow_adv : weightedAdvOn π g R (liftMid (lowProbMid C_A C_B α π μ U) ∩ U) <
          (1 / 3 : ℝ) * weightedAdvOn π g R U := by
        have hp1 := prop_max_U_part1 π f hU hUpos hlow_pt Set.inter_subset_right
        have hcond_eq : evProbCond π (liftMid (lowProbMid C_A C_B α π μ U) ∩ U) U =
            evProbCond π (liftMid (lowProbMid C_A C_B α π μ U)) U := by
          rw [evProbCond_eq_div, evProbCond_eq_div, Set.inter_assoc, Set.inter_self]
        rw [hcond_eq] at hp1
        have hsqrt_lt : Real.sqrt (evProbCond π (liftMid (lowProbMid C_A C_B α π μ U)) U) <
            1 / 3 := by
          calc
            Real.sqrt (evProbCond π (liftMid (lowProbMid C_A C_B α π μ U)) U)
              < Real.sqrt (1 / 9) := Real.sqrt_lt_sqrt (evProbCond_nonneg ..) hlow_prob
            _ = 1 / 3 := by
              rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        exact lt_of_le_of_lt hp1 (mul_lt_mul_of_pos_right hsqrt_lt hUw_pos)
      obtain ⟨hpart, hd1, hd2, hd3⟩ :=
        partition_highCost_good_lowProb hr hα0 hα_ub hCA hCB π μ U
      have hEqU : U = (highCostEvent C_A C_B α π μ U ∩ U ∪
          liftMid (goodMid C_A C_B α π μ U) ∩ U) ∪
          liftMid (lowProbMid C_A C_B α π μ U) ∩ U := by
        ext p
        have hp :
            p ∈ highCostEvent C_A C_B α π μ U ∪ liftMid (goodMid C_A C_B α π μ U) ∪
              liftMid (lowProbMid C_A C_B α π μ U) := hpart.symm ▸ Set.mem_univ p
        simp only [Set.mem_union, Set.mem_inter_iff] at hp ⊢
        tauto
      have hdisj1 : Disjoint (highCostEvent C_A C_B α π μ U ∩ U)
          (liftMid (goodMid C_A C_B α π μ U) ∩ U) :=
        hd1.mono Set.inter_subset_left Set.inter_subset_left
      have hdisj2 : Disjoint
          (highCostEvent C_A C_B α π μ U ∩ U ∪ liftMid (goodMid C_A C_B α π μ U) ∩ U)
          (liftMid (lowProbMid C_A C_B α π μ U) ∩ U) :=
        Disjoint.union_left (hd2.mono Set.inter_subset_left Set.inter_subset_left)
          (hd3.mono Set.inter_subset_left Set.inter_subset_left)
      have hsum1 := lem_adv_super_additivity π g R hdisj2
      have hsum2 := lem_adv_super_additivity π g R hdisj1
      rw [← hEqU] at hsum1
      have hsum3 := add_lt_add (add_lt_add hhigh hgood) hlow_adv
      rw [show (1 / 3 : ℝ) * weightedAdvOn π g R U + (1 / 3 : ℝ) * weightedAdvOn π g R U +
            (1 / 3 : ℝ) * weightedAdvOn π g R U = weightedAdvOn π g R U by ring] at hsum3
      exact not_lt.mpr (hsum1.trans (add_le_add hsum2 le_rfl)) hsum3

end InductionMain

end Papers.arxiv_2208_11152
