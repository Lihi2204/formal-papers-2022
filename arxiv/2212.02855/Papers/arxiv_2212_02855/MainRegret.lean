module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilin Zhang and Wang Chi Cheung,
   "Online Resource Allocation for Reusable Resources", arXiv:2212.02855 (v1, iMWU_v7.tex),
   https://arxiv.org/abs/2212.02855.
   Original paper copyright (c) 2022 Xilin Zhang and Wang Chi Cheung, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2212_02855.Applications
public import Papers.arxiv_2212_02855.LPBenchmarks
public import Papers.arxiv_2212_02855.PhaseConcentration

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Repaired Main Performance Guarantee of `iMWU` (`thm:main`)

This module proves the repaired main finite-horizon high-probability performance guarantee of the
iterated Multiplicative Weight Update (`iMWU`) algorithm of Zhang and Cheung (`arXiv:2212.02855v1`,
Section 4, Theorem `thm:main`, lines 373–381 and 626), under standard Lean axioms:

- `AllocationInstance.etaRepaired_add_two_sqrt_xi_le`: under `RepairedAssCap`,
  `etaRepaired + 2 * √ξ ≤ 4 * etaPaper` (replacing the nominal `3 * etaPaper` factor; see
  `MainCounterexample.lean` and `README.md#formalization-notes`).
- `mainRegretConstRaw` and `AllocationInstance.mainRegretConst`: explicit problem-dependent
  multiplicative constant depending only on `|I_r|`, `|I_c|`, `dMax`, `wMax`, `vMax`, `cMin`, and
  `δ` (syntactically independent of `|J|`, `|K|`, and `T`).
- `AllocationInstance.thm_main_repaired` and
  `AllocationInstance.thm_main_repaired_log_T_div_sqrt_T`: high-probability `(1 - 4 * etaPaper)`
  competitive ratio against `ipCVal T` minus `O(log T / √T)` additive estimation error with
  probability `≥ 1 - 8 * phaseCount T * δ ≥ 1 - 8 * (Nat.clog 2 T + 1) * δ`, together with
  almost-sure `(IP-C)` feasibility (`iMWU_isIPCFeasible`).
- `admissionControlWitness_thm_main`: joint intended-domain non-vacuity instantiation on the
  correlated stochastic 2-objective, 2-resource `admissionControlWitness` instance.

## Source correspondence

- `iMWU_v7.tex` (`arXiv:2212.02855v1`):
  - Section 4 (`lines 373–381`).
  - Section 4.2 (`line 626`): phase summation and union bound over doubling phases.

## Formalization Notes

See `Papers/arxiv_2212_02855/MainCounterexample.lean` and `README.md#formalization-notes`
for a compiling counterexample showing that the nominal `(1 - 3 * etaPaper)` factor under `AssCap`
and `etaPaper` fails for every constant `C` (`Erratum 4`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_02855

/-! ### Explicit `|J|, |K|, T`-Independent Regret Constant -/

/-- Explicit additive regret factor in Theorem `thm:main`, depending solely on
`|I_r|`, `|I_c|`, `dMax`, `wMax`, `vMax`, `cMin`, and `δ` (and syntactically independent of the
customer type space `J`, action space `K`, and horizon `T`). -/
noncomputable def mainRegretConstRaw (ir ic dMax : ℕ) (wMax vMax cMin δ : ℝ) : ℝ :=
  let gamma := max wMax vMax
  let L := Real.log (((ir + ic : ℕ) : ℝ) / δ)
  let D1 := ((dMax + 1 : ℕ) : ℝ)
  let L' := Real.log ((ir : ℝ) * D1 / δ)
  8192 * wMax * (gamma / cMin) ^ 2 * L +
    4 * wMax * ((dMax : ℝ) + 2) +
    (12 * wMax * Real.sqrt (gamma / cMin * L) +
      20 * wMax * Real.sqrt L +
      32 * (1 + wMax / cMin) * gamma * Real.sqrt L +
      4 * wMax * Real.sqrt (2 * D1 * L') +
      4 * wMax * (gamma / cMin) * L +
      4 * wMax * L)

theorem mainRegretConstRaw_def (ir ic dMax : ℕ) (wMax vMax cMin δ : ℝ) :
    mainRegretConstRaw ir ic dMax wMax vMax cMin δ =
      let gamma := max wMax vMax
      let L := Real.log (((ir + ic : ℕ) : ℝ) / δ)
      let D1 := ((dMax + 1 : ℕ) : ℝ)
      let L' := Real.log ((ir : ℝ) * D1 / δ)
      8192 * wMax * (gamma / cMin) ^ 2 * L +
        4 * wMax * ((dMax : ℝ) + 2) +
        (12 * wMax * Real.sqrt (gamma / cMin * L) +
          20 * wMax * Real.sqrt L +
          32 * (1 + wMax / cMin) * gamma * Real.sqrt L +
          4 * wMax * Real.sqrt (2 * D1 * L') +
          4 * wMax * (gamma / cMin) * L +
          4 * wMax * L) := rfl

namespace AllocationInstance

section MainRegret

/-- Explicit additive regret constant of `inst` at confidence parameter `δ`, defined via
`mainRegretConstRaw` so it depends only on `|I_r|`, `|I_c|`, `dMax`, `wMax`, `vMax`, `cMin`, and
`δ` (independent of `|J|`, `|K|`, and `T`). -/
noncomputable def mainRegretConst {I_r I_c J K : Type*} [Fintype I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K) (δ : ℝ) : ℝ :=
  mainRegretConstRaw (Fintype.card I_r) (Fintype.card I_c) inst.dMax
    inst.wMax inst.vMax inst.cMin δ

theorem mainRegretConst_def {I_r I_c J K : Type*} [Fintype I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K) (δ : ℝ) :
    inst.mainRegretConst δ =
      mainRegretConstRaw (Fintype.card I_r) (Fintype.card I_c) inst.dMax
        inst.wMax inst.vMax inst.cMin δ := rfl

/-- Under `IsRegular` and `RepairedAssCap` (`ξ ≤ 1 / 4 ∧ 12 * ξ * log(|I_c| / ξ) ≤ 1`),
`etaRepaired + 2 * √ξ ≤ 4 * etaPaper` (since `ξ = 0` gives `0 ≤ 0`, while `0 < ξ` and `ξ ≤ 1 / 4`
give `4 ≤ |I_c| / ξ` (`log(|I_c| / ξ) > 1`), which together with `12 * ξ * log(|I_c| / ξ) ≤ 1`
implies `ξ < 1 / 12`, `|I_c| / ξ > 12 > e^(9/4)`, `2 * √ξ ≤ (4/3) * etaPaper ≤ (3/2) * etaPaper`,
and `etaRepaired = (5/2) * etaPaper`). -/
theorem etaRepaired_add_two_sqrt_xi_le {I_r I_c J K : Type*} [Fintype I_c] [Nonempty I_c]
    (inst : AllocationInstance I_r I_c J K) [hreg : inst.IsRegular]
    (hcap : inst.RepairedAssCap) :
    inst.etaRepaired + 2 * Real.sqrt inst.xi ≤ 4 * inst.etaPaper := by
  rw [etaRepaired_def, etaPaper_def]
  rcases eq_or_lt_of_le inst.xi_nonneg with hxi0 | hxi_pos
  · simp [← hxi0]
  · have hIc : (1 : ℝ) ≤ Fintype.card I_c := by exact_mod_cast Fintype.card_pos (α := I_c)
    have h4 : (4 : ℝ) ≤ (Fintype.card I_c : ℝ) / inst.xi := by
      rw [le_div_iff₀ hxi_pos]; linarith [hcap.1, hIc]
    have hexp1 : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith
    have hlog_gt1 : 1 < Real.log ((Fintype.card I_c : ℝ) / inst.xi) :=
      hlog4.trans_le (Real.log_le_log (by norm_num) h4)
    have hxi_lt : inst.xi < 1 / 12 := by
      have h12 : 12 * inst.xi * 1 < 12 * inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi) :=
        mul_lt_mul_of_pos_left hlog_gt1 (by positivity)
      linarith [hcap.2]
    have h12_le : (12 : ℝ) ≤ (Fintype.card I_c : ℝ) / inst.xi := by
      rw [le_div_iff₀ hxi_pos]; linarith [hxi_lt, hIc]
    have hexp94 : Real.exp (9 / 4 : ℝ) < 12 := by
      have hpow : (Real.exp (9 / 4 : ℝ)) ^ 4 < (12 : ℝ) ^ 4 := by
        rw [← Real.exp_nat_mul]
        have hmul : (4 : ℕ) * (9 / 4 : ℝ) = (9 : ℕ) * (1 : ℝ) := by norm_num
        rw [hmul, Real.exp_nat_mul]
        calc
          (Real.exp 1) ^ 9 ≤ (2.72 : ℝ) ^ 9 := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1.le 9
          _ < (12 : ℝ) ^ 4 := by norm_num
      by_contra hge
      have hle := pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) 4
      linarith
    have hlog_ge : (9 / 4 : ℝ) ≤ Real.log ((Fintype.card I_c : ℝ) / inst.xi) := by
      have hlt : (9 / 4 : ℝ) < Real.log 12 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp94
      exact hlt.le.trans (Real.log_le_log (by norm_num) h12_le)
    have hsq : (9 / 4 : ℝ) * inst.xi ≤ inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi) := by
      nlinarith
    have hrt : (3 / 2 : ℝ) * Real.sqrt inst.xi ≤
        Real.sqrt (inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi)) := by
      calc
        (3 / 2 : ℝ) * Real.sqrt inst.xi
          = Real.sqrt ((9 / 4 : ℝ) * inst.xi) := by
              rw [Real.sqrt_mul (by norm_num), show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi)) :=
              Real.sqrt_le_sqrt hsq
    calc
      5 / 2 * Real.sqrt (inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi)) +
          2 * Real.sqrt inst.xi
        = 5 / 2 * Real.sqrt (inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi)) +
            (4 / 3 : ℝ) * ((3 / 2 : ℝ) * Real.sqrt inst.xi) := by ring
      _ ≤ 5 / 2 * Real.sqrt (inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi)) +
            (4 / 3 : ℝ) * Real.sqrt (inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hrt (by norm_num))
      _ ≤ 4 * Real.sqrt (inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi)) := by
          have hnn := Real.sqrt_nonneg (inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi))
          linarith

private lemma log_card_sum_div_nonneg {I_r I_c : Type*} [Fintype I_r] [Nonempty I_r]
    [Fintype I_c] [Nonempty I_c] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) := by
  have hIr : 1 ≤ Fintype.card I_r := Fintype.card_pos
  have hIc : 1 ≤ Fintype.card I_c := Fintype.card_pos
  refine Real.log_nonneg ((one_le_div hδ0).mpr ?_)
  have h2 : (2 : ℝ) ≤ ((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ Fintype.card I_r + Fintype.card I_c)
  linarith

theorem mainRegretConst_nonneg {I_r I_c J K : Type*} [Fintype I_r] [Nonempty I_r]
    [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) [hreg : inst.IsRegular]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 0 ≤ inst.mainRegretConst δ := by
  rw [mainRegretConst_def, mainRegretConstRaw_def, ← gamma_def]
  have hw0 : 0 ≤ inst.wMax := hreg.wMax_nonneg
  have hγ0 : 0 ≤ inst.gamma := inst.gamma_nonneg
  have hc0 : 0 < inst.cMin := inst.cMin_pos
  have hIr : 1 ≤ Fintype.card I_r := Fintype.card_pos
  have hL0 := log_card_sum_div_nonneg (I_r := I_r) (I_c := I_c) hδ0 hδ1
  have hL'_ge1 : (1 : ℝ) ≤ (Fintype.card I_r : ℝ) * ((inst.dMax + 1 : ℕ) : ℝ) / δ := by
    rw [one_le_div hδ0]
    have h1 : (1 : ℝ) ≤ (Fintype.card I_r : ℝ) := by exact_mod_cast hIr
    have h2 : (1 : ℝ) ≤ ((inst.dMax + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos inst.dMax
    exact hδ1.trans (one_le_mul_of_one_le_of_one_le h1 h2)
  have hL'0 : 0 ≤ Real.log ((Fintype.card I_r : ℝ) * ((inst.dMax + 1 : ℕ) : ℝ) / δ) :=
    Real.log_nonneg hL'_ge1
  positivity

private lemma sum_sqrt_phaseStart_le {I_r I_c J K : Type*}
    (inst : AllocationInstance I_r I_c J K) (T : ℕ) :
    ∑ q ∈ Finset.range (inst.phaseCount T), Real.sqrt (inst.phaseStart q : ℝ) ≤
      4 * Real.sqrt (T : ℝ) := by
  let Q := inst.phaseCount T
  rcases Nat.eq_zero_or_pos Q with hQ0 | hQpos
  · simp only [Q] at hQ0; rw [hQ0, Finset.range_zero, Finset.sum_empty]
    positivity
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hQpos.ne'
    have hlt_T : inst.phaseStart m < T := by
      by_contra hge
      have hle : Q ≤ m := (inst.phaseCount_le_iff T m).mpr (not_lt.mp hge)
      omega
    have hps_le_T : (inst.phaseStart m : ℝ) ≤ (T : ℝ) := by exact_mod_cast hlt_T.le
    have hterm_eq : ∀ q ≤ m, Real.sqrt (inst.phaseStart q : ℝ) =
        Real.sqrt (inst.phaseStart m : ℝ) * (1 / Real.sqrt 2) ^ (m - q) := fun q hq ↦ by
      have hps : (inst.phaseStart m : ℝ) = (inst.phaseStart q : ℝ) * (2 : ℝ) ^ (m - q) := by
        rw [phaseStart_def, phaseStart_def]
        push_cast
        have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ q * (2 : ℝ) ^ (m - q) := by
          rw [← pow_add, Nat.add_sub_of_le hq]
        rw [hpow]; ring
      have hrt : Real.sqrt (inst.phaseStart m : ℝ) =
          Real.sqrt (inst.phaseStart q : ℝ) * (Real.sqrt 2) ^ (m - q) := by
        have hpow_rt : Real.sqrt ((2 : ℝ) ^ (m - q)) = (Real.sqrt 2) ^ (m - q) := by
          refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
          rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt zero_le_two]
        rw [hps, Real.sqrt_mul (Nat.cast_nonneg _), hpow_rt]
      have hne : (Real.sqrt 2) ^ (m - q) ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.mpr zero_lt_two).ne'
      rw [one_div, inv_pow, eq_mul_inv_iff_mul_eq₀ hne, hrt]
    have hsum_reindex : ∑ q ∈ Finset.range (m + 1), (1 / Real.sqrt 2 : ℝ) ^ (m - q) =
        ∑ k ∈ Finset.range (m + 1), (1 / Real.sqrt 2 : ℝ) ^ k :=
      Finset.sum_range_reflect (fun k ↦ (1 / Real.sqrt 2 : ℝ) ^ k) (m + 1)
    have hgeom_le : ∑ k ∈ Finset.range (m + 1), (1 / Real.sqrt 2 : ℝ) ^ k ≤ 4 := by
      set r : ℝ := 1 / Real.sqrt 2
      have hr0 : 0 ≤ r := by positivity
      have hsq2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hr_le : r ≤ 5 / 7 := by
        have h1 : 1 / Real.sqrt 2 ≤ 1 / (7 / 5 : ℝ) :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) hsq2
        exact h1.trans_eq (by norm_num)
      have hr_lt1 : r < 1 := hr_le.trans_lt (by norm_num)
      have h1mr_pos : 0 < 1 - r := by linarith
      have hsum_eq : ∑ i ∈ Finset.range (m + 1), r ^ i = (1 - r ^ (m + 1)) / (1 - r) := by
        rw [geom_sum_eq hr_lt1.ne (m + 1)]
        have hne1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt1.ne
        have hne2 : 1 - r ≠ 0 := h1mr_pos.ne'
        field_simp [hne1, hne2]
        ring
      have hnum_le : 1 - r ^ (m + 1) ≤ 1 := sub_le_self _ (pow_nonneg hr0 _)
      rw [hsum_eq, div_le_iff₀ h1mr_pos]
      linarith
    calc
      ∑ q ∈ Finset.range Q, Real.sqrt (inst.phaseStart q : ℝ)
        = ∑ q ∈ Finset.range (m + 1),
            Real.sqrt (inst.phaseStart m : ℝ) * (1 / Real.sqrt 2) ^ (m - q) := by
          rw [hm]
          exact Finset.sum_congr rfl fun q hq ↦
            hterm_eq q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
      _ = Real.sqrt (inst.phaseStart m : ℝ) *
            ∑ k ∈ Finset.range (m + 1), (1 / Real.sqrt 2) ^ k := by
          rw [← Finset.mul_sum, hsum_reindex]
      _ ≤ Real.sqrt (T : ℝ) * 4 :=
          mul_le_mul (Real.sqrt_le_sqrt hps_le_T) hgeom_le
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (Real.sqrt_nonneg _)
      _ = 4 * Real.sqrt (T : ℝ) := mul_comm _ _

private lemma phase_error_term_le {I_r I_c J K : Type*} [Fintype I_r] [Nonempty I_r]
    [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) [hreg : inst.IsRegular]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q U : ℕ) (hU : U ≤ inst.phaseEnd q) :
    let L := Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ)
    let D1 := ((inst.dMax + 1 : ℕ) : ℝ)
    let L' := Real.log ((Fintype.card I_r : ℝ) * D1 / δ)
    ((U - inst.barTauStart q : ℕ) : ℝ) *
        (inst.lpSVal * inst.epsA δ q + inst.epsB δ q + inst.epsC δ q +
          (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q) +
      inst.wMax * Real.sqrt (2 * D1 * (inst.phaseStart q : ℝ) * L') ≤
    (3 * inst.wMax * Real.sqrt (inst.gamma / inst.cMin * L) +
        5 * inst.wMax * Real.sqrt L +
        8 * (1 + inst.wMax / inst.cMin) * inst.gamma * Real.sqrt L +
        inst.wMax * Real.sqrt (2 * D1 * L')) * Real.sqrt (inst.phaseStart q : ℝ) +
      (4 * inst.wMax * (inst.gamma / inst.cMin) * L + 4 * inst.wMax * L) := by
  intro L D1 L'
  set P : ℝ := (inst.phaseStart q : ℝ)
  have hP_pos : 0 < P := Nat.cast_pos.mpr (inst.phaseStart_pos q)
  have hrtP_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
  have hw0 : 0 ≤ inst.wMax := hreg.wMax_nonneg
  have hγ0 : 0 ≤ inst.gamma := inst.gamma_nonneg
  have hc0 : 0 < inst.cMin := inst.cMin_pos
  have hU_sub : ((U - inst.barTauStart q : ℕ) : ℝ) ≤ P := by
    have hnat : U - inst.barTauStart q ≤ inst.phaseStart q := by
      have h1 := inst.phaseEnd_eq_two_mul_phaseStart q
      have h2 := inst.barTauStart_eq q
      omega
    exact Nat.cast_le.mpr hnat
  have hIr : 1 ≤ Fintype.card I_r := Fintype.card_pos
  have hIc : 1 ≤ Fintype.card I_c := Fintype.card_pos
  have hL0 : 0 ≤ L := log_card_sum_div_nonneg (I_r := I_r) (I_c := I_c) hδ0 hδ1
  have hlog_Ic : Real.log ((Fintype.card I_c : ℝ) / δ) ≤ L := by
    refine Real.log_le_log (div_pos (by positivity) hδ0) (div_le_div_of_nonneg_right ?_ hδ0.le)
    exact_mod_cast (by omega : Fintype.card I_c ≤ Fintype.card I_r + Fintype.card I_c)
  have hlog_Ir : Real.log ((Fintype.card I_r : ℝ) / δ) ≤ L := by
    refine Real.log_le_log (div_pos (by positivity) hδ0) (div_le_div_of_nonneg_right ?_ hδ0.le)
    exact_mod_cast (by omega : Fintype.card I_r ≤ Fintype.card I_r + Fintype.card I_c)
  have hlog_1 : Real.log (1 / δ) ≤ L := by
    refine Real.log_le_log (div_pos zero_lt_one hδ0) (div_le_div_of_nonneg_right ?_ hδ0.le)
    exact_mod_cast (by omega : 1 ≤ Fintype.card I_r + Fintype.card I_c)
  have hlp_le : inst.lpSVal ≤ inst.wMax := inst.lpSVal_le_wMax
  have hlp_nn : 0 ≤ inst.lpSVal := inst.lpSVal_nonneg
  have hsq2 : 2 * Real.sqrt 2 ≤ 3 := by
    have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  have hP_sq : P = Real.sqrt P * Real.sqrt P := (Real.mul_self_sqrt hP_pos.le).symm
  have hsum_nn : 0 ≤ inst.lpSVal * inst.epsA δ q + inst.epsB δ q + inst.epsC δ q +
      (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q := by
    have := inst.epsA_nonneg hδ0 hδ1 q
    have := inst.epsB_nonneg δ q
    have := inst.epsC_nonneg hδ0 hδ1 q
    have := inst.epsD_nonneg δ q
    positivity
  have hstepU : ((U - inst.barTauStart q : ℕ) : ℝ) *
      (inst.lpSVal * inst.epsA δ q + inst.epsB δ q + inst.epsC δ q +
        (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q) ≤
      P * (inst.lpSVal * inst.epsA δ q + inst.epsB δ q + inst.epsC δ q +
        (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q) :=
    mul_le_mul_of_nonneg_right hU_sub hsum_nn
  have hA_mul : P * (inst.lpSVal * inst.epsA δ q) ≤
      3 * inst.wMax * Real.sqrt (inst.gamma / inst.cMin * L) * Real.sqrt P +
        4 * inst.wMax * (inst.gamma / inst.cMin) * L := by
    have hepsA_nn := inst.epsA_nonneg hδ0 hδ1 q
    have h1 : P * (inst.lpSVal * inst.epsA δ q) ≤ inst.wMax * (P * inst.epsA δ q) := by
      have hmul := mul_le_mul_of_nonneg_right hlp_le (mul_nonneg hP_pos.le hepsA_nn)
      linarith
    have hP_epsA : P * inst.epsA δ q ≤
        3 * Real.sqrt (inst.gamma / inst.cMin * L) * Real.sqrt P +
          4 * (inst.gamma / inst.cMin) * L := by
      rw [epsA_def]
      have hlin : P * (4 * inst.gamma / (inst.cMin * P) *
          Real.log ((Fintype.card I_c : ℝ) / δ)) ≤ 4 * (inst.gamma / inst.cMin) * L := by
        have heq : P * (4 * inst.gamma / (inst.cMin * P) *
            Real.log ((Fintype.card I_c : ℝ) / δ)) =
            4 * (inst.gamma / inst.cMin) * Real.log ((Fintype.card I_c : ℝ) / δ) := by
          field_simp [hc0.ne', hP_pos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left hlog_Ic (by positivity)
      have hrt : P * (2 * Real.sqrt (2 * inst.gamma / (inst.cMin * P) *
          Real.log ((Fintype.card I_c : ℝ) / δ))) ≤
          3 * Real.sqrt (inst.gamma / inst.cMin * L) * Real.sqrt P := by
        have harg : 2 * inst.gamma / (inst.cMin * P) * Real.log ((Fintype.card I_c : ℝ) / δ) ≤
            2 * (inst.gamma / inst.cMin * L) / P := by
          have heq : 2 * inst.gamma / (inst.cMin * P) * Real.log ((Fintype.card I_c : ℝ) / δ) =
              2 * (inst.gamma / inst.cMin * Real.log ((Fintype.card I_c : ℝ) / δ)) / P := by
            field_simp [hc0.ne', hP_pos.ne']
          rw [heq]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_Ic (div_nonneg hγ0 hc0.le)) zero_le_two) hP_pos.le
        have h2 : P * (2 * Real.sqrt (2 * inst.gamma / (inst.cMin * P) *
            Real.log ((Fintype.card I_c : ℝ) / δ))) ≤
            P * (2 * Real.sqrt (2 * (inst.gamma / inst.cMin * L) / P)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg) zero_le_two)
            hP_pos.le
        have h3 : P * (2 * Real.sqrt (2 * (inst.gamma / inst.cMin * L) / P)) =
            (2 * Real.sqrt 2) * Real.sqrt (inst.gamma / inst.cMin * L) * Real.sqrt P := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
          calc
            P * (2 * (Real.sqrt 2 * Real.sqrt (inst.gamma / inst.cMin * L) / Real.sqrt P))
              = (Real.sqrt P * Real.sqrt P) *
                  (2 * (Real.sqrt 2 * Real.sqrt (inst.gamma / inst.cMin * L) / Real.sqrt P)) := by
                nth_rw 1 [hP_sq]
            _ = (2 * Real.sqrt 2) * Real.sqrt (inst.gamma / inst.cMin * L) * Real.sqrt P := by
                field_simp [hrtP_pos.ne']
        refine h2.trans (h3.trans_le ?_)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hP_epsA hw0
    linarith
  have hB_mul : P * inst.epsB δ q ≤ 2 * inst.wMax * Real.sqrt L * Real.sqrt P := by
    rw [epsB_def]
    have hrt : Real.sqrt (Real.log ((Fintype.card I_r : ℝ) / δ) / P) ≤
        Real.sqrt L / Real.sqrt P := by
      rw [← Real.sqrt_div hL0]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog_Ir hP_pos.le)
    calc
      P * (2 * inst.wMax * Real.sqrt (Real.log ((Fintype.card I_r : ℝ) / δ) / P))
        ≤ P * (2 * inst.wMax * (Real.sqrt L / Real.sqrt P)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrt (by positivity)) hP_pos.le
      _ = (Real.sqrt P * Real.sqrt P) * (2 * inst.wMax * (Real.sqrt L / Real.sqrt P)) := by
          nth_rw 1 [hP_sq]
      _ = 2 * inst.wMax * Real.sqrt L * Real.sqrt P := by field_simp [hrtP_pos.ne']
  have hC_mul : P * inst.epsC δ q ≤
      3 * inst.wMax * Real.sqrt L * Real.sqrt P + 4 * inst.wMax * L := by
    rw [epsC_def]
    have hmin : min (2 * inst.wMax * (Real.sqrt (2 * Real.log (1 / δ) / P) +
        2 * Real.log (1 / δ) / P)) inst.wMax ≤
        2 * inst.wMax * (Real.sqrt (2 * Real.log (1 / δ) / P) + 2 * Real.log (1 / δ) / P) :=
      min_le_left _ _
    have h1 : P * min (2 * inst.wMax * (Real.sqrt (2 * Real.log (1 / δ) / P) +
        2 * Real.log (1 / δ) / P)) inst.wMax ≤
        P * (2 * inst.wMax * (Real.sqrt (2 * L / P) + 2 * L / P)) := by
      refine (mul_le_mul_of_nonneg_left hmin hP_pos.le).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
          hP_pos.le)
      · exact Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_1 zero_le_two) hP_pos.le)
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_1 zero_le_two) hP_pos.le
    have h2 : P * (2 * inst.wMax * (Real.sqrt (2 * L / P) + 2 * L / P)) =
        (2 * Real.sqrt 2) * inst.wMax * Real.sqrt L * Real.sqrt P + 4 * inst.wMax * L := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
      have h2a : P * (2 * inst.wMax * (Real.sqrt 2 * Real.sqrt L / Real.sqrt P)) =
          (2 * Real.sqrt 2) * inst.wMax * Real.sqrt L * Real.sqrt P := by
        calc
          P * (2 * inst.wMax * (Real.sqrt 2 * Real.sqrt L / Real.sqrt P))
            = (Real.sqrt P * Real.sqrt P) *
                (2 * inst.wMax * (Real.sqrt 2 * Real.sqrt L / Real.sqrt P)) := by
              nth_rw 1 [hP_sq]
          _ = (2 * Real.sqrt 2) * inst.wMax * Real.sqrt L * Real.sqrt P := by
              field_simp [hrtP_pos.ne']
      have h2b : P * (2 * inst.wMax * (2 * L / P)) = 4 * inst.wMax * L := by
        field_simp [hP_pos.ne']; ring
      linarith
    have h3 : (2 * Real.sqrt 2) * inst.wMax * Real.sqrt L * Real.sqrt P ≤
        3 * inst.wMax * Real.sqrt L * Real.sqrt P :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq2 hw0) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    linarith
  have hD_mul : P * ((1 + inst.lpSVal / inst.cMin) * inst.epsD δ q) ≤
      8 * (1 + inst.wMax / inst.cMin) * inst.gamma * Real.sqrt L * Real.sqrt P := by
    have hcoef : 1 + inst.lpSVal / inst.cMin ≤ 1 + inst.wMax / inst.cMin := by
      gcongr
    have hepsD_nn := inst.epsD_nonneg δ q
    have h1 : P * ((1 + inst.lpSVal / inst.cMin) * inst.epsD δ q) ≤
        (1 + inst.wMax / inst.cMin) * (P * inst.epsD δ q) := by
      calc
        P * ((1 + inst.lpSVal / inst.cMin) * inst.epsD δ q)
          ≤ P * ((1 + inst.wMax / inst.cMin) * inst.epsD δ q) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef hepsD_nn) hP_pos.le
        _ = (1 + inst.wMax / inst.cMin) * (P * inst.epsD δ q) := by ring
    have h2 : P * inst.epsD δ q = 8 * inst.gamma * Real.sqrt L * Real.sqrt P := by
      rw [epsD_def, Real.sqrt_div hL0]
      calc
        P * (8 * inst.gamma * (Real.sqrt L / Real.sqrt P))
          = (Real.sqrt P * Real.sqrt P) * (8 * inst.gamma * (Real.sqrt L / Real.sqrt P)) := by
            nth_rw 1 [hP_sq]
        _ = 8 * inst.gamma * Real.sqrt L * Real.sqrt P := by field_simp [hrtP_pos.ne']
    rw [h2] at h1
    linarith
  have hwL' : inst.wMax * Real.sqrt (2 * D1 * P * L') =
      inst.wMax * Real.sqrt (2 * D1 * L') * Real.sqrt P := by
    have hL'_ge1 : (1 : ℝ) ≤ (Fintype.card I_r : ℝ) * D1 / δ := by
      rw [one_le_div hδ0]
      have h1 : (1 : ℝ) ≤ (Fintype.card I_r : ℝ) := by exact_mod_cast hIr
      have h2 : (1 : ℝ) ≤ D1 := by
        dsimp only [D1]; exact_mod_cast (by omega : 1 ≤ inst.dMax + 1)
      exact hδ1.trans (one_le_mul_of_one_le_of_one_le h1 h2)
    have hL'0 : 0 ≤ L' := Real.log_nonneg hL'_ge1
    have hD10 : 0 ≤ D1 := by positivity
    rw [show 2 * D1 * P * L' = (2 * D1 * L') * P by ring,
      Real.sqrt_mul (by positivity)]
    ring
  linarith

private lemma sum_phases_partition {I_r I_c J K : Type*}
    (inst : AllocationInstance I_r I_c J K) {T : ℕ} (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) :
    ∑ q ∈ Finset.range (inst.phaseCount T),
        ∑ t ∈ Finset.Ico (inst.phaseStart q) (min (inst.phaseEnd q) T), f t ≤
      ∑ t ∈ Finset.range T, f t := by
  let Q := inst.phaseCount T
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ ↦ hf t
    intro t ht
    rw [Finset.mem_biUnion] at ht
    rcases ht with ⟨q, _, htq⟩
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp htq).2.trans_le (min_le_right _ _))
  · intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    have h1 := Finset.mem_Ico.mp ht1
    have h2 := Finset.mem_Ico.mp ht2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : inst.phaseEnd q₁ ≤ inst.phaseStart q₂ := by
        rw [phaseEnd_def, phaseStart_def]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hlt)
      have := h1.2.trans_le (min_le_left _ _)
      omega
    · have hle : inst.phaseEnd q₂ ≤ inst.phaseStart q₁ := by
        rw [phaseEnd_def, phaseStart_def]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hgt)
      have := h2.2.trans_le (min_le_left _ _)
      omega

private lemma measureReal_biUnion_finset_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] {α : Type*}
    (s : Finset α) (E : α → Set Ω) :
    μ.real (⋃ x ∈ s, E x) ≤ ∑ x ∈ s, μ.real (E x) := by
  classical
  have h1 : μ (⋃ x ∈ s, E x) ≤ ∑ x ∈ s, μ (E x) := measure_biUnion_finset_le s E
  have htop : ∀ x ∈ s, μ (E x) ≠ ⊤ := fun x _ ↦ measure_ne_top μ (E x)
  calc
    μ.real (⋃ x ∈ s, E x) ≤ (∑ x ∈ s, μ (E x)).toReal :=
      ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr htop) h1
    _ = ∑ x ∈ s, μ.real (E x) := ENNReal.toReal_sum htop

/-- **Repaired Theorem `thm:main` (`iMWU_v7.tex`, lines 373–381, 626)**:
Under `IsRegular`, `RepairedAssCap`, `1 ≤ T`, `0 < δ ≤ 1`, and optimization oracle `κ`,
`iMWUPolicy` with discount `etaRepaired` is `(IP-C)`-feasible and with probability at least
`1 - 8 * (phaseCount T : ℝ) * δ` (hence at least `1 - 8 * (Nat.clog 2 T + 1 : ℝ) * δ`) achieves
time-averaged reward at least
`(1 - 4 * etaPaper) * ipCVal T - mainRegretConst δ * (Nat.clog 2 T + 1 : ℝ) / √T`
simultaneously across all reward types `i : I_r`. -/
theorem thm_main_repaired {I_r I_c J K : Type*} [Fintype I_r] [Nonempty I_r]
    [Fintype I_c] [Nonempty I_c] [Fintype J] [MeasurableSpace J]
    [DiscreteMeasurableSpace J] [Fintype K] [MeasurableSpace K]
    [DiscreteMeasurableSpace K]
    (inst : AllocationInstance I_r I_c J K) [hreg : inst.IsRegular]
    (hcap : inst.RepairedAssCap) {κ : PMF (I_r ⊕ I_c) → J → K} (hκ : inst.IsOptOracle κ)
    (warmup : K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {T : ℕ} (hT : 1 ≤ T) :
    let π := iMWUPolicy inst κ warmup δ inst.etaRepaired
    let Ev : Set (SamplePath I_r I_c J K) :=
      {ω | ∀ i : I_r,
        (1 - 4 * inst.etaPaper) * inst.ipCVal T -
          inst.mainRegretConst δ * ((Nat.clog 2 T + 1 : ℕ) : ℝ) / Real.sqrt (T : ℝ) ≤
          (∑ t ∈ Finset.range T, policyReward π t i ω) / (T : ℝ)}
    inst.IsIPCFeasible T π ∧
      1 - 8 * (inst.phaseCount T : ℝ) * δ ≤ inst.pathMeasure.real Ev ∧
      1 - 8 * ((Nat.clog 2 T + 1 : ℕ) : ℝ) * δ ≤ inst.pathMeasure.real Ev := by
  intro π Ev
  refine ⟨iMWU_isIPCFeasible inst κ warmup δ inst.etaRepaired T, ?_⟩
  have hprob_ge : 1 - 8 * (inst.phaseCount T : ℝ) * δ ≤ inst.pathMeasure.real Ev := by
    let η := inst.etaRepaired
    let Q := inst.phaseCount T
    let L := Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ)
    let D1 : ℝ := ((inst.dMax + 1 : ℕ) : ℝ)
    let L' := Real.log ((Fintype.card I_r : ℝ) * D1 / δ)
    let Thresh : ℝ := 4096 * inst.gamma ^ 2 / inst.cMin ^ 2 * L
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
    have hT_le_sq : Real.sqrt (T : ℝ) ≤ (T : ℝ) := by
      have h1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hsq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
      have hrt1 : 1 ≤ Real.sqrt (T : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
      nlinarith
    let S_good : Finset ℕ := (Finset.range Q).filter (fun q ↦ Thresh ≤ (inst.phaseStart q : ℝ))
    let S_small : Finset ℕ := (Finset.range Q).filter (fun q ↦ ¬ Thresh ≤ (inst.phaseStart q : ℝ))
    let G_q : ℕ → Set (SamplePath I_r I_c J K) := fun q ↦
      let U := min (inst.phaseEnd q) T
      let r := (1 - η - 2 * Real.sqrt inst.xi) * inst.lpSVal - inst.lpSVal * inst.epsA δ q -
        inst.epsB δ q - inst.epsC δ q - (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q
      {ω : SamplePath I_r I_c J K | ∀ i : I_r,
        ((U - inst.barTauStart q : ℕ) : ℝ) * r -
          inst.wMax * Real.sqrt (2 * D1 * (inst.phaseStart q : ℝ) * L') ≤
          ∑ t ∈ Finset.Ico (inst.barTauStart q) U,
            hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω}
    have hGq_prob : ∀ q ∈ S_good, inst.pathMeasure.real (G_q q)ᶜ ≤ 8 * δ := fun q hq ↦ by
      have hthresh : Thresh ≤ (inst.phaseStart q : ℝ) := (Finset.mem_filter.mp hq).2
      have hcorr := inst.lem_correlated_repaired_upto hcap hκ warmup hδ0 hδ1
        (U := min (inst.phaseEnd q) T) (min_le_left _ _) hthresh
      have hG_meas : MeasurableSet (G_q q) := by
        dsimp only [G_q]
        rw [Set.ofPred_forall]
        refine MeasurableSet.iInter fun i ↦ ?_
        have hm : Measurable (fun ω ↦ ∑ t ∈ Finset.Ico (inst.barTauStart q)
            (min (inst.phaseEnd q) T),
            hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω) :=
          Finset.measurable_sum _ fun t _ ↦
            (measurable_hatReward inst κ warmup δ η t i).mul
              (measurable_acceptInd inst κ warmup δ η t)
        exact measurableSet_le measurable_const hm
      rw [measureReal_compl hG_meas, probReal_univ]
      linarith
    have hEv_meas : MeasurableSet Ev := by
      dsimp only [Ev]
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun i ↦ ?_
      have hm : Measurable (fun ω ↦ (∑ t ∈ Finset.range T, policyReward π t i ω) / (T : ℝ)) :=
        (Finset.measurable_sum _ fun t _ ↦
          measurable_policyReward
            ((iMWU_isNonAnticipatory inst κ warmup δ η).measurable t) i).div_const _
      exact measurableSet_le measurable_const hm
    -- Almost-sure coupling and nonnegativity of policyReward
    have hae_coup : ∀ᵐ ω ∂inst.pathMeasure,
        (∀ t ∈ Finset.range T, ∀ i : I_r, 0 ≤ policyReward π t i ω) ∧
        (∀ q ∈ Finset.range Q, ∀ i : I_r,
          ∑ t ∈ Finset.Ico (inst.barTauStart q) (min (inst.phaseEnd q) T),
              hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω ≤
            ∑ t ∈ Finset.Ico (inst.phaseStart q) (min (inst.phaseEnd q) T),
              policyReward π t i ω) := by
      have h1 : ∀ᵐ ω ∂inst.pathMeasure,
          ∀ t ∈ Finset.range T, ∀ i : I_r, 0 ≤ policyReward π t i ω :=
        (ae_ball_iff (Finset.range T).countable_toSet).mpr fun t _ ↦
          ae_all_iff.mpr fun i ↦ (inst.ae_policyReward_mem_Icc π t i).mono fun _ h ↦ h.1
      have h2 : ∀ᵐ ω ∂inst.pathMeasure, ∀ q ∈ Finset.range Q, ∀ i : I_r,
          ∑ t ∈ Finset.Ico (inst.barTauStart q) (min (inst.phaseEnd q) T),
              hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω ≤
            ∑ t ∈ Finset.Ico (inst.phaseStart q) (min (inst.phaseEnd q) T),
              policyReward π t i ω :=
        (ae_ball_iff (Finset.range Q).countable_toSet).mpr fun q _ ↦
          ae_all_iff.mpr fun i ↦
            sum_policyReward_ge_sum_hatReward_mul_acceptInd_min inst κ warmup δ η q T i
      exact h1.and h2
    -- Deterministic algebra: on `⋂ q ∈ S_good, G_q q` and `hae_coup`, `ω ∈ Ev`!
    have hdet : ∀ ω,
        ((∀ t ∈ Finset.range T, ∀ i : I_r, 0 ≤ policyReward π t i ω) ∧
          (∀ q ∈ Finset.range Q, ∀ i : I_r,
            ∑ t ∈ Finset.Ico (inst.barTauStart q) (min (inst.phaseEnd q) T),
                hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω ≤
              ∑ t ∈ Finset.Ico (inst.phaseStart q) (min (inst.phaseEnd q) T),
                policyReward π t i ω)) →
        (∀ q ∈ S_good, ω ∈ G_q q) → ω ∈ Ev := by
      intro ω ⟨hrew_nn, hcoup⟩ hG i
      let α_pos : ℝ := max (1 - η - 2 * Real.sqrt inst.xi) 0
      have hα_ge : 1 - 4 * inst.etaPaper ≤ α_pos :=
        (sub_le_sub_left (inst.etaRepaired_add_two_sqrt_xi_le hcap) 1).trans
          (by rw [← sub_sub]; exact le_max_left _ _)
      have hα_nn : 0 ≤ α_pos := le_max_right _ _
      have hα_le1 : α_pos ≤ 1 := by
        refine max_le ?_ zero_le_one
        have : 0 ≤ η + 2 * Real.sqrt inst.xi :=
          add_nonneg inst.etaRepaired_nonneg (by positivity)
        linarith
      -- Bound missing steps in T:
      -- `T ≤ tauBase + ∑ q ∈ range Q, (min (phaseEnd q) T - phaseStart q)`
      have hT_cov : (T : ℝ) ≤ (inst.tauBase : ℝ) +
          ∑ q ∈ Finset.range Q,
            ((min (inst.phaseEnd q) T - inst.phaseStart q : ℕ) : ℝ) := by
        suffices hnat : T ≤ inst.tauBase +
            ∑ q ∈ Finset.range Q, (min (inst.phaseEnd q) T - inst.phaseStart q) by
          exact_mod_cast hnat
        have hstep : ∀ k ≤ Q,
            min (inst.phaseStart k) T ≤ inst.tauBase +
              ∑ q ∈ Finset.range k, (min (inst.phaseEnd q) T - inst.phaseStart q) := by
          intro k _
          induction k with
          | zero => simp
          | succ m ih =>
            have ihm := ih (by omega)
            rw [Finset.sum_range_succ, phaseStart_succ]
            omega
        have hQ := hstep Q le_rfl
        rw [min_eq_right (inst.le_phaseStart_phaseCount T)] at hQ
        exact hQ
      -- Split `range Q` into `S_small` and `S_good`
      have hsplit_Q : ∑ q ∈ Finset.range Q,
            ((min (inst.phaseEnd q) T - inst.phaseStart q : ℕ) : ℝ) =
          (∑ q ∈ S_small, ((min (inst.phaseEnd q) T - inst.phaseStart q : ℕ) : ℝ)) +
            ∑ q ∈ S_good, ((min (inst.phaseEnd q) T - inst.phaseStart q : ℕ) : ℝ) := by
        rw [add_comm]
        exact (Finset.sum_filter_add_sum_filter_not (Finset.range Q)
          (fun q ↦ Thresh ≤ (inst.phaseStart q : ℝ)) _).symm
      -- Bound sum over `S_small`: every `q ∈ S_small` has `phaseStart q < Thresh`, and
      -- since `phaseStart q = 2^q * tauBase`, the sum of `phaseStart q` over `S_small` is
      -- at most `2 * Thresh`!
      have hsum_small : ∑ q ∈ S_small,
          ((min (inst.phaseEnd q) T - inst.phaseStart q : ℕ) : ℝ) ≤ 2 * Thresh := by
        have hIr : 1 ≤ Fintype.card I_r := Fintype.card_pos
        have hIc : 1 ≤ Fintype.card I_c := Fintype.card_pos
        have hL_ge1 : (1 : ℝ) ≤ ((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ := by
          rw [one_le_div hδ0]
          have h2 : (2 : ℝ) ≤ ((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 ≤ Fintype.card I_r + Fintype.card I_c)
          linarith
        have hThresh_nn : 0 ≤ Thresh := by
          dsimp [Thresh]
          have := Real.log_nonneg hL_ge1
          have := inst.cMin_pos
          positivity
        by_cases hne : S_small.Nonempty
        · let q_max := S_small.max' hne
          have hqmax_mem : q_max ∈ S_small := Finset.max'_mem S_small hne
          have hqmax_lt : (inst.phaseStart q_max : ℝ) < Thresh :=
            not_le.mp (Finset.mem_filter.mp hqmax_mem).2
          have hsub_range : S_small ⊆ Finset.range (q_max + 1) := fun q hq ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S_small q hq))
          have hlen_le : ∀ q, ((min (inst.phaseEnd q) T - inst.phaseStart q : ℕ) : ℝ) ≤
              (inst.phaseStart q : ℝ) := fun q ↦ by
            have hnat : min (inst.phaseEnd q) T - inst.phaseStart q ≤ inst.phaseStart q := by
              have h1 := min_le_left (inst.phaseEnd q) T
              have h2 := inst.phaseEnd_eq_two_mul_phaseStart q
              omega
            exact_mod_cast hnat
          have hgeom_nat : ∑ q ∈ Finset.range (q_max + 1), inst.phaseStart q ≤
              2 * inst.phaseStart q_max := by
            have hsum_pow : ∑ q ∈ Finset.range (q_max + 1), 2 ^ q ≤ 2 * 2 ^ q_max := by
              have h1 := Nat.geomSum_eq (by decide : 2 ≥ 2) (q_max + 1)
              rw [pow_succ'] at h1
              omega
            calc
              ∑ q ∈ Finset.range (q_max + 1), inst.phaseStart q
                = (∑ q ∈ Finset.range (q_max + 1), 2 ^ q) * inst.tauBase := by
                    simp_rw [phaseStart_def, ← Finset.sum_mul]
              _ ≤ (2 * 2 ^ q_max) * inst.tauBase := Nat.mul_le_mul_right _ hsum_pow
              _ = 2 * inst.phaseStart q_max := by rw [phaseStart_def, mul_assoc]
          have hgeom_real : ∑ q ∈ Finset.range (q_max + 1), (inst.phaseStart q : ℝ) ≤
              2 * (inst.phaseStart q_max : ℝ) := by exact_mod_cast hgeom_nat
          calc
            ∑ q ∈ S_small, ((min (inst.phaseEnd q) T - inst.phaseStart q : ℕ) : ℝ)
              ≤ ∑ q ∈ S_small, (inst.phaseStart q : ℝ) :=
                Finset.sum_le_sum fun q _ ↦ hlen_le q
            _ ≤ ∑ q ∈ Finset.range (q_max + 1), (inst.phaseStart q : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ Nat.cast_nonneg _
            _ ≤ 2 * (inst.phaseStart q_max : ℝ) := hgeom_real
            _ ≤ 2 * Thresh := by linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          positivity
      -- For each `q ∈ S_good`, relate `(min (phaseEnd q) T - phaseStart q)` to
      -- `(min (phaseEnd q) T - barTauStart q) + dMax`
      have hgood_gap : ∀ q, ((min (inst.phaseEnd q) T - inst.phaseStart q : ℕ) : ℝ) ≤
          ((min (inst.phaseEnd q) T - inst.barTauStart q : ℕ) : ℝ) + (inst.dMax : ℝ) := fun q ↦ by
        have hnat : min (inst.phaseEnd q) T - inst.phaseStart q ≤
            (min (inst.phaseEnd q) T - inst.barTauStart q) + inst.dMax := by
          rw [inst.barTauStart_eq q]; omega
        exact_mod_cast hnat
      -- Also for each `q ∈ S_good`, we have two lower bounds on
      -- `∑ t ∈ Ico (phaseStart q) (min (phaseEnd q) T), policyReward π t i ω`:
      -- (1) `0` (`hrew_nn`), and (2) `((U - barTauStart q) * r - wMax * sqrt(...))` (`hG q`).
      -- In both cases of `1 - η - 2 * √ξ` (`≥ 0` or `< 0`), replacing `1 - η - 2 * √ξ` with
      -- `α_pos = max (1 - η - 2 * √ξ) 0` yields `(U - barTau) * (α_pos * lpSVal) - err_q`.
      let err_q : ℕ → ℝ := fun q ↦
        (3 * inst.wMax * Real.sqrt (inst.gamma / inst.cMin * L) +
            5 * inst.wMax * Real.sqrt L +
            8 * (1 + inst.wMax / inst.cMin) * inst.gamma * Real.sqrt L +
            inst.wMax * Real.sqrt (2 * D1 * L')) * Real.sqrt (inst.phaseStart q : ℝ) +
          (4 * inst.wMax * (inst.gamma / inst.cMin) * L + 4 * inst.wMax * L)
      have herr_nn : ∀ q, 0 ≤ err_q q := fun q ↦ by
        dsimp only [err_q]
        have hw0 : 0 ≤ inst.wMax := hreg.wMax_nonneg
        have hγ0 : 0 ≤ inst.gamma := inst.gamma_nonneg
        have hc0 : 0 < inst.cMin := inst.cMin_pos
        have hIr : 1 ≤ Fintype.card I_r := Fintype.card_pos
        have hIc : 1 ≤ Fintype.card I_c := Fintype.card_pos
        have hL_ge1 : (1 : ℝ) ≤ ((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ := by
          rw [one_le_div hδ0]
          have h2 : (2 : ℝ) ≤ ((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 ≤ Fintype.card I_r + Fintype.card I_c)
          linarith
        have hL0 : 0 ≤ L := Real.log_nonneg hL_ge1
        positivity
      have hphase_lb : ∀ q ∈ S_good,
          ((min (inst.phaseEnd q) T - inst.barTauStart q : ℕ) : ℝ) * (α_pos * inst.lpSVal) -
            err_q q ≤
          ∑ t ∈ Finset.Ico (inst.phaseStart q) (min (inst.phaseEnd q) T),
            policyReward π t i ω := fun q hq ↦ by
        have hq_range : q ∈ Finset.range Q := (Finset.mem_filter.mp hq).1
        rcases le_or_gt 0 (1 - η - 2 * Real.sqrt inst.xi) with hpos | hneg
        · have hα_eq : α_pos = 1 - η - 2 * Real.sqrt inst.xi := max_eq_left hpos
          have hGi := hG q hq i
          have hcoup_q := hcoup q hq_range i
          have herr_le := inst.phase_error_term_le hδ0 hδ1 q (min (inst.phaseEnd q) T)
            (min_le_left _ _)
          dsimp only [L, D1, L', err_q] at herr_le ⊢
          rw [hα_eq]
          have hrew_r : ((min (inst.phaseEnd q) T - inst.barTauStart q : ℕ) : ℝ) *
              ((1 - η - 2 * Real.sqrt inst.xi) * inst.lpSVal - inst.lpSVal * inst.epsA δ q -
                inst.epsB δ q - inst.epsC δ q - (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q) -
              inst.wMax * Real.sqrt (2 * D1 * (inst.phaseStart q : ℝ) * L') =
              ((min (inst.phaseEnd q) T - inst.barTauStart q : ℕ) : ℝ) *
                ((1 - η - 2 * Real.sqrt inst.xi) * inst.lpSVal) -
              (((min (inst.phaseEnd q) T - inst.barTauStart q : ℕ) : ℝ) *
                (inst.lpSVal * inst.epsA δ q + inst.epsB δ q + inst.epsC δ q +
                  (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q) +
                inst.wMax * Real.sqrt (2 * D1 * (inst.phaseStart q : ℝ) * L')) := by ring
          linarith
        · have hα_eq : α_pos = 0 := max_eq_right hneg.le
          rw [hα_eq, zero_mul, mul_zero, zero_sub]
          have hsum_nn : 0 ≤ ∑ t ∈ Finset.Ico (inst.phaseStart q) (min (inst.phaseEnd q) T),
              policyReward π t i ω :=
            Finset.sum_nonneg fun t ht ↦
              hrew_nn t (Finset.mem_range.mpr ((Finset.mem_Ico.mp ht).2.trans_le
                (min_le_right _ _))) i
          linarith [herr_nn q]
      -- Sum `hphase_lb` over `q ∈ S_good` and use `sum_phases_partition`!
      have htot_ge :
          (∑ q ∈ S_good, ((min (inst.phaseEnd q) T - inst.barTauStart q : ℕ) : ℝ)) *
              (α_pos * inst.lpSVal) -
            ∑ q ∈ S_good, err_q q ≤
          ∑ t ∈ Finset.range T, policyReward π t i ω := by
        have h1 : ∑ q ∈ S_good,
              (((min (inst.phaseEnd q) T - inst.barTauStart q : ℕ) : ℝ) * (α_pos * inst.lpSVal) -
                err_q q) ≤
            ∑ q ∈ S_good, ∑ t ∈ Finset.Ico (inst.phaseStart q) (min (inst.phaseEnd q) T),
              policyReward π t i ω :=
          Finset.sum_le_sum hphase_lb
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h1
        have h2 : ∑ q ∈ S_good, ∑ t ∈ Finset.Ico (inst.phaseStart q) (min (inst.phaseEnd q) T),
              policyReward π t i ω ≤
            ∑ q ∈ Finset.range Q, ∑ t ∈ Finset.Ico (inst.phaseStart q) (min (inst.phaseEnd q) T),
              policyReward π t i ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ ↦
            Finset.sum_nonneg fun t ht ↦
              hrew_nn t (Finset.mem_range.mpr ((Finset.mem_Ico.mp ht).2.trans_le
                (min_le_right _ _))) i
        have hrew_all_nn : ∀ t, 0 ≤ (if t < T then policyReward π t i ω else 0) := fun t ↦ by
          split_ifs with ht
          · exact hrew_nn t (Finset.mem_range.mpr ht) i
          · exact le_rfl
        have h3 : ∑ q ∈ Finset.range Q,
              ∑ t ∈ Finset.Ico (inst.phaseStart q) (min (inst.phaseEnd q) T),
                policyReward π t i ω ≤
            ∑ t ∈ Finset.range T, policyReward π t i ω := by
          have hp := inst.sum_phases_partition (T := T)
            (fun t ↦ if t < T then policyReward π t i ω else 0) hrew_all_nn
          have hlhs : ∑ q ∈ Finset.range Q,
              ∑ t ∈ Finset.Ico (inst.phaseStart q) (min (inst.phaseEnd q) T),
                (if t < T then policyReward π t i ω else 0) =
              ∑ q ∈ Finset.range Q,
                ∑ t ∈ Finset.Ico (inst.phaseStart q) (min (inst.phaseEnd q) T),
                  policyReward π t i ω :=
            Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun t ht ↦ by
              have htT : t < T := (Finset.mem_Ico.mp ht).2.trans_le (min_le_right _ _)
              simp [htT]
          have hrhs : ∑ t ∈ Finset.range T, (if t < T then policyReward π t i ω else 0) =
              ∑ t ∈ Finset.range T, policyReward π t i ω :=
            Finset.sum_congr rfl fun t ht ↦ by simp [Finset.mem_range.mp ht]
          linarith
        linarith
      -- Relate `(∑ q ∈ S_good, (U_q - barTauStart q))` to `T`:
      -- `T - tauBase - 2 * Thresh - |S_good| * dMax ≤ ∑ q ∈ S_good, (U_q - barTauStart q)`
      have hcard_good_le : (S_good.card : ℝ) ≤ (Q : ℝ) := by
        have hnat : S_good.card ≤ Q :=
          (Finset.card_le_card (Finset.filter_subset _ (Finset.range Q))).trans_eq
            (Finset.card_range Q)
        exact_mod_cast hnat
      have hQ_le_clog : (Q : ℝ) ≤ ((Nat.clog 2 T + 1 : ℕ) : ℝ) := by
        exact_mod_cast inst.phaseCount_le_clog T
      have htauBase_le : (inst.tauBase : ℝ) ≤ (inst.dMax : ℝ) + 2 := by
        have hnat : inst.tauBase ≤ inst.dMax + 2 := by rw [tauBase_def]; omega
        exact_mod_cast hnat
      have hgood_sum_steps :
          (T : ℝ) - (inst.tauBase : ℝ) - 2 * Thresh - (Q : ℝ) * (inst.dMax : ℝ) ≤
            ∑ q ∈ S_good, ((min (inst.phaseEnd q) T - inst.barTauStart q : ℕ) : ℝ) := by
        have h1 : ∑ q ∈ S_good, ((min (inst.phaseEnd q) T - inst.phaseStart q : ℕ) : ℝ) ≤
            (∑ q ∈ S_good, ((min (inst.phaseEnd q) T - inst.barTauStart q : ℕ) : ℝ)) +
              (S_good.card : ℝ) * (inst.dMax : ℝ) := by
          calc
            ∑ q ∈ S_good, ((min (inst.phaseEnd q) T - inst.phaseStart q : ℕ) : ℝ)
              ≤ ∑ q ∈ S_good,
                  (((min (inst.phaseEnd q) T - inst.barTauStart q : ℕ) : ℝ) + (inst.dMax : ℝ)) :=
                Finset.sum_le_sum fun q _ ↦ hgood_gap q
            _ = (∑ q ∈ S_good, ((min (inst.phaseEnd q) T - inst.barTauStart q : ℕ) : ℝ)) +
                  (S_good.card : ℝ) * (inst.dMax : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have h2 : (S_good.card : ℝ) * (inst.dMax : ℝ) ≤ (Q : ℝ) * (inst.dMax : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_good_le (Nat.cast_nonneg _)
        linarith [hT_cov, hsplit_Q, hsum_small]
      -- Multiply `hgood_sum_steps` by `α_pos * inst.lpSVal ≥ 0` (`≤ inst.wMax`)
      have hα_lp_nn : 0 ≤ α_pos * inst.lpSVal := mul_nonneg hα_nn inst.lpSVal_nonneg
      have hα_lp_le : α_pos * inst.lpSVal ≤ inst.wMax := by
        calc
          α_pos * inst.lpSVal ≤ 1 * inst.wMax :=
            mul_le_mul hα_le1 inst.lpSVal_le_wMax inst.lpSVal_nonneg zero_le_one
          _ = inst.wMax := one_mul _
      have hL0 : 0 ≤ L := log_card_sum_div_nonneg (I_r := I_r) (I_c := I_c) hδ0 hδ1
      have hThresh_nn : 0 ≤ Thresh := by
        dsimp [Thresh]
        have := inst.cMin_pos
        positivity
      have hdrop_missing :
          (T : ℝ) * (α_pos * inst.lpSVal) -
            inst.wMax * ((inst.dMax : ℝ) + 2 + 2 * Thresh + (Q : ℝ) * (inst.dMax : ℝ)) ≤
            (∑ q ∈ S_good, ((min (inst.phaseEnd q) T - inst.barTauStart q : ℕ) : ℝ)) *
              (α_pos * inst.lpSVal) := by
        have hm := mul_le_mul_of_nonneg_right hgood_sum_steps hα_lp_nn
        have hmiss_nn : 0 ≤ (inst.tauBase : ℝ) + 2 * Thresh + (Q : ℝ) * (inst.dMax : ℝ) := by
          positivity
        have hm2 : ((inst.tauBase : ℝ) + 2 * Thresh + (Q : ℝ) * (inst.dMax : ℝ)) *
            (α_pos * inst.lpSVal) ≤
            ((inst.dMax : ℝ) + 2 + 2 * Thresh + (Q : ℝ) * (inst.dMax : ℝ)) * inst.wMax :=
          mul_le_mul (by linarith [htauBase_le]) hα_lp_le hα_lp_nn (by positivity)
        linarith
      -- Bound `∑ q ∈ S_good, err_q q`
      have hsum_err : ∑ q ∈ S_good, err_q q ≤
          (12 * inst.wMax * Real.sqrt (inst.gamma / inst.cMin * L) +
              20 * inst.wMax * Real.sqrt L +
              32 * (1 + inst.wMax / inst.cMin) * inst.gamma * Real.sqrt L +
              4 * inst.wMax * Real.sqrt (2 * D1 * L')) * Real.sqrt (T : ℝ) +
            (4 * inst.wMax * (inst.gamma / inst.cMin) * L + 4 * inst.wMax * L) * (Q : ℝ) := by
        have hsub : ∑ q ∈ S_good, err_q q ≤ ∑ q ∈ Finset.range Q, err_q q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ ↦ herr_nn q
        have heq_range : ∑ q ∈ Finset.range Q, err_q q =
            (3 * inst.wMax * Real.sqrt (inst.gamma / inst.cMin * L) +
                5 * inst.wMax * Real.sqrt L +
                8 * (1 + inst.wMax / inst.cMin) * inst.gamma * Real.sqrt L +
                inst.wMax * Real.sqrt (2 * D1 * L')) *
              (∑ q ∈ Finset.range Q, Real.sqrt (inst.phaseStart q : ℝ)) +
            (4 * inst.wMax * (inst.gamma / inst.cMin) * L + 4 * inst.wMax * L) * (Q : ℝ) := by
          dsimp only [err_q]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_comm (Q : ℝ)]
        have hcoef_nn : 0 ≤ 3 * inst.wMax * Real.sqrt (inst.gamma / inst.cMin * L) +
            5 * inst.wMax * Real.sqrt L +
            8 * (1 + inst.wMax / inst.cMin) * inst.gamma * Real.sqrt L +
            inst.wMax * Real.sqrt (2 * D1 * L') := by
          have hw0 : 0 ≤ inst.wMax := hreg.wMax_nonneg
          have hγ0 : 0 ≤ inst.gamma := inst.gamma_nonneg
          have hc0 : 0 < inst.cMin := inst.cMin_pos
          positivity
        have hrt_bd := mul_le_mul_of_nonneg_left (inst.sum_sqrt_phaseStart_le T) hcoef_nn
        linarith
      -- Relate `(T : ℝ) * (α_pos * inst.lpSVal)` to `(T : ℝ) * ((1 - 4 * etaPaper) * ipCVal T)`:
      -- By `ipCVal_le_lpEVal` and `benchmark2_ineq`:
      -- `T * ipCVal T - dMax * wMax ≤ T * lpEVal T - dMax * wMax ≤ T * lpSVal`!
      have hbench : (T : ℝ) * inst.ipCVal T - (inst.dMax : ℝ) * inst.wMax ≤
          (T : ℝ) * inst.lpSVal := by
        have h1 : (T : ℝ) * inst.ipCVal T ≤ (T : ℝ) * inst.lpEVal T :=
          mul_le_mul_of_nonneg_left (inst.ipCVal_le_lpEVal T) hT_pos.le
        linarith [(inst.benchmark2_ineq T).1]
      have hbench_α : (T : ℝ) * ((1 - 4 * inst.etaPaper) * inst.ipCVal T) -
          (inst.dMax : ℝ) * inst.wMax ≤ (T : ℝ) * (α_pos * inst.lpSVal) := by
        have h1 : (T : ℝ) * ((1 - 4 * inst.etaPaper) * inst.ipCVal T) ≤
            (T : ℝ) * (α_pos * inst.ipCVal T) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hα_ge (inst.ipCVal_nonneg T)) hT_pos.le
        have h2 : α_pos * ((T : ℝ) * inst.ipCVal T - (inst.dMax : ℝ) * inst.wMax) ≤
            α_pos * ((T : ℝ) * inst.lpSVal) :=
          mul_le_mul_of_nonneg_left hbench hα_nn
        have h3 : (1 - α_pos) * ((inst.dMax : ℝ) * inst.wMax) ≥ 0 :=
          mul_nonneg (sub_nonneg.mpr hα_le1) (mul_nonneg (Nat.cast_nonneg _) hreg.wMax_nonneg)
        linarith
      -- Assemble total additive regret bound ≤ `mainRegretConst δ * (Nat.clog 2 T + 1) * √T`!
      have hclog_ge1 : (1 : ℝ) ≤ ((Nat.clog 2 T + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos (Nat.clog 2 T)
      have hrtT_ge1 : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
      have hprod_ge1 : (1 : ℝ) ≤ ((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ) :=
        one_le_mul_of_one_le_of_one_le hclog_ge1 hrtT_ge1
      have hQ_le_prod : (Q : ℝ) ≤ ((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ) :=
        hQ_le_clog.trans (le_mul_of_one_le_right (by positivity) hrtT_ge1)
      have hrtT_le_prod : Real.sqrt (T : ℝ) ≤
          ((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ) :=
        le_mul_of_one_le_left hrtT_pos.le hclog_ge1
      have hThresh_eq : 2 * inst.wMax * Thresh =
          8192 * inst.wMax * (inst.gamma / inst.cMin) ^ 2 * L := by
        dsimp only [Thresh]; ring
      have hreg_tot :
          (inst.dMax : ℝ) * inst.wMax +
            inst.wMax * ((inst.dMax : ℝ) + 2 + 2 * Thresh + (Q : ℝ) * (inst.dMax : ℝ)) +
            ((12 * inst.wMax * Real.sqrt (inst.gamma / inst.cMin * L) +
                20 * inst.wMax * Real.sqrt L +
                32 * (1 + inst.wMax / inst.cMin) * inst.gamma * Real.sqrt L +
                4 * inst.wMax * Real.sqrt (2 * D1 * L')) * Real.sqrt (T : ℝ) +
              (4 * inst.wMax * (inst.gamma / inst.cMin) * L + 4 * inst.wMax * L) * (Q : ℝ)) ≤
          inst.mainRegretConst δ * ((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ) := by
        rw [mainRegretConst_def, mainRegretConstRaw_def, ← gamma_def]
        dsimp only [L, D1, L']
        have hw0 : 0 ≤ inst.wMax := hreg.wMax_nonneg
        have hγ0 : 0 ≤ inst.gamma := inst.gamma_nonneg
        have hc0 : 0 < inst.cMin := inst.cMin_pos
        -- Bound each piece by its corresponding piece times `(clog + 1) * sqrt T`:
        have hp1 : 2 * inst.wMax * Thresh ≤
            (8192 * inst.wMax * (inst.gamma / inst.cMin) ^ 2 * L) *
              (((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ)) := by
          rw [hThresh_eq]
          exact le_mul_of_one_le_right (by positivity) hprod_ge1
        have hp2 : (inst.dMax : ℝ) * inst.wMax +
            inst.wMax * ((inst.dMax : ℝ) + 2 + (Q : ℝ) * (inst.dMax : ℝ)) ≤
            (4 * inst.wMax * ((inst.dMax : ℝ) + 2)) *
              (((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ)) := by
          set P_T : ℝ := ((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ)
          have hQd : (Q : ℝ) * (inst.dMax : ℝ) ≤ P_T * ((inst.dMax : ℝ) + 2) :=
            mul_le_mul hQ_le_prod (by linarith) (Nat.cast_nonneg _)
              (le_trans (Nat.cast_nonneg _) hQ_le_prod)
          have hsum_d : (inst.dMax : ℝ) + ((inst.dMax : ℝ) + 2 + (Q : ℝ) * (inst.dMax : ℝ)) ≤
              4 * ((inst.dMax : ℝ) + 2) * P_T := by
            have h1 : 2 * ((inst.dMax : ℝ) + 2) ≤ 2 * ((inst.dMax : ℝ) + 2) * P_T :=
              le_mul_of_one_le_right (by positivity) hprod_ge1
            linarith
          have hmul := mul_le_mul_of_nonneg_left hsum_d hw0
          linarith
        have hp3 : (12 * inst.wMax * Real.sqrt (inst.gamma / inst.cMin * L) +
              20 * inst.wMax * Real.sqrt L +
              32 * (1 + inst.wMax / inst.cMin) * inst.gamma * Real.sqrt L +
              4 * inst.wMax * Real.sqrt (2 * D1 * L')) * Real.sqrt (T : ℝ) ≤
            (12 * inst.wMax * Real.sqrt (inst.gamma / inst.cMin * L) +
              20 * inst.wMax * Real.sqrt L +
              32 * (1 + inst.wMax / inst.cMin) * inst.gamma * Real.sqrt L +
              4 * inst.wMax * Real.sqrt (2 * D1 * L')) *
              (((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hrtT_le_prod (by positivity)
        have hp4 : (4 * inst.wMax * (inst.gamma / inst.cMin) * L + 4 * inst.wMax * L) * (Q : ℝ) ≤
            (4 * inst.wMax * (inst.gamma / inst.cMin) * L + 4 * inst.wMax * L) *
              (((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hQ_le_prod (by positivity)
        have hrhs_eq :
            (8192 * inst.wMax * (inst.gamma / inst.cMin) ^ 2 * L +
              4 * inst.wMax * ((inst.dMax : ℝ) + 2) +
              (12 * inst.wMax * Real.sqrt (inst.gamma / inst.cMin * L) +
                20 * inst.wMax * Real.sqrt L +
                32 * (1 + inst.wMax / inst.cMin) * inst.gamma * Real.sqrt L +
                4 * inst.wMax * Real.sqrt (2 * D1 * L') +
                4 * inst.wMax * (inst.gamma / inst.cMin) * L +
                4 * inst.wMax * L)) * ((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ) =
            (8192 * inst.wMax * (inst.gamma / inst.cMin) ^ 2 * L) *
                (((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ)) +
              (4 * inst.wMax * ((inst.dMax : ℝ) + 2)) *
                (((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ)) +
              (12 * inst.wMax * Real.sqrt (inst.gamma / inst.cMin * L) +
                20 * inst.wMax * Real.sqrt L +
                32 * (1 + inst.wMax / inst.cMin) * inst.gamma * Real.sqrt L +
                4 * inst.wMax * Real.sqrt (2 * D1 * L')) *
                (((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ)) +
              (4 * inst.wMax * (inst.gamma / inst.cMin) * L + 4 * inst.wMax * L) *
                (((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ)) := by ring
        rw [hrhs_eq]
        linarith
      have hsum_final :
          (T : ℝ) * ((1 - 4 * inst.etaPaper) * inst.ipCVal T) -
            inst.mainRegretConst δ * ((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ) ≤
            ∑ t ∈ Finset.range T, policyReward π t i ω := by
        linarith [htot_ge, hdrop_missing, hsum_err, hbench_α, hreg_tot]
      -- Divide by `(T : ℝ) > 0`, using `√T / T = 1 / √T`:
      have hdiv := div_le_div_of_nonneg_right hsum_final hT_pos.le
      have hlhs_eq : ((T : ℝ) * ((1 - 4 * inst.etaPaper) * inst.ipCVal T) -
          inst.mainRegretConst δ * ((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ)) / (T : ℝ) =
          (1 - 4 * inst.etaPaper) * inst.ipCVal T -
            inst.mainRegretConst δ * ((Nat.clog 2 T + 1 : ℕ) : ℝ) / Real.sqrt (T : ℝ) := by
        have hT_sq : (T : ℝ) = Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) :=
          (Real.mul_self_sqrt hT_pos.le).symm
        rw [sub_div, mul_div_cancel_left₀ _ hT_pos.ne']
        congr 1
        calc
          inst.mainRegretConst δ * ((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ) / (T : ℝ)
            = inst.mainRegretConst δ * ((Nat.clog 2 T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ) /
                (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by nth_rw 2 [hT_sq]
          _ = inst.mainRegretConst δ * ((Nat.clog 2 T + 1 : ℕ) : ℝ) / Real.sqrt (T : ℝ) := by
              field_simp [hrtT_pos.ne']
      rwa [hlhs_eq] at hdiv
    -- Union bound over `S_good` + `hae_coup` null set:
    let N_null : Set (SamplePath I_r I_c J K) :=
      {ω | ¬ ((∀ t ∈ Finset.range T, ∀ i : I_r, 0 ≤ policyReward π t i ω) ∧
        (∀ q ∈ Finset.range Q, ∀ i : I_r,
          ∑ t ∈ Finset.Ico (inst.barTauStart q) (min (inst.phaseEnd q) T),
              hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω ≤
            ∑ t ∈ Finset.Ico (inst.phaseStart q) (min (inst.phaseEnd q) T),
              policyReward π t i ω))}
    have hN_zero : inst.pathMeasure.real N_null = 0 := by
      rw [measureReal_def, ae_iff.mp hae_coup, ENNReal.toReal_zero]
    have hcompl_sub : Evᶜ ⊆ N_null ∪ ⋃ q ∈ S_good, (G_q q)ᶜ := by
      intro ω hω
      by_cases hN : ω ∈ N_null
      · exact Or.inl hN
      · refine Or.inr ?_
        rw [Set.mem_iUnion₂]
        by_contra hall
        have hall' : ∀ x ∈ S_good, ω ∉ (G_q x)ᶜ := fun x hx hmem ↦ hall ⟨x, hx, hmem⟩
        have hc : (∀ t ∈ Finset.range T, ∀ i : I_r, 0 ≤ policyReward π t i ω) ∧
            (∀ q ∈ Finset.range Q, ∀ i : I_r,
              ∑ t ∈ Finset.Ico (inst.barTauStart q) (min (inst.phaseEnd q) T),
                  hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω ≤
                ∑ t ∈ Finset.Ico (inst.phaseStart q) (min (inst.phaseEnd q) T),
                  policyReward π t i ω) := not_not.mp hN
        exact hω (hdet ω hc fun q hq ↦ not_not.mp (hall' q hq))
    have hEv_compl_le : inst.pathMeasure.real Evᶜ ≤ 8 * (Q : ℝ) * δ := by
      have h1 : inst.pathMeasure.real Evᶜ ≤
          inst.pathMeasure.real N_null + inst.pathMeasure.real (⋃ q ∈ S_good, (G_q q)ᶜ) :=
        (measureReal_mono hcompl_sub).trans (measureReal_union_le _ _)
      have h2 : inst.pathMeasure.real (⋃ q ∈ S_good, (G_q q)ᶜ) ≤
          ∑ q ∈ S_good, inst.pathMeasure.real (G_q q)ᶜ :=
        measureReal_biUnion_finset_le inst.pathMeasure S_good (fun q ↦ (G_q q)ᶜ)
      have h3 : ∑ q ∈ S_good, inst.pathMeasure.real (G_q q)ᶜ ≤ (S_good.card : ℝ) * (8 * δ) := by
        calc
          ∑ q ∈ S_good, inst.pathMeasure.real (G_q q)ᶜ
            ≤ ∑ _q ∈ S_good, (8 * δ) := Finset.sum_le_sum hGq_prob
          _ = (S_good.card : ℝ) * (8 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_Q : (S_good.card : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
          (Finset.card_range Q)
      have h4 : (S_good.card : ℝ) * (8 * δ) ≤ 8 * (Q : ℝ) * δ := by nlinarith
      linarith [hN_zero]
    rw [measureReal_compl hEv_meas, probReal_univ] at hEv_compl_le
    linarith
  refine ⟨hprob_ge, ?_⟩
  have hQ_le : (inst.phaseCount T : ℝ) ≤ ((Nat.clog 2 T + 1 : ℕ) : ℝ) := by
    exact_mod_cast inst.phaseCount_le_clog T
  have h8Q : 8 * (inst.phaseCount T : ℝ) * δ ≤ 8 * ((Nat.clog 2 T + 1 : ℕ) : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le (by norm_num : (0 : ℝ) ≤ 8)) hδ0.le
  linarith

/-- Natural-logarithm `log T / √T` form of `thm_main_repaired` for `2 ≤ T`:
since `Nat.clog 2 T + 1 ≤ 4 * Real.log T` for all `T ≥ 2`, `4 * mainRegretConst δ` bounds the
`log T / √T` additive regret coefficient, and the failure probability is at most
`32 * Real.log T * δ`. -/
theorem thm_main_repaired_log_T_div_sqrt_T {I_r I_c J K : Type*} [Fintype I_r] [Nonempty I_r]
    [Fintype I_c] [Nonempty I_c] [Fintype J] [MeasurableSpace J]
    [DiscreteMeasurableSpace J] [Fintype K] [MeasurableSpace K]
    [DiscreteMeasurableSpace K]
    (inst : AllocationInstance I_r I_c J K) [hreg : inst.IsRegular]
    (hcap : inst.RepairedAssCap) {κ : PMF (I_r ⊕ I_c) → J → K} (hκ : inst.IsOptOracle κ)
    (warmup : K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {T : ℕ} (hT : 2 ≤ T) :
    let π := iMWUPolicy inst κ warmup δ inst.etaRepaired
    let Ev : Set (SamplePath I_r I_c J K) :=
      {ω | ∀ i : I_r,
        (1 - 4 * inst.etaPaper) * inst.ipCVal T -
          (4 * inst.mainRegretConst δ) * Real.log (T : ℝ) / Real.sqrt (T : ℝ) ≤
          (∑ t ∈ Finset.range T, policyReward π t i ω) / (T : ℝ)}
    inst.IsIPCFeasible T π ∧
      1 - 32 * Real.log (T : ℝ) * δ ≤ inst.pathMeasure.real Ev := by
  intro π Ev
  have hmain := inst.thm_main_repaired hcap hκ warmup hδ0 hδ1 (by omega : 1 ≤ T)
  refine ⟨hmain.1, ?_⟩
  -- Prove `((Nat.clog 2 T + 1 : ℕ) : ℝ) ≤ 4 * Real.log (T : ℝ)` for `2 ≤ T`!
  have hclog_le : ((Nat.clog 2 T + 1 : ℕ) : ℝ) ≤ 4 * Real.log (T : ℝ) := by
    let c := Nat.clog 2 T
    have hc_pos : 1 ≤ c := by
      dsimp [c]
      by_contra h0
      have hc0 : Nat.clog 2 T ≤ 0 := by omega
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hc0
      omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
    have hpow_lt : 2 ^ m < T := by
      by_contra hge
      have hle : c ≤ m := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (not_lt.mp hge)
      omega
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le zero_lt_two]
      have hexp1 : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have hpow : (Real.exp (0.69 : ℝ)) ^ (100 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) := by
        rw [← Real.exp_nat_mul, show (100 : ℕ) * (0.69 : ℝ) = (69 : ℕ) * (1 : ℝ) by norm_num,
          Real.exp_nat_mul]
        calc
          (Real.exp 1) ^ 69 ≤ (2.72 : ℝ) ^ 69 := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1.le 69
          _ ≤ (2 : ℝ) ^ 100 := by norm_num
      by_contra hgt
      have hlt := pow_lt_pow_left₀ (not_le.mp hgt) (by norm_num) (by decide : 100 ≠ 0)
      linarith
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hlogT : Real.log 2 ≤ Real.log (T : ℝ) := Real.log_le_log zero_lt_two hT2
      have hval : ((c + 1 : ℕ) : ℝ) = 2 := by rw [hm]; norm_num
      linarith
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with hm1 | hm2
      · have hT3 : (3 : ℝ) ≤ (T : ℝ) := by
          rw [← hm1] at hpow_lt; exact_mod_cast (by omega : 3 ≤ T)
        have hlog3 : (1 : ℝ) < Real.log 3 := by
          rw [Real.lt_log_iff_exp_lt (by norm_num)]
          linarith [Real.exp_one_lt_d9]
        have hlogT : (1 : ℝ) ≤ Real.log (T : ℝ) :=
          hlog3.le.trans (Real.log_le_log (by norm_num) hT3)
        have hval : ((c + 1 : ℕ) : ℝ) = 3 := by rw [hm, ← hm1]; norm_num
        linarith
      · have h2m : (2 : ℝ) ^ m ≤ (T : ℝ) := by exact_mod_cast hpow_lt.le
        have hlogT : (m : ℝ) * Real.log 2 ≤ Real.log (T : ℝ) := by
          have h := Real.log_le_log (by positivity) h2m
          rwa [Real.log_pow] at h
        have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        have hc_eq : ((c + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by rw [hm]; push_cast; ring
        nlinarith
  have hsub : {ω : SamplePath I_r I_c J K | ∀ i : I_r,
      (1 - 4 * inst.etaPaper) * inst.ipCVal T -
        inst.mainRegretConst δ * ((Nat.clog 2 T + 1 : ℕ) : ℝ) / Real.sqrt (T : ℝ) ≤
        (∑ t ∈ Finset.range T, policyReward π t i ω) / (T : ℝ)} ⊆ Ev := by
    intro ω hω i
    have hC_nn := inst.mainRegretConst_nonneg hδ0 hδ1
    have hmul : inst.mainRegretConst δ * ((Nat.clog 2 T + 1 : ℕ) : ℝ) ≤
        (4 * inst.mainRegretConst δ) * Real.log (T : ℝ) := by nlinarith
    have hdiv : inst.mainRegretConst δ * ((Nat.clog 2 T + 1 : ℕ) : ℝ) / Real.sqrt (T : ℝ) ≤
        (4 * inst.mainRegretConst δ) * Real.log (T : ℝ) / Real.sqrt (T : ℝ) :=
      div_le_div_of_nonneg_right hmul (Real.sqrt_nonneg _)
    linarith [hω i]
  have hp1 : 1 - 32 * Real.log (T : ℝ) * δ ≤
      1 - 8 * ((Nat.clog 2 T + 1 : ℕ) : ℝ) * δ := by nlinarith
  exact hp1.trans (hmain.2.2.trans (measureReal_mono hsub))

end MainRegret

end AllocationInstance

/-! ### Joint Intended-Domain Non-Vacuity Instantiation -/

section NonVacuity

/-- Concrete non-vacuity instantiation of `thm_main_repaired` on the non-degenerate 2-objective,
2-resource, correlated stochastic `admissionControlWitness` instance (`ξ = 1 / 120`,
`ipCVal T > 0`), verifying that all hypotheses (`IsRegular`, `RepairedAssCap`, `IsOptOracle`) are
jointly inhabited and yield a non-trivial high-probability performance guarantee for every `1 ≤ T`
and `0 < δ ≤ 1`. -/
theorem admissionControlWitness_thm_main {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ κ : PMF (Fin 2 ⊕ Fin 2) → Fin 2 → Fin 2,
      admissionControlWitness.IsOptOracle κ ∧
      admissionControlWitness.IsIPCFeasible T
        (iMWUPolicy admissionControlWitness κ 0 δ admissionControlWitness.etaRepaired) ∧
      1 - 8 * ((Nat.clog 2 T + 1 : ℕ) : ℝ) * δ ≤
        admissionControlWitness.pathMeasure.real
          {ω | ∀ i : Fin 2,
            (1 - 4 * admissionControlWitness.etaPaper) * admissionControlWitness.ipCVal T -
              admissionControlWitness.mainRegretConst δ *
                ((Nat.clog 2 T + 1 : ℕ) : ℝ) / Real.sqrt (T : ℝ) ≤
              (∑ t ∈ Finset.range T,
                policyReward
                  (iMWUPolicy admissionControlWitness κ 0 δ admissionControlWitness.etaRepaired)
                  t i ω) / (T : ℝ)} := by
  obtain ⟨κ, hκ⟩ := admissionControlWitness.exists_isOptOracle
  have hmain := admissionControlWitness.thm_main_repaired
    admissionControlWitness_repairedAssCap hκ 0 hδ0 hδ1 hT
  exact ⟨κ, hκ, hmain.1, hmain.2.2⟩

end NonVacuity

end Papers.arxiv_2212_02855
