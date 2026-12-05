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

public import PaperLib.Probability.Decision.OnlineRegret.AnytimeHedge
public import Papers.arxiv_2212_02855.Model

import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.Floor

/-!
# Iterated Multiplicative Weight Update (iMWU) Algorithm

This module formalizes the iterated multiplicative weight update (iMWU) algorithm of Zhang and
Cheung (`arXiv:2212.02855v1`, Section 4.1–4.2 and Appendix B.3), covering its doubling phase
schedule, error and discount parameters, optimization oracle, empirical LP surrogate, virtual MWU
subroutine connected to `ProbabilityTheory.scheduledHedgeForecaster`, non-anticipativity,
almost-sure `(IP-C)` feasibility, and pathwise coupling identities.

## Source correspondence

- `iMWU_v7.tex` (`arXiv:2212.02855v1`):
  - Section 4.1 (`lines 405–496`): phase schedule, parameters, oracle, empirical
    distribution, virtual MWU, and `iMWUPolicy`.
  - Section 4.2 (`lines 529–586`, `\label{eq:hatWAD}`–`\label{eq:couple3}`,
    `\label{eq:epsilon_A}`–`\label{eq:epsilon_C}`): error parameters and coupling identities.
  - Appendix B.3 (`lines 940–945`): virtual MWU loss specification.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_02855

/-! ### Doubling Phase Schedule -/

namespace AllocationInstance

section PhaseSchedule

variable {I_r I_c J K : Type*} (inst : AllocationInstance I_r I_c J K)

/-- Even base phase length $\tau^{(-1)} \ge 2$ dominating `inst.dMax`. -/
def tauBase : ℕ := max 2 (2 * ((inst.dMax + 1) / 2))
/-- Start step $\tau^{(q - 1)} = 2^q \tau_{\mathrm{base}}$ of phase $q \in \mathbb{N}$. -/
def phaseStart (q : ℕ) : ℕ := 2 ^ q * inst.tauBase
/-- End step $\tau^{(q)} = 2^{q + 1} \tau_{\mathrm{base}}$ of phase $q \in \mathbb{N}$. -/
def phaseEnd (q : ℕ) : ℕ := 2 ^ (q + 1) * inst.tauBase
/-- Half-phase length $\tau^{(q - 1)} / 2 = 2^q (\tau_{\mathrm{base}} / 2)$ in phase $q$. -/
def phaseHalf (q : ℕ) : ℕ := 2 ^ q * (inst.tauBase / 2)
/-- End $\min(\tau^{(q - 1)} + d_{\max}, \tau^{(q)})$ of the initial $d_{\max}$ phase-$q$ steps. -/
def barTauStart (q : ℕ) : ℕ := min (inst.phaseStart q + inst.dMax) (inst.phaseEnd q)
/-- Phase index containing step `t`: `none` for warm-up `t < tauBase` and `some q` otherwise. -/
def phaseIndex (t : ℕ) : Option ℕ :=
  if t < inst.tauBase then none else some (Nat.log 2 (t / inst.tauBase))
/-- Minimal phase count `Q` with `T ≤ inst.phaseStart Q`. -/
def phaseCount (T : ℕ) : ℕ := Nat.clog 2 ((T + inst.tauBase - 1) / inst.tauBase)

theorem tauBase_def : inst.tauBase = max 2 (2 * ((inst.dMax + 1) / 2)) := rfl
theorem phaseStart_def (q : ℕ) : inst.phaseStart q = 2 ^ q * inst.tauBase := rfl
theorem phaseEnd_def (q : ℕ) : inst.phaseEnd q = 2 ^ (q + 1) * inst.tauBase := rfl
theorem phaseHalf_def (q : ℕ) : inst.phaseHalf q = 2 ^ q * (inst.tauBase / 2) := rfl
theorem barTauStart_def (q : ℕ) :
    inst.barTauStart q = min (inst.phaseStart q + inst.dMax) (inst.phaseEnd q) := rfl
theorem phaseIndex_def (t : ℕ) :
    inst.phaseIndex t =
      if t < inst.tauBase then none else some (Nat.log 2 (t / inst.tauBase)) := rfl
theorem phaseCount_def (T : ℕ) :
    inst.phaseCount T = Nat.clog 2 ((T + inst.tauBase - 1) / inst.tauBase) := rfl

theorem two_le_tauBase : 2 ≤ inst.tauBase := le_max_left _ _
theorem tauBase_pos : 0 < inst.tauBase := by have := inst.two_le_tauBase; omega
theorem dMax_le_tauBase : inst.dMax ≤ inst.tauBase := by rw [tauBase_def]; omega
theorem even_tauBase : Even inst.tauBase := by
  rw [tauBase_def]; rcases le_total 2 (2 * ((inst.dMax + 1) / 2)) with h | h
  · rw [max_eq_right h]; exact ⟨(inst.dMax + 1) / 2, by ring⟩
  · rw [max_eq_left h]; exact ⟨1, by norm_num⟩
theorem two_mul_tauBase_div_two : 2 * (inst.tauBase / 2) = inst.tauBase := by
  obtain ⟨k, hk⟩ := inst.even_tauBase; omega
theorem tauBase_eq_of_even (hd : 2 ≤ inst.dMax) (he : Even inst.dMax) :
    inst.tauBase = inst.dMax := by obtain ⟨k, hk⟩ := he; rw [tauBase_def]; omega
@[simp, grind =] theorem phaseStart_zero : inst.phaseStart 0 = inst.tauBase := by
  simp only [phaseStart_def, pow_zero, one_mul]
theorem phaseStart_succ (q : ℕ) : inst.phaseStart (q + 1) = inst.phaseEnd q := rfl
theorem phaseEnd_eq_two_mul_phaseStart (q : ℕ) : inst.phaseEnd q = 2 * inst.phaseStart q := by
  rw [phaseEnd_def, phaseStart_def, pow_succ']; ring
theorem two_mul_phaseHalf (q : ℕ) : 2 * inst.phaseHalf q = inst.phaseStart q := by
  rw [phaseHalf_def, phaseStart_def, mul_left_comm, inst.two_mul_tauBase_div_two]
theorem one_le_phaseHalf (q : ℕ) : 1 ≤ inst.phaseHalf q := by
  have := inst.two_le_tauBase
  rw [phaseHalf_def]; exact Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by omega)
theorem phaseHalf_lt_phaseStart (q : ℕ) : inst.phaseHalf q < inst.phaseStart q := by
  have := inst.two_mul_phaseHalf q; have := inst.one_le_phaseHalf q; omega
theorem phaseStart_pos (q : ℕ) : 0 < inst.phaseStart q := by
  have := inst.one_le_phaseHalf q; have := inst.phaseHalf_lt_phaseStart q; omega
theorem tauBase_le_phaseStart (q : ℕ) : inst.tauBase ≤ inst.phaseStart q := by
  rw [phaseStart_def]; exact Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))
theorem phaseStart_lt_phaseEnd (q : ℕ) : inst.phaseStart q < inst.phaseEnd q := by
  rw [phaseEnd_eq_two_mul_phaseStart]; have := inst.phaseStart_pos q; omega
theorem phaseStart_le_barTauStart (q : ℕ) : inst.phaseStart q ≤ inst.barTauStart q := by
  rw [barTauStart_def]; exact le_min (Nat.le_add_right _ _) (inst.phaseStart_lt_phaseEnd q).le
theorem barTauStart_le_phaseEnd (q : ℕ) : inst.barTauStart q ≤ inst.phaseEnd q := min_le_right _ _
theorem barTauStart_eq (q : ℕ) : inst.barTauStart q = inst.phaseStart q + inst.dMax := by
  rw [barTauStart_def, min_eq_left]
  have := inst.dMax_le_tauBase.trans (inst.tauBase_le_phaseStart q)
  rw [phaseEnd_eq_two_mul_phaseStart]; omega

theorem phaseIndex_eq_none_iff (t : ℕ) : inst.phaseIndex t = none ↔ t < inst.tauBase := by
  rw [phaseIndex_def]; split_ifs with h <;> simp [h]

theorem phaseIndex_eq_some_iff (t q : ℕ) :
    inst.phaseIndex t = some q ↔ inst.phaseStart q ≤ t ∧ t < inst.phaseEnd q := by
  rw [phaseIndex_def]; split_ifs with h
  · constructor
    · rintro ⟨⟩
    · rintro ⟨hq, _⟩; have := inst.tauBase_le_phaseStart q; omega
  · have ht := Nat.le_of_not_lt h
    have hdiv_pos : 0 < t / inst.tauBase := Nat.div_pos ht inst.tauBase_pos
    set q₀ := Nat.log 2 (t / inst.tauBase)
    have hlt1 := Nat.lt_mul_div_succ t inst.tauBase_pos; rw [Nat.mul_comm] at hlt1
    have hbound₀ : inst.phaseStart q₀ ≤ t ∧ t < inst.phaseEnd q₀ :=
      ⟨(Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hdiv_pos.ne')).trans
        (Nat.div_mul_le_self t inst.tauBase),
       hlt1.trans_le (Nat.mul_le_mul_right _
         (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t / inst.tauBase)))⟩
    refine ⟨fun hs ↦ Option.some.inj hs ▸ hbound₀, fun ⟨hq1, hq2⟩ ↦ ?_⟩
    suffices q₀ = q by simp [this]
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : inst.phaseEnd q₀ ≤ inst.phaseStart q :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hlt)
      omega
    · have : inst.phaseEnd q ≤ inst.phaseStart q₀ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hgt)
      omega

theorem phaseIndex_phaseStart (q : ℕ) : inst.phaseIndex (inst.phaseStart q) = some q :=
  (inst.phaseIndex_eq_some_iff _ _).mpr ⟨le_rfl, inst.phaseStart_lt_phaseEnd q⟩

theorem phaseCount_le_iff (T Q : ℕ) : inst.phaseCount T ≤ Q ↔ T ≤ inst.phaseStart Q := by
  rw [phaseCount_def, Nat.clog_le_iff_le_pow (by decide), phaseStart_def]
  have hb : 0 < inst.tauBase := inst.tauBase_pos
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [Nat.div_eq_of_lt (show inst.tauBase - 1 < inst.tauBase by omega)]
  · constructor
    · intro hdiv
      have hlt := Nat.lt_mul_div_succ (T + inst.tauBase - 1) hb; rw [Nat.mul_comm] at hlt
      have hmul : ((T + inst.tauBase - 1) / inst.tauBase + 1) * inst.tauBase ≤
          (2 ^ Q + 1) * inst.tauBase := Nat.mul_le_mul_right _ (Nat.succ_le_succ hdiv)
      have : T + inst.tauBase - 1 < 2 ^ Q * inst.tauBase + inst.tauBase :=
        (hlt.trans_le hmul).trans_eq (Nat.add_one_mul _ _)
      omega
    · intro hle
      have hlt : T + inst.tauBase - 1 < (2 ^ Q + 1) * inst.tauBase := by
        rw [Nat.add_one_mul]; omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr hlt)

theorem le_phaseStart_phaseCount (T : ℕ) : T ≤ inst.phaseStart (inst.phaseCount T) :=
  (inst.phaseCount_le_iff T _).mp le_rfl

theorem phaseCount_le_clog (T : ℕ) : inst.phaseCount T ≤ Nat.clog 2 T + 1 := by
  rw [phaseCount_def]; have hb : 1 ≤ inst.tauBase := inst.tauBase_pos
  have hdiv : (T + inst.tauBase - 1) / inst.tauBase ≤ T := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp [Nat.div_eq_of_lt (show inst.tauBase - 1 < inst.tauBase by omega)]
    · exact Nat.div_le_of_le_mul (by
        have h1 := Nat.le_mul_of_pos_left (inst.tauBase - 1) hT
        have h2 : T * (inst.tauBase - 1) + T = inst.tauBase * T := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hb, Nat.mul_comm]
        omega)
  exact (Nat.clog_mono_right 2 hdiv).trans (Nat.le_succ _)

theorem exists_phase_of_lt {T t : ℕ} (ht : t < T) (hbase : inst.tauBase ≤ t) :
    ∃ q < inst.phaseCount T, inst.phaseStart q ≤ t ∧ t < inst.phaseEnd q := by
  have hnone : inst.phaseIndex t ≠ none := by rw [ne_eq, inst.phaseIndex_eq_none_iff]; omega
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hnone
  obtain ⟨h1, h2⟩ := (inst.phaseIndex_eq_some_iff t q).mp hq
  refine ⟨q, ?_, h1, h2⟩; by_contra hge
  have := (inst.phaseCount_le_iff T q).mp (Nat.le_of_not_lt hge); omega

end PhaseSchedule

/-! ### Algorithm Parameters -/

section Parameters

variable {I_r I_c J K : Type*} (inst : AllocationInstance I_r I_c J K)

/-- Nominal discount parameter $\eta = \sqrt{\xi \log(|\mathcal{I}_c| / \xi)}$. -/
noncomputable def etaPaper [Fintype I_c] [Nonempty I_c] : ℝ :=
  Real.sqrt (inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi))
/-- Repaired discount parameter $\frac{5}{2} \eta$. -/
noncomputable def etaRepaired [Fintype I_c] [Nonempty I_c] : ℝ := (5 / 2 : ℝ) * inst.etaPaper
/-- Phase-$q$ MWU estimation tolerance $\epsilon_D^{(q)}$. -/
noncomputable def epsD [Fintype I_r] [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
    (δ : ℝ) (q : ℕ) : ℝ :=
  8 * inst.gamma * Real.sqrt (Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) /
    (inst.phaseStart q : ℝ))
/-- Normalized phase-$q$ rejection-thinning tolerance
$\bar{\epsilon}_D^{(q)} = \epsilon_D^{(q)} / c_{\min}$. -/
noncomputable def barEpsD [Fintype I_r] [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
    (δ : ℝ) (q : ℕ) : ℝ := inst.epsD δ q / inst.cMin
/-- Phase-$q$ capacity-perturbation error bound $\epsilon_A^{(q)}$. -/
noncomputable def epsA [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
    (δ : ℝ) (q : ℕ) : ℝ :=
  2 * Real.sqrt (2 * inst.gamma / (inst.cMin * (inst.phaseStart q : ℝ)) *
      Real.log ((Fintype.card I_c : ℝ) / δ)) +
    4 * inst.gamma / (inst.cMin * (inst.phaseStart q : ℝ)) *
      Real.log ((Fintype.card I_c : ℝ) / δ)
/-- Phase-$q$ reward-concentration error bound $\epsilon_B^{(q)}$. -/
noncomputable def epsB [Fintype I_r] (δ : ℝ) (q : ℕ) : ℝ :=
  2 * inst.wMax * Real.sqrt (Real.log ((Fintype.card I_r : ℝ) / δ) / (inst.phaseStart q : ℝ))
/-- Phase-$q$ upper-bound empirical error parameter $\epsilon_C^{(q)}$. -/
noncomputable def epsC (δ : ℝ) (q : ℕ) : ℝ :=
  min (2 * inst.wMax * (Real.sqrt (2 * Real.log (1 / δ) / (inst.phaseStart q : ℝ)) +
    2 * Real.log (1 / δ) / (inst.phaseStart q : ℝ))) inst.wMax

theorem etaPaper_def [Fintype I_c] [Nonempty I_c] :
    inst.etaPaper = Real.sqrt (inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi)) := rfl
theorem etaRepaired_def [Fintype I_c] [Nonempty I_c] :
    inst.etaRepaired = (5 / 2 : ℝ) * inst.etaPaper := rfl
theorem epsD_def [Fintype I_r] [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
    (δ : ℝ) (q : ℕ) :
    inst.epsD δ q = 8 * inst.gamma * Real.sqrt (Real.log (((Fintype.card I_r +
      Fintype.card I_c : ℕ) : ℝ) / δ) / (inst.phaseStart q : ℝ)) := rfl
theorem barEpsD_def [Fintype I_r] [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
    (δ : ℝ) (q : ℕ) : inst.barEpsD δ q = inst.epsD δ q / inst.cMin := rfl
theorem epsA_def [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K] (δ : ℝ) (q : ℕ) :
    inst.epsA δ q = 2 * Real.sqrt (2 * inst.gamma / (inst.cMin * (inst.phaseStart q : ℝ)) *
      Real.log ((Fintype.card I_c : ℝ) / δ)) + 4 * inst.gamma /
      (inst.cMin * (inst.phaseStart q : ℝ)) * Real.log ((Fintype.card I_c : ℝ) / δ) := rfl
theorem epsB_def [Fintype I_r] (δ : ℝ) (q : ℕ) :
    inst.epsB δ q = 2 * inst.wMax *
      Real.sqrt (Real.log ((Fintype.card I_r : ℝ) / δ) / (inst.phaseStart q : ℝ)) := rfl
theorem epsC_def (δ : ℝ) (q : ℕ) :
    inst.epsC δ q = min (2 * inst.wMax * (Real.sqrt (2 * Real.log (1 / δ) /
      (inst.phaseStart q : ℝ)) + 2 * Real.log (1 / δ) / (inst.phaseStart q : ℝ)))
      inst.wMax := rfl
theorem etaPaper_nonneg [Fintype I_c] [Nonempty I_c] : 0 ≤ inst.etaPaper := Real.sqrt_nonneg _
theorem etaRepaired_nonneg [Fintype I_c] [Nonempty I_c] : 0 ≤ inst.etaRepaired :=
  mul_nonneg (by norm_num) inst.etaPaper_nonneg
theorem epsD_nonneg [Fintype I_r] [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
    [inst.IsRegular] (δ : ℝ) (q : ℕ) : 0 ≤ inst.epsD δ q :=
  mul_nonneg (mul_nonneg (by norm_num) inst.gamma_nonneg) (Real.sqrt_nonneg _)
theorem barEpsD_nonneg [Fintype I_r] [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
    [inst.IsRegular] (δ : ℝ) (q : ℕ) : 0 ≤ inst.barEpsD δ q :=
  div_nonneg (inst.epsD_nonneg δ q) inst.cMin_pos.le
theorem epsA_nonneg [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K] [inst.IsRegular]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : ℕ) : 0 ≤ inst.epsA δ q := by
  have hcard : (1 : ℝ) ≤ (Fintype.card I_c : ℝ) := by exact_mod_cast Fintype.card_pos (α := I_c)
  have hlog : 0 ≤ Real.log ((Fintype.card I_c : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (hδ1.trans hcard))
  have hden : 0 < inst.cMin * (inst.phaseStart q : ℝ) :=
    mul_pos inst.cMin_pos (Nat.cast_pos.mpr (inst.phaseStart_pos q))
  rw [epsA_def]
  exact add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) inst.gamma_nonneg) hden.le) hlog)
theorem epsB_nonneg [Fintype I_r] [hreg : inst.IsRegular] (δ : ℝ) (q : ℕ) :
    0 ≤ inst.epsB δ q :=
  mul_nonneg (mul_nonneg (by norm_num) hreg.wMax_nonneg) (Real.sqrt_nonneg _)
theorem epsC_nonneg [hreg : inst.IsRegular] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : ℕ) :
    0 ≤ inst.epsC δ q := by
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  exact le_min (mul_nonneg (mul_nonneg (by norm_num) hreg.wMax_nonneg) (add_nonneg
    (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg (by norm_num) hlog) (Nat.cast_nonneg _))))
    hreg.wMax_nonneg
theorem epsC_le_wMax (δ : ℝ) (q : ℕ) : inst.epsC δ q ≤ inst.wMax := min_le_right _ _

end Parameters

/-! ### Optimization Oracle and Empirical LP Estimate -/

section OracleAndEmpirical

variable {I_r I_c J K : Type*} (inst : AllocationInstance I_r I_c J K)

/-- An optimization oracle $\kappa : \Delta^{\mathcal{I}_r \cup \mathcal{I}_c} \times
\mathcal{J} \to \mathcal{K}$ maximizing $\sum_i \phi_i w_{ijk} - \sum_i \psi_i v_{ijk}$. -/
def IsOptOracle [Fintype I_r] [Fintype I_c] (κ : PMF (I_r ⊕ I_c) → J → K) : Prop :=
  ∀ θ : PMF (I_r ⊕ I_c), ∀ j : J, ∀ k : K,
    ∑ i : I_r, (θ (.inl i)).toReal * inst.expectedReward i j k -
      ∑ i : I_c, (θ (.inr i)).toReal * inst.expectedVolume i j k ≤
    ∑ i : I_r, (θ (.inl i)).toReal * inst.expectedReward i j (κ θ j) -
      ∑ i : I_c, (θ (.inr i)).toReal * inst.expectedVolume i j (κ θ j)

theorem isOptOracle_def [Fintype I_r] [Fintype I_c] (κ : PMF (I_r ⊕ I_c) → J → K) :
    inst.IsOptOracle κ ↔
      ∀ θ : PMF (I_r ⊕ I_c), ∀ j : J, ∀ k : K,
        ∑ i : I_r, (θ (.inl i)).toReal * inst.expectedReward i j k -
          ∑ i : I_c, (θ (.inr i)).toReal * inst.expectedVolume i j k ≤
        ∑ i : I_r, (θ (.inl i)).toReal * inst.expectedReward i j (κ θ j) -
          ∑ i : I_c, (θ (.inr i)).toReal * inst.expectedVolume i j (κ θ j) := Iff.rfl

/-- Every instance with a finite nonempty action space admits an optimization oracle. -/
theorem exists_isOptOracle [Fintype I_r] [Fintype I_c] [Finite K] [Nonempty K] :
    ∃ κ, inst.IsOptOracle κ := by
  let _ := Fintype.ofFinite K
  have hex : ∀ θ : PMF (I_r ⊕ I_c), ∀ j : J, ∃ k₀ : K, ∀ k : K,
      ∑ i : I_r, (θ (.inl i)).toReal * inst.expectedReward i j k -
        ∑ i : I_c, (θ (.inr i)).toReal * inst.expectedVolume i j k ≤
      ∑ i : I_r, (θ (.inl i)).toReal * inst.expectedReward i j k₀ -
        ∑ i : I_c, (θ (.inr i)).toReal * inst.expectedVolume i j k₀ := fun θ j ↦ by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k : K ↦
      ∑ i : I_r, (θ (.inl i)).toReal * inst.expectedReward i j k -
        ∑ i : I_c, (θ (.inr i)).toReal * inst.expectedVolume i j k) Finset.univ_nonempty
    exact ⟨k₀, fun k ↦ hk₀ k (Finset.mem_univ k)⟩
  exact ⟨fun θ j ↦ Classical.choose (hex θ j), fun θ j k ↦ Classical.choose_spec (hex θ j) k⟩

/-- Empirical arrival distribution $\hat{p}^{(q)}$ over $[\tau^{(q-1)} / 2, \tau^{(q-1)})$. -/
noncomputable def empiricalDist (q : ℕ) (ω : SamplePath I_r I_c J K) (j : J) : ℝ :=
  (∑ t ∈ Finset.Ico (inst.phaseHalf q) (inst.phaseStart q),
    ({j} : Set J).indicator (fun _ ↦ (1 : ℝ)) (arrivalRV t ω)) / (inst.phaseHalf q : ℝ)

/-- Sample-average surrogate LP optimal value
$\hat{\lambda}_*^{(q)} = \mathrm{opt}(\text{LP-RS})(\hat{p}^{(q)})$. -/
noncomputable def hatLambdaStar [Fintype I_r] [Nonempty I_r] [Fintype J] [Fintype K]
    (q : ℕ) (ω : SamplePath I_r I_c J K) : ℝ :=
  inst.lpRSVal (inst.empiricalDist q ω)

theorem empiricalDist_def (q : ℕ) (ω : SamplePath I_r I_c J K) (j : J) :
    inst.empiricalDist q ω j =
      (∑ t ∈ Finset.Ico (inst.phaseHalf q) (inst.phaseStart q),
        ({j} : Set J).indicator (fun _ ↦ (1 : ℝ)) (arrivalRV t ω)) / (inst.phaseHalf q : ℝ) := rfl
theorem empiricalDist_eq_ite [DecidableEq J] (q : ℕ) (ω : SamplePath I_r I_c J K) (j : J) :
    inst.empiricalDist q ω j = (∑ t ∈ Finset.Ico (inst.phaseHalf q) (inst.phaseStart q),
      if arrivalRV t ω = j then (1 : ℝ) else 0) / (inst.phaseHalf q : ℝ) := by
  rw [empiricalDist_def]; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : arrivalRV t ω = j <;> simp [h]
theorem hatLambdaStar_def [Fintype I_r] [Nonempty I_r] [Fintype J] [Fintype K]
    (q : ℕ) (ω : SamplePath I_r I_c J K) :
    inst.hatLambdaStar q ω = inst.lpRSVal (inst.empiricalDist q ω) := rfl
theorem empiricalDist_nonneg (q : ℕ) (ω : SamplePath I_r I_c J K) (j : J) :
    0 ≤ inst.empiricalDist q ω j :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun (_ : J) _ ↦ zero_le_one) _)
    (Nat.cast_nonneg _)
theorem sum_empiricalDist_eq_one [Fintype J] (q : ℕ) (ω : SamplePath I_r I_c J K) :
    ∑ j : J, inst.empiricalDist q ω j = 1 := by
  let _ := Classical.decEq J
  simp_rw [inst.empiricalDist_eq_ite q ω, ← Finset.sum_div]; rw [Finset.sum_comm]
  have hinner : ∀ t ∈ Finset.Ico (inst.phaseHalf q) (inst.phaseStart q),
      (∑ j : J, if arrivalRV t ω = j then (1 : ℝ) else 0) = 1 := fun t _ ↦ by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have hsub : inst.phaseStart q - inst.phaseHalf q = inst.phaseHalf q := by
    have := inst.two_mul_phaseHalf q; omega
  rw [hsub, div_self (Nat.cast_pos.mpr (inst.one_le_phaseHalf q)).ne']
theorem hatLambdaStar_nonneg [Fintype I_r] [Nonempty I_r] [Fintype J] [Fintype K]
    [inst.IsRegular] (q : ℕ) (ω : SamplePath I_r I_c J K) : 0 ≤ inst.hatLambdaStar q ω :=
  (inst.lpRSObj_nonneg_of_isLPRSFeasible (inst.empiricalDist_nonneg q ω)
    (inst.zero_isLPRSFeasible _)).trans (inst.lpRSObj_le_lpRSVal (inst.zero_isLPRSFeasible _))
theorem hatLambdaStar_le_wMax [Fintype I_r] [Nonempty I_r] [Fintype J] [Fintype K]
    [inst.IsRegular] (q : ℕ) (ω : SamplePath I_r I_c J K) :
    inst.hatLambdaStar q ω ≤ inst.wMax :=
  inst.lpRSVal_le_of_forall fun _ hy ↦ by
    simpa [inst.sum_empiricalDist_eq_one q ω] using
      inst.lpRSObj_le_wMax_mul_sum_of_isLPRSFeasible (inst.empiricalDist_nonneg q ω) hy
theorem empiricalDist_eq_of_eqOn (q : ℕ) {ω₁ ω₂ : SamplePath I_r I_c J K}
    (h : ∀ t ∈ Finset.Ico (inst.phaseHalf q) (inst.phaseStart q),
      arrivalRV t ω₁ = arrivalRV t ω₂) :
    inst.empiricalDist q ω₁ = inst.empiricalDist q ω₂ := by
  ext j; simp only [empiricalDist_def]
  congr 1; exact Finset.sum_congr rfl fun t ht ↦ by rw [h t ht]
theorem hatLambdaStar_eq_of_eqOn [Fintype I_r] [Nonempty I_r] [Fintype J] [Fintype K]
    (q : ℕ) {ω₁ ω₂ : SamplePath I_r I_c J K}
    (h : ∀ t ∈ Finset.Ico (inst.phaseHalf q) (inst.phaseStart q),
      arrivalRV t ω₁ = arrivalRV t ω₂) :
    inst.hatLambdaStar q ω₁ = inst.hatLambdaStar q ω₂ := by
  simp only [hatLambdaStar_def, inst.empiricalDist_eq_of_eqOn q h]

end OracleAndEmpirical

/-! ### Virtual MWU Subroutine -/

section VirtualMWU

variable {I_r I_c J K : Type*}

/-- One-step virtual MWU loss vector on `I_r ⊕ I_c`. -/
noncomputable def virtualLossStep [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) (target : ℝ) (j : J) (k : K) : I_r ⊕ I_c → ℝ
  | .inl i => inst.expectedReward i j k - target
  | .inr i => -inst.expectedVolume i j k + min (inst.capacity i) inst.vMax

theorem virtualLossStep_inl [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) (target : ℝ) (j : J) (k : K) (i : I_r) :
    inst.virtualLossStep target j k (.inl i) = inst.expectedReward i j k - target := rfl
theorem virtualLossStep_inr [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) (target : ℝ) (j : J) (k : K) (i : I_c) :
    inst.virtualLossStep target j k (.inr i) =
      -inst.expectedVolume i j k + min (inst.capacity i) inst.vMax := rfl
theorem virtualLossStep_mem_Icc_of_mem_Icc [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) [hreg : inst.IsRegular] {target : ℝ}
    (htarget : target ∈ Set.Icc 0 inst.wMax) (j : J) (k : K) (e : I_r ⊕ I_c) :
    inst.virtualLossStep target j k e ∈ Set.Icc (-inst.gamma) inst.gamma := by
  rcases e with i | i
  · rw [virtualLossStep_inl]; have hw := inst.expectedReward_mem_Icc i j k
    exact ⟨by linarith [hw.1, htarget.2, inst.wMax_le_gamma],
      by linarith [hw.2, htarget.1, inst.wMax_le_gamma]⟩
  · rw [virtualLossStep_inr]
    have hv0 := inst.expectedVolume_nonneg i j k; have hvγ := inst.expectedVolume_le_gamma i j k
    have hm0 : 0 ≤ min (inst.capacity i) inst.vMax :=
      le_min (hreg.capacity_pos i).le inst.vMax_nonneg
    have hmγ : min (inst.capacity i) inst.vMax ≤ inst.gamma :=
      (min_le_right _ _).trans inst.vMax_le_gamma
    exact ⟨by linarith, by linarith⟩

section VirtualRecursion

variable [Fintype I_r] [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
  (inst : AllocationInstance I_r I_c J K)

private noncomputable def virtualStepWeight (ℓ : ℕ → I_r ⊕ I_c → ℝ) (s : ℕ) :
    PMF (I_r ⊕ I_c) :=
  if inst.gamma = 0 then uniformPMF (I_r ⊕ I_c)
  else scheduledHedgeForecaster (uniformPMF (I_r ⊕ I_c)) ℓ
    (anytimeHedgeRate (Fintype.card (I_r ⊕ I_c)) inst.gamma) s

private noncomputable def virtualLossPrefix (κ : PMF (I_r ⊕ I_c) → J → K) (target : ℝ)
    (arr : ℕ → J) : ℕ → ℕ → I_r ⊕ I_c → ℝ
  | 0 => fun _ _ ↦ 0
  | s + 1 => fun r e ↦ if r = s then inst.virtualLossStep target (arr s)
      (κ (virtualStepWeight inst (virtualLossPrefix κ target arr s) s) (arr s)) e
    else virtualLossPrefix κ target arr s r e

private theorem virtualLossPrefix_eq_of_lt (κ : PMF (I_r ⊕ I_c) → J → K) (target : ℝ)
    (arr : ℕ → J) {r n : ℕ} (hr : r < n) :
    virtualLossPrefix inst κ target arr n r = virtualLossPrefix inst κ target arr (r + 1) r := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · ext e; conv_lhs => dsimp only [virtualLossPrefix]
      split_ifs with h
      · omega
      · exact congrFun (ih hlt) e
    · rfl

private theorem virtualStepWeight_congr_range {ℓ₁ ℓ₂ : ℕ → I_r ⊕ I_c → ℝ} {s : ℕ}
    (h : ∀ r < s, ℓ₁ r = ℓ₂ r) :
    virtualStepWeight inst ℓ₁ s = virtualStepWeight inst ℓ₂ s := by
  simp only [virtualStepWeight]; split_ifs
  · rfl
  · ext e; simp only [scheduledHedgeForecaster_apply, hedgeWeight_def, cumExpertLoss_def]
    have hsum : ∀ e' : I_r ⊕ I_c, (∑ r ∈ Finset.range s, ℓ₁ r e') =
        ∑ r ∈ Finset.range s, ℓ₂ r e' := fun e' ↦
      Finset.sum_congr rfl fun r hr ↦ congrFun (h r (Finset.mem_range.mp hr)) e'
    simp_rw [hsum]

/-- Virtual MWU loss sequence for target `target` and arrival path `arr`. -/
@[no_expose] noncomputable def virtualLossOf (κ : PMF (I_r ⊕ I_c) → J → K) (target : ℝ)
    (arr : ℕ → J) (s : ℕ) : I_r ⊕ I_c → ℝ := virtualLossPrefix inst κ target arr (s + 1) s
/-- Virtual MWU weight vector at step `s` for target `target` and arrival path `arr`. -/
@[no_expose] noncomputable def virtualWeightOf (κ : PMF (I_r ⊕ I_c) → J → K) (target : ℝ)
    (arr : ℕ → J) (s : ℕ) : PMF (I_r ⊕ I_c) :=
  virtualStepWeight inst (inst.virtualLossOf κ target arr) s
/-- Virtual MWU action at step `s` for target `target` and arrival path `arr`. -/
noncomputable def virtualActionOf (κ : PMF (I_r ⊕ I_c) → J → K) (target : ℝ) (arr : ℕ → J)
    (s : ℕ) : K := κ (inst.virtualWeightOf κ target arr s) (arr s)

private theorem virtualWeightOf_eq_prefix (κ : PMF (I_r ⊕ I_c) → J → K) (target : ℝ)
    (arr : ℕ → J) (s : ℕ) :
    inst.virtualWeightOf κ target arr s =
      virtualStepWeight inst (virtualLossPrefix inst κ target arr s) s :=
  virtualStepWeight_congr_range inst fun _ hr ↦
    (virtualLossPrefix_eq_of_lt inst κ target arr hr).symm

theorem virtualLossOf_eq (κ : PMF (I_r ⊕ I_c) → J → K) (target : ℝ) (arr : ℕ → J) (s : ℕ) :
    inst.virtualLossOf κ target arr s =
      inst.virtualLossStep target (arr s) (inst.virtualActionOf κ target arr s) := by
  ext e; simp only [virtualLossOf, virtualLossPrefix, ↓reduceIte, virtualActionOf,
    ← inst.virtualWeightOf_eq_prefix κ target arr s]
theorem virtualWeightOf_zero (κ : PMF (I_r ⊕ I_c) → J → K) (target : ℝ) (arr : ℕ → J) :
    inst.virtualWeightOf κ target arr 0 = uniformPMF (I_r ⊕ I_c) := by
  simp only [virtualWeightOf, virtualStepWeight, scheduledHedgeForecaster_zero_round, ite_self]
theorem virtualWeightOf_eq_scheduledHedgeForecaster (κ : PMF (I_r ⊕ I_c) → J → K) (target : ℝ)
    (arr : ℕ → J) (hγ : inst.gamma ≠ 0) (s : ℕ) :
    inst.virtualWeightOf κ target arr s =
      scheduledHedgeForecaster (uniformPMF (I_r ⊕ I_c)) (inst.virtualLossOf κ target arr)
        (anytimeHedgeRate (Fintype.card (I_r ⊕ I_c)) inst.gamma) s := by
  simp [virtualWeightOf, virtualStepWeight, hγ]

private theorem virtualLossPrefix_eq_of_eqOn (κ : PMF (I_r ⊕ I_c) → J → K) (target : ℝ)
    {arr₁ arr₂ : ℕ → J} (n : ℕ) (h : ∀ r < n, arr₁ r = arr₂ r) :
    ∀ r < n, virtualLossPrefix inst κ target arr₁ n r =
      virtualLossPrefix inst κ target arr₂ n r := by
  induction n with
  | zero => intro r hr; omega
  | succ m ih =>
    have hm : ∀ r < m, arr₁ r = arr₂ r := fun r hr ↦ h r (Nat.lt_succ_of_lt hr)
    intro r hr; rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · ext e; dsimp only [virtualLossPrefix]; split_ifs with heq
      · omega
      · exact congrFun (ih hm r hlt) e
    · ext e; simp only [virtualLossPrefix, ↓reduceIte]
      rw [virtualStepWeight_congr_range inst (ih hm), h r (Nat.lt_succ_self r)]

theorem virtualWeightOf_eq_of_eqOn (κ : PMF (I_r ⊕ I_c) → J → K) (target : ℝ)
    {arr₁ arr₂ : ℕ → J} (s : ℕ) (h : ∀ r < s, arr₁ r = arr₂ r) :
    inst.virtualWeightOf κ target arr₁ s = inst.virtualWeightOf κ target arr₂ s := by
  rw [inst.virtualWeightOf_eq_prefix, inst.virtualWeightOf_eq_prefix]
  exact virtualStepWeight_congr_range inst (virtualLossPrefix_eq_of_eqOn inst κ target s h)

/-- Phase-$q$ virtual MWU loss sequence evaluated along sample path `ω`. -/
noncomputable def virtualLoss [Nonempty I_r] (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    (ω : SamplePath I_r I_c J K) (s : ℕ) : I_r ⊕ I_c → ℝ :=
  inst.virtualLossOf κ (inst.hatLambdaStar q ω - inst.epsC δ q) (fun r ↦ arrivalRV r ω) s
/-- Phase-$q$ virtual MWU weight vector $\theta^{(q)}(s)$ at virtual step `s`. -/
noncomputable def virtualWeight [Nonempty I_r] (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    (ω : SamplePath I_r I_c J K) (s : ℕ) : PMF (I_r ⊕ I_c) :=
  inst.virtualWeightOf κ (inst.hatLambdaStar q ω - inst.epsC δ q) (fun r ↦ arrivalRV r ω) s
/-- Phase-$q$ virtual MWU action $k^{(q)}(s) = \kappa(\theta^{(q)}(s), j(s))$. -/
noncomputable def virtualAction [Nonempty I_r] (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    (ω : SamplePath I_r I_c J K) (s : ℕ) : K :=
  inst.virtualActionOf κ (inst.hatLambdaStar q ω - inst.epsC δ q) (fun r ↦ arrivalRV r ω) s

theorem virtualLoss_def [Nonempty I_r] (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    (ω : SamplePath I_r I_c J K) (s : ℕ) : inst.virtualLoss κ δ q ω s =
      inst.virtualLossOf κ (inst.hatLambdaStar q ω - inst.epsC δ q)
        (fun r ↦ arrivalRV r ω) s := rfl
theorem virtualWeight_def [Nonempty I_r] (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    (ω : SamplePath I_r I_c J K) (s : ℕ) : inst.virtualWeight κ δ q ω s =
      inst.virtualWeightOf κ (inst.hatLambdaStar q ω - inst.epsC δ q)
        (fun r ↦ arrivalRV r ω) s := rfl
theorem virtualAction_def [Nonempty I_r] (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    (ω : SamplePath I_r I_c J K) (s : ℕ) :
    inst.virtualAction κ δ q ω s = κ (inst.virtualWeight κ δ q ω s) (arrivalRV s ω) := rfl
theorem virtualWeight_zero [Nonempty I_r] (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    (ω : SamplePath I_r I_c J K) : inst.virtualWeight κ δ q ω 0 = uniformPMF (I_r ⊕ I_c) :=
  inst.virtualWeightOf_zero _ _ _
theorem virtualWeight_eq_uniform_of_gamma_eq_zero [Nonempty I_r]
    (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ) (ω : SamplePath I_r I_c J K)
    (hγ : inst.gamma = 0) (s : ℕ) :
    inst.virtualWeight κ δ q ω s = uniformPMF (I_r ⊕ I_c) := by
  simp [virtualWeight_def, virtualWeightOf, virtualStepWeight, hγ]
theorem virtualWeight_eq_scheduledHedgeForecaster [Nonempty I_r]
    (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ) (ω : SamplePath I_r I_c J K)
    (hγ : 0 < inst.gamma) (s : ℕ) :
    inst.virtualWeight κ δ q ω s =
      scheduledHedgeForecaster (uniformPMF (I_r ⊕ I_c)) (inst.virtualLoss κ δ q ω)
        (anytimeHedgeRate (Fintype.card (I_r ⊕ I_c)) inst.gamma) s :=
  inst.virtualWeightOf_eq_scheduledHedgeForecaster _ _ _ hγ.ne' s
theorem virtualLoss_inl [Nonempty I_r] (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    (ω : SamplePath I_r I_c J K) (s : ℕ) (i : I_r) :
    inst.virtualLoss κ δ q ω s (.inl i) =
      inst.expectedReward i (arrivalRV s ω) (inst.virtualAction κ δ q ω s) -
        (inst.hatLambdaStar q ω - inst.epsC δ q) := by
  rw [virtualLoss_def, inst.virtualLossOf_eq, virtualLossStep_inl, virtualAction_def,
    virtualWeight_def, virtualActionOf]
theorem virtualLoss_inr [Nonempty I_r] (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    (ω : SamplePath I_r I_c J K) (s : ℕ) (i : I_c) :
    inst.virtualLoss κ δ q ω s (.inr i) =
      -inst.expectedVolume i (arrivalRV s ω) (inst.virtualAction κ δ q ω s) +
        min (inst.capacity i) inst.vMax := by
  rw [virtualLoss_def, inst.virtualLossOf_eq, virtualLossStep_inr, virtualAction_def,
    virtualWeight_def, virtualActionOf]
theorem virtualLoss_mem_Icc_of_le [Nonempty I_r] [inst.IsRegular]
    (κ : PMF (I_r ⊕ I_c) → J → K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : ℕ)
    (ω : SamplePath I_r I_c J K) (h : inst.epsC δ q ≤ inst.hatLambdaStar q ω) (s : ℕ)
    (e : I_r ⊕ I_c) : inst.virtualLoss κ δ q ω s e ∈ Set.Icc (-inst.gamma) inst.gamma := by
  rw [virtualLoss_def, inst.virtualLossOf_eq]
  refine inst.virtualLossStep_mem_Icc_of_mem_Icc ⟨sub_nonneg.mpr h, ?_⟩ _ _ e
  linarith [inst.hatLambdaStar_le_wMax q ω, inst.epsC_nonneg hδ0 hδ1 q]
theorem virtualLoss_mem_Icc [Nonempty I_r] [hreg : inst.IsRegular]
    (κ : PMF (I_r ⊕ I_c) → J → K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : ℕ)
    (ω : SamplePath I_r I_c J K) (s : ℕ) (e : I_r ⊕ I_c) :
    inst.virtualLoss κ δ q ω s e ∈ Set.Icc (-inst.gamma) (inst.gamma + inst.epsC δ q) := by
  have hε0 := inst.epsC_nonneg hδ0 hδ1 q
  rcases e with i | i
  · rw [inst.virtualLoss_inl]
    have hw := inst.expectedReward_mem_Icc i (arrivalRV s ω) (inst.virtualAction κ δ q ω s)
    have h0 := inst.hatLambdaStar_nonneg q ω; have h1 := inst.hatLambdaStar_le_wMax q ω
    have hg := inst.wMax_le_gamma; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  · rw [inst.virtualLoss_inr]
    have hmem := inst.virtualLossStep_mem_Icc_of_mem_Icc ⟨le_rfl, hreg.wMax_nonneg⟩
      (arrivalRV s ω) (inst.virtualAction κ δ q ω s) (.inr i)
    rw [virtualLossStep_inr] at hmem; exact ⟨hmem.1, by linarith [hmem.2]⟩
theorem virtualWeight_eq_of_eqOn [Nonempty I_r] (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    {ω₁ ω₂ : SamplePath I_r I_c J K} (s : ℕ)
    (h1 : ∀ r < s, arrivalRV r ω₁ = arrivalRV r ω₂)
    (h2 : ∀ t ∈ Finset.Ico (inst.phaseHalf q) (inst.phaseStart q),
      arrivalRV t ω₁ = arrivalRV t ω₂) :
    inst.virtualWeight κ δ q ω₁ s = inst.virtualWeight κ δ q ω₂ s := by
  simp only [virtualWeight_def, inst.hatLambdaStar_eq_of_eqOn q h2]
  exact inst.virtualWeightOf_eq_of_eqOn κ _ s h1

end VirtualRecursion

end VirtualMWU

end AllocationInstance

/-! ### Online iMWU Policy, Non-Anticipativity, and Feasibility -/

section OnlinePolicy

variable {I_r I_c J K : Type*}

/-- Resource `i` already occupied prior to step `t` by allocations made at steps `τ < t`. -/
def preOccupiedResources (π : Policy I_r I_c J K) (t : ℕ) (i : I_c)
    (ω : SamplePath I_r I_c J K) : ℝ :=
  ∑ τ ∈ Finset.range t,
    if t - τ + 1 ≤ policyDuration π τ i ω then policyUsage π τ i ω else 0

theorem preOccupiedResources_def (π : Policy I_r I_c J K) (t : ℕ) (i : I_c)
    (ω : SamplePath I_r I_c J K) :
    preOccupiedResources π t i ω = ∑ τ ∈ Finset.range t,
      if t - τ + 1 ≤ policyDuration π τ i ω then policyUsage π τ i ω else 0 := rfl
@[simp, grind =] theorem preOccupiedResources_zero (π : Policy I_r I_c J K) (i : I_c)
    (ω : SamplePath I_r I_c J K) : preOccupiedResources π 0 i ω = 0 := by
  simp [preOccupiedResources_def]
theorem occupiedResources_eq_preOccupiedResources_add (π : Policy I_r I_c J K) (t : ℕ) (i : I_c)
    (ω : SamplePath I_r I_c J K) :
    occupiedResources π t i ω = preOccupiedResources π t i ω +
      if 1 ≤ policyDuration π t i ω then policyUsage π t i ω else 0 := by
  rw [occupiedResources_def, preOccupiedResources_def, Finset.sum_range_succ, Nat.sub_self,
    zero_add]
theorem preOccupiedResources_succ_le_occupiedResources {π : Policy I_r I_c J K} {t : ℕ}
    {i : I_c} {ω : SamplePath I_r I_c J K} (hnonneg : ∀ τ ≤ t, 0 ≤ policyUsage π τ i ω) :
    preOccupiedResources π (t + 1) i ω ≤ occupiedResources π t i ω := by
  rw [preOccupiedResources_def, occupiedResources_def]; refine Finset.sum_le_sum fun τ hτ ↦ ?_
  have hpos := hnonneg τ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ))
  have hlag : t - τ + 1 ≤ t + 1 - τ + 1 := by omega
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hlag.trans h1) h2
  · exact hpos
  · exact le_rfl

end OnlinePolicy

namespace AllocationInstance

section Coins

variable {I_r I_c J K : Type*} (inst : AllocationInstance I_r I_c J K)

/-- Uniform virtual-step index in `Fin (inst.phaseHalf q)` derived from `weightCoinRV t ω`. -/
noncomputable def sampledVirtualIdx (q t : ℕ) (ω : SamplePath I_r I_c J K) :
    Fin (inst.phaseHalf q) :=
  ⟨min (Nat.floor (max (weightCoinRV t ω) 0 * (inst.phaseHalf q : ℝ))) (inst.phaseHalf q - 1),
    by have := inst.one_le_phaseHalf q; omega⟩

/-- Bernoulli acceptance thinning coin $B(t) \in \{0, 1\}$ with success threshold
$1 / (1 + \bar{\epsilon}_D^{(q)} + \eta)$. -/
@[no_expose] noncomputable def acceptCoinFlag [Fintype I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] (δ η : ℝ) (q t : ℕ) (ω : SamplePath I_r I_c J K) : Bool := by
  classical exact decide (acceptCoinRV t ω ≤ 1 / (1 + inst.barEpsD δ q + η))

theorem sampledVirtualIdx_def (q t : ℕ) (ω : SamplePath I_r I_c J K) :
    inst.sampledVirtualIdx q t ω =
      ⟨min (Nat.floor (max (weightCoinRV t ω) 0 * (inst.phaseHalf q : ℝ))) (inst.phaseHalf q - 1),
        by have := inst.one_le_phaseHalf q; omega⟩ := rfl
theorem acceptCoinFlag_eq_true_iff [Fintype I_r] [Fintype I_c] [Nonempty I_c] [Fintype J]
    [Fintype K] (δ η : ℝ) (q t : ℕ) (ω : SamplePath I_r I_c J K) :
    inst.acceptCoinFlag δ η q t ω = true ↔
      acceptCoinRV t ω ≤ 1 / (1 + inst.barEpsD δ q + η) := by
  classical simp [acceptCoinFlag]
theorem acceptCoinFlag_eq_false_iff [Fintype I_r] [Fintype I_c] [Nonempty I_c] [Fintype J]
    [Fintype K] (δ η : ℝ) (q t : ℕ) (ω : SamplePath I_r I_c J K) :
    inst.acceptCoinFlag δ η q t ω = false ↔
      1 / (1 + inst.barEpsD δ q + η) < acceptCoinRV t ω := by
  rw [Bool.eq_false_iff, ne_eq, inst.acceptCoinFlag_eq_true_iff, not_le]
theorem sampledVirtualIdx_eq_iff {q t : ℕ} {ω : SamplePath I_r I_c J K}
    (hu : 0 ≤ weightCoinRV t ω) (m : Fin (inst.phaseHalf q)) (hm : m.1 + 1 < inst.phaseHalf q) :
    inst.sampledVirtualIdx q t ω = m ↔
      (m.1 : ℝ) / (inst.phaseHalf q : ℝ) ≤ weightCoinRV t ω ∧
        weightCoinRV t ω < ((m.1 + 1 : ℕ) : ℝ) / (inst.phaseHalf q : ℝ) := by
  have hM : (0 : ℝ) < inst.phaseHalf q := Nat.cast_pos.mpr (inst.one_le_phaseHalf q)
  simp only [sampledVirtualIdx_def, Fin.ext_iff, max_eq_left hu]
  have hmin : min (Nat.floor (weightCoinRV t ω * (inst.phaseHalf q : ℝ)))
      (inst.phaseHalf q - 1) = m.1 ↔
      Nat.floor (weightCoinRV t ω * (inst.phaseHalf q : ℝ)) = m.1 := by omega
  rw [hmin, Nat.floor_eq_iff (mul_nonneg hu hM.le), div_le_iff₀ hM, lt_div_iff₀ hM]
  push_cast; rfl
theorem sampledVirtualIdx_eq_last_iff {q t : ℕ} {ω : SamplePath I_r I_c J K}
    (hu : 0 ≤ weightCoinRV t ω) :
    (inst.sampledVirtualIdx q t ω).1 = inst.phaseHalf q - 1 ↔
      ((inst.phaseHalf q - 1 : ℕ) : ℝ) / (inst.phaseHalf q : ℝ) ≤ weightCoinRV t ω := by
  have hM : (0 : ℝ) < inst.phaseHalf q := Nat.cast_pos.mpr (inst.one_le_phaseHalf q)
  simp only [sampledVirtualIdx_def, max_eq_left hu]
  rw [min_eq_right_iff, Nat.le_floor_iff (mul_nonneg hu hM.le), div_le_iff₀ hM]

end Coins

end AllocationInstance

section AlgorithmPolicies

variable {I_r I_c J K : Type*} [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
  [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K)

/-- Unthinned phase-$q$ action $\tilde{k}(t) = \kappa(\theta(t), j(t))$. -/
noncomputable def tildeAction (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) : Policy I_r I_c J K :=
  fun t ω ↦ match inst.phaseIndex t with
    | none => inst.nullAction
    | some q => κ (inst.virtualWeight κ δ q ω (inst.sampledVirtualIdx q t ω).1) (arrivalRV t ω)

/-- Acceptance-thinned action $\hat{k}(t)$, taking `warmup` for $t < \tau_{\mathrm{base}}$ and
thinning `tildeAction` via `acceptCoinFlag` in phase $q \ge 0$. -/
noncomputable def hatAction (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) :
    Policy I_r I_c J K :=
  fun t ω ↦ match inst.phaseIndex t with
    | none => warmup
    | some q =>
      if inst.acceptCoinFlag δ η q t ω then tildeAction inst κ δ t ω else inst.nullAction

private noncomputable def iMWUStep (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ)
    (t : ℕ) (rec : ∀ y < t, SamplePath I_r I_c J K → K) (ω : SamplePath I_r I_c J K) : K := by
  classical
  exact if ∀ i : I_c,
      (∑ τ : Fin t,
        let out := outcomeRV τ.1 (arrivalRV τ.1 ω) (rec τ.1 τ.isLt ω) ω
        if t - τ.1 + 1 ≤ out.2.2 i then out.2.1 i else 0) ≤
        inst.capacity i - inst.aMax then
    hatAction inst κ warmup δ η t ω
  else inst.nullAction

private noncomputable def iMWUPolicyAux (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K)
    (δ η : ℝ) : Policy I_r I_c J K :=
  Nat.lt_wfRel.wf.fix (iMWUStep inst κ warmup δ η)

/-- Iterated Multiplicative Weight Update (`iMWU`) online policy parameterized by optimization
oracle `κ`, warm-up action `warmup`, confidence `δ`, and discount `η`. -/
@[no_expose] noncomputable def iMWUPolicy (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K)
    (δ η : ℝ) : Policy I_r I_c J K :=
  iMWUPolicyAux inst κ warmup δ η

/-- Indicator of the pre-decision resource availability gate at step `t`. -/
@[no_expose] noncomputable def iMWUGateInd (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ)
    (t : ℕ) (ω : SamplePath I_r I_c J K) : ℝ := by
  classical
  exact if ∀ i : I_c, preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i ω ≤
      inst.capacity i - inst.aMax then 1 else 0

theorem tildeAction_def (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (t : ℕ)
    (ω : SamplePath I_r I_c J K) : tildeAction inst κ δ t ω = match inst.phaseIndex t with
      | none => inst.nullAction
      | some q => κ (inst.virtualWeight κ δ q ω (inst.sampledVirtualIdx q t ω).1)
          (arrivalRV t ω) := rfl
theorem hatAction_def (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) (t : ℕ)
    (ω : SamplePath I_r I_c J K) : hatAction inst κ warmup δ η t ω = match inst.phaseIndex t with
      | none => warmup
      | some q => if inst.acceptCoinFlag δ η q t ω then tildeAction inst κ δ t ω
          else inst.nullAction := rfl
theorem tildeAction_phase (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) {q t : ℕ}
    (ht1 : inst.phaseStart q ≤ t) (ht2 : t < inst.phaseEnd q) (ω : SamplePath I_r I_c J K) :
    tildeAction inst κ δ t ω =
      κ (inst.virtualWeight κ δ q ω (inst.sampledVirtualIdx q t ω).1) (arrivalRV t ω) := by
  rw [tildeAction_def, (inst.phaseIndex_eq_some_iff t q).mpr ⟨ht1, ht2⟩]
theorem hatAction_lt_tauBase (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) {t : ℕ}
    (ht : t < inst.tauBase) (ω : SamplePath I_r I_c J K) :
    hatAction inst κ warmup δ η t ω = warmup := by
  rw [hatAction_def, (inst.phaseIndex_eq_none_iff t).mpr ht]
theorem hatAction_phase (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) {q t : ℕ}
    (ht1 : inst.phaseStart q ≤ t) (ht2 : t < inst.phaseEnd q) (ω : SamplePath I_r I_c J K) :
    hatAction inst κ warmup δ η t ω =
      if inst.acceptCoinFlag δ η q t ω then tildeAction inst κ δ t ω else inst.nullAction := by
  rw [hatAction_def, (inst.phaseIndex_eq_some_iff t q).mpr ⟨ht1, ht2⟩]
theorem iMWUGateInd_eq_one_iff (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ)
    (t : ℕ) (ω : SamplePath I_r I_c J K) : iMWUGateInd inst κ warmup δ η t ω = 1 ↔
      ∀ i : I_c, preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i ω ≤
        inst.capacity i - inst.aMax := by classical simp [iMWUGateInd]
theorem iMWUGateInd_eq_zero_iff (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ)
    (t : ℕ) (ω : SamplePath I_r I_c J K) : iMWUGateInd inst κ warmup δ η t ω = 0 ↔
      ¬ ∀ i : I_c, preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i ω ≤
        inst.capacity i - inst.aMax := by classical simp [iMWUGateInd]

private lemma preOccupiedResources_iMWU_eq_finSum (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K)
    (δ η : ℝ) (t : ℕ) (ω : SamplePath I_r I_c J K) (i : I_c) :
    (∑ τ : Fin t,
      let out := outcomeRV τ.1 (arrivalRV τ.1 ω) (iMWUPolicyAux inst κ warmup δ η τ.1 ω) ω
      if t - τ.1 + 1 ≤ out.2.2 i then out.2.1 i else 0) =
      preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i ω := by
  rw [preOccupiedResources_def, Fin.sum_univ_eq_sum_range (fun τ ↦
    if t - τ + 1 ≤ (outcomeRV τ (arrivalRV τ ω)
        (iMWUPolicyAux inst κ warmup δ η τ ω) ω).2.2 i then
      (outcomeRV τ (arrivalRV τ ω) (iMWUPolicyAux inst κ warmup δ η τ ω) ω).2.1 i else 0)]
  rfl

theorem iMWUPolicy_eq_hatAction (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ)
    {t : ℕ} {ω : SamplePath I_r I_c J K}
    (hgate : ∀ i : I_c, preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i ω ≤
      inst.capacity i - inst.aMax) :
    iMWUPolicy inst κ warmup δ η t ω = hatAction inst κ warmup δ η t ω := by
  rw [iMWUPolicy, iMWUPolicyAux, WellFounded.fix_eq]; dsimp only [iMWUStep]
  have hrec : ∀ τ : Fin t, Nat.lt_wfRel.wf.fix (iMWUStep inst κ warmup δ η) τ.1 ω =
      iMWUPolicyAux inst κ warmup δ η τ.1 ω := fun _ ↦ rfl
  simp_rw [hrec, preOccupiedResources_iMWU_eq_finSum]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hgate h

theorem iMWUPolicy_eq_nullAction (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ)
    {t : ℕ} {ω : SamplePath I_r I_c J K}
    (hgate : ¬ ∀ i : I_c, preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i ω ≤
      inst.capacity i - inst.aMax) :
    iMWUPolicy inst κ warmup δ η t ω = inst.nullAction := by
  rw [iMWUPolicy, iMWUPolicyAux, WellFounded.fix_eq]; dsimp only [iMWUStep]
  have hrec : ∀ τ : Fin t, Nat.lt_wfRel.wf.fix (iMWUStep inst κ warmup δ η) τ.1 ω =
      iMWUPolicyAux inst κ warmup δ η τ.1 ω := fun _ ↦ rfl
  simp_rw [hrec, preOccupiedResources_iMWU_eq_finSum]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hgate

theorem iMWUPolicy_lt_tauBase (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) {t : ℕ}
    (ht : t < inst.tauBase) {ω : SamplePath I_r I_c J K}
    (hgate : ∀ i : I_c, preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i ω ≤
      inst.capacity i - inst.aMax) : iMWUPolicy inst κ warmup δ η t ω = warmup := by
  rw [iMWUPolicy_eq_hatAction inst κ warmup δ η hgate, hatAction_lt_tauBase inst κ warmup δ η ht]

theorem iMWUPolicy_phase (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) {q t : ℕ}
    (ht1 : inst.phaseStart q ≤ t) (ht2 : t < inst.phaseEnd q) {ω : SamplePath I_r I_c J K}
    (hgate : ∀ i : I_c, preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i ω ≤
      inst.capacity i - inst.aMax) : iMWUPolicy inst κ warmup δ η t ω =
      if inst.acceptCoinFlag δ η q t ω then tildeAction inst κ δ t ω else inst.nullAction := by
  rw [iMWUPolicy_eq_hatAction inst κ warmup δ η hgate, hatAction_phase inst κ warmup δ η ht1 ht2]

end AlgorithmPolicies

/-! ### Non-Anticipativity and Deterministic Resource Feasibility -/

section MeasurabilityBase

variable {I_r I_c J K : Type*} [MeasurableSpace J]

private theorem measurable_historySigma_arrivalRV {s t : ℕ} (hst : s < t) :
    Measurable[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t]
      (arrivalRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) s) := by
  rw [historySigma_def]; exact measurable_fst.comp (TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun r (ω : SamplePath I_r I_c J K) ↦ ω r) (Set.mem_Iio.mpr hst))

private theorem measurable_historySigma_outcomeRV {s t : ℕ} (hst : s < t) (j : J) (k : K) :
    Measurable[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t]
      (outcomeRV (I_r := I_r) (I_c := I_c) s j k) := by
  rw [historySigma_def]
  exact ((measurable_pi_apply (j, k)).comp (measurable_fst.comp measurable_snd)).comp
    (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun r (ω : SamplePath I_r I_c J K) ↦ ω r) (Set.mem_Iio.mpr hst))

private theorem measurable_historySigma_randRV {s t : ℕ} (hst : s < t) :
    Measurable[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t]
      (randRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) s) := by
  rw [historySigma_def]
  exact (measurable_snd.comp measurable_snd).comp (TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun r (ω : SamplePath I_r I_c J K) ↦ ω r) (Set.mem_Iio.mpr hst))

private theorem decisionSigma_le_historySigma {τ t : ℕ} (hτ : τ < t) :
    decisionSigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) τ ≤ historySigma t :=
  sup_le (sup_le (historySigma_mono hτ.le) (measurable_historySigma_arrivalRV hτ).comap_le)
    (measurable_historySigma_randRV hτ).comap_le

private theorem measurable_decisionSigma_arrivalRV (t : ℕ) :
    Measurable[decisionSigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t]
      (arrivalRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t) :=
  Measurable.of_comap_le (le_sup_right.trans le_sup_left)

private theorem measurable_decisionSigma_randRV (t : ℕ) :
    Measurable[decisionSigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t]
      (randRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t) :=
  Measurable.of_comap_le le_sup_right

private def arrivalPrefixPad (inst : AllocationInstance I_r I_c J K) (N : ℕ)
    (arr : Fin N → J) : SamplePath I_r I_c J K := fun t ↦
  if ht : t < N then (arr ⟨t, ht⟩, fun _ ↦ (0, 0, 0), 0, 0)
  else (inst.nullCustomer, fun _ ↦ (0, 0, 0), 0, 0)

omit [MeasurableSpace J] in
private lemma arrivalRV_arrivalPrefixPad (inst : AllocationInstance I_r I_c J K)
    {N t : ℕ} (ht : t < N) (ω : SamplePath I_r I_c J K) :
    arrivalRV t ω =
      arrivalRV t (arrivalPrefixPad inst N fun τ : Fin N ↦ arrivalRV τ.1 ω) := by
  simp [arrivalRV_def, arrivalPrefixPad, ht]

private theorem measurable_historySigma_of_arrivalPrefix [Finite J] [DiscreteMeasurableSpace J]
    {α : Type*} [MeasurableSpace α] (N : ℕ) (F : (Fin N → J) → α) :
    Measurable[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) N]
      (fun ω : SamplePath I_r I_c J K ↦ F (fun τ : Fin N ↦ arrivalRV τ.1 ω)) := by
  intro S _
  have heq : (fun ω : SamplePath I_r I_c J K ↦ F (fun τ : Fin N ↦ arrivalRV τ.1 ω)) ⁻¹' S =
      ⋃ a ∈ F ⁻¹' S, ⋂ τ : Fin N,
        arrivalRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) τ.1 ⁻¹' {a τ} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨_, h, fun _ ↦ rfl⟩, fun ⟨a, ha, heq⟩ ↦ by rw [funext heq]; exact ha⟩
  rw [heq]
  refine MeasurableSet.biUnion (Set.toFinite _).countable fun a _ ↦ MeasurableSet.iInter fun τ ↦ ?_
  exact (measurable_historySigma_arrivalRV τ.isLt) MeasurableSet.of_discrete

private theorem measurable_historySigma_policyOutcome [Finite J] [DiscreteMeasurableSpace J]
    [Finite K] [MeasurableSpace K] [DiscreteMeasurableSpace K] {π : Policy I_r I_c J K} {τ t : ℕ}
    (hπ : Measurable[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t] (π τ))
    (hτ : τ < t) :
    Measurable[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t]
      (policyOutcome π τ) := by
  intro s hs
  have heq : policyOutcome π τ ⁻¹' s =
      ⋃ j : J, ⋃ k : K, (arrivalRV τ ⁻¹' {j}) ∩ (π τ ⁻¹' {k}) ∩ (outcomeRV τ j k ⁻¹' s) := by
    ext ω; simp [policyOutcome_def]
  rw [heq]
  exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun k ↦
    (((measurable_historySigma_arrivalRV hτ) MeasurableSet.of_discrete).inter
      (hπ MeasurableSet.of_discrete)).inter ((measurable_historySigma_outcomeRV hτ j k) hs)

private theorem ae_nullAction_zero_at [Fintype J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) [hreg : inst.IsRegular] (t : ℕ) :
    ∀ᵐ ω ∂inst.pathMeasure,
      (∀ i : I_r, (outcomeRV t (arrivalRV t ω) inst.nullAction ω).1 i = 0) ∧
      (∀ i : I_c, (outcomeRV t (arrivalRV t ω) inst.nullAction ω).2.1 i = 0) ∧
      (∀ i : I_c, (outcomeRV t (arrivalRV t ω) inst.nullAction ω).2.2 i = 0) := by
  have hall : ∀ᵐ ω ∂inst.pathMeasure, ∀ j : J,
      (∀ i : I_r, (outcomeRV t j inst.nullAction ω).1 i = 0) ∧
      (∀ i : I_c, (outcomeRV t j inst.nullAction ω).2.1 i = 0) ∧
      (∀ i : I_c, (outcomeRV t j inst.nullAction ω).2.2 i = 0) := by
    rw [ae_all_iff]; intro j; have hae := hreg.nullAction_zero j
    rw [← inst.map_outcomeRV t j inst.nullAction] at hae
    exact ae_of_ae_map (measurable_outcomeRV t j inst.nullAction).aemeasurable hae
  exact hall.mono fun ω hω ↦ hω (arrivalRV t ω)

theorem AllocationInstance.measurable_sampledVirtualIdx
    (inst : AllocationInstance I_r I_c J K) (q t : ℕ) :
    Measurable[decisionSigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t]
      (inst.sampledVirtualIdx q t) := by
  have hval : Measurable[decisionSigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t]
      (fun ω ↦ (inst.sampledVirtualIdx q t ω).1) :=
    (Nat.measurable_floor.comp (((measurable_fst.comp (measurable_decisionSigma_randRV t)).max
      (measurable_const (a := (0 : ℝ)))).mul
      (measurable_const (a := (inst.phaseHalf q : ℝ))))).min
      (measurable_const (a := inst.phaseHalf q - 1))
  intro S _
  have heq : inst.sampledVirtualIdx q t ⁻¹' S =
      (fun ω ↦ (inst.sampledVirtualIdx q t ω).1) ⁻¹' (Fin.val '' S) := by
    ext ω; exact Fin.val_injective.mem_set_image.symm
  rw [heq]; exact hval MeasurableSet.of_discrete

theorem AllocationInstance.measurable_acceptCoinFlag [Fintype I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K) (δ η : ℝ) (q t : ℕ) :
    Measurable[decisionSigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t]
      (inst.acceptCoinFlag δ η q t) := by
  classical
  have hset : MeasurableSet[decisionSigma t]
      {ω : SamplePath I_r I_c J K | acceptCoinRV t ω ≤ 1 / (1 + inst.barEpsD δ q + η)} :=
    (measurable_snd.comp (measurable_decisionSigma_randRV t)) measurableSet_Iic
  have heq : inst.acceptCoinFlag δ η q t = fun ω ↦
      if acceptCoinRV t ω ≤ 1 / (1 + inst.barEpsD δ q + η) then true else false := by
    ext ω; split_ifs with h
    · exact (inst.acceptCoinFlag_eq_true_iff δ η q t ω).mpr h
    · exact (inst.acceptCoinFlag_eq_false_iff δ η q t ω).mpr (lt_of_not_ge h)
  rw [heq]; exact Measurable.ite hset measurable_const measurable_const

theorem AllocationInstance.measurable_hatLambdaStar [Fintype I_r] [Nonempty I_r]
    [Fintype J] [Fintype K] [DiscreteMeasurableSpace J]
    (inst : AllocationInstance I_r I_c J K) (q : ℕ) :
    Measurable[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)]
      (inst.hatLambdaStar q) := by
  have heq : inst.hatLambdaStar q = fun ω ↦
      inst.hatLambdaStar q (arrivalPrefixPad inst (inst.phaseStart q)
        (fun τ : Fin (inst.phaseStart q) ↦ arrivalRV τ.1 ω)) := by
    ext ω; exact inst.hatLambdaStar_eq_of_eqOn q fun t ht ↦
      arrivalRV_arrivalPrefixPad inst (Finset.mem_Ico.mp ht).2 ω
  rw [heq]; exact measurable_historySigma_of_arrivalPrefix (inst.phaseStart q)
    (fun arr ↦ inst.hatLambdaStar q (arrivalPrefixPad inst (inst.phaseStart q) arr))

end MeasurabilityBase

section MeasurabilityAndFeasibility

variable {I_r I_c J K : Type*} [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
  [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K)

section Measurability

variable [MeasurableSpace J]

theorem AllocationInstance.measurable_toReal_virtualWeight [DiscreteMeasurableSpace J]
    (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q s : ℕ) (hs : s ≤ inst.phaseHalf q)
    (e : I_r ⊕ I_c) :
    Measurable[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)]
      (fun ω ↦ (inst.virtualWeight κ δ q ω s e).toReal) := by
  have heq : (fun ω ↦ (inst.virtualWeight κ δ q ω s e).toReal) = fun ω ↦
      (inst.virtualWeight κ δ q (arrivalPrefixPad inst (inst.phaseStart q)
        (fun τ : Fin (inst.phaseStart q) ↦ arrivalRV τ.1 ω)) s e).toReal := by
    ext ω; congr 2; refine inst.virtualWeight_eq_of_eqOn κ δ q s ?_ ?_
    · intro r hr
      exact arrivalRV_arrivalPrefixPad inst
        (hr.trans_le (hs.trans (inst.phaseHalf_lt_phaseStart q).le)) ω
    · intro t ht; exact arrivalRV_arrivalPrefixPad inst (Finset.mem_Ico.mp ht).2 ω
  rw [heq]; exact measurable_historySigma_of_arrivalPrefix (inst.phaseStart q)
    (fun arr ↦ (inst.virtualWeight κ δ q (arrivalPrefixPad inst (inst.phaseStart q) arr)
      s e).toReal)

private lemma preimage_triple {Ω A B C K : Type*} {N : ℕ} (f : (Fin N → A) × B × C → K)
    (g₁ : ∀ _ : Fin N, Ω → A) (g₂ : Ω → B) (g₃ : Ω → C) (S : Set K) :
    (fun ω ↦ f (fun τ : Fin N ↦ g₁ τ ω, g₂ ω, g₃ ω)) ⁻¹' S =
      ⋃ x ∈ f ⁻¹' S, (⋂ τ : Fin N, (g₁ τ) ⁻¹' {x.1 τ}) ∩
        ((g₂ ⁻¹' {x.2.1}) ∩ (g₃ ⁻¹' {x.2.2})) := by
  ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_singleton_iff]
  refine ⟨fun h ↦ ⟨(fun τ ↦ g₁ τ ω, g₂ ω, g₃ ω), h, fun _ ↦ rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨⟨a, b, c⟩, hx, h1, h2, h3⟩
  have h1' : (fun τ : Fin N ↦ g₁ τ ω) = a := funext h1
  rw [h1', h2, h3]; exact hx

theorem measurable_tildeAction [DiscreteMeasurableSpace J] [MeasurableSpace K]
    (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (t : ℕ) :
    Measurable[decisionSigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t]
      (tildeAction inst κ δ t) := by
  cases hidx : inst.phaseIndex t with
  | none =>
    have heq : tildeAction inst κ δ t = fun _ ↦ inst.nullAction := by
      ext ω; simp [tildeAction_def, hidx]
    rw [heq]; exact measurable_const
  | some q =>
    have hq := (inst.phaseIndex_eq_some_iff t q).mp hidx
    let f : (Fin (inst.phaseStart q) → J) × Fin (inst.phaseHalf q) × J → K :=
      fun ⟨arr, s, j⟩ ↦ κ (inst.virtualWeight κ δ q
        (arrivalPrefixPad inst (inst.phaseStart q) arr) s.1) j
    have heq : tildeAction inst κ δ t = fun ω ↦
        f (fun τ : Fin (inst.phaseStart q) ↦ arrivalRV τ.1 ω,
          inst.sampledVirtualIdx q t ω, arrivalRV t ω) := by
      ext ω; rw [tildeAction_phase inst κ δ hq.1 hq.2]; dsimp only [f]; congr 1
      refine inst.virtualWeight_eq_of_eqOn κ δ q _ ?_ ?_
      · intro r hr
        exact arrivalRV_arrivalPrefixPad inst
          (hr.trans ((inst.sampledVirtualIdx q t ω).isLt.trans
            (inst.phaseHalf_lt_phaseStart q))) ω
      · intro r hr; exact arrivalRV_arrivalPrefixPad inst (Finset.mem_Ico.mp hr).2 ω
    rw [heq]; intro S _
    rw [preimage_triple f (fun τ ω ↦ arrivalRV τ.1 ω) (inst.sampledVirtualIdx q t)
      (arrivalRV t) S]
    refine MeasurableSet.biUnion (Set.toFinite _).countable fun x _ ↦
      (MeasurableSet.iInter fun τ ↦ ?_).inter
        (((inst.measurable_sampledVirtualIdx q t) MeasurableSet.of_discrete).inter
          ((measurable_decisionSigma_arrivalRV t) MeasurableSet.of_discrete))
    exact ((measurable_historySigma_arrivalRV (τ.isLt.trans_le hq.1)).mono
      (le_sup_left.trans le_sup_left) le_rfl) MeasurableSet.of_discrete

theorem tildeAction_isNonAnticipatory [DiscreteMeasurableSpace J] [MeasurableSpace K]
    (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) : IsNonAnticipatory (tildeAction inst κ δ) :=
  fun t ↦ measurable_tildeAction inst κ δ t

theorem measurable_hatAction [DiscreteMeasurableSpace J] [MeasurableSpace K]
    (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) (t : ℕ) :
    Measurable[decisionSigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t]
      (hatAction inst κ warmup δ η t) := by
  cases hidx : inst.phaseIndex t with
  | none =>
    have heq : hatAction inst κ warmup δ η t = fun _ ↦ warmup := by
      ext ω; simp [hatAction_def, hidx]
    rw [heq]; exact measurable_const
  | some q =>
    have heq : hatAction inst κ warmup δ η t = fun ω ↦
        if inst.acceptCoinFlag δ η q t ω = true then tildeAction inst κ δ t ω
        else inst.nullAction := by ext ω; simp [hatAction_def, hidx]
    rw [heq]
    exact Measurable.ite ((inst.measurable_acceptCoinFlag δ η q t) (MeasurableSet.singleton true))
      (measurable_tildeAction inst κ δ t) measurable_const

theorem hatAction_isNonAnticipatory [DiscreteMeasurableSpace J] [MeasurableSpace K]
    (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) :
    IsNonAnticipatory (hatAction inst κ warmup δ η) :=
  fun t ↦ measurable_hatAction inst κ warmup δ η t

/-- Non-anticipativity of `iMWUPolicy`: at every step `t`, the action is `decisionSigma t`-
measurable. -/
theorem iMWU_isNonAnticipatory [DiscreteMeasurableSpace J] [MeasurableSpace K]
    [DiscreteMeasurableSpace K] (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) :
    IsNonAnticipatory (iMWUPolicy inst κ warmup δ η) := by
  intro t; induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hpre : ∀ i : I_c, Measurable[historySigma t]
        (preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i) := fun i ↦ by
      refine Finset.measurable_sum _ fun τ hτ ↦ ?_
      have hτlt : τ < t := Finset.mem_range.mp hτ
      have hout := measurable_historySigma_policyOutcome
        ((ih τ hτlt).mono (decisionSigma_le_historySigma hτlt) le_rfl) hτlt
      exact Measurable.ite (((measurable_outcome_duration i).comp hout)
        (MeasurableSet.of_discrete (s := Set.Ici (t - τ + 1))))
        ((measurable_outcome_usage i).comp hout) measurable_const
    have hgate : MeasurableSet[decisionSigma t]
        {ω : SamplePath I_r I_c J K | ∀ i : I_c,
          preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i ω ≤
            inst.capacity i - inst.aMax} := by
      rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun i ↦
        ((hpre i).mono (le_sup_left.trans le_sup_left) le_rfl) measurableSet_Iic
    classical
    have heq : iMWUPolicy inst κ warmup δ η t = fun ω ↦
        if ∀ i : I_c, preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i ω ≤
            inst.capacity i - inst.aMax then
          hatAction inst κ warmup δ η t ω else inst.nullAction := by
      ext ω; split_ifs with hg
      · exact iMWUPolicy_eq_hatAction inst κ warmup δ η hg
      · exact iMWUPolicy_eq_nullAction inst κ warmup δ η hg
    rw [heq]; exact Measurable.ite hgate (measurable_hatAction inst κ warmup δ η t) measurable_const

end Measurability

section Feasibility

private lemma occupiedResources_iMWU_step_le (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ)
    [hreg : inst.IsRegular] {s : ℕ} {ω : SamplePath I_r I_c J K}
    (hpre : ∀ j : I_c, preOccupiedResources (iMWUPolicy inst κ warmup δ η) s j ω ≤ inst.capacity j)
    (husg : ∀ i' : I_c,
      policyUsage (iMWUPolicy inst κ warmup δ η) s i' ω ∈ Set.Icc 0 inst.aMax)
    (hnull : ∀ i' : I_c, (outcomeRV s (arrivalRV s ω) inst.nullAction ω).2.1 i' = 0) (i' : I_c) :
    occupiedResources (iMWUPolicy inst κ warmup δ η) s i' ω ≤ inst.capacity i' := by
  rw [occupiedResources_eq_preOccupiedResources_add]
  by_cases hgate : ∀ j : I_c,
      preOccupiedResources (iMWUPolicy inst κ warmup δ η) s j ω ≤ inst.capacity j - inst.aMax
  · have hcur : (if 1 ≤ policyDuration (iMWUPolicy inst κ warmup δ η) s i' ω then
        policyUsage (iMWUPolicy inst κ warmup δ η) s i' ω else 0) ≤ inst.aMax := by
      split_ifs
      · exact (husg i').2
      · exact hreg.aMax_nonneg
    linarith [hgate i']
  · have hz : policyUsage (iMWUPolicy inst κ warmup δ η) s i' ω = 0 := by
      simpa [policyUsage_def, policyOutcome_def,
        iMWUPolicy_eq_nullAction inst κ warmup δ η hgate] using hnull i'
    rw [hz]; split_ifs <;> simp [hpre i']

variable [MeasurableSpace J] [hreg : inst.IsRegular]

/-- Almost-sure capacity feasibility of `iMWUPolicy` at every step `t` and resource `i`. -/
theorem iMWU_occupiedResources_le (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ)
    (t : ℕ) (i : I_c) :
    ∀ᵐ ω ∂inst.pathMeasure,
      occupiedResources (iMWUPolicy inst κ warmup δ η) t i ω ≤ inst.capacity i := by
  let π := iMWUPolicy inst κ warmup δ η
  have husg : ∀ᵐ ω ∂inst.pathMeasure, ∀ τ ∈ Finset.range (t + 1), ∀ i' : I_c,
      policyUsage π τ i' ω ∈ Set.Icc 0 inst.aMax :=
    (ae_ball_iff (Finset.range (t + 1)).countable_toSet).mpr fun τ _ ↦
      ae_all_iff.mpr fun i' ↦ inst.ae_policyUsage_mem_Icc π τ i'
  have hnull : ∀ᵐ ω ∂inst.pathMeasure, ∀ τ ∈ Finset.range (t + 1), ∀ i' : I_c,
      (outcomeRV τ (arrivalRV τ ω) inst.nullAction ω).2.1 i' = 0 :=
    (ae_ball_iff (Finset.range (t + 1)).countable_toSet).mpr fun τ _ ↦
      (ae_nullAction_zero_at inst τ).mono fun ω hω i' ↦ hω.2.1 i'
  filter_upwards [husg, hnull] with ω hω_usg hω_null
  suffices h : ∀ s ≤ t, ∀ i' : I_c, occupiedResources π s i' ω ≤ inst.capacity i' from h t le_rfl i
  intro s hs; induction s with
  | zero =>
    exact occupiedResources_iMWU_step_le inst κ warmup δ η
      (fun j ↦ by simp [(hreg.capacity_pos j).le])
      (hω_usg 0 (Finset.mem_range.mpr (Nat.zero_lt_succ t)))
      (hω_null 0 (Finset.mem_range.mpr (Nat.zero_lt_succ t)))
  | succ r ih =>
    have ihr := ih (Nat.le_of_succ_le hs)
    exact occupiedResources_iMWU_step_le inst κ warmup δ η
      (fun j ↦ (preOccupiedResources_succ_le_occupiedResources fun τ hτ ↦
        (hω_usg τ (Finset.mem_range.mpr (by omega)) j).1).trans (ihr j))
      (hω_usg (r + 1) (Finset.mem_range.mpr (by omega)))
      (hω_null (r + 1) (Finset.mem_range.mpr (by omega)))

/-- `iMWUPolicy` is `(IP-C)`-feasible over every finite horizon `T`. -/
theorem iMWU_isIPCFeasible [DiscreteMeasurableSpace J] [MeasurableSpace K]
    [DiscreteMeasurableSpace K] (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ)
    (T : ℕ) : inst.IsIPCFeasible T (iMWUPolicy inst κ warmup δ η) :=
  ⟨iMWU_isNonAnticipatory inst κ warmup δ η,
    fun i t _ ↦ iMWU_occupiedResources_le inst κ warmup δ η t i⟩

end Feasibility

end MeasurabilityAndFeasibility

/-! ### Pathwise Coupling Identities and Reward Bounds -/

section Coupling

variable {I_r I_c J K : Type*} [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
  [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K)

/-- Unthinned counterfactual outcome $(\tilde{W}(t), \tilde{A}(t), \tilde{D}(t))$ at step `t`. -/
noncomputable def tildeOutcome (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) :
    ℕ → SamplePath I_r I_c J K → Outcome I_r I_c := policyOutcome (tildeAction inst κ δ)
/-- Unthinned counterfactual reward $\tilde{W}_i(t)$ at step `t`. -/
noncomputable def tildeReward (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) :
    ℕ → I_r → SamplePath I_r I_c J K → ℝ := policyReward (tildeAction inst κ δ)
/-- Unthinned counterfactual resource usage $\tilde{A}_i(t)$ at step `t`. -/
noncomputable def tildeUsage (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) :
    ℕ → I_c → SamplePath I_r I_c J K → ℝ := policyUsage (tildeAction inst κ δ)
/-- Unthinned counterfactual duration $\tilde{D}_i(t)$ at step `t`. -/
noncomputable def tildeDuration (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) :
    ℕ → I_c → SamplePath I_r I_c J K → ℕ := policyDuration (tildeAction inst κ δ)
/-- Acceptance-thinned counterfactual outcome $(\hat{W}(t), \hat{A}(t), \hat{D}(t))$. -/
noncomputable def hatOutcome (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) :
    ℕ → SamplePath I_r I_c J K → Outcome I_r I_c := policyOutcome (hatAction inst κ warmup δ η)
/-- Acceptance-thinned counterfactual reward $\hat{W}_i(t)$ at step `t`. -/
noncomputable def hatReward (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) :
    ℕ → I_r → SamplePath I_r I_c J K → ℝ := policyReward (hatAction inst κ warmup δ η)
/-- Acceptance-thinned counterfactual resource usage $\hat{A}_i(t)$ at step `t`. -/
noncomputable def hatUsage (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) :
    ℕ → I_c → SamplePath I_r I_c J K → ℝ := policyUsage (hatAction inst κ warmup δ η)
/-- Acceptance-thinned counterfactual duration $\hat{D}_i(t)$ at step `t`. -/
noncomputable def hatDuration (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) :
    ℕ → I_c → SamplePath I_r I_c J K → ℕ := policyDuration (hatAction inst κ warmup δ η)
/-- Coupled acceptance indicator $L(t) \in \{0, 1\}$ from `dMax`-windowed counterfactual usage. -/
@[no_expose] noncomputable def acceptInd (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ)
    (t : ℕ) (ω : SamplePath I_r I_c J K) : ℝ := by
  classical
  exact if ∀ i : I_c, (∑ τ ∈ Finset.Ico (t - inst.dMax) t,
      if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω then
        hatUsage inst κ warmup δ η τ i ω else 0) ≤ inst.capacity i - inst.aMax then 1 else 0

theorem tildeOutcome_def (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) :
    tildeOutcome inst κ δ = policyOutcome (tildeAction inst κ δ) := rfl
theorem tildeReward_def (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) :
    tildeReward inst κ δ = policyReward (tildeAction inst κ δ) := rfl
theorem tildeUsage_def (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) :
    tildeUsage inst κ δ = policyUsage (tildeAction inst κ δ) := rfl
theorem tildeDuration_def (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) :
    tildeDuration inst κ δ = policyDuration (tildeAction inst κ δ) := rfl
theorem hatOutcome_def (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) :
    hatOutcome inst κ warmup δ η = policyOutcome (hatAction inst κ warmup δ η) := rfl
theorem hatReward_def (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) :
    hatReward inst κ warmup δ η = policyReward (hatAction inst κ warmup δ η) := rfl
theorem hatUsage_def (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) :
    hatUsage inst κ warmup δ η = policyUsage (hatAction inst κ warmup δ η) := rfl
theorem hatDuration_def (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) :
    hatDuration inst κ warmup δ η = policyDuration (hatAction inst κ warmup δ η) := rfl
theorem acceptInd_eq_one_iff (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) (t : ℕ)
    (ω : SamplePath I_r I_c J K) : acceptInd inst κ warmup δ η t ω = 1 ↔ ∀ i : I_c,
      (∑ τ ∈ Finset.Ico (t - inst.dMax) t, if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω
        then hatUsage inst κ warmup δ η τ i ω else 0) ≤ inst.capacity i - inst.aMax := by
  classical simp [acceptInd]
theorem acceptInd_eq_zero_iff (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) (t : ℕ)
    (ω : SamplePath I_r I_c J K) : acceptInd inst κ warmup δ η t ω = 0 ↔ ¬ ∀ i : I_c,
      (∑ τ ∈ Finset.Ico (t - inst.dMax) t, if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω
        then hatUsage inst κ warmup δ η τ i ω else 0) ≤ inst.capacity i - inst.aMax := by
  classical simp [acceptInd]
theorem acceptInd_eq_zero_or_one (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ)
    (t : ℕ) (ω : SamplePath I_r I_c J K) :
    acceptInd inst κ warmup δ η t ω = 0 ∨ acceptInd inst κ warmup δ η t ω = 1 := by
  classical rw [acceptInd]; split_ifs <;> simp

section CouplingMeasurability

variable [MeasurableSpace J] [DiscreteMeasurableSpace J] [MeasurableSpace K]
  [DiscreteMeasurableSpace K]

theorem measurable_hatReward (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) (t : ℕ)
    (i : I_r) : Measurable (hatReward inst κ warmup δ η t i) :=
  measurable_policyReward ((hatAction_isNonAnticipatory inst κ warmup δ η).measurable t) i
theorem measurable_hatUsage (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) (t : ℕ)
    (i : I_c) : Measurable (hatUsage inst κ warmup δ η t i) :=
  measurable_policyUsage ((hatAction_isNonAnticipatory inst κ warmup δ η).measurable t) i
theorem measurable_hatDuration (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) (t : ℕ)
    (i : I_c) : Measurable (hatDuration inst κ warmup δ η t i) :=
  measurable_policyDuration ((hatAction_isNonAnticipatory inst κ warmup δ η).measurable t) i

theorem measurable_acceptInd (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) (t : ℕ) :
    Measurable (acceptInd inst κ warmup δ η t) := by
  classical
  have hterm : ∀ i : I_c, Measurable (fun ω ↦ ∑ τ ∈ Finset.Ico (t - inst.dMax) t,
      if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω then
        hatUsage inst κ warmup δ η τ i ω else 0) := fun i ↦ Finset.measurable_sum _ fun τ _ ↦
    Measurable.ite ((measurable_hatDuration inst κ warmup δ η τ i)
      (MeasurableSet.of_discrete (s := Set.Ici (t - τ + 1))))
      (measurable_hatUsage inst κ warmup δ η τ i) measurable_const
  have hset : MeasurableSet {ω : SamplePath I_r I_c J K | ∀ i : I_c,
      (∑ τ ∈ Finset.Ico (t - inst.dMax) t, if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω
        then hatUsage inst κ warmup δ η τ i ω else 0) ≤ inst.capacity i - inst.aMax} := by
    rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun i ↦ (hterm i) measurableSet_Iic
  have heq : acceptInd inst κ warmup δ η t = fun ω ↦
      if ∀ i : I_c, (∑ τ ∈ Finset.Ico (t - inst.dMax) t,
          if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω then
            hatUsage inst κ warmup δ η τ i ω else 0) ≤ inst.capacity i - inst.aMax then 1
      else 0 := by ext ω; rw [acceptInd]
  rw [heq]; exact Measurable.ite hset measurable_const measurable_const

end CouplingMeasurability

section CouplingLaws

variable [MeasurableSpace J] [hreg : inst.IsRegular]

theorem ae_hatReward_eq_acceptCoin_mul_tildeReward (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K)
    (δ η : ℝ) {q t : ℕ} (ht1 : inst.phaseStart q ≤ t) (ht2 : t < inst.phaseEnd q) (i : I_r) :
    ∀ᵐ ω ∂inst.pathMeasure, hatReward inst κ warmup δ η t i ω =
      (if inst.acceptCoinFlag δ η q t ω then (1 : ℝ) else 0) * tildeReward inst κ δ t i ω := by
  filter_upwards [ae_nullAction_zero_at inst t] with ω hω
  rw [hatReward_def, policyReward_def, policyOutcome_def, hatAction_phase inst κ warmup δ η ht1 ht2]
  cases inst.acceptCoinFlag δ η q t ω <;>
    simp only [tildeReward_def, policyReward_def, policyOutcome_def, hω.1 i, Bool.false_eq_true,
      ↓reduceIte, zero_mul, one_mul]

theorem ae_hatUsage_eq_acceptCoin_mul_tildeUsage (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K)
    (δ η : ℝ) {q t : ℕ} (ht1 : inst.phaseStart q ≤ t) (ht2 : t < inst.phaseEnd q) (i : I_c) :
    ∀ᵐ ω ∂inst.pathMeasure, hatUsage inst κ warmup δ η t i ω =
      (if inst.acceptCoinFlag δ η q t ω then (1 : ℝ) else 0) * tildeUsage inst κ δ t i ω := by
  filter_upwards [ae_nullAction_zero_at inst t] with ω hω
  rw [hatUsage_def, policyUsage_def, policyOutcome_def, hatAction_phase inst κ warmup δ η ht1 ht2]
  cases inst.acceptCoinFlag δ η q t ω <;>
    simp only [tildeUsage_def, policyUsage_def, policyOutcome_def, hω.2.1 i, Bool.false_eq_true,
      ↓reduceIte, zero_mul, one_mul]

theorem ae_hatDuration_eq_acceptCoin_mul_tildeDuration (κ : PMF (I_r ⊕ I_c) → J → K)
    (warmup : K) (δ η : ℝ) {q t : ℕ} (ht1 : inst.phaseStart q ≤ t) (ht2 : t < inst.phaseEnd q)
    (i : I_c) : ∀ᵐ ω ∂inst.pathMeasure, hatDuration inst κ warmup δ η t i ω =
      (if inst.acceptCoinFlag δ η q t ω then 1 else 0) * tildeDuration inst κ δ t i ω := by
  filter_upwards [ae_nullAction_zero_at inst t] with ω hω
  rw [hatDuration_def, policyDuration_def, policyOutcome_def,
    hatAction_phase inst κ warmup δ η ht1 ht2]
  cases inst.acceptCoinFlag δ η q t ω <;>
    simp only [tildeDuration_def, policyDuration_def, policyOutcome_def, hω.2.2 i,
      Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul]

theorem ae_policyReward_eq_gate_mul_hatReward (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K)
    (δ η : ℝ) (t : ℕ) (i : I_r) :
    ∀ᵐ ω ∂inst.pathMeasure, policyReward (iMWUPolicy inst κ warmup δ η) t i ω =
      iMWUGateInd inst κ warmup δ η t ω * hatReward inst κ warmup δ η t i ω := by
  filter_upwards [ae_nullAction_zero_at inst t] with ω hω
  rw [policyReward_def, policyOutcome_def]
  by_cases hg : ∀ i' : I_c,
      preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i' ω ≤ inst.capacity i' - inst.aMax
  · rw [(iMWUGateInd_eq_one_iff inst κ warmup δ η t ω).mpr hg,
      iMWUPolicy_eq_hatAction inst κ warmup δ η hg, one_mul, hatReward_def, policyReward_def,
      policyOutcome_def]
  · rw [(iMWUGateInd_eq_zero_iff inst κ warmup δ η t ω).mpr hg,
      iMWUPolicy_eq_nullAction inst κ warmup δ η hg, zero_mul, hω.1 i]

theorem ae_policyUsage_eq_gate_mul_hatUsage (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K)
    (δ η : ℝ) (t : ℕ) (i : I_c) :
    ∀ᵐ ω ∂inst.pathMeasure, policyUsage (iMWUPolicy inst κ warmup δ η) t i ω =
      iMWUGateInd inst κ warmup δ η t ω * hatUsage inst κ warmup δ η t i ω := by
  filter_upwards [ae_nullAction_zero_at inst t] with ω hω
  rw [policyUsage_def, policyOutcome_def]
  by_cases hg : ∀ i' : I_c,
      preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i' ω ≤ inst.capacity i' - inst.aMax
  · rw [(iMWUGateInd_eq_one_iff inst κ warmup δ η t ω).mpr hg,
      iMWUPolicy_eq_hatAction inst κ warmup δ η hg, one_mul, hatUsage_def, policyUsage_def,
      policyOutcome_def]
  · rw [(iMWUGateInd_eq_zero_iff inst κ warmup δ η t ω).mpr hg,
      iMWUPolicy_eq_nullAction inst κ warmup δ η hg, zero_mul, hω.2.1 i]

theorem ae_policyUsage_le_hatUsage (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) (t : ℕ)
    (i : I_c) : ∀ᵐ ω ∂inst.pathMeasure,
      policyUsage (iMWUPolicy inst κ warmup δ η) t i ω ≤ hatUsage inst κ warmup δ η t i ω := by
  filter_upwards [ae_nullAction_zero_at inst t,
    inst.ae_policyUsage_mem_Icc (hatAction inst κ warmup δ η) t i] with ω hω hmem
  by_cases hg : ∀ i' : I_c,
      preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i' ω ≤ inst.capacity i' - inst.aMax
  · rw [policyUsage_def, policyOutcome_def, iMWUPolicy_eq_hatAction inst κ warmup δ η hg]; rfl
  · rw [policyUsage_def, policyOutcome_def, iMWUPolicy_eq_nullAction inst κ warmup δ η hg,
      hω.2.1 i]; exact hmem.1

theorem ae_policyDuration_le_hatDuration (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ)
    (t : ℕ) (i : I_c) : ∀ᵐ ω ∂inst.pathMeasure,
      policyDuration (iMWUPolicy inst κ warmup δ η) t i ω ≤
        hatDuration inst κ warmup δ η t i ω := by
  filter_upwards [ae_nullAction_zero_at inst t] with ω hω
  by_cases hg : ∀ i' : I_c,
      preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i' ω ≤ inst.capacity i' - inst.aMax
  · rw [policyDuration_def, policyOutcome_def, iMWUPolicy_eq_hatAction inst κ warmup δ η hg]; rfl
  · rw [policyDuration_def, policyOutcome_def, iMWUPolicy_eq_nullAction inst κ warmup δ η hg,
      hω.2.2 i]; exact Nat.zero_le _

theorem ae_preOccupiedResources_le_sum_hatUsage (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K)
    (δ η : ℝ) (t : ℕ) (i : I_c) : ∀ᵐ ω ∂inst.pathMeasure,
      preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i ω ≤
        ∑ τ ∈ Finset.Ico (t - inst.dMax) t,
          if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω then
            hatUsage inst κ warmup δ η τ i ω else 0 := by
  have hbd : ∀ᵐ ω ∂inst.pathMeasure, ∀ τ ∈ Finset.range t,
      (policyUsage (iMWUPolicy inst κ warmup δ η) τ i ω ≤ hatUsage inst κ warmup δ η τ i ω ∧
        0 ≤ hatUsage inst κ warmup δ η τ i ω) ∧
      (policyDuration (iMWUPolicy inst κ warmup δ η) τ i ω ≤ hatDuration inst κ warmup δ η τ i ω ∧
        hatDuration inst κ warmup δ η τ i ω ≤ inst.dMax) :=
    (ae_ball_iff (Finset.range t).countable_toSet).mpr fun τ _ ↦ by
      filter_upwards [ae_policyUsage_le_hatUsage inst κ warmup δ η τ i,
        inst.ae_policyUsage_mem_Icc (hatAction inst κ warmup δ η) τ i,
        ae_policyDuration_le_hatDuration inst κ warmup δ η τ i,
        inst.ae_policyDuration_le (hatAction inst κ warmup δ η) τ i] with ω h1 h2 h3 h4
      exact ⟨⟨h1, h2.1⟩, ⟨h3, h4⟩⟩
  filter_upwards [hbd] with ω hω; rw [preOccupiedResources_def]
  have hle :
      ∑ τ ∈ Finset.range t, (if t - τ + 1 ≤ policyDuration (iMWUPolicy inst κ warmup δ η) τ i ω
        then policyUsage (iMWUPolicy inst κ warmup δ η) τ i ω else 0) ≤
      ∑ τ ∈ Finset.range t, (if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω then
        hatUsage inst κ warmup δ η τ i ω else 0) := by
    refine Finset.sum_le_sum fun τ hτ ↦ ?_
    obtain ⟨⟨hu1, hu2⟩, ⟨hd1, _⟩⟩ := hω τ hτ
    split_ifs with h1 h2
    · exact hu1
    · exact absurd (h1.trans hd1) h2
    · exact hu2
    · exact le_rfl
  refine hle.trans_eq (Finset.sum_subset
    (fun τ hτ ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hτ).2) fun τ hτ hnot ↦ ?_).symm
  have hτlt := Finset.mem_range.mp hτ
  have hlt_sub : τ < t - inst.dMax := by rw [Finset.mem_Ico] at hnot; omega
  have hd2 := (hω τ hτ).2.2
  simp [show ¬ t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω by omega]

theorem ae_hatReward_mul_acceptInd_le_policyReward (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K)
    (δ η : ℝ) (t : ℕ) (i : I_r) : ∀ᵐ ω ∂inst.pathMeasure,
      hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω ≤
        policyReward (iMWUPolicy inst κ warmup δ η) t i ω := by
  have hpre : ∀ᵐ ω ∂inst.pathMeasure, ∀ i' : I_c,
      preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i' ω ≤
        ∑ τ ∈ Finset.Ico (t - inst.dMax) t,
          if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i' ω then
            hatUsage inst κ warmup δ η τ i' ω else 0 :=
    ae_all_iff.mpr fun i' ↦ ae_preOccupiedResources_le_sum_hatUsage inst κ warmup δ η t i'
  filter_upwards [ae_policyReward_eq_gate_mul_hatReward inst κ warmup δ η t i, hpre,
    inst.ae_policyReward_mem_Icc (hatAction inst κ warmup δ η) t i] with ω heq hpreω hrew
  rw [heq]; rcases acceptInd_eq_zero_or_one inst κ warmup δ η t ω with h0 | h1
  · rw [h0, mul_zero]
    by_cases hg : ∀ i' : I_c,
        preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i' ω ≤ inst.capacity i' - inst.aMax
    · rw [(iMWUGateInd_eq_one_iff inst κ warmup δ η t ω).mpr hg, one_mul]; exact hrew.1
    · rw [(iMWUGateInd_eq_zero_iff inst κ warmup δ η t ω).mpr hg, zero_mul]
  · have hL := (acceptInd_eq_one_iff inst κ warmup δ η t ω).mp h1
    have hG : ∀ i' : I_c, preOccupiedResources (iMWUPolicy inst κ warmup δ η) t i' ω ≤
        inst.capacity i' - inst.aMax := fun i' ↦ (hpreω i').trans (hL i')
    rw [h1, (iMWUGateInd_eq_one_iff inst κ warmup δ η t ω).mpr hG, mul_one, one_mul]

private theorem ae_sum_policyReward_ge_sum_hatReward_mul_acceptInd_ico
    (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) (q b : ℕ) (i : I_r) :
    ∀ᵐ ω ∂inst.pathMeasure,
      ∑ t ∈ Finset.Ico (inst.barTauStart q) b,
          hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω ≤
        ∑ t ∈ Finset.Ico (inst.phaseStart q) b,
          policyReward (iMWUPolicy inst κ warmup δ η) t i ω := by
  have hterm : ∀ᵐ ω ∂inst.pathMeasure, ∀ t ∈ Finset.Ico (inst.barTauStart q) b,
      hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω ≤
        policyReward (iMWUPolicy inst κ warmup δ η) t i ω :=
    (ae_ball_iff (Finset.Ico (inst.barTauStart q) b).countable_toSet).mpr fun t _ ↦
      ae_hatReward_mul_acceptInd_le_policyReward inst κ warmup δ η t i
  have hnonneg : ∀ᵐ ω ∂inst.pathMeasure, ∀ t ∈ Finset.Ico (inst.phaseStart q) b,
      0 ≤ policyReward (iMWUPolicy inst κ warmup δ η) t i ω :=
    (ae_ball_iff (Finset.Ico (inst.phaseStart q) b).countable_toSet).mpr fun t _ ↦
      (inst.ae_policyReward_mem_Icc (iMWUPolicy inst κ warmup δ η) t i).mono fun _ h ↦ h.1
  filter_upwards [hterm, hnonneg] with ω hω1 hω2
  exact (Finset.sum_le_sum hω1).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_left (inst.phaseStart_le_barTauStart q)) fun t ht _ ↦ hω2 t ht)

/-- Pathwise phase-$q$ reward coupling lower bound over `[barTauStart q, phaseEnd q)`. -/
theorem sum_policyReward_ge_sum_hatReward_mul_acceptInd (κ : PMF (I_r ⊕ I_c) → J → K)
    (warmup : K) (δ η : ℝ) (q : ℕ) (i : I_r) :
    ∀ᵐ ω ∂inst.pathMeasure,
      ∑ t ∈ Finset.Ico (inst.barTauStart q) (inst.phaseEnd q),
          hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω ≤
        ∑ t ∈ Finset.Ico (inst.phaseStart q) (inst.phaseEnd q),
          policyReward (iMWUPolicy inst κ warmup δ η) t i ω :=
  ae_sum_policyReward_ge_sum_hatReward_mul_acceptInd_ico inst κ warmup δ η q (inst.phaseEnd q) i

/-- Horizon-truncated pathwise phase-$q$ reward coupling lower bound up to step `T`. -/
theorem sum_policyReward_ge_sum_hatReward_mul_acceptInd_min (κ : PMF (I_r ⊕ I_c) → J → K)
    (warmup : K) (δ η : ℝ) (q T : ℕ) (i : I_r) :
    ∀ᵐ ω ∂inst.pathMeasure,
      ∑ t ∈ Finset.Ico (inst.barTauStart q) (min (inst.phaseEnd q) T),
          hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω ≤
        ∑ t ∈ Finset.Ico (inst.phaseStart q) (min (inst.phaseEnd q) T),
          policyReward (iMWUPolicy inst κ warmup δ η) t i ω :=
  ae_sum_policyReward_ge_sum_hatReward_mul_acceptInd_ico inst κ warmup δ η q
    (min (inst.phaseEnd q) T) i

theorem ae_hatReward_mul_acceptInd_mem_Icc (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K)
    (δ η : ℝ) (t : ℕ) (i : I_r) :
    ∀ᵐ ω ∂inst.pathMeasure,
      hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω ∈
        Set.Icc 0 inst.wMax := by
  filter_upwards [inst.ae_policyReward_mem_Icc (hatAction inst κ warmup δ η) t i] with ω hω
  rcases acceptInd_eq_zero_or_one inst κ warmup δ η t ω with h0 | h1
  · rw [h0, mul_zero]; exact ⟨le_rfl, hreg.wMax_nonneg⟩
  · simpa [hatReward_def, h1] using hω

end CouplingLaws

end Coupling

end Papers.arxiv_2212_02855
