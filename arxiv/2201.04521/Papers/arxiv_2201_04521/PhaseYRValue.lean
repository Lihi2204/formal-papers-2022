module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Alexander Vladimirsky,
   "Optimal Driving Under Traffic Signal Uncertainty", arXiv:2201.04521,
   https://arxiv.org/abs/2201.04521. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04521.PhaseG
public import Papers.arxiv_2201_04521.StateConstraints

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Phase $Y$–$R$ Value Function

Formalizes the finite-horizon yellow-and-red optimal control problem (`eqn:cost_functional_yr`,
`eqn:valuefn_timedep`), crossing vs. waiting admissibility branches, terminal condition
$u(\x, T_G) = q(\x)$, downstream equivalence $u(\x, t) = q(\x)$ for $d < d_\ell$ (Example 2),
time-shift invariance, and uniform bounds from Sections 2 and 5 of Mallory E. Gaspard and
Alexander Vladimirsky, *"Optimal Driving Under Traffic Signal Uncertainty"* (`arXiv:2201.04521`,
CC BY 4.0).

## Main declarations

* `Papers.arxiv_2201_04521.IsCrossingPhaseYR`, `IsWaitingPhaseYR`, `IsAdmissiblePhaseYR`,
  `phaseYRCost`, `phaseYRValue`, `phaseYRUniformBound`.
* `Papers.arxiv_2201_04521.phaseYRValue_tG`, `phaseYRValue_downstream_eq_phaseGValue`,
  `phaseYRValue_shift_tY`, `admissiblePhaseYR_waiting_of_dAlpha_le`,
  `admissiblePhaseYR_crossing_of_le_dBeta`.

## Source correspondence

* `problem_formulation.tex` lines 97–133 (`eqn:cost_functional_yr`,
  `eqn:valuefn_timedep`).
* `examples.tex` line 37 (Example 2 downstream equivalence).

## Formalization Notes

None in this module. All proofs use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_04521

open Filter InnerProductSpace MeasureTheory Metric Set Topology

/-! ### Phase $Y$–$R$ Admissibility, Cost Functional & Basic Value Identities -/

/-- Intersection-crossing branch during Phases $Y$ and $R$: either planning starts in Phase $Y$ (or
at $T_R$) and the vehicle enters the intersection by $T_R$ (`d < d_ℓ` at `min exitT T_R`, or
crossing `d_ℓ` with positive speed `v(T_R) > 0` at `T_R ≤ exitT`), or planning starts during red
($t > T_R$) with the vehicle already strictly past $d_\ell$. -/
def IsCrossingPhaseYR (S : TrafficSignal) (tY t : ℝ) (x : StateVec) (a : ℝ → ℝ)
    (exitT : ℝ) : Prop :=
  (t ≤ tR S tY ∧
    (dCoord (odeTraj t x a (min exitT (tR S tY))) < S.dEll ∨
      (tR S tY ≤ exitT ∧ dCoord (odeTraj t x a (tR S tY)) = S.dEll ∧
        0 < vCoord (odeTraj t x a (tR S tY))))) ∨
  (tR S tY < t ∧ dCoord x < S.dEll)

/-- Red-light waiting branch during Phases $Y$ and $R$: throughout the active red interval
$[\max(t, T_R), \mathrm{exitT})$, the vehicle remains at or upstream of the stopping parabola
$d_\alpha(v(r)) \le d(r)$ (`problem_formulation.tex:131–133`). -/
def IsWaitingPhaseYR (S : TrafficSignal) (tY t : ℝ) (x : StateVec) (a : ℝ → ℝ)
    (exitT : ℝ) : Prop :=
  ∀ r ∈ Set.Ico (max t (tR S tY)) exitT,
    dAlpha S (vCoord (odeTraj t x a r)) ≤ dCoord (odeTraj t x a r)

/-- Admissibility of `(a, exitT)` for deterministic Phase $Y$–$R$ planning starting at `(t, x)`
(`problem_formulation.tex:97–133`). -/
def IsAdmissiblePhaseYR (S : TrafficSignal) (tY t : ℝ) (x : StateVec) (a : ℝ → ℝ)
    (exitT : ℝ) : Prop :=
  Measurable a ∧ (∀ s, a s ∈ controlSet S) ∧
    t ≤ exitT ∧ exitT ≤ tG S tY ∧
    (exitT = tG S tY ∨ dCoord (odeTraj t x a exitT) = S.dStar) ∧
    (∀ r ∈ Set.Ico t exitT, S.dStar < dCoord (odeTraj t x a r)) ∧
    (∀ r ∈ Set.Icc t exitT, odeTraj t x a r ∈ spatialDomain S) ∧
    (IsCrossingPhaseYR S tY t x a exitT ∨ IsWaitingPhaseYR S tY t x a exitT)

/-- Control-specific Phase $Y$–$R$ cost functional
$\mathcal{J}(\x, t, a(\cdot)) = \int_t^{\mathrm{exitT}} K(\y(r), a(r))\,dr + q(\y(\mathrm{exitT}))$
(`eqn:cost_functional_yr`; note $q(d^*, v) = 0$ on early target arrival). -/
def phaseYRCost (S : TrafficSignal) (_tY : ℝ) (x : StateVec) (t exitT : ℝ) (a : ℝ → ℝ) : ℝ :=
  (∫ r in t..exitT, runningCost S (odeTraj t x a r) (a r)) +
    phaseGValue S (odeTraj t x a exitT)

/-- Time-dependent Phase $Y$–$R$ value function
$u(\x, t) = \inf_{a(\cdot)} \mathcal{J}(\x, t, a(\cdot))$ (`eqn:valuefn_timedep`). -/
def phaseYRValue (S : TrafficSignal) (tY : ℝ) (x : StateVec) (t : ℝ) : ℝ :=
  sInf {c : ℝ | ∃ a exitT, IsAdmissiblePhaseYR S tY t x a exitT ∧
    c = phaseYRCost S tY x t exitT a}

lemma isCrossingPhaseYR_def (S : TrafficSignal) (tY t : ℝ) (x : StateVec) (a : ℝ → ℝ)
    (exitT : ℝ) :
    IsCrossingPhaseYR S tY t x a exitT =
      ((t ≤ tR S tY ∧
        (dCoord (odeTraj t x a (min exitT (tR S tY))) < S.dEll ∨
          (tR S tY ≤ exitT ∧ dCoord (odeTraj t x a (tR S tY)) = S.dEll ∧
            0 < vCoord (odeTraj t x a (tR S tY))))) ∨
      (tR S tY < t ∧ dCoord x < S.dEll)) := by
  have _ := S; rw [IsCrossingPhaseYR]

lemma isWaitingPhaseYR_def (S : TrafficSignal) (tY t : ℝ) (x : StateVec) (a : ℝ → ℝ)
    (exitT : ℝ) :
    IsWaitingPhaseYR S tY t x a exitT =
      (∀ r ∈ Set.Ico (max t (tR S tY)) exitT,
        dAlpha S (vCoord (odeTraj t x a r)) ≤ dCoord (odeTraj t x a r)) := by
  have _ := S; rw [IsWaitingPhaseYR]

lemma isAdmissiblePhaseYR_def (S : TrafficSignal) (tY t : ℝ) (x : StateVec) (a : ℝ → ℝ)
    (exitT : ℝ) :
    IsAdmissiblePhaseYR S tY t x a exitT =
      (Measurable a ∧ (∀ s, a s ∈ controlSet S) ∧
        t ≤ exitT ∧ exitT ≤ tG S tY ∧
        (exitT = tG S tY ∨ dCoord (odeTraj t x a exitT) = S.dStar) ∧
        (∀ r ∈ Set.Ico t exitT, S.dStar < dCoord (odeTraj t x a r)) ∧
        (∀ r ∈ Set.Icc t exitT, odeTraj t x a r ∈ spatialDomain S) ∧
        (IsCrossingPhaseYR S tY t x a exitT ∨ IsWaitingPhaseYR S tY t x a exitT)) := by
  have _ := S; rw [IsAdmissiblePhaseYR]

lemma phaseYRCost_def (S : TrafficSignal) (tY : ℝ) (x : StateVec) (t exitT : ℝ) (a : ℝ → ℝ) :
    phaseYRCost S tY x t exitT a =
      (∫ r in t..exitT, runningCost S (odeTraj t x a r) (a r)) +
        phaseGValue S (odeTraj t x a exitT) := by
  have _ := S; rw [phaseYRCost]

lemma phaseYRValue_def (S : TrafficSignal) (tY : ℝ) (x : StateVec) (t : ℝ) :
    phaseYRValue S tY x t =
      sInf {c : ℝ | ∃ a exitT, IsAdmissiblePhaseYR S tY t x a exitT ∧
        c = phaseYRCost S tY x t exitT a} := by
  have _ := S; rw [phaseYRValue]

@[simp, grind =] lemma isCrossingPhaseYR_iff {S : TrafficSignal} {tY t : ℝ} {x : StateVec}
    {a : ℝ → ℝ} {exitT : ℝ} :
    IsCrossingPhaseYR S tY t x a exitT ↔
      (t ≤ tR S tY ∧
        (dCoord (odeTraj t x a (min exitT (tR S tY))) < S.dEll ∨
          (tR S tY ≤ exitT ∧ dCoord (odeTraj t x a (tR S tY)) = S.dEll ∧
            0 < vCoord (odeTraj t x a (tR S tY))))) ∨
      (tR S tY < t ∧ dCoord x < S.dEll) := by
  rw [isCrossingPhaseYR_def]

@[simp, grind =] lemma isWaitingPhaseYR_iff {S : TrafficSignal} {tY t : ℝ} {x : StateVec}
    {a : ℝ → ℝ} {exitT : ℝ} :
    IsWaitingPhaseYR S tY t x a exitT ↔
      ∀ r ∈ Set.Ico (max t (tR S tY)) exitT,
        dAlpha S (vCoord (odeTraj t x a r)) ≤ dCoord (odeTraj t x a r) := by
  rw [isWaitingPhaseYR_def]

@[simp, grind =] lemma isAdmissiblePhaseYR_iff {S : TrafficSignal} {tY t : ℝ} {x : StateVec}
    {a : ℝ → ℝ} {exitT : ℝ} :
    IsAdmissiblePhaseYR S tY t x a exitT ↔
      Measurable a ∧ (∀ s, a s ∈ controlSet S) ∧
        t ≤ exitT ∧ exitT ≤ tG S tY ∧
        (exitT = tG S tY ∨ dCoord (odeTraj t x a exitT) = S.dStar) ∧
        (∀ r ∈ Set.Ico t exitT, S.dStar < dCoord (odeTraj t x a r)) ∧
        (∀ r ∈ Set.Icc t exitT, odeTraj t x a r ∈ spatialDomain S) ∧
        (IsCrossingPhaseYR S tY t x a exitT ∨ IsWaitingPhaseYR S tY t x a exitT) := by
  rw [isAdmissiblePhaseYR_def]

lemma isAdmissiblePhaseYR_mk {S : TrafficSignal} {tY t : ℝ} {x : StateVec}
    {a : ℝ → ℝ} {exitT : ℝ}
    (hm : Measurable a) (hc : ∀ s, a s ∈ controlSet S)
    (hle1 : t ≤ exitT) (hle2 : exitT ≤ tG S tY)
    (hexit : exitT = tG S tY ∨ dCoord (odeTraj t x a exitT) = S.dStar)
    (hpre : ∀ r ∈ Set.Ico t exitT, S.dStar < dCoord (odeTraj t x a r))
    (hsp : ∀ r ∈ Set.Icc t exitT, odeTraj t x a r ∈ spatialDomain S)
    (hbr : IsCrossingPhaseYR S tY t x a exitT ∨ IsWaitingPhaseYR S tY t x a exitT) :
    IsAdmissiblePhaseYR S tY t x a exitT :=
  isAdmissiblePhaseYR_iff.mpr ⟨hm, hc, hle1, hle2, hexit, hpre, hsp, hbr⟩

@[simp, grind =] lemma phaseYRCost_apply (S : TrafficSignal) (tY : ℝ) (x : StateVec)
    (t exitT : ℝ) (a : ℝ → ℝ) :
    phaseYRCost S tY x t exitT a =
      (∫ r in t..exitT, runningCost S (odeTraj t x a r) (a r)) +
        phaseGValue S (odeTraj t x a exitT) := by
  rw [phaseYRCost]

/-- Decomposes `∫ runningCost` along a spliced control `if s < t₁ then a₁ s else a₂ s`. -/
theorem integral_runningCost_splice {S : TrafficSignal} {t t₁ t₂ : ℝ} (ht₁ : t ≤ t₁)
    (ht₂ : t₁ ≤ t₂) (x z : StateVec) {a₁ a₂ : ℝ → ℝ}
    (ha₁_m : Measurable a₁) (ha₂_m : Measurable a₂)
    (ha₁_c : ∀ s, a₁ s ∈ controlSet S) (ha₂_c : ∀ s, a₂ s ∈ controlSet S) :
    ∫ r in t..t₂, runningCost S (odeTraj t x (fun s ↦ if s < t₁ then a₁ s else a₂ s) r)
        (if r < t₁ then a₁ r else a₂ r) =
      (∫ r in t..t₁, runningCost S (odeTraj t x a₁ r) (a₁ r)) +
        ∫ r in t₁..t₂, runningCost S (odeTraj t₁ z a₂ r) (a₂ r) := by
  obtain ⟨hm, hc, _, _⟩ := odeTraj_splice ht₁ ha₁_m ha₂_m ha₁_c ha₂_c (x := x)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_runningCost (t := t) (x := x) hm hc t t₁)
    (intervalIntegrable_runningCost (t := t) (x := x) hm hc t₁ t₂)]
  congr 1
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t₁)] with s hs₁ hs
    rw [Set.uIoc_of_le ht₁] at hs
    simp only [runningCost_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.lt_of_ne hs₁) h]
  · refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    rw [Set.uIoc_of_le ht₂] at hs
    simp only [runningCost_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1.le)]

lemma integral_runningCost_step_zero {S : TrafficSignal} {t tSw tEnd c : ℝ}
    (h1 : t ≤ tSw) (h2 : tSw ≤ tEnd) (hc_mem : c ∈ controlSet S) (x : StateVec) :
    ∫ r in t..tEnd, runningCost S
        (odeTraj t x (fun s ↦ if s < tSw then c else 0) r)
        (if r < tSw then c else 0) =
      (S.c1 * max c 0 + S.c2 * c ^ 2) * (tSw - t) + S.c3 * (tEnd - t) := by
  rw [integral_runningCost_splice h1 h2 x x measurable_const measurable_const
    (fun _ ↦ hc_mem) (fun _ ↦ zero_mem_controlSet S)]
  simp only [runningCost_apply, intervalIntegral.integral_const, smul_eq_mul, max_self, mul_zero,
    zero_pow (by decide : 2 ≠ 0), zero_add]
  ring

theorem phaseYRCost_nonneg {S : TrafficSignal} {tY : ℝ} {x : StateVec} {t exitT : ℝ}
    (hle : t ≤ exitT) (a : ℝ → ℝ) :
    0 ≤ phaseYRCost S tY x t exitT a := by
  rw [phaseYRCost_apply]
  exact add_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ runningCost_nonneg S _ _)
    (phaseGValue_nonneg S _)

theorem phaseYRValue_nonneg (S : TrafficSignal) (tY : ℝ) (x : StateVec) (t : ℝ) :
    0 ≤ phaseYRValue S tY x t := by
  rw [phaseYRValue_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨a, exitT, hadm, rfl⟩
  exact phaseYRCost_nonneg hadm.2.2.1 a

theorem phaseYRValue_le_of_admissible {S : TrafficSignal} {tY t : ℝ} {x : StateVec}
    {a : ℝ → ℝ} {exitT : ℝ} (hadm : IsAdmissiblePhaseYR S tY t x a exitT) :
    phaseYRValue S tY x t ≤ phaseYRCost S tY x t exitT a := by
  rw [phaseYRValue_def]
  refine csInf_le ⟨0, ?_⟩ ⟨a, exitT, hadm, rfl⟩
  rintro _ ⟨a', exitT', hadm', rfl⟩
  exact phaseYRCost_nonneg hadm'.2.2.1 a'

/-- Minimum travel-time lower bound on Phase $G$: `c₃ (d - d*) / v̄ ≤ phaseGValue S x`. -/
theorem phaseGValue_ge_minTimeCost {S : TrafficSignal} {x : StateVec}
    (hx : x ∈ spatialDomain S) :
    S.c3 * ((dCoord x - S.dStar) / S.vBar) ≤ phaseGValue S x := by
  obtain ⟨a₀, T₀, hadm₀⟩ := admissiblePhaseG_nonempty_of_mem_spatialDomain hx 0
  rw [phaseGValue_def]
  refine le_csInf ⟨phaseGCost S x 0 T₀ a₀, a₀, T₀, hadm₀, rfl⟩ ?_
  rintro _ ⟨a, T, hadm, rfl⟩
  rcases isAdmissiblePhaseG_iff.mp hadm with ⟨ha_m, ha_c, hT_nn, hsp, hhit, _⟩
  have hv_cont := continuous_odeVel_of_bounded ha_m (control_norm_bound ha_c)
    (t := 0) (v₀ := vCoord x)
  have hint_le : ∫ s in (0 : ℝ)..T, odeVel 0 (vCoord x) a s ≤ S.vBar * T := by
    have h1 := intervalIntegral.integral_mono_on hT_nn
      (hv_cont.intervalIntegrable (μ := volume) 0 T) intervalIntegrable_const
      fun s hs ↦ by simpa using (mem_spatialDomain_iff.mp (hsp s hs)).2.2
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
  have hd_hit : dCoord x - ∫ s in (0 : ℝ)..T, odeVel 0 (vCoord x) a s = S.dStar := by
    simpa [dCoord_odeTraj, odePos_def] using hhit
  have hT_ge : (dCoord x - S.dStar) / S.vBar ≤ T := (div_le_iff₀ S.vBar_pos).mpr (by linarith)
  have hcost_ge : S.c3 * T ≤ phaseGCost S x 0 T a := by
    rw [phaseGCost_apply]
    have h1 := intervalIntegral.integral_mono_on hT_nn intervalIntegrable_const
      (intervalIntegrable_runningCost (t := 0) (x := x) ha_m ha_c 0 T)
      fun s _ ↦ c3_le_runningCost S (odeTraj 0 x a s) (a s)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
  exact (mul_le_mul_of_nonneg_left hT_ge S.c3_nonneg).trans hcost_ge

/-- Terminal condition $u(\x, T_G) = q(\x)$ at the start of Phase $G$
(`problem_formulation.tex:116`). -/
theorem phaseYRValue_tG (S : TrafficSignal) (tY : ℝ) {x : StateVec}
    (hx : x ∈ spatialDomain S) :
    phaseYRValue S tY x (tG S tY) = phaseGValue S x := by
  have hadm₀ : IsAdmissiblePhaseYR S tY (tG S tY) x (fun _ ↦ 0) (tG S tY) :=
    ⟨measurable_const, fun _ ↦ zero_mem_controlSet S, le_rfl, le_rfl, Or.inl rfl,
      fun _ hr ↦ by linarith [hr.1, hr.2],
      fun r hr ↦ by rw [le_antisymm hr.2 hr.1, odeTraj_self]; exact hx,
      Or.inr (isWaitingPhaseYR_iff.mpr fun _ hr ↦ by
        linarith [hr.1, hr.2, le_max_left (tG S tY) (tR S tY)])⟩
  refine le_antisymm (by simpa [phaseYRCost_apply, odeTraj_self] using
    phaseYRValue_le_of_admissible hadm₀) ?_
  rw [phaseYRValue_def]
  refine le_csInf ⟨_, _, _, hadm₀, rfl⟩ ?_
  rintro _ ⟨a, exitT, hadm, rfl⟩
  rcases le_antisymm hadm.2.2.2.1 hadm.2.2.1 with rfl
  simp [phaseYRCost_apply, odeTraj_self]

/-- Target boundary condition $u(d^*, v, t) = 0$ for $t \le T_G$ and $x \in \mathrm{spatialDomain}$
with $d = d^*$. -/
theorem phaseYRValue_target_eq_zero {S : TrafficSignal} {tY t : ℝ} (ht : t ≤ tG S tY)
    {x : StateVec} (hx : x ∈ spatialDomain S) (hd : dCoord x = S.dStar) :
    phaseYRValue S tY x t = 0 := by
  have hcross : IsCrossingPhaseYR S tY t x (fun _ ↦ 0) t := by
    rw [isCrossingPhaseYR_iff]
    by_cases htR : t ≤ tR S tY
    · exact Or.inl ⟨htR, Or.inl (by rw [min_eq_left htR, odeTraj_self, hd]; exact S.dStar_lt_dEll)⟩
    · exact Or.inr ⟨lt_of_not_ge htR, hd ▸ S.dStar_lt_dEll⟩
  have hadm : IsAdmissiblePhaseYR S tY t x (fun _ ↦ 0) t :=
    ⟨measurable_const, fun _ ↦ zero_mem_controlSet S, le_rfl, ht, Or.inr (by simp [hd]),
      fun _ hr ↦ by linarith [hr.1, hr.2],
      fun r hr ↦ by rw [le_antisymm hr.2 hr.1, odeTraj_self]; exact hx, Or.inl hcross⟩
  refine le_antisymm ?_ (phaseYRValue_nonneg S tY x t)
  simpa [phaseYRCost_apply, odeTraj_self, phaseGValue_target_eq_zero hd] using
    phaseYRValue_le_of_admissible hadm

/-- Simultaneous shift of $T_Y$ and $t$ by $h$ leaves `phaseYRValue` invariant:
$u_{T_Y + h}(\x, t + h) = u_{T_Y}(\x, t)$ (`opt_driving_under_uncert.tex:8`). -/
theorem phaseYRValue_shift_tY (S : TrafficSignal) (tY t h : ℝ) (x : StateVec) :
    phaseYRValue S (tY + h) x (t + h) = phaseYRValue S tY x t := by
  have hfwd : ∀ u δ (b : ℝ → ℝ) exitT (k : ℝ),
      IsAdmissiblePhaseYR S u δ x b exitT →
        IsAdmissiblePhaseYR S (u + k) (δ + k) x (fun s ↦ b (s - k)) (exitT + k) ∧
        phaseYRCost S (u + k) x (δ + k) (exitT + k) (fun s ↦ b (s - k)) =
          phaseYRCost S u x δ exitT b := by
    intro u δ b exitT k hadm
    have htraj : ∀ r, odeTraj (δ + k) x (fun s ↦ b (s - k)) r = odeTraj δ x b (r - k) := fun r ↦ by
      simpa [sub_add_cancel] using odeTraj_shift δ k (r - k) x b
    have htR_k : tR S (u + k) = tR S u + k := by simp [tR_apply]; ring
    have htG_k : tG S (u + k) = tG S u + k := by simp [tG_apply]; ring
    rcases isAdmissiblePhaseYR_iff.mp hadm with
      ⟨hb_meas, hb_mem, hle1, hle2, hexit, hgt, hsp, hbranch⟩
    refine ⟨isAdmissiblePhaseYR_iff.mpr ⟨hb_meas.comp (measurable_id.sub_const k),
      fun s ↦ hb_mem (s - k), by linarith, by rw [htG_k]; linarith, ?_,
      fun r hr ↦ htraj r ▸ hgt (r - k) ⟨by linarith [hr.1], by linarith [hr.2]⟩,
      fun r hr ↦ htraj r ▸ hsp (r - k) ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩, ?_⟩
    · rcases hexit with rfl | hd
      · exact Or.inl htG_k.symm
      · exact Or.inr (by rw [htraj, add_sub_cancel_right]; exact hd)
    · rcases hbranch with hcr | hwt
      · refine Or.inl (isCrossingPhaseYR_iff.mpr ?_)
        rcases isCrossingPhaseYR_iff.mp hcr with ⟨ht1, hsub⟩ | ⟨ht1, hd⟩
        · refine Or.inl ⟨by rw [htR_k]; linarith, ?_⟩
          rcases hsub with hmin | ⟨hleR, hdR, hvR⟩
          · exact Or.inl (by rw [htR_k, min_add_add_right, htraj, add_sub_cancel_right]; exact hmin)
          · exact Or.inr ⟨by rw [htR_k]; linarith,
              by rw [htR_k, htraj, add_sub_cancel_right]; exact hdR,
              by rw [htR_k, htraj, add_sub_cancel_right]; exact hvR⟩
        · exact Or.inr ⟨by rw [htR_k]; linarith, hd⟩
      · refine Or.inr (isWaitingPhaseYR_iff.mpr fun r hr ↦ ?_)
        rw [htR_k, max_add_add_right] at hr
        rw [htraj]
        exact isWaitingPhaseYR_iff.mp hwt (r - k) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · rw [phaseYRCost_apply, phaseYRCost_apply, htraj (exitT + k), add_sub_cancel_right]
      congr 1
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun s ↦ runningCost S (odeTraj δ x b s) (b s)) k (a := δ + k) (b := exitT + k)
      have heq : (∫ s in (δ + k)..(exitT + k), runningCost S x (b (s - k))) =
          ∫ s in δ..exitT, runningCost S x (b s) := by
        simpa [add_sub_cancel_right, runningCost_apply] using hcomp
      simpa [runningCost_apply] using heq
  have hset : {c : ℝ | ∃ a exitT, IsAdmissiblePhaseYR S (tY + h) (t + h) x a exitT ∧
      c = phaseYRCost S (tY + h) x (t + h) exitT a} =
    {c : ℝ | ∃ a exitT, IsAdmissiblePhaseYR S tY t x a exitT ∧
      c = phaseYRCost S tY x t exitT a} := by
    ext c; constructor
    · rintro ⟨a, exitT, hadm, rfl⟩
      obtain ⟨hadm', hcost'⟩ := hfwd (tY + h) (t + h) a exitT (-h) hadm
      simp only [add_neg_cancel_right] at hadm' hcost'
      exact ⟨_, _, hadm', hcost'.symm⟩
    · rintro ⟨a, exitT, hadm, rfl⟩
      obtain ⟨hadm', hcost'⟩ := hfwd tY t a exitT h hadm
      exact ⟨_, _, hadm', hcost'.symm⟩
  rw [phaseYRValue_def, phaseYRValue_def, hset]

private lemma phaseYRValue_eq_phaseGValue_of_unconstrained_crossing {S : TrafficSignal}
    {tY t : ℝ} (ht_hi : t ≤ tG S tY) {x : StateVec} (hx : x ∈ spatialDomain S)
    (hcross_all : ∀ a exitT, Measurable a → (∀ s, a s ∈ controlSet S) →
      t ≤ exitT → exitT ≤ tG S tY →
      (exitT = tG S tY ∨ dCoord (odeTraj t x a exitT) = S.dStar) →
      (∀ r ∈ Set.Icc t exitT, odeTraj t x a r ∈ spatialDomain S) →
      IsCrossingPhaseYR S tY t x a exitT) :
    phaseYRValue S tY x t = phaseGValue S x := by
  have hbddG : ∀ s z, BddBelow {c : ℝ | ∃ b T, IsAdmissiblePhaseG S s z b T ∧
      c = phaseGCost S z s T b} := fun s z ↦
    ⟨0, fun _ ⟨b, _, hb, hc⟩ ↦ hc ▸ phaseGCost_nonneg (isAdmissiblePhaseG_iff.mp hb).2.2.1 b⟩
  obtain ⟨aG₀, TG₀, hadmG₀⟩ := admissiblePhaseG_nonempty_of_mem_spatialDomain hx t
  have hto_YR : ∀ a T, IsAdmissiblePhaseG S t x a T →
      ∃ exitT, IsAdmissiblePhaseYR S tY t x a exitT ∧
        phaseYRCost S tY x t exitT a ≤ phaseGCost S x t T a := by
    intro a T hadmG
    rcases isAdmissiblePhaseG_iff.mp hadmG with ⟨ha_m, ha_c, htT, hspG, hhitG, hpreG⟩
    by_cases hTG : T ≤ tG S tY
    · refine ⟨T, ⟨ha_m, ha_c, htT, hTG, Or.inr hhitG, hpreG, hspG,
        Or.inl (hcross_all a T ha_m ha_c htT hTG (Or.inr hhitG) hspG)⟩, ?_⟩
      rw [phaseYRCost_apply, phaseGValue_target_eq_zero hhitG, add_zero, phaseGCost_apply]
    · push Not at hTG
      have hsp_cut : ∀ r ∈ Set.Icc t (tG S tY), odeTraj t x a r ∈ spatialDomain S :=
        fun r hr ↦ hspG r ⟨hr.1, hr.2.trans hTG.le⟩
      have hex : IsAdmissiblePhaseYR S tY t x a (tG S tY) :=
        ⟨ha_m, ha_c, ht_hi, le_rfl, Or.inl rfl,
          fun r hr ↦ hpreG r ⟨hr.1, hr.2.trans hTG⟩, hsp_cut,
          Or.inl (hcross_all a (tG S tY) ha_m ha_c ht_hi le_rfl (Or.inl rfl) hsp_cut)⟩
      have htail_adm : IsAdmissiblePhaseG S (tG S tY) (odeTraj t x a (tG S tY)) a T :=
        isAdmissiblePhaseG_iff.mpr ⟨ha_m, ha_c, hTG.le,
          fun r hr ↦ (odeTraj_concat ha_m ha_c).symm ▸ hspG r ⟨ht_hi.trans hr.1, hr.2⟩,
          (odeTraj_concat ha_m ha_c).symm ▸ hhitG,
          fun r hr ↦ (odeTraj_concat ha_m ha_c).symm ▸ hpreG r ⟨ht_hi.trans hr.1, hr.2⟩⟩
      have hq_le : phaseGValue S (odeTraj t x a (tG S tY)) ≤
          phaseGCost S (odeTraj t x a (tG S tY)) (tG S tY) T a := by
        rw [phaseGValue_eq_sInf_at S _ (tG S tY)]
        exact csInf_le (hbddG _ _) ⟨a, T, htail_adm, rfl⟩
      have hsplit : phaseGCost S x t T a =
          (∫ r in t..(tG S tY), runningCost S (odeTraj t x a r) (a r)) +
            phaseGCost S (odeTraj t x a (tG S tY)) (tG S tY) T a := by
        rw [phaseGCost_apply, phaseGCost_apply,
          ← intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_runningCost (t := t) (x := x) ha_m ha_c t (tG S tY))
            (intervalIntegrable_runningCost (t := t) (x := x) ha_m ha_c (tG S tY) T)]
        simp [runningCost_apply]
      exact ⟨tG S tY, hex, by rw [phaseYRCost_apply, hsplit]; linarith⟩
  obtain ⟨exit₀, hadmYR₀, _⟩ := hto_YR aG₀ TG₀ hadmG₀
  refine le_antisymm ?_ ?_
  · rw [phaseGValue_eq_sInf_at S x t]
    refine le_csInf ⟨phaseGCost S x t TG₀ aG₀, aG₀, TG₀, hadmG₀, rfl⟩ ?_
    rintro _ ⟨a, T, hadmG, rfl⟩
    obtain ⟨exitT, hadmYR, hle⟩ := hto_YR a T hadmG
    exact (phaseYRValue_le_of_admissible hadmYR).trans hle
  · rw [phaseYRValue_def]
    refine le_csInf ⟨phaseYRCost S tY x t exit₀ aG₀, aG₀, exit₀, hadmYR₀, rfl⟩ ?_
    rintro _ ⟨a, exitT, hadm, rfl⟩
    rcases isAdmissiblePhaseYR_iff.mp hadm with ⟨ha_m, ha_c, hle1, _, hexit, hpre, hsp, _⟩
    by_cases hhit : dCoord (odeTraj t x a exitT) = S.dStar
    · have hadmG : IsAdmissiblePhaseG S t x a exitT :=
        isAdmissiblePhaseG_iff.mpr ⟨ha_m, ha_c, hle1, hsp, hhit, hpre⟩
      rw [phaseYRCost_apply, phaseGValue_target_eq_zero hhit, add_zero, ← phaseGCost_apply,
        phaseGValue_eq_sInf_at S x t]
      exact csInf_le (hbddG _ _) ⟨a, exitT, hadmG, rfl⟩
    · rcases hexit.resolve_right hhit with rfl
      rw [le_iff_forall_pos_lt_add]
      intro ε hε
      let xG := odeTraj t x a (tG S tY)
      obtain ⟨a_t0, T_t0, hadm_t0⟩ :=
        admissiblePhaseG_nonempty_of_mem_spatialDomain (hsp (tG S tY) ⟨hle1, le_rfl⟩) (tG S tY)
      have hne : {c : ℝ | ∃ b T, IsAdmissiblePhaseG S (tG S tY) xG b T ∧
          c = phaseGCost S xG (tG S tY) T b}.Nonempty := ⟨_, a_t0, T_t0, hadm_t0, rfl⟩
      have hlt_inf : sInf {c : ℝ | ∃ b T, IsAdmissiblePhaseG S (tG S tY) xG b T ∧
          c = phaseGCost S xG (tG S tY) T b} < phaseGValue S xG + ε := by
        rw [← phaseGValue_eq_sInf_at S xG (tG S tY)]; exact lt_add_of_pos_right _ hε
      obtain ⟨_, ⟨a₁, T₁, hadm₁, rfl⟩, hlt₁⟩ := (csInf_lt_iff (hbddG _ _) hne).mp hlt_inf
      rcases isAdmissiblePhaseG_iff.mp hadm₁ with ⟨ha₁_m, ha₁_c, hleG₁, hsp₁, hhit₁, hpre₁⟩
      obtain ⟨hsp_m, hsp_c, hsp_1, hsp_2⟩ :=
        odeTraj_splice hle1 ha_m ha₁_m ha_c ha₁_c (x := x)
      let a_comb : ℝ → ℝ := fun s ↦ if s < tG S tY then a s else a₁ s
      have hadm_comb : IsAdmissiblePhaseG S t x a_comb T₁ :=
        isAdmissiblePhaseG_iff.mpr ⟨hsp_m, hsp_c, hle1.trans hleG₁,
          fun r hr ↦ by
            by_cases hrG : r ≤ tG S tY
            · dsimp only [a_comb]; rw [hsp_1 r ⟨hr.1, hrG⟩]; exact hsp r ⟨hr.1, hrG⟩
            · dsimp only [a_comb]; rw [hsp_2 r (le_of_not_ge hrG)]
              exact hsp₁ r ⟨le_of_not_ge hrG, hr.2⟩,
          by dsimp only [a_comb]; rw [hsp_2 T₁ hleG₁]; exact hhit₁,
          fun r hr ↦ by
            by_cases hrG : r < tG S tY
            · dsimp only [a_comb]; rw [hsp_1 r ⟨hr.1, hrG.le⟩]; exact hpre r ⟨hr.1, hrG⟩
            · dsimp only [a_comb]; rw [hsp_2 r (not_lt.mp hrG)]
              exact hpre₁ r ⟨not_lt.mp hrG, hr.2⟩⟩
      have hq_le : phaseGValue S x ≤ phaseGCost S x t T₁ a_comb := by
        rw [phaseGValue_eq_sInf_at S x t]
        exact csInf_le (hbddG _ _) ⟨a_comb, T₁, hadm_comb, rfl⟩
      have hcost_comb : phaseGCost S x t T₁ a_comb =
          (∫ r in t..(tG S tY), runningCost S (odeTraj t x a r) (a r)) +
            phaseGCost S xG (tG S tY) T₁ a₁ := by
        rw [phaseGCost_apply, phaseGCost_apply]
        exact integral_runningCost_splice hle1 hleG₁ x xG ha_m ha₁_m ha_c ha₁_c
      rw [phaseYRCost_apply]
      linarith [hq_le, hcost_comb, hlt₁]

/-- **Example 2 Downstream Equivalence (`examples.tex:37`)**: beyond the traffic light
($d < d_\ell$), during the red phase $t \in [T_R, T_G]$, $u(\x, t) = q(\x)$. -/
theorem phaseYRValue_downstream_eq_phaseGValue {S : TrafficSignal} {tY t : ℝ}
    (ht : t ∈ Set.Icc (tR S tY) (tG S tY)) {x : StateVec} (hx : x ∈ spatialDomain S)
    (hd : dCoord x < S.dEll) :
    phaseYRValue S tY x t = phaseGValue S x := by
  refine phaseYRValue_eq_phaseGValue_of_unconstrained_crossing ht.2 hx
    fun a exitT _ _ hle1 _ _ _ ↦ isCrossingPhaseYR_iff.mpr ?_
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · exact Or.inl ⟨le_rfl, Or.inl (by rw [min_eq_right hle1, odeTraj_self]; exact hd)⟩
  · exact Or.inr ⟨hgt, hd⟩

/-- At $t = T_R$ on $d = d_\ell$ with $v > 0$, $u((d_\ell, v), T_R) = q(d_\ell, v)$. -/
theorem phaseYRValue_at_tR_dEll_pos_vel {S : TrafficSignal} (tY : ℝ) {v : ℝ}
    (hv : v ∈ Set.Ioc 0 S.vBar) :
    phaseYRValue S tY (stateVec S.dEll v) (tR S tY) = phaseGValue S (stateVec S.dEll v) := by
  have hx : stateVec S.dEll v ∈ spatialDomain S := by
    simp [S.dStar_lt_dEll.le, S.dEll_lt_dBar.le, hv.1.le, hv.2]
  refine phaseYRValue_eq_phaseGValue_of_unconstrained_crossing (tR_lt_tG S tY).le hx
    fun a exitT _ _ hle1 _ _ _ ↦ isCrossingPhaseYR_iff.mpr ?_
  exact Or.inl ⟨le_rfl, Or.inr ⟨hle1, by simp, by simpa using hv.1⟩⟩

/-- Uniform upper bound constant for `phaseYRValue S tY` across feasible states on $[T_Y, T_G]$. -/
def phaseYRUniformBound (S : TrafficSignal) : ℝ :=
  (S.c1 * S.beta + S.c2 * (max S.alpha S.beta) ^ 2 + S.c3) * (S.DY + S.DR) +
    phaseGUniformBound S

lemma phaseYRUniformBound_def (S : TrafficSignal) :
    phaseYRUniformBound S =
      (S.c1 * S.beta + S.c2 * (max S.alpha S.beta) ^ 2 + S.c3) * (S.DY + S.DR) +
        phaseGUniformBound S := by
  have _ := S; rw [phaseYRUniformBound]

private lemma runningCost_le_phaseYRRate (S : TrafficSignal) (x : StateVec) {a : ℝ}
    (ha : a ∈ controlSet S) :
    runningCost S x a ≤ S.c1 * S.beta + S.c2 * (max S.alpha S.beta) ^ 2 + S.c3 := by
  rcases mem_controlSet_iff.mp ha with ⟨ha_lo, ha_hi⟩
  rw [runningCost_apply]
  have hmax : max a 0 ≤ S.beta := max_le ha_hi S.beta_pos.le
  have hbm : 0 ≤ max S.alpha S.beta := S.alpha_pos.le.trans (le_max_left _ _)
  have habs : |a| ≤ max S.alpha S.beta := abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ha_lo, ha_hi.trans (le_max_right _ _)⟩
  have hsq : a ^ 2 ≤ (max S.alpha S.beta) ^ 2 := by nlinarith [abs_le.mp habs, hbm]
  linarith [mul_le_mul_of_nonneg_left hmax S.c1_nonneg,
    mul_le_mul_of_nonneg_left hsq S.c2_nonneg]

lemma phaseYRValue_le_uniformBound_of_admissible {S : TrafficSignal} {tY t exitT : ℝ}
    (ht : tY ≤ t) {x : StateVec} {a : ℝ → ℝ} (hadm : IsAdmissiblePhaseYR S tY t x a exitT) :
    phaseYRValue S tY x t ≤ phaseYRUniformBound S := by
  rcases isAdmissiblePhaseYR_iff.mp hadm with ⟨ha_m, ha_c, hle1, hle2, _, _, hsp, _⟩
  refine (phaseYRValue_le_of_admissible hadm).trans ?_
  rw [phaseYRCost_apply, phaseYRUniformBound_def]
  have hK_nn : 0 ≤ S.c1 * S.beta + S.c2 * (max S.alpha S.beta) ^ 2 + S.c3 := by
    have := S.c1_nonneg; have := S.c2_nonneg; have := S.c3_nonneg; have := S.beta_pos; positivity
  have h1 := intervalIntegral.integral_mono_on hle1
    (intervalIntegrable_runningCost (t := t) (x := x) ha_m ha_c t exitT) intervalIntegrable_const
    fun s _ ↦ runningCost_le_phaseYRRate S (odeTraj t x a s) (ha_c s)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1
  have hlen : exitT - t ≤ S.DY + S.DR := by rw [tG_apply] at hle2; linarith
  exact add_le_add (h1.trans (mul_le_mul_of_nonneg_left hlen hK_nn))
    (phaseGValue_le_uniformBound (hsp exitT ⟨hle1, le_rfl⟩))

/-- Every state in `spatialDomain S` at or upstream of `dAlpha` admits `brakingControl` as a
feasible waiting trajectory on `[t, T_G]`, bounding `phaseYRValue` by `phaseYRUniformBound S`. -/
theorem admissiblePhaseYR_waiting_of_dAlpha_le {S : TrafficSignal} {tY t : ℝ}
    (ht : t ∈ Set.Icc tY (tG S tY)) {x : StateVec} (hx : x ∈ spatialDomain S)
    (hd : dAlpha S (vCoord x) ≤ dCoord x) :
    IsAdmissiblePhaseYR S tY t x (brakingControl S t (vCoord x)) (tG S tY) ∧
      phaseYRValue S tY x t ≤ phaseYRUniformBound S := by
  rcases mem_spatialDomain_iff.mp hx with ⟨⟨_, hd_hi⟩, ⟨hv_lo, hv_hi⟩⟩
  have hphi_ge := (dAlpha_le_dCoord_iff_dEll_le_phiAlpha S x).mp hd
  obtain ⟨h1, h2, hphi_eq⟩ := odeTraj_brakingControl_eq (S := S) (t := t) hv_lo
  let aB := brakingControl S t (vCoord x)
  have haB_m : Measurable aB := measurable_brakingControl S t (vCoord x)
  have haB_c : ∀ s, aB s ∈ controlSet S := brakingControl_mem_controlSet S t (vCoord x)
  have hv_sp : ∀ r, t ≤ r → vCoord (odeTraj t x aB r) ∈ Set.Icc 0 S.vBar := fun r htr ↦ by
    by_cases hrt : r ≤ t + vCoord x / S.alpha
    · rw [h1 r ⟨htr, hrt⟩, vCoord_stateVec]
      have hnn : 0 ≤ S.alpha * (r - t) := mul_nonneg S.alpha_pos.le (sub_nonneg.mpr htr)
      have hle : S.alpha * (r - t) ≤ vCoord x := by
        calc S.alpha * (r - t) ≤ S.alpha * (vCoord x / S.alpha) :=
            mul_le_mul_of_nonneg_left (by linarith) S.alpha_pos.le
          _ = vCoord x := mul_div_cancel₀ _ S.alpha_pos.ne'
      exact ⟨by linarith, by linarith⟩
    · rw [h2 r (le_of_not_ge hrt), vCoord_stateVec]; exact ⟨le_rfl, S.vBar_pos.le⟩
  have hd_alpha : ∀ r, t ≤ r →
      dAlpha S (vCoord (odeTraj t x aB r)) ≤ dCoord (odeTraj t x aB r) := fun r htr ↦ by
    rw [dAlpha_le_dCoord_iff_dEll_le_phiAlpha, hphi_eq r htr]; exact hphi_ge
  have hsp : ∀ r ∈ Set.Icc t (tG S tY), odeTraj t x aB r ∈ spatialDomain S := fun r hr ↦ by
    have hlo : S.dStar < dCoord (odeTraj t x aB r) :=
      S.dStar_lt_dEll.trans_le ((dEll_le_dAlpha S _).trans (hd_alpha r hr.1))
    have hant := odePos_antitoneOn haB_m haB_c (t := t) (t₁ := t) (t₂ := tG S tY) (x := x)
      (fun s hs ↦ (hv_sp s hs.1).1) ⟨le_rfl, ht.2⟩ hr hr.1
    rw [odeTraj_self] at hant
    exact mem_spatialDomain_iff.mpr ⟨⟨hlo.le, hant.trans hd_hi⟩, hv_sp r hr.1⟩
  have hadm : IsAdmissiblePhaseYR S tY t x aB (tG S tY) :=
    ⟨haB_m, haB_c, ht.2, le_rfl, Or.inl rfl,
      fun r hr ↦ S.dStar_lt_dEll.trans_le ((dEll_le_dAlpha S _).trans (hd_alpha r hr.1)),
      hsp, Or.inr (isWaitingPhaseYR_iff.mpr fun r hr ↦ hd_alpha r ((le_max_left _ _).trans hr.1))⟩
  exact ⟨hadm, phaseYRValue_le_uniformBound_of_admissible ht.1 hadm⟩

/-- Every state in `spatialDomain S` with `t ∈ [T_Y, T_R)` and `d ≤ dBeta(v, t)` admits an
admissible crossing trajectory with `phaseYRValue` bounded by `phaseYRUniformBound S`. -/
theorem admissiblePhaseYR_crossing_of_le_dBeta {S : TrafficSignal} {tY t : ℝ}
    (ht : t ∈ Set.Ico tY (tR S tY)) {x : StateVec} (hx : x ∈ spatialDomain S)
    (hd : dCoord x ≤ dBeta S tY (vCoord x) t) :
    (∃ a exitT, IsAdmissiblePhaseYR S tY t x a exitT) ∧
      phaseYRValue S tY x t ≤ phaseYRUniformBound S := by
  rcases mem_spatialDomain_iff.mp hx with ⟨⟨hd_lo, hd_hi⟩, hv⟩
  obtain ⟨hv_aY, hend_aY, _⟩ :=
    odeTraj_yellowAccelControl_properties (S := S) (tY := tY) (d₀ := dCoord x) ht.2.le hv
  rw [stateVec_eta] at hv_aY hend_aY
  let aY := yellowAccelControl S tY t (vCoord x)
  have haY_m : Measurable aY := measurable_yellowAccelControl S tY t (vCoord x)
  have haY_c : ∀ s, aY s ∈ controlSet S := yellowAccelControl_mem_controlSet S tY t (vCoord x)
  let d_fn : ℝ → ℝ := fun s ↦ dCoord (odeTraj t x aY s)
  have hd_cont : Continuous d_fn :=
    continuous_dCoord.comp (continuous_odeTraj_of_mem_controlSet haY_m haY_c)
  by_cases hhit_early : d_fn (tR S tY) ≤ S.dStar
  · let H : Set ℝ := {s ∈ Set.Icc t (tR S tY) | d_fn s = S.dStar}
    have hH_ne : H.Nonempty := by
      obtain ⟨s, hs_Icc, hs_eq⟩ := intermediate_value_Icc' ht.2.le hd_cont.continuousOn
        ⟨hhit_early, by simpa [d_fn, odeTraj_self] using hd_lo⟩
      exact ⟨s, hs_Icc, hs_eq⟩
    obtain ⟨T₁, ⟨hT₁_Icc, hT₁_eq⟩, hT₁_lb⟩ :=
      (isCompact_Icc.inter_right (isClosed_eq hd_cont continuous_const)).exists_isLeast hH_ne
    have hpre : ∀ r ∈ Set.Ico t T₁, S.dStar < d_fn r := fun r hr ↦ by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact absurd (hT₁_lb ⟨⟨hr.1, hr.2.le.trans hT₁_Icc.2⟩, heq⟩) (not_le.mpr hr.2)
      · obtain ⟨u, hu_Icc, hu_eq⟩ := intermediate_value_Icc' hr.1 hd_cont.continuousOn
          ⟨hlt.le, by simpa [d_fn, odeTraj_self] using hd_lo⟩
        exact absurd (hT₁_lb ⟨⟨hu_Icc.1, (hu_Icc.2.trans hr.2.le).trans hT₁_Icc.2⟩, hu_eq⟩)
          (not_le.mpr (lt_of_le_of_lt hu_Icc.2 hr.2))
    have hsp : ∀ r ∈ Set.Icc t T₁, odeTraj t x aY r ∈ spatialDomain S := fun r hr ↦ by
      have hrR : r ∈ Set.Icc t (tR S tY) := ⟨hr.1, hr.2.trans hT₁_Icc.2⟩
      have hlo : S.dStar ≤ d_fn r := by
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · exact hT₁_eq.ge
        · exact (hpre r ⟨hr.1, hlt⟩).le
      have hant := odePos_antitoneOn haY_m haY_c (t := t) (t₁ := t) (t₂ := tR S tY) (x := x)
        (fun s hs ↦ (hv_aY s hs).1) ⟨le_rfl, ht.2.le⟩ hrR hr.1
      rw [odeTraj_self] at hant
      exact mem_spatialDomain_iff.mpr ⟨⟨hlo, hant.trans hd_hi⟩, hv_aY r hrR⟩
    have hadm : IsAdmissiblePhaseYR S tY t x aY T₁ :=
      ⟨haY_m, haY_c, hT₁_Icc.1, hT₁_Icc.2.trans (tR_lt_tG S tY).le, Or.inr hT₁_eq, hpre, hsp,
        Or.inl (isCrossingPhaseYR_iff.mpr (Or.inl ⟨ht.2.le, Or.inl (by
          rw [min_eq_left hT₁_Icc.2]; exact hT₁_eq.trans_lt S.dStar_lt_dEll)⟩))⟩
    exact ⟨⟨aY, T₁, hadm⟩, phaseYRValue_le_uniformBound_of_admissible ht.1 hadm⟩
  · push Not at hhit_early
    have hsp_Y : ∀ r ∈ Set.Icc t (tR S tY),
        S.dStar < d_fn r ∧ odeTraj t x aY r ∈ spatialDomain S := fun r hr ↦ by
      have hant_lo := odePos_antitoneOn haY_m haY_c (t := t) (t₁ := t) (t₂ := tR S tY) (x := x)
        (fun s hs ↦ (hv_aY s hs).1) hr ⟨ht.2.le, le_rfl⟩ hr.2
      have hant_hi := odePos_antitoneOn haY_m haY_c (t := t) (t₁ := t) (t₂ := tR S tY) (x := x)
        (fun s hs ↦ (hv_aY s hs).1) ⟨le_rfl, ht.2.le⟩ hr hr.1
      rw [odeTraj_self] at hant_hi
      have hgt : S.dStar < d_fn r := hhit_early.trans_le hant_lo
      exact ⟨hgt, mem_spatialDomain_iff.mpr ⟨⟨hgt.le, hant_hi.trans hd_hi⟩, hv_aY r hr⟩⟩
    let xR := odeTraj t x aY (tR S tY)
    have hxR_d_le : dCoord xR ≤ S.dEll := by
      rw [show xR = _ from hend_aY, dCoord_stateVec]; linarith
    have hxR_v_pos : 0 < vCoord xR := by
      rw [show xR = _ from hend_aY, vCoord_stateVec]
      have hsR_pos : 0 < sR S tY t := by rw [sR_apply]; linarith [ht.2]
      exact lt_min S.vBar_pos (by linarith [hv.1, mul_pos S.beta_pos hsR_pos])
    obtain ⟨aG, TG, hadmG, _⟩ :=
      admissiblePhaseG_nonempty_with_bound (hsp_Y (tR S tY) ⟨ht.2.le, le_rfl⟩).2 (tR S tY)
    rcases isAdmissiblePhaseG_iff.mp hadmG with ⟨haG_m, haG_c, htR_TG, hspG, hhitG, hpreG⟩
    obtain ⟨hsp_m, hsp_c, hsp_1, hsp_2⟩ :=
      odeTraj_splice ht.2.le haY_m haG_m haY_c haG_c (x := x)
    let a_comb : ℝ → ℝ := fun s ↦ if s < tR S tY then aY s else aG s
    let exitT := min TG (tG S tY)
    have htR_le_ex : tR S tY ≤ exitT := le_min htR_TG (tR_lt_tG S tY).le
    have hxR_comb : odeTraj t x a_comb (tR S tY) = xR := by
      dsimp only [a_comb, xR]; exact hsp_1 (tR S tY) ⟨ht.2.le, le_rfl⟩
    have hcr : IsCrossingPhaseYR S tY t x a_comb exitT := by
      rw [isCrossingPhaseYR_iff]; refine Or.inl ⟨ht.2.le, ?_⟩
      rcases lt_or_eq_of_le hxR_d_le with hlt | heq
      · exact Or.inl (by rw [min_eq_right htR_le_ex, hxR_comb]; exact hlt)
      · exact Or.inr ⟨htR_le_ex, by rw [hxR_comb]; exact heq, by rw [hxR_comb]; exact hxR_v_pos⟩
    have hadm : IsAdmissiblePhaseYR S tY t x a_comb exitT := by
      refine ⟨hsp_m, hsp_c, ht.2.le.trans htR_le_ex, min_le_right _ _, ?_, ?_, ?_, Or.inl hcr⟩
      · by_cases hTG_le : TG ≤ tG S tY
        · right; dsimp only [a_comb]; rw [show exitT = TG from min_eq_left hTG_le, hsp_2 TG htR_TG]
          exact hhitG
        · exact Or.inl (min_eq_right (le_of_not_ge hTG_le))
      · intro r hr
        by_cases hrR : r ≤ tR S tY
        · dsimp only [a_comb]; rw [hsp_1 r ⟨hr.1, hrR⟩]; exact (hsp_Y r ⟨hr.1, hrR⟩).1
        · dsimp only [a_comb]; rw [hsp_2 r (le_of_not_ge hrR)]
          exact hpreG r ⟨le_of_not_ge hrR, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
      · intro r hr
        by_cases hrR : r ≤ tR S tY
        · dsimp only [a_comb]; rw [hsp_1 r ⟨hr.1, hrR⟩]; exact (hsp_Y r ⟨hr.1, hrR⟩).2
        · dsimp only [a_comb]; rw [hsp_2 r (le_of_not_ge hrR)]
          exact hspG r ⟨le_of_not_ge hrR, hr.2.trans (min_le_left _ _)⟩
    exact ⟨⟨a_comb, exitT, hadm⟩, phaseYRValue_le_uniformBound_of_admissible ht.1 hadm⟩


end Papers.arxiv_2201_04521
