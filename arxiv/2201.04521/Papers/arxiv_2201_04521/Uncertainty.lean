module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Alexander Vladimirsky,
   "Optimal Driving Under Traffic Signal Uncertainty", arXiv:2201.04521v1,
   https://arxiv.org/abs/2201.04521. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2201_04521.NumericsSweeps
public import Papers.arxiv_2201_04521.PhaseYRHJB

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Initial Green Phase $I$ & Uncertain DP

Formalizes Section 3 (`opt_driving_under_uncert.tex:1–76`) of Mallory E. Gaspard and Alexander
Vladimirsky, *"Optimal Driving Under Traffic Signal Uncertainty"* (`arXiv:2201.04521v1`, CC BY 4.0):
the yellow-transition terminal cost $\delta(\x) = u(\x, T_Y)$, deterministic initial green phase
$I$, the two-outcome algebraic expectation decomposition (`n = 2`), general $n$-outcome conditional
probabilities $\hat{p}_i$, the sequential backward value functions $w^i(\x, t)$ satisfying terminal
conditions `eq:term_uncertain`, discontinuous backward-time HJB viscosity solutions
(`eqn:hjb_timedep`), and dynamic programming equivalence with global non-anticipative expected
cost minimization $\inf \mathcal{C}(\x, t, a(\cdot))$.

## Main declarations

* `Papers.arxiv_2201_04521.deltaCost`, `phaseYRValue_tY_eq_deltaCost`,
  `deltaCost_le_uniformBound`: shift-invariant yellow-onset terminal cost $\delta(\x) = u(\x, T_Y)$
  and uniform upper bound under the standing dilemma-free hypothesis $\bar{v} / (2\alpha) < D_Y$.
* `Papers.arxiv_2201_04521.IsAdmissiblePhaseI`, `phaseICost`, `phaseIValue`,
  `detPhaseIGreenValue`, `isDiscontinuousBackwardHJSolutionOnSet_phaseIValue`,
  `isDiscontinuousBackwardHJSolutionOnSet_detPhaseIGreenValue`: finite-horizon green-phase DP
  operator, deterministic initial green value function $w(\x, t)$, and discontinuous HJB theorem.
* `Papers.arxiv_2201_04521.twoOutcomeExpectedCost_eq_split`,
  `twoOutcomeExpectedCost_pmf_eq_split`: exact $n = 2$ algebraic expectation decomposition
  (`opt_driving_under_uncert.tex:33–45`).
* `Papers.arxiv_2201_04521.stage3CondProb_eq_condProb_measure`, `uncertainPhaseIValue`,
  `uncertainPhaseIValue_terminal_of_lt`, `uncertainPhaseIValue_terminal_last`,
  `twoOutcome_uncertainPhaseIValue_eq`,
  `isDiscontinuousBackwardHJSolutionOnSet_uncertainPhaseIValue`: sequential conditional value
  functions $w^i$, terminal conditions `eq:term_uncertain`, and HJB viscosity solutions.
* `Papers.arxiv_2201_04521.IsAdmissibleNonAnticipative`, `uncertainExpectedCost`,
  `condExpectedCost`, `uncertainPhaseIValue_eq_sInf_condExpectedCost`,
  `uncertainPhaseIValue_zero_eq_sInf_expectedCost`: non-anticipative adaptive expected-cost
  optimal control formulation and dynamic programming equivalence.

## Source correspondence

* `opt_driving_under_uncert.tex` lines 1–76 (`eq:term_uncertain`).

## Formalization Notes

None in this module. All proofs use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_04521

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology

/-! ### Yellow-Transition Terminal Cost $\delta(\x) = u(\x, T_Y)$ & Phase-$I$ Value Operator -/

section TerminalAndPhaseI

private lemma phaseYRUniformBound_nonneg_aux (S : TrafficSignal) : 0 ≤ phaseYRUniformBound S := by
  rw [phaseYRUniformBound_def]
  have h1 : 0 ≤ (S.c1 * S.beta + S.c2 * (max S.alpha S.beta) ^ 2 + S.c3) * (S.DY + S.DR) := by
    have := S.c1_nonneg; have := S.c2_nonneg; have := S.c3_nonneg
    have := S.beta_pos; have := S.dy_pos; have := S.dr_pos
    positivity
  exact add_nonneg h1 (phaseGUniformBound_nonneg S)

/-- Shift-invariant yellow-onset terminal cost $\delta(\x) = u(\x, T_Y)$ evaluated at reference
transition time $T_Y = 0$ (`opt_driving_under_uncert.tex:7–8`). -/
def deltaCost (S : TrafficSignal) (x : StateVec) : ℝ := phaseYRValue S 0 x 0

lemma deltaCost_def (S : TrafficSignal) (x : StateVec) :
    deltaCost S x = phaseYRValue S 0 x 0 := by have _ := S; rw [deltaCost]
@[simp, grind =] lemma deltaCost_apply (S : TrafficSignal) (x : StateVec) :
    deltaCost S x = phaseYRValue S 0 x 0 := by rw [deltaCost]

/-- Exact independence of `phaseYRValue S tY x tY` from the yellow transition time `tY`:
$u_{T_Y}(\x, T_Y) = \delta(\x)$ (`opt_driving_under_uncert.tex:8`). -/
theorem phaseYRValue_tY_eq_deltaCost (S : TrafficSignal) (tY : ℝ) (x : StateVec) :
    phaseYRValue S tY x tY = deltaCost S x := by
  simpa [deltaCost_apply] using phaseYRValue_shift_tY S 0 0 tY x

theorem deltaCost_nonneg (S : TrafficSignal) (x : StateVec) : 0 ≤ deltaCost S x := by
  rw [deltaCost_apply]; exact phaseYRValue_nonneg S 0 x 0

theorem deltaCost_target_eq_zero {S : TrafficSignal} {x : StateVec} (hx : x ∈ spatialDomain S)
    (hd : dCoord x = S.dStar) : deltaCost S x = 0 := by
  rw [deltaCost_apply]
  exact phaseYRValue_target_eq_zero
    (by rw [tG_apply, zero_add]; exact add_nonneg S.dy_pos.le S.dr_pos.le) hx hd

/-- Under the standing dilemma-free yellow condition $\bar{v} / (2\alpha) < D_Y$, every state in
`spatialDomain S` admits a valid Phase $Y$–$R$ continuation at `t = tY`. -/
theorem admissiblePhaseYR_at_tY_of_dilemmaFree {S : TrafficSignal}
    (hDY : S.vBar / (2 * S.alpha) < S.DY) (tY : ℝ) {x : StateVec}
    (hx : x ∈ spatialDomain S) :
    (∃ a exitT, IsAdmissiblePhaseYR S tY tY x a exitT) ∧
      phaseYRValue S tY x tY ≤ phaseYRUniformBound S := by
  have hemp : disallowedY S tY tY = ∅ := (disallowedY_tY_eq_empty_iff S tY).mpr hDY
  have hnot_mem : x ∉ disallowedY S tY tY := by rw [hemp]; exact Set.notMem_empty x
  have hv := (mem_spatialDomain_iff.mp hx).2
  by_cases hdB : dCoord x ≤ dBeta S tY (vCoord x) tY
  · exact admissiblePhaseYR_crossing_of_le_dBeta ⟨le_rfl, tY_lt_tR S tY⟩ hx hdB
  · have hdA : dAlpha S (vCoord x) ≤ dCoord x := by
      by_contra hlt
      exact hnot_mem (mem_disallowedY_iff.mpr ⟨⟨le_of_not_ge hdB, le_of_not_ge hlt⟩, hv⟩)
    obtain ⟨hadm, hbd⟩ := admissiblePhaseYR_waiting_of_dAlpha_le
      ⟨le_rfl, (tY_lt_tG S tY).le⟩ hx hdA
    exact ⟨⟨_, _, hadm⟩, hbd⟩

/-- Uniform upper bound $\delta(\x) \le \mathrm{phaseYRUniformBound}\, S$ across `spatialDomain S`
under the standing condition $\bar{v} / (2\alpha) < D_Y$. -/
theorem deltaCost_le_uniformBound {S : TrafficSignal} (hDY : S.vBar / (2 * S.alpha) < S.DY)
    {x : StateVec} (hx : x ∈ spatialDomain S) : deltaCost S x ≤ phaseYRUniformBound S := by
  rw [deltaCost_apply]; exact (admissiblePhaseYR_at_tY_of_dilemmaFree hDY 0 hx).2

/-- Admissibility of `(a, exitT)` on an unconstrained green-light Phase-$I$ interval `[t, T]`
starting at `(t, x)`: the vehicle remains in `spatialDomain S` through `exitT ≤ T`, stopping early
only upon hitting `S.dStar`. -/
def IsAdmissiblePhaseI (S : TrafficSignal) (T t : ℝ) (x : StateVec) (a : ℝ → ℝ)
    (exitT : ℝ) : Prop :=
  Measurable a ∧ (∀ s, a s ∈ controlSet S) ∧
    t ≤ exitT ∧ exitT ≤ T ∧
    (exitT = T ∨ dCoord (odeTraj t x a exitT) = S.dStar) ∧
    (∀ r ∈ Set.Ico t exitT, S.dStar < dCoord (odeTraj t x a r)) ∧
    (∀ r ∈ Set.Icc t exitT, odeTraj t x a r ∈ spatialDomain S)

/-- Finite-horizon green-phase cost functional with terminal payoff `g : StateVec → ℝ`:
$\int_t^{\mathrm{exitT}} K(\y(r), a(r))\,dr + g(\y(\mathrm{exitT}))$. -/
def phaseICost (S : TrafficSignal) (g : StateVec → ℝ) (x : StateVec) (t exitT : ℝ)
    (a : ℝ → ℝ) : ℝ :=
  (∫ r in t..exitT, runningCost S (odeTraj t x a r) (a r)) + g (odeTraj t x a exitT)

/-- Finite-horizon Phase-$I$ value function with terminal payoff `g` and horizon `T`. -/
def phaseIValue (S : TrafficSignal) (T : ℝ) (g : StateVec → ℝ) (x : StateVec) (t : ℝ) : ℝ :=
  sInf {c : ℝ | ∃ a exitT, IsAdmissiblePhaseI S T t x a exitT ∧ c = phaseICost S g x t exitT a}

lemma isAdmissiblePhaseI_def (S : TrafficSignal) (T t : ℝ) (x : StateVec) (a : ℝ → ℝ)
    (exitT : ℝ) :
    IsAdmissiblePhaseI S T t x a exitT =
      (Measurable a ∧ (∀ s, a s ∈ controlSet S) ∧ t ≤ exitT ∧ exitT ≤ T ∧
        (exitT = T ∨ dCoord (odeTraj t x a exitT) = S.dStar) ∧
        (∀ r ∈ Set.Ico t exitT, S.dStar < dCoord (odeTraj t x a r)) ∧
        (∀ r ∈ Set.Icc t exitT, odeTraj t x a r ∈ spatialDomain S)) := by
  have _ := S; rw [IsAdmissiblePhaseI]
@[grind =] lemma isAdmissiblePhaseI_iff {S : TrafficSignal} {T t : ℝ} {x : StateVec}
    {a : ℝ → ℝ} {exitT : ℝ} :
    IsAdmissiblePhaseI S T t x a exitT ↔
      Measurable a ∧ (∀ s, a s ∈ controlSet S) ∧ t ≤ exitT ∧ exitT ≤ T ∧
        (exitT = T ∨ dCoord (odeTraj t x a exitT) = S.dStar) ∧
        (∀ r ∈ Set.Ico t exitT, S.dStar < dCoord (odeTraj t x a r)) ∧
        (∀ r ∈ Set.Icc t exitT, odeTraj t x a r ∈ spatialDomain S) := by rw [isAdmissiblePhaseI_def]
lemma isAdmissiblePhaseI_mk {S : TrafficSignal} {T t : ℝ} {x : StateVec}
    {a : ℝ → ℝ} {exitT : ℝ} (hm : Measurable a) (hc : ∀ s, a s ∈ controlSet S)
    (hle1 : t ≤ exitT) (hle2 : exitT ≤ T)
    (hexit : exitT = T ∨ dCoord (odeTraj t x a exitT) = S.dStar)
    (hpre : ∀ r ∈ Set.Ico t exitT, S.dStar < dCoord (odeTraj t x a r))
    (hsp : ∀ r ∈ Set.Icc t exitT, odeTraj t x a r ∈ spatialDomain S) :
    IsAdmissiblePhaseI S T t x a exitT :=
  isAdmissiblePhaseI_iff.mpr ⟨hm, hc, hle1, hle2, hexit, hpre, hsp⟩
lemma phaseICost_def (S : TrafficSignal) (g : StateVec → ℝ) (x : StateVec) (t exitT : ℝ)
    (a : ℝ → ℝ) : phaseICost S g x t exitT a =
      (∫ r in t..exitT, runningCost S (odeTraj t x a r) (a r)) + g (odeTraj t x a exitT) := by
  have _ := S; rw [phaseICost]
@[simp, grind =] lemma phaseICost_apply (S : TrafficSignal) (g : StateVec → ℝ) (x : StateVec)
    (t exitT : ℝ) (a : ℝ → ℝ) : phaseICost S g x t exitT a =
      (∫ r in t..exitT, runningCost S (odeTraj t x a r) (a r)) + g (odeTraj t x a exitT) := by
  rw [phaseICost]
lemma phaseIValue_def (S : TrafficSignal) (T : ℝ) (g : StateVec → ℝ) (x : StateVec) (t : ℝ) :
    phaseIValue S T g x t =
      sInf {c : ℝ | ∃ a exitT, IsAdmissiblePhaseI S T t x a exitT ∧
        c = phaseICost S g x t exitT a} := by
  have _ := S; rw [phaseIValue]

theorem phaseICost_nonneg {S : TrafficSignal} {T t exitT : ℝ} {x : StateVec}
    {g : StateVec → ℝ} {a : ℝ → ℝ} (hadm : IsAdmissiblePhaseI S T t x a exitT)
    (hg_nn : ∀ z ∈ spatialDomain S, 0 ≤ g z) :
    0 ≤ phaseICost S g x t exitT a := by
  rcases isAdmissiblePhaseI_iff.mp hadm with ⟨_, _, hle1, _, _, _, hsp⟩
  rw [phaseICost_apply]
  exact add_nonneg (intervalIntegral.integral_nonneg hle1 fun _ _ ↦ runningCost_nonneg S _ _)
    (hg_nn _ (hsp exitT ⟨hle1, le_rfl⟩))

theorem phaseIValue_nonneg {S : TrafficSignal} (T : ℝ) {g : StateVec → ℝ}
    (hg_nn : ∀ z ∈ spatialDomain S, 0 ≤ g z) (x : StateVec) (t : ℝ) :
    0 ≤ phaseIValue S T g x t := by
  rw [phaseIValue_def]; refine Real.sInf_nonneg ?_
  rintro _ ⟨a, exitT, hadm, rfl⟩; exact phaseICost_nonneg hadm hg_nn

theorem phaseIValue_le_of_admissible {S : TrafficSignal} {T t : ℝ} {x : StateVec}
    {g : StateVec → ℝ} (hg_nn : ∀ z ∈ spatialDomain S, 0 ≤ g z)
    {a : ℝ → ℝ} {exitT : ℝ} (hadm : IsAdmissiblePhaseI S T t x a exitT) :
    phaseIValue S T g x t ≤ phaseICost S g x t exitT a := by
  rw [phaseIValue_def]; refine csInf_le ⟨0, ?_⟩ ⟨a, exitT, hadm, rfl⟩
  rintro _ ⟨a', exitT', hadm', rfl⟩; exact phaseICost_nonneg hadm' hg_nn

/-- Explicit coasting control `a ≡ 0` witnesses nonemptiness of `IsAdmissiblePhaseI S T t x` for
every `t ≤ T` and `x ∈ spatialDomain S`. -/
theorem admissiblePhaseI_const_zero {S : TrafficSignal} {T t : ℝ} (htT : t ≤ T)
    {x : StateVec} (hx : x ∈ spatialDomain S) :
    ∃ exitT, IsAdmissiblePhaseI S T t x (fun _ ↦ 0) exitT := by
  rcases mem_spatialDomain_iff.mp hx with ⟨⟨hd_lo, hd_hi⟩, hv⟩
  let exitT : ℝ :=
    if dCoord x = S.dStar then t
    else if 0 < vCoord x ∧ dCoord x - vCoord x * (T - t) < S.dStar
      then t + (dCoord x - S.dStar) / vCoord x else T
  have htraj : ∀ r, odeTraj t x (fun _ ↦ (0 : ℝ)) r =
      stateVec (dCoord x - vCoord x * (r - t)) (vCoord x) := fun r ↦ by
    calc odeTraj t x (fun _ ↦ (0 : ℝ)) r
        = odeTraj t (stateVec (dCoord x) (vCoord x)) (fun _ ↦ (0 : ℝ)) r := by rw [stateVec_eta]
      _ = stateVec (dCoord x - vCoord x * (r - t)) (vCoord x) := by
          rw [odeTraj_const]; congr 1 <;> ring
  have hlt : t ≤ exitT := by
    dsimp only [exitT]; split_ifs with h1 h2
    · exact le_rfl
    · linarith [div_nonneg (sub_nonneg.mpr hd_lo) h2.1.le]
    · exact htT
  have hle : exitT ≤ T := by
    dsimp only [exitT]; split_ifs with h1 h2
    · exact htT
    · have : (dCoord x - S.dStar) / vCoord x < T - t := by rw [div_lt_iff₀ h2.1]; linarith [h2.2]
      linarith
    · exact le_rfl
  have hpre : ∀ r ∈ Set.Ico t exitT, S.dStar < dCoord (odeTraj t x (fun _ ↦ 0) r) := by
    intro r hr; rw [htraj, dCoord_stateVec]
    dsimp only [exitT] at hr; split_ifs at hr with h1 h2
    · linarith [hr.1, hr.2]
    · have hr1 : r - t < (dCoord x - S.dStar) / vCoord x := by linarith [hr.2]
      have := (lt_div_iff₀ h2.1).mp hr1; linarith
    · have hd_gt : S.dStar < dCoord x := lt_of_le_of_ne hd_lo (Ne.symm h1)
      push Not at h2
      rcases eq_or_lt_of_le hv.1 with hv0 | hv_pos
      · simp only [← hv0, zero_mul, sub_zero]; exact hd_gt
      · have hge := h2 hv_pos
        have hlt_mul : vCoord x * (r - t) < vCoord x * (T - t) :=
          mul_lt_mul_of_pos_left (sub_lt_sub_right hr.2 t) hv_pos
        linarith
  refine ⟨exitT, isAdmissiblePhaseI_mk measurable_const (fun _ ↦ zero_mem_controlSet S)
    hlt hle ?_ hpre ?_⟩
  · dsimp only [exitT]; split_ifs with h1 h2
    · right; rw [odeTraj_self]; exact h1
    · right; rw [htraj, dCoord_stateVec]; field_simp [h2.1.ne']; ring
    · exact Or.inl rfl
  · intro r hr; rw [htraj, mem_spatialDomain_iff, dCoord_stateVec, vCoord_stateVec]
    refine ⟨⟨?_, by linarith [mul_nonneg hv.1 (sub_nonneg.mpr hr.1)]⟩, hv⟩
    rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
    · dsimp only [exitT]; split_ifs with h1 h2
      · rw [sub_self, mul_zero, sub_zero]; exact hd_lo
      · have : vCoord x * (t + (dCoord x - S.dStar) / vCoord x - t) = dCoord x - S.dStar := by
          field_simp [h2.1.ne']; ring
        linarith
      · push Not at h2; rcases eq_or_lt_of_le hv.1 with hv0 | hv_pos
        · simp only [← hv0, zero_mul, sub_zero]; exact hd_lo
        · exact h2 hv_pos
    · have h' := hpre r ⟨hr.1, hr_lt⟩; rw [htraj, dCoord_stateVec] at h'; exact h'.le

theorem phaseIValue_le_bound {S : TrafficSignal} {T t B : ℝ} (htT : t ≤ T) {x : StateVec}
    (hx : x ∈ spatialDomain S) {g : StateVec → ℝ}
    (hg : ∀ z ∈ spatialDomain S, 0 ≤ g z ∧ g z ≤ B) :
    phaseIValue S T g x t ≤ S.c3 * (T - t) + B := by
  obtain ⟨ex, hadm⟩ := admissiblePhaseI_const_zero htT hx
  refine (phaseIValue_le_of_admissible (fun z hz ↦ (hg z hz).1) hadm).trans ?_
  rcases isAdmissiblePhaseI_iff.mp hadm with ⟨_, _, h1, h2, _, _, hsp⟩
  rw [phaseICost_apply]
  have hint : ∫ _r in t..ex, runningCost S (odeTraj t x (fun _ ↦ 0) _r) 0 = S.c3 * (ex - t) := by
    simp only [runningCost_apply, max_self, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hint]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) S.c3_nonneg)
    (hg _ (hsp ex ⟨h1, le_rfl⟩)).2

/-- Terminal condition `phaseIValue S T g x T = g x` for `x ∈ spatialDomain S` when `g ≥ 0`. -/
theorem phaseIValue_terminal {S : TrafficSignal} (T : ℝ) {x : StateVec}
    (hx : x ∈ spatialDomain S) {g : StateVec → ℝ} (hg_nn : ∀ z ∈ spatialDomain S, 0 ≤ g z) :
    phaseIValue S T g x T = g x := by
  have hadm₀ : IsAdmissiblePhaseI S T T x (fun _ ↦ 0) T :=
    isAdmissiblePhaseI_mk measurable_const (fun _ ↦ zero_mem_controlSet S) le_rfl le_rfl
      (Or.inl rfl) (fun _ hr ↦ by linarith [hr.1, hr.2])
      fun r hr ↦ by rw [le_antisymm hr.2 hr.1, odeTraj_self]; exact hx
  refine le_antisymm (by simpa [phaseICost_apply, odeTraj_self] using
    phaseIValue_le_of_admissible hg_nn hadm₀) ?_
  rw [phaseIValue_def]; refine le_csInf ⟨_, _, _, hadm₀, rfl⟩ ?_
  rintro _ ⟨a, ex, hadm, rfl⟩
  rcases le_antisymm hadm.2.2.2.1 hadm.2.2.1 with rfl
  simp [phaseICost_apply, odeTraj_self]

/-- Target boundary condition `phaseIValue S T g x t = 0` when `dCoord x = S.dStar` and `g x = 0`.
-/
theorem phaseIValue_target_eq_zero {S : TrafficSignal} {T t : ℝ} (ht : t ≤ T)
    {x : StateVec} (hx : x ∈ spatialDomain S) (hd : dCoord x = S.dStar)
    {g : StateVec → ℝ} (hg_nn : ∀ z ∈ spatialDomain S, 0 ≤ g z) (hgx : g x = 0) :
    phaseIValue S T g x t = 0 := by
  have hadm : IsAdmissiblePhaseI S T t x (fun _ ↦ 0) t :=
    isAdmissiblePhaseI_mk measurable_const (fun _ ↦ zero_mem_controlSet S) le_rfl ht
      (Or.inr (by simp [hd])) (fun _ hr ↦ by linarith [hr.1, hr.2])
      fun r hr ↦ by rw [le_antisymm hr.2 hr.1, odeTraj_self]; exact hx
  refine le_antisymm ?_ (phaseIValue_nonneg T hg_nn x t)
  simpa [phaseICost_apply, odeTraj_self, hgx] using phaseIValue_le_of_admissible hg_nn hadm

/-- **Time-Dependent Discontinuous HJB Viscosity Theorem for Phase $I$ (`eqn:hjb_timedep`)**:
for any `t₀ < T` and nonnegative bounded terminal cost `g` on `spatialDomain S`,
`(t, x) ↦ phaseIValue S T g x t` is a backward-time Hamilton–Jacobi viscosity solution on
`Set.Ioo t₀ T ×ˢ openSpatialDomain S`. -/
theorem isDiscontinuousBackwardHJSolutionOnSet_phaseIValue {S : TrafficSignal} {t₀ T B : ℝ}
    (_hB : 0 ≤ B) {g : StateVec → ℝ} (hg : ∀ z ∈ spatialDomain S, 0 ≤ g z ∧ g z ≤ B) :
    Viscosity.IsDiscontinuousBackwardHJSolutionOnSet
      (Viscosity.bellmanHamiltonian (controlSet S) dynField (runningCost S))
      (Set.Ioo t₀ T ×ˢ openSpatialDomain S) (fun t x ↦ phaseIValue S T g x t) := by
  let Q := Set.Ioo t₀ T ×ˢ openSpatialDomain S
  have hQ_open : IsOpen Q := isOpen_Ioo.prod (isOpen_openSpatialDomain S)
  have hg_nn : ∀ z ∈ spatialDomain S, 0 ≤ g z := fun z hz ↦ (hg z hz).1
  have hbdd :
      Viscosity.IsLocallyBoundedOn Q (Function.uncurry fun t x ↦ phaseIValue S T g x t) := by
    rw [Viscosity.isLocallyBoundedOn_iff]
    refine fun q _ ↦ ⟨Q, self_mem_nhdsWithin, ⟨0, ?_⟩, ⟨S.c3 * (T - t₀) + B, ?_⟩⟩
    · rintro _ ⟨z, _, rfl⟩
      dsimp only [Function.uncurry]; exact phaseIValue_nonneg T hg_nn z.2 z.1
    · rintro _ ⟨z, hz, rfl⟩
      dsimp only [Function.uncurry]
      have h1 := phaseIValue_le_bound (T := T) (t := z.1) hz.1.2.le
        (openSpatialDomain_subset_spatialDomain S hz.2) hg
      have h2 : S.c3 * (T - z.1) ≤ S.c3 * (T - t₀) :=
        mul_le_mul_of_nonneg_left (by linarith [hz.1.1]) S.c3_nonneg
      linarith
  refine isDiscontinuousBackwardHJSolutionOnSet_traffic_of_dpp hQ_open hbdd ?_ ?_
  · intro t x τ hτ a ha hseg
    have hτQ := hseg τ ⟨hτ.le, le_rfl⟩
    let yτ := odeTraj t x (fun _ ↦ a) (t + τ)
    obtain ⟨ex₀, hadm₀⟩ :=
      admissiblePhaseI_const_zero hτQ.1.2.le (openSpatialDomain_subset_spatialDomain S hτQ.2)
    have hbdd_τ : BddBelow {c : ℝ | ∃ b ex, IsAdmissiblePhaseI S T (t + τ) yτ b ex ∧
        c = phaseICost S g yτ (t + τ) ex b} :=
      ⟨0, fun _ ⟨b, _, hb, hc⟩ ↦ hc ▸ phaseICost_nonneg hb hg_nn⟩
    rw [le_iff_forall_pos_lt_add]
    intro ε hε
    obtain ⟨_, ⟨a₁, ex₁, hadm₁, rfl⟩, hlt₁⟩ :=
      (csInf_lt_iff hbdd_τ ⟨_, fun _ ↦ 0, ex₀, hadm₀, rfl⟩).mp
        (by rw [← phaseIValue_def]; exact lt_add_of_pos_right _ hε)
    rcases isAdmissiblePhaseI_iff.mp hadm₁ with ⟨ha₁_m, ha₁_c, htτ_ex₁, hex₁_T, hexit₁, hpre₁, hsp₁⟩
    obtain ⟨hsp_m, hsp_c, hsp_1, hsp_2⟩ := odeTraj_splice (by linarith : t ≤ t + τ)
      measurable_const ha₁_m (fun _ ↦ ha) ha₁_c (x := x)
    let a_comb : ℝ → ℝ := fun s ↦ if s < t + τ then a else a₁ s
    have hadm_comb : IsAdmissiblePhaseI S T t x a_comb ex₁ := by
      refine isAdmissiblePhaseI_mk hsp_m hsp_c (by linarith) hex₁_T ?_ ?_ ?_
      · rcases hexit₁ with rfl | hd
        · exact Or.inl rfl
        · exact Or.inr (by dsimp only [a_comb]; rw [hsp_2 ex₁ htτ_ex₁]; exact hd)
      · intro r hr; by_cases hrτ : r ≤ t + τ
        · dsimp only [a_comb]; rw [hsp_1 r ⟨hr.1, hrτ⟩]
          have hqr := hseg (r - t) ⟨by linarith [hr.1], by linarith⟩
          rw [show t + (r - t) = r by ring] at hqr
          exact (mem_openSpatialDomain_iff.mp hqr.2).1.1
        · dsimp only [a_comb]; rw [hsp_2 r (le_of_not_ge hrτ)]
          exact hpre₁ r ⟨le_of_not_ge hrτ, hr.2⟩
      · intro r hr; by_cases hrτ : r ≤ t + τ
        · dsimp only [a_comb]; rw [hsp_1 r ⟨hr.1, hrτ⟩]
          have hqr := hseg (r - t) ⟨by linarith [hr.1], by linarith⟩
          rw [show t + (r - t) = r by ring] at hqr
          exact openSpatialDomain_subset_spatialDomain S hqr.2
        · dsimp only [a_comb]; rw [hsp_2 r (le_of_not_ge hrτ)]
          exact hsp₁ r ⟨le_of_not_ge hrτ, hr.2⟩
    have hcost_comb : phaseICost S g x t ex₁ a_comb =
        runningCost S x a * τ + phaseICost S g yτ (t + τ) ex₁ a₁ := by
      rw [phaseICost_apply, phaseICost_apply, show odeTraj t x a_comb ex₁ =
          odeTraj (t + τ) yτ a₁ ex₁ from hsp_2 ex₁ htτ_ex₁, ← add_assoc,
        integral_runningCost_splice (by linarith : t ≤ t + τ) htτ_ex₁ x yτ measurable_const
          ha₁_m (fun _ ↦ ha) ha₁_c]
      simp [runningCost_apply, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hval := phaseIValue_le_of_admissible hg_nn hadm_comb
    rw [hcost_comb] at hval; linarith
  · intro t x τ hτ hball ε hε
    have h0 : (t, x) ∈ Q := hball (t, x) (by
      rw [dist_self]
      have := S.vBar_pos; have := S.alpha_pos.le.trans (le_max_left S.alpha S.beta); positivity)
    obtain ⟨ex₀, hadm₀⟩ :=
      admissiblePhaseI_const_zero h0.1.2.le (openSpatialDomain_subset_spatialDomain S h0.2)
    have hbdd_t : BddBelow {c : ℝ | ∃ b ex, IsAdmissiblePhaseI S T t x b ex ∧
        c = phaseICost S g x t ex b} :=
      ⟨0, fun _ ⟨b, _, hb, hc⟩ ↦ hc ▸ phaseICost_nonneg hb hg_nn⟩
    obtain ⟨_, ⟨a, ex, hadm, rfl⟩, hlt⟩ :=
      (csInf_lt_iff hbdd_t ⟨_, fun _ ↦ 0, ex₀, hadm₀, rfl⟩).mp
        (by rw [← phaseIValue_def]; exact lt_add_of_pos_right _ hε)
    rcases isAdmissiblePhaseI_iff.mp hadm with ⟨ha_m, ha_c, ht_ex, hex_T, hexit, hpre, hsp⟩
    have hv_abs : ∀ r ∈ Set.Icc t ex, |vCoord (odeTraj t x a r)| ≤ S.vBar := fun r hr ↦ by
      rcases (mem_spatialDomain_iff.mp (hsp r hr)).2 with ⟨hv0, hv1⟩
      exact abs_le.mpr ⟨by linarith [S.vBar_pos], hv1⟩
    have htτ_lt_ex : t + τ < ex := by
      by_contra hex_le; push Not at hex_le
      have hd_ex := dist_odeTraj_sub_le ha_m ha_c ht_ex fun s hs ↦ hv_abs s hs
      have hmem_ex : (ex, odeTraj t x a ex) ∈ Q := hball _ (by
        rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ex)]
        refine max_le (by have := S.vBar_pos
                          have := S.alpha_pos.le.trans (le_max_left S.alpha S.beta)
                          nlinarith) ?_
        have hnn : 0 ≤ S.vBar + max S.alpha S.beta := by
          have := S.vBar_pos; have := S.alpha_pos.le.trans (le_max_left S.alpha S.beta); positivity
        calc dist (odeTraj t x a ex) x ≤ (S.vBar + max S.alpha S.beta) * (ex - t) := hd_ex
          _ ≤ (S.vBar + max S.alpha S.beta) * τ := mul_le_mul_of_nonneg_left (by linarith) hnn
          _ ≤ (1 + S.vBar + max S.alpha S.beta) * τ :=
              mul_le_mul_of_nonneg_right (by linarith) hτ.le)
      rcases hexit with rfl | hd_st
      · exact hmem_ex.1.2.ne rfl
      · exact (mem_openSpatialDomain_iff.mp hmem_ex.2).1.1.ne' hd_st
    let yτ := odeTraj t x a (t + τ)
    have hcat : ∀ r, odeTraj (t + τ) yτ a r = odeTraj t x a r := fun _ ↦ odeTraj_concat ha_m ha_c
    have htail_adm : IsAdmissiblePhaseI S T (t + τ) yτ a ex :=
      isAdmissiblePhaseI_mk ha_m ha_c htτ_lt_ex.le hex_T (hexit.imp id fun hd ↦ hcat ex ▸ hd)
        (fun r hr ↦ hcat r ▸ hpre r ⟨(by linarith : t ≤ t + τ).trans hr.1, hr.2⟩)
        (fun r hr ↦ hcat r ▸ hsp r ⟨(by linarith : t ≤ t + τ).trans hr.1, hr.2⟩)
    have htail_le := phaseIValue_le_of_admissible hg_nn htail_adm
    rw [phaseICost_apply, hcat ex,
      intervalIntegral.integral_congr fun s _ ↦ by rw [hcat s]] at htail_le
    rw [phaseICost_apply,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_runningCost (t := t) (x := x) ha_m ha_c t (t + τ))
        (intervalIntegrable_runningCost (t := t) (x := x) ha_m ha_c (t + τ) ex)] at hlt
    exact ⟨a, ha_m, ha_c, fun s hs ↦ hv_abs s ⟨hs.1, hs.2.trans htτ_lt_ex.le⟩, by linarith⟩

/-- Deterministic initial green-phase value function $w(\x, t)$ on $[0, T]$ with yellow transition
horizon $T = D - \xi$ and terminal cost $\delta(\x) = u(\x, T_Y)$
(`opt_driving_under_uncert.tex:3–10`). -/
def detPhaseIGreenValue (S : TrafficSignal) (T : ℝ) (x : StateVec) (t : ℝ) : ℝ :=
  phaseIValue S T (deltaCost S) x t

lemma detPhaseIGreenValue_def (S : TrafficSignal) (T : ℝ) (x : StateVec) (t : ℝ) :
    detPhaseIGreenValue S T x t = phaseIValue S T (deltaCost S) x t := by
  have _ := S; rw [detPhaseIGreenValue]
@[simp, grind =] lemma detPhaseIGreenValue_apply (S : TrafficSignal) (T : ℝ) (x : StateVec)
    (t : ℝ) : detPhaseIGreenValue S T x t = phaseIValue S T (deltaCost S) x t := by
  rw [detPhaseIGreenValue]

theorem detPhaseIGreenValue_terminal (S : TrafficSignal) (T : ℝ) {x : StateVec}
    (hx : x ∈ spatialDomain S) : detPhaseIGreenValue S T x T = deltaCost S x :=
  phaseIValue_terminal T hx fun z _ ↦ deltaCost_nonneg S z

/-- Deterministic initial green-phase value function $w(\x, t)$ solves `eqn:hjb_timedep` in the
discontinuous backward-time viscosity sense on `(0, T) × openSpatialDomain S`. -/
theorem isDiscontinuousBackwardHJSolutionOnSet_detPhaseIGreenValue {S : TrafficSignal}
    (hDY : S.vBar / (2 * S.alpha) < S.DY) (T : ℝ) :
    Viscosity.IsDiscontinuousBackwardHJSolutionOnSet
      (Viscosity.bellmanHamiltonian (controlSet S) dynField (runningCost S))
      (Set.Ioo 0 T ×ˢ openSpatialDomain S) (fun t x ↦ detPhaseIGreenValue S T x t) :=
  isDiscontinuousBackwardHJSolutionOnSet_phaseIValue (phaseYRUniformBound_nonneg_aux S)
    fun _ hz ↦ ⟨deltaCost_nonneg S _, deltaCost_le_uniformBound hDY hz⟩

end TerminalAndPhaseI

/-! ### Two-Outcome Decomposition & General $n$-Outcome Conditional Value Functions -/

section UncertainBackwardDP

/-- Exact two-outcome algebraic expectation decomposition (`opt_driving_under_uncert.tex:33–45`):
split at $T_1 = T\,0$ for $t \le T_1$ using non-anticipativity on $[t, T_1)$, turning
$\sum_{i=1}^2 p_i (\dots)$ into $\int_t^{T_1} K + p_1 \delta(\y_0(T_1)) +
(1 - p_1)(\int_{T_1}^{T_2} K + \delta(\y_1(T_2)))$. -/
theorem twoOutcomeExpectedCost_eq_split {S : TrafficSignal} {t : ℝ} {x : StateVec}
    (T : Fin 2 → ℝ) (htT : t ≤ T 0) (p : ℝ) {a : Fin 2 → ℝ → ℝ}
    (ha_m : ∀ ω, Measurable (a ω)) (ha_c : ∀ ω s, a ω s ∈ controlSet S)
    (hna : ∀ r ∈ Set.Ico t (T 0), a 0 r = a 1 r) :
    ∑ ω : Fin 2, binaryPrior p ω * phaseICost S (deltaCost S) x t (T ω) (a ω) =
      (∫ r in t..(T 0), runningCost S (odeTraj t x (a 0) r) (a 0 r)) +
        p * deltaCost S (odeTraj t x (a 0) (T 0)) +
        (1 - p) * ((∫ r in (T 0)..(T 1), runningCost S (odeTraj t x (a 1) r) (a 1 r)) +
          deltaCost S (odeTraj t x (a 1) (T 1))) := by
  have hint0 : IntervalIntegrable
      (fun r ↦ runningCost S (odeTraj t x (a 1) r) (a 1 r)) volume t (T 0) :=
    intervalIntegrable_runningCost (ha_m 1) (ha_c 1) t (T 0)
  have hint1 : IntervalIntegrable
      (fun r ↦ runningCost S (odeTraj t x (a 1) r) (a 1 r)) volume (T 0) (T 1) :=
    intervalIntegrable_runningCost (ha_m 1) (ha_c 1) (T 0) (T 1)
  have hcongr : ∫ r in t..(T 0), runningCost S (odeTraj t x (a 1) r) (a 1 r) =
      ∫ r in t..(T 0), runningCost S (odeTraj t x (a 0) r) (a 0 r) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (T 0))] with s hs0 hs
    rw [Set.uIoc_of_le htT] at hs
    simp only [runningCost_apply, (hna s ⟨hs.1.le, hs.2.lt_of_ne hs0⟩).symm]
  rw [Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one, phaseICost_apply, phaseICost_apply,
    ← intervalIntegral.integral_add_adjacent_intervals hint0 hint1, hcongr]
  ring

/-- `PMF`-integral version of the two-outcome algebraic expectation decomposition (`n = 2`). -/
theorem twoOutcomeExpectedCost_pmf_eq_split {S : TrafficSignal} {t : ℝ} {x : StateVec}
    (T : Fin 2 → ℝ) (htT : t ≤ T 0) (pmf : PMF (Fin 2)) {a : Fin 2 → ℝ → ℝ}
    (ha_m : ∀ ω, Measurable (a ω)) (ha_c : ∀ ω s, a ω s ∈ controlSet S)
    (hna : ∀ r ∈ Set.Ico t (T 0), a 0 r = a 1 r) :
    (∫ ω, phaseICost S (deltaCost S) x t (T ω) (a ω) ∂pmf.toMeasure) =
      (∫ r in t..(T 0), runningCost S (odeTraj t x (a 0) r) (a 0 r)) +
        (pmf 0).toReal * deltaCost S (odeTraj t x (a 0) (T 0)) +
        (1 - (pmf 0).toReal) *
          ((∫ r in (T 0)..(T 1), runningCost S (odeTraj t x (a 1) r) (a 1 r)) +
            deltaCost S (odeTraj t x (a 1) (T 1))) := by
  have hint : Integrable (fun ω : Fin 2 ↦ phaseICost S (deltaCost S) x t (T ω) (a ω))
      pmf.toMeasure := Integrable.of_finite
  rw [MeasureTheory.integral_fintype hint]
  have hp : ∀ ω : Fin 2, pmf.toMeasure.real {ω} = (pmf ω).toReal := fun ω ↦ by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω)]
  simp only [hp, smul_eq_mul]
  have hsum : (pmf 0).toReal + (pmf 1).toReal = 1 := by
    have h := PMF.sum_toReal_eq_one pmf
    rwa [Fin.sum_univ_two] at h
  have h1 : (pmf 1).toReal = 1 - (pmf 0).toReal := by linarith
  have hsplit := twoOutcomeExpectedCost_eq_split (x := x) T htT (pmf 0).toReal ha_m ha_c hna
  rw [Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one] at hsplit
  rw [Fin.sum_univ_two, h1]
  exact hsplit

/-- Tail probability $\sum_{l \ge i} p_l = \mathbb{P}(\widetilde{T}_Y \ge T_i)$ for
`pmf : PMF (Fin n)`. -/
def tailProbSum {n : ℕ} (pmf : PMF (Fin n)) (i : Fin n) : ℝ :=
  ∑ l : Fin n with i ≤ l, (pmf l).toReal

lemma tailProbSum_def {n : ℕ} (pmf : PMF (Fin n)) (i : Fin n) :
    tailProbSum pmf i = ∑ l : Fin n with i ≤ l, (pmf l).toReal := by rw [tailProbSum]

theorem tailProbSum_zero_eq_one {n : ℕ} [NeZero n] (pmf : PMF (Fin n)) :
    tailProbSum pmf 0 = 1 := by
  rw [tailProbSum_def]
  have hfilt : (Finset.univ.filter fun l : Fin n ↦ (0 : Fin n) ≤ l) = Finset.univ := by
    ext l; simp
  rw [hfilt, PMF.sum_toReal_eq_one pmf]

theorem tailProbSum_nonneg {n : ℕ} (pmf : PMF (Fin n)) (i : Fin n) :
    0 ≤ tailProbSum pmf i := by
  rw [tailProbSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem tailProbSum_pos {n : ℕ} [NeZero n] (pmf : PMF (Fin n))
    (hlast : 0 < (pmf ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩).toReal) (i : Fin n) :
    0 < tailProbSum pmf i := by
  rw [tailProbSum_def]
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hmem : last ∈ Finset.univ.filter fun l : Fin n ↦ i ≤ l := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, last]
    exact Nat.le_sub_one_of_lt i.isLt
  exact lt_of_lt_of_le hlast
    (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hmem)

theorem tailProbSum_eq_add_succ {n : ℕ} (pmf : PMF (Fin n)) {i : Fin n} (h : i.val + 1 < n) :
    tailProbSum pmf i = (pmf i).toReal + tailProbSum pmf ⟨i.val + 1, h⟩ := by
  rw [tailProbSum_def, tailProbSum_def]
  have hsplit : (Finset.univ.filter fun l : Fin n ↦ i ≤ l) =
      insert i (Finset.univ.filter fun l : Fin n ↦ (⟨i.val + 1, h⟩ : Fin n) ≤ l) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.le_iff_val_le_val]
    omega
  have hnot : i ∉ Finset.univ.filter fun l : Fin n ↦ (⟨i.val + 1, h⟩ : Fin n) ≤ l := by
    simp [Fin.le_iff_val_le_val]
  rw [hsplit, Finset.sum_insert hnot]

/-- Probabilistic interpretation of `stage3CondProb pmf m` (`opt_driving_under_uncert.tex:69–71`):
$\hat{p}_m = \mathbb{P}_{\mathrm{pmf}}(\omega = m) / \mathbb{P}_{\mathrm{pmf}}(m \le \omega)$. -/
theorem stage3CondProb_eq_condProb_measure {n : ℕ} (pmf : PMF (Fin n)) (m : Fin n) :
    stage3CondProb pmf m =
      (pmf.toMeasure {m}).toReal / (pmf.toMeasure {l : Fin n | m ≤ l}).toReal := by
  rw [stage3CondProb_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m)]
  have hmeas : (pmf.toMeasure {l : Fin n | m ≤ l}).toReal =
      ∑ l : Fin n with m ≤ l, (pmf l).toReal := by
    have hset : ({l : Fin n | m ≤ l} : Set (Fin n)) =
        (Finset.univ.filter fun l : Fin n ↦ m ≤ l : Finset (Fin n)) := by
      ext l; simp
    rw [hset, PMF.toMeasure_apply_finset pmf (Finset.univ.filter fun l : Fin n ↦ m ≤ l),
      ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top pmf _]
  rw [hmeas]

theorem stage3CondProb_binaryPrior_zero (pmf : PMF (Fin 2)) :
    stage3CondProb pmf 0 = (pmf 0).toReal := by
  rw [stage3CondProb_def]
  have hfilt : (Finset.univ.filter fun l : Fin 2 ↦ (0 : Fin 2) ≤ l) = Finset.univ := by
    ext l; simp
  rw [hfilt, PMF.sum_toReal_eq_one pmf, div_one]

/-- Starting time $T_{i-1}$ of the $i$-th uncertain interval (with $T_{-1} = t_0$, matching
$T_0 = 0$ in `opt_driving_under_uncert.tex:60`). -/
def phaseStart {n : ℕ} (t₀ : ℝ) (T : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : 0 < i.val then T ⟨i.val - 1, by omega⟩ else t₀

lemma phaseStart_zero {n : ℕ} [NeZero n] (t₀ : ℝ) (T : Fin n → ℝ) : phaseStart t₀ T 0 = t₀ := by
  simp [phaseStart]

lemma phaseStart_succ {n : ℕ} (t₀ : ℝ) (T : Fin n → ℝ) {i : ℕ} (hi : i + 1 < n) :
    phaseStart t₀ T ⟨i + 1, hi⟩ = T ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  simp [phaseStart]

theorem phaseStart_lt {n : ℕ} (t₀ : ℝ) {T : Fin n → ℝ} (ht₀ : ∀ i, t₀ < T i)
    (hT : StrictMono T) (i : Fin n) : phaseStart t₀ T i < T i := by
  rw [phaseStart]; split_ifs with h
  · exact hT (Fin.lt_def.mpr (by dsimp; omega))
  · exact ht₀ i

private def uncertainPhaseIAux (S : TrafficSignal) {n : ℕ} [NeZero n]
    (T : Fin n → ℝ) (pmf : PMF (Fin n)) : ℕ → StateVec → ℝ → ℝ
  | 0 => phaseIValue S (T ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) (deltaCost S)
  | r + 1 =>
    if hr : r + 1 < n then
      let i : Fin n := ⟨n - 1 - (r + 1), by omega⟩
      let pHat := stage3CondProb pmf i
      let wNext := uncertainPhaseIAux S T pmf r
      phaseIValue S (T i) (fun z ↦ pHat * deltaCost S z + (1 - pHat) * wNext z (T i))
    else
      phaseIValue S (T ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) (deltaCost S)

/-- Sequential backward conditional value functions $w^i(\x, t)$ on $[T_{i-1}, T_i]$ for general
$n$-outcome green-duration uncertainty (`opt_driving_under_uncert.tex:59–75`). -/
def uncertainPhaseIValue (S : TrafficSignal) {n : ℕ} [NeZero n] (T : Fin n → ℝ)
    (pmf : PMF (Fin n)) (i : Fin n) (x : StateVec) (t : ℝ) : ℝ :=
  uncertainPhaseIAux S T pmf (n - 1 - i.val) x t

/-- Terminal payoff at switch time $T_i$ appearing in Eq. `eq:term_uncertain`. -/
def uncertainTerminalCost (S : TrafficSignal) {n : ℕ} [NeZero n] (T : Fin n → ℝ)
    (pmf : PMF (Fin n)) (i : Fin n) (z : StateVec) : ℝ :=
  if h : i.val + 1 < n then
    stage3CondProb pmf i * deltaCost S z +
      (1 - stage3CondProb pmf i) * uncertainPhaseIValue S T pmf ⟨i.val + 1, h⟩ z (T i)
  else deltaCost S z

theorem uncertainPhaseIValue_last (S : TrafficSignal) {n : ℕ} [NeZero n] (T : Fin n → ℝ)
    (pmf : PMF (Fin n)) (x : StateVec) (t : ℝ) :
    uncertainPhaseIValue S T pmf ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ x t =
      phaseIValue S (T ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) (deltaCost S) x t := by
  have _ := S; rw [uncertainPhaseIValue]; dsimp only; rw [Nat.sub_self]; rfl

theorem uncertainPhaseIValue_succ (S : TrafficSignal) {n : ℕ} [NeZero n] (T : Fin n → ℝ)
    (pmf : PMF (Fin n)) {i : Fin n} (h : i.val + 1 < n) (x : StateVec) (t : ℝ) :
    uncertainPhaseIValue S T pmf i x t =
      phaseIValue S (T i)
        (fun z ↦ stage3CondProb pmf i * deltaCost S z + (1 - stage3CondProb pmf i) *
          uncertainPhaseIValue S T pmf ⟨i.val + 1, h⟩ z (T i)) x t := by
  dsimp only [uncertainPhaseIValue]
  let r := n - 1 - (i.val + 1)
  have hrem : n - 1 - i.val = r + 1 := by omega
  have hr_lt : r + 1 < n := by omega
  have hi_eq : (⟨n - 1 - (r + 1), by omega⟩ : Fin n) = i := Fin.ext (by dsimp [r]; omega)
  have hnext_eq : n - 1 - (⟨i.val + 1, h⟩ : Fin n).val = r := by dsimp [r]
  rw [hrem, hnext_eq, uncertainPhaseIAux, dite_eq_left hr_lt, hi_eq]

theorem uncertainPhaseIValue_eq_phaseIValue (S : TrafficSignal) {n : ℕ} [NeZero n]
    (T : Fin n → ℝ) (pmf : PMF (Fin n)) (i : Fin n) (x : StateVec) (t : ℝ) :
    uncertainPhaseIValue S T pmf i x t =
      phaseIValue S (T i) (uncertainTerminalCost S T pmf i) x t := by
  by_cases h : i.val + 1 < n
  · rw [uncertainPhaseIValue_succ S T pmf h]
    congr 1; ext z; rw [uncertainTerminalCost, dite_eq_left h]
  · have hi_last : i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
      Fin.ext (by have := i.isLt; dsimp; omega)
    subst hi_last
    rw [uncertainPhaseIValue_last]
    congr 1; ext z; rw [uncertainTerminalCost, dite_eq_right h]

private lemma uncertainPhaseIAux_bounds (S : TrafficSignal) (hDY : S.vBar / (2 * S.alpha) < S.DY)
    {n : ℕ} [NeZero n] {T : Fin n → ℝ} (hT : StrictMono T) (pmf : PMF (Fin n)) :
    ∀ (rem : ℕ) (hrem : rem < n),
      let i : Fin n := ⟨n - 1 - rem, by omega⟩
      let B : ℝ := phaseYRUniformBound S +
        S.c3 * (T ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ - T i)
      (∀ z ∈ spatialDomain S, 0 ≤ uncertainPhaseIAux S T pmf rem z (T i) ∧
        uncertainPhaseIAux S T pmf rem z (T i) ≤ B) ∧
      (∀ t ≤ T i, ∀ z ∈ spatialDomain S,
        0 ≤ uncertainPhaseIAux S T pmf rem z t ∧
        uncertainPhaseIAux S T pmf rem z t ≤
          phaseYRUniformBound S +
            S.c3 * (T ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ - t)) ∧
      (∀ t ≤ T i, ∀ z ∈ spatialDomain S, dCoord z = S.dStar →
        uncertainPhaseIAux S T pmf rem z t = 0) := by
  intro rem; induction rem with
  | zero =>
    intro hrem
    let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    have hg : ∀ z ∈ spatialDomain S, 0 ≤ deltaCost S z ∧ deltaCost S z ≤ phaseYRUniformBound S :=
      fun z hz ↦ ⟨deltaCost_nonneg S z, deltaCost_le_uniformBound hDY hz⟩
    have hbd : ∀ t ≤ T last, ∀ z ∈ spatialDomain S,
        0 ≤ phaseIValue S (T last) (deltaCost S) z t ∧
        phaseIValue S (T last) (deltaCost S) z t ≤
          phaseYRUniformBound S + S.c3 * (T last - t) := fun t ht z hz ↦
      ⟨phaseIValue_nonneg (T last) (fun _ _ ↦ deltaCost_nonneg S _) z t,
        by linarith [phaseIValue_le_bound ht hz hg]⟩
    refine ⟨?_, ?_, fun t ht z hz hdz ↦ ?_⟩
    · simpa [uncertainPhaseIAux, last, sub_self, mul_zero, add_zero] using hbd (T last) le_rfl
    · simpa [uncertainPhaseIAux, last] using hbd
    · exact phaseIValue_target_eq_zero ht hz hdz (fun _ _ ↦ deltaCost_nonneg S _)
        (deltaCost_target_eq_zero hz hdz)
  | succ r ih =>
    intro hr1
    obtain ⟨ih_T, ih_all, _⟩ := ih (Nat.lt_of_succ_lt hr1)
    let i : Fin n := ⟨n - 1 - (r + 1), by omega⟩
    let iNext : Fin n := ⟨n - 1 - r, by omega⟩
    let pHat := stage3CondProb pmf i
    have hpHat := stage3CondProb_mem_Icc pmf i
    have hi_lt : i < iNext := Fin.lt_def.mpr (by dsimp [i, iNext]; omega)
    have hTi_le : T i ≤ T iNext := (hT hi_lt).le
    let M : ℝ := phaseYRUniformBound S +
      S.c3 * (T ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ - T i)
    have hterm : ∀ z ∈ spatialDomain S,
        0 ≤ pHat * deltaCost S z + (1 - pHat) * uncertainPhaseIAux S T pmf r z (T i) ∧
        pHat * deltaCost S z + (1 - pHat) * uncertainPhaseIAux S T pmf r z (T i) ≤ M := by
      intro z hz
      obtain ⟨hw_nn, hw_le⟩ := ih_all (T i) hTi_le z hz
      refine ⟨add_nonneg (mul_nonneg hpHat.1 (deltaCost_nonneg S z))
          (mul_nonneg (sub_nonneg.mpr hpHat.2) hw_nn), ?_⟩
      have hd_le : deltaCost S z ≤ M := (deltaCost_le_uniformBound hDY hz).trans
        (le_add_of_nonneg_right (mul_nonneg S.c3_nonneg
          (sub_nonneg.mpr (hT.monotone (Fin.le_def.mpr (by dsimp [i]; omega))))))
      have hcomb : pHat * deltaCost S z + (1 - pHat) * uncertainPhaseIAux S T pmf r z (T i) ≤
          pHat * M + (1 - pHat) * M :=
        add_le_add (mul_le_mul_of_nonneg_left hd_le hpHat.1)
          (mul_le_mul_of_nonneg_left hw_le (sub_nonneg.mpr hpHat.2))
      linarith
    have hstep_eq : uncertainPhaseIAux S T pmf (r + 1) =
        phaseIValue S (T i)
          (fun z ↦ pHat * deltaCost S z + (1 - pHat) * uncertainPhaseIAux S T pmf r z (T i)) := by
      rw [uncertainPhaseIAux, dite_eq_left hr1]
    refine ⟨?_, ?_, ?_⟩
    · intro z hz; rw [hstep_eq, phaseIValue_terminal (T i) hz fun w hw ↦ (hterm w hw).1]
      exact hterm z hz
    · intro t ht z hz; rw [hstep_eq]
      refine ⟨phaseIValue_nonneg (T i) (fun w hw ↦ (hterm w hw).1) z t, ?_⟩
      have hle := phaseIValue_le_bound ht hz hterm
      dsimp only [M] at hle
      have hring : S.c3 * (T i - t) + (phaseYRUniformBound S +
          S.c3 * (T ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ - T i)) =
          phaseYRUniformBound S +
            S.c3 * (T ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ - t) := by ring
      linarith
    · intro t ht z hz hdz; rw [hstep_eq]
      refine phaseIValue_target_eq_zero ht hz hdz (fun w hw ↦ (hterm w hw).1) ?_
      have hnext0 := (ih (Nat.lt_of_succ_lt hr1)).2.2 (T i) hTi_le z hz hdz
      rw [deltaCost_target_eq_zero hz hdz, hnext0]; ring

theorem uncertainPhaseIValue_nonneg {S : TrafficSignal} (hDY : S.vBar / (2 * S.alpha) < S.DY)
    {n : ℕ} [NeZero n] {T : Fin n → ℝ} (hT : StrictMono T) (pmf : PMF (Fin n))
    (i : Fin n) {t : ℝ} (ht : t ≤ T i) {x : StateVec} (hx : x ∈ spatialDomain S) :
    0 ≤ uncertainPhaseIValue S T pmf i x t := by
  have hi_eq : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i :=
    Fin.ext (by have := i.isLt; dsimp; omega)
  have h := (uncertainPhaseIAux_bounds S hDY hT pmf (n - 1 - i.val) (by omega)).2.1 t
    (hi_eq ▸ ht) x hx
  exact h.1

theorem uncertainPhaseIValue_target_eq_zero {S : TrafficSignal}
    (hDY : S.vBar / (2 * S.alpha) < S.DY) {n : ℕ} [NeZero n] {T : Fin n → ℝ}
    (hT : StrictMono T) (pmf : PMF (Fin n)) (i : Fin n) {t : ℝ} (ht : t ≤ T i)
    {x : StateVec} (hx : x ∈ spatialDomain S) (hdx : dCoord x = S.dStar) :
    uncertainPhaseIValue S T pmf i x t = 0 := by
  have hi_eq : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i :=
    Fin.ext (by have := i.isLt; dsimp; omega)
  exact (uncertainPhaseIAux_bounds S hDY hT pmf (n - 1 - i.val) (by omega)).2.2 t
    (hi_eq ▸ ht) x hx hdx

/-- **Sequential Terminal Condition `eq:term_uncertain` (`opt_driving_under_uncert.tex:64–65`)**:
for $i + 1 < n$, $w^i(\x, T_i) = \hat{p}_i \delta(\x) + (1 - \hat{p}_i) w^{i+1}(\x, T_i)$. -/
theorem uncertainPhaseIValue_terminal_of_lt {S : TrafficSignal}
    (hDY : S.vBar / (2 * S.alpha) < S.DY) {n : ℕ} [NeZero n] {T : Fin n → ℝ} (hT : StrictMono T)
    (pmf : PMF (Fin n)) {i : Fin n} (h : i.val + 1 < n) {x : StateVec}
    (hx : x ∈ spatialDomain S) :
    uncertainPhaseIValue S T pmf i x (T i) =
      stage3CondProb pmf i * deltaCost S x +
        (1 - stage3CondProb pmf i) * uncertainPhaseIValue S T pmf ⟨i.val + 1, h⟩ x (T i) := by
  rw [uncertainPhaseIValue_succ S T pmf h]
  refine phaseIValue_terminal (T i) hx fun z hz ↦ ?_
  have hp := stage3CondProb_mem_Icc pmf i
  have hle : T i ≤ T ⟨i.val + 1, h⟩ := (hT (Fin.lt_def.mpr (by dsimp; omega))).le
  exact add_nonneg (mul_nonneg hp.1 (deltaCost_nonneg S z))
    (mul_nonneg (sub_nonneg.mpr hp.2) (uncertainPhaseIValue_nonneg hDY hT pmf _ hle hz))

/-- **Final Interval Terminal Condition (`opt_driving_under_uncert.tex:73`)**: on the last
interval $[T_{n-1}, T_n)$, $w^n(\x, T_n) = \delta(\x)$. -/
theorem uncertainPhaseIValue_terminal_last (S : TrafficSignal) {n : ℕ} [NeZero n]
    (T : Fin n → ℝ) (pmf : PMF (Fin n)) {x : StateVec} (hx : x ∈ spatialDomain S) :
    uncertainPhaseIValue S T pmf ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ x
        (T ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) =
      deltaCost S x := by
  rw [uncertainPhaseIValue_last]
  exact phaseIValue_terminal _ hx fun z _ ↦ deltaCost_nonneg S z

/-- Specialization of `uncertainPhaseIValue` to $n = 2$ (`opt_driving_under_uncert.tex:48–54`):
$(w^1, w^2)$ satisfies $w^2(\x, T_2) = \delta(\x)$ and
$w^1(\x, T_1) = p_1 \delta(\x) + (1 - p_1) w^2(\x, T_1)$. -/
theorem twoOutcome_uncertainPhaseIValue_eq {S : TrafficSignal}
    (hDY : S.vBar / (2 * S.alpha) < S.DY) {T : Fin 2 → ℝ} (hT : StrictMono T)
    (pmf : PMF (Fin 2)) {x : StateVec} (hx : x ∈ spatialDomain S) :
    uncertainPhaseIValue S T pmf 1 x (T 1) = deltaCost S x ∧
      uncertainPhaseIValue S T pmf 0 x (T 0) =
        (pmf 0).toReal * deltaCost S x +
          (1 - (pmf 0).toReal) * uncertainPhaseIValue S T pmf 1 x (T 0) := by
  refine ⟨uncertainPhaseIValue_terminal_last S T pmf hx, ?_⟩
  have ht := uncertainPhaseIValue_terminal_of_lt hDY hT pmf (i := (0 : Fin 2)) (by decide) hx
  rwa [stage3CondProb_binaryPrior_zero] at ht

/-- **HJB PDE Theorem for Sequential Uncertain Value Functions (`opt_driving_under_uncert.tex:61`,
`eqn:hjb_timedep`)**: for every $i \in \{0, \dots, n-1\}$, $(t, \x) \mapsto w^i(\x, t)$ is a
discontinuous backward-time Hamilton–Jacobi viscosity solution on
`(phaseStart t₀ T i, T i) × openSpatialDomain S`. -/
theorem isDiscontinuousBackwardHJSolutionOnSet_uncertainPhaseIValue {S : TrafficSignal}
    (hDY : S.vBar / (2 * S.alpha) < S.DY) {n : ℕ} [NeZero n] (t₀ : ℝ) {T : Fin n → ℝ}
    (hT : StrictMono T) (pmf : PMF (Fin n)) (i : Fin n) :
    Viscosity.IsDiscontinuousBackwardHJSolutionOnSet
      (Viscosity.bellmanHamiltonian (controlSet S) dynField (runningCost S))
      (Set.Ioo (phaseStart t₀ T i) (T i) ×ˢ openSpatialDomain S)
      (fun t x ↦ uncertainPhaseIValue S T pmf i x t) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let B : ℝ := phaseYRUniformBound S + S.c3 * (T last - T i)
  have hB_nn : 0 ≤ B := add_nonneg (phaseYRUniformBound_nonneg_aux S)
    (mul_nonneg S.c3_nonneg (sub_nonneg.mpr (hT.monotone (Fin.le_def.mpr
      (Nat.le_sub_one_of_lt i.isLt)))))
  have hg : ∀ z ∈ spatialDomain S,
      0 ≤ uncertainTerminalCost S T pmf i z ∧ uncertainTerminalCost S T pmf i z ≤ B := by
    intro z hz
    by_cases h : i.val + 1 < n
    · rw [uncertainTerminalCost, dite_eq_left h]
      let iNext : Fin n := ⟨i.val + 1, h⟩
      have hp := stage3CondProb_mem_Icc pmf i
      have hi_eq : (⟨n - 1 - (n - 1 - iNext.val), by omega⟩ : Fin n) = iNext :=
        Fin.ext (by dsimp [iNext]; omega)
      have hw := (uncertainPhaseIAux_bounds S hDY hT pmf (n - 1 - iNext.val)
        (by dsimp [iNext]; omega)).2.1 (T i) (by
          rw [hi_eq]; exact (hT (Fin.lt_def.mpr (by dsimp [iNext]; omega))).le) z hz
      change 0 ≤ stage3CondProb pmf i * deltaCost S z +
          (1 - stage3CondProb pmf i) * uncertainPhaseIValue S T pmf iNext z (T i) ∧
        stage3CondProb pmf i * deltaCost S z +
          (1 - stage3CondProb pmf i) * uncertainPhaseIValue S T pmf iNext z (T i) ≤ B
      have hw_nn : 0 ≤ uncertainPhaseIValue S T pmf iNext z (T i) := hw.1
      have hw_le : uncertainPhaseIValue S T pmf iNext z (T i) ≤ B := hw.2
      have hd_le : deltaCost S z ≤ B := (deltaCost_le_uniformBound hDY hz).trans
        (le_add_of_nonneg_right (mul_nonneg S.c3_nonneg (sub_nonneg.mpr (hT.monotone
          (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))))))
      refine ⟨add_nonneg (mul_nonneg hp.1 (deltaCost_nonneg S z))
          (mul_nonneg (sub_nonneg.mpr hp.2) hw_nn), ?_⟩
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left hd_le hp.1)
        (mul_le_mul_of_nonneg_left hw_le (sub_nonneg.mpr hp.2))
      linarith
    · rw [uncertainTerminalCost, dite_eq_right h]
      exact ⟨deltaCost_nonneg S z, (deltaCost_le_uniformBound hDY hz).trans
        (le_add_of_nonneg_right (mul_nonneg S.c3_nonneg (sub_nonneg.mpr (hT.monotone
          (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))))))⟩
  have hfun : (fun t x ↦ uncertainPhaseIValue S T pmf i x t) =
      fun t x ↦ phaseIValue S (T i) (uncertainTerminalCost S T pmf i) x t := by
    ext t x; exact uncertainPhaseIValue_eq_phaseIValue S T pmf i x t
  rw [hfun]
  exact isDiscontinuousBackwardHJSolutionOnSet_phaseIValue hB_nn hg

end UncertainBackwardDP

/-! ### Non-Anticipative Expected-Cost Optimization & Dynamic Programming Equivalence -/

section NonAnticipativeDP

/-- Non-anticipative scenario-indexed control strategy starting at `(i, t, x)`: every surviving
scenario `ω ≥ i` is `IsAdmissiblePhaseI S (T ω) t x (a ω) (exitT ω)`, and controls agree prior to
each branching epoch `T k` (`i ≤ k ≤ ω₁, ω₂ → ∀ r ∈ [t, T k), a ω₁ r = a ω₂ r`). -/
def IsAdmissibleNonAnticipative (S : TrafficSignal) {n : ℕ} (T : Fin n → ℝ) (i : Fin n)
    (t : ℝ) (x : StateVec) (a : Fin n → ℝ → ℝ) (exitT : Fin n → ℝ) : Prop :=
  (∀ ω, i ≤ ω → IsAdmissiblePhaseI S (T ω) t x (a ω) (exitT ω)) ∧
    ∀ k ω₁ ω₂, i ≤ k → k ≤ ω₁ → k ≤ ω₂ → ∀ r ∈ Set.Ico t (T k), a ω₁ r = a ω₂ r

lemma isAdmissibleNonAnticipative_def (S : TrafficSignal) {n : ℕ} (T : Fin n → ℝ) (i : Fin n)
    (t : ℝ) (x : StateVec) (a : Fin n → ℝ → ℝ) (exitT : Fin n → ℝ) :
    IsAdmissibleNonAnticipative S T i t x a exitT =
      ((∀ ω, i ≤ ω → IsAdmissiblePhaseI S (T ω) t x (a ω) (exitT ω)) ∧
        ∀ k ω₁ ω₂, i ≤ k → k ≤ ω₁ → k ≤ ω₂ → ∀ r ∈ Set.Ico t (T k), a ω₁ r = a ω₂ r) := by
  have _ := S; rw [IsAdmissibleNonAnticipative]

@[grind =] lemma isAdmissibleNonAnticipative_iff {S : TrafficSignal} {n : ℕ}
    {T : Fin n → ℝ} {i : Fin n} {t : ℝ} {x : StateVec} {a : Fin n → ℝ → ℝ}
    {exitT : Fin n → ℝ} :
    IsAdmissibleNonAnticipative S T i t x a exitT ↔
      (∀ ω, i ≤ ω → IsAdmissiblePhaseI S (T ω) t x (a ω) (exitT ω)) ∧
        ∀ k ω₁ ω₂, i ≤ k → k ≤ ω₁ → k ≤ ω₂ → ∀ r ∈ Set.Ico t (T k), a ω₁ r = a ω₂ r := by
  rw [isAdmissibleNonAnticipative_def]

/-- Early target hitting before branching epoch `T k` forces identical hitting times across all
surviving scenarios `ω₁, ω₂ ≥ k`. -/
theorem IsAdmissibleNonAnticipative.exitT_eq_of_lt {S : TrafficSignal} {n : ℕ}
    {T : Fin n → ℝ} (hT : StrictMono T) {i : Fin n} {t : ℝ} {x : StateVec}
    {a : Fin n → ℝ → ℝ} {exitT : Fin n → ℝ}
    (hadm : IsAdmissibleNonAnticipative S T i t x a exitT)
    {k ω₁ ω₂ : Fin n} (hik : i ≤ k) (hk₁ : k ≤ ω₁) (hk₂ : k ≤ ω₂)
    (hlt : exitT ω₁ < T k) : exitT ω₁ = exitT ω₂ := by
  have hadm₁ := isAdmissiblePhaseI_iff.mp (hadm.1 ω₁ (hik.trans hk₁))
  have hadm₂ := isAdmissiblePhaseI_iff.mp (hadm.1 ω₂ (hik.trans hk₂))
  have htraj : ∀ r ∈ Set.Icc t (exitT ω₁), odeTraj t x (a ω₁) r = odeTraj t x (a ω₂) r :=
    odeTraj_congr_Ico fun s hs ↦ hadm.2 k ω₁ ω₂ hik hk₁ hk₂ s ⟨hs.1, hs.2.trans hlt⟩
  rcases lt_trichotomy (exitT ω₁) (exitT ω₂) with hlt12 | heq | hgt12
  · have hltT₁ : exitT ω₁ < T ω₁ := hlt.trans_le (hT.monotone hk₁)
    have hhit₁ : dCoord (odeTraj t x (a ω₁) (exitT ω₁)) = S.dStar :=
      hadm₁.2.2.2.2.1.resolve_left hltT₁.ne
    have hgt₂ : S.dStar < dCoord (odeTraj t x (a ω₂) (exitT ω₁)) :=
      hadm₂.2.2.2.2.2.1 (exitT ω₁) ⟨hadm₁.2.2.1, hlt12⟩
    rw [← htraj (exitT ω₁) ⟨hadm₁.2.2.1, le_rfl⟩] at hgt₂
    exact absurd hhit₁ hgt₂.ne'
  · exact heq
  · have hltT₂ : exitT ω₂ < T ω₂ := (hgt12.trans hlt).trans_le (hT.monotone hk₂)
    have hhit₂ : dCoord (odeTraj t x (a ω₂) (exitT ω₂)) = S.dStar :=
      hadm₂.2.2.2.2.1.resolve_left hltT₂.ne
    have hgt₁ : S.dStar < dCoord (odeTraj t x (a ω₁) (exitT ω₂)) :=
      hadm₁.2.2.2.2.2.1 (exitT ω₂) ⟨hadm₂.2.2.1, hgt12⟩
    rw [htraj (exitT ω₂) ⟨hadm₂.2.2.1, hgt12.le⟩] at hgt₁
    exact absurd hhit₂ hgt₁.ne'

/-- Scenario-wise realized Phase-$I$ cost up to yellow transition $\widetilde{T}_Y = T_\omega$. -/
def scenarioCost (S : TrafficSignal) {n : ℕ} (x : StateVec) (t : ℝ)
    (a : Fin n → ℝ → ℝ) (exitT : Fin n → ℝ) (ω : Fin n) : ℝ :=
  phaseICost S (deltaCost S) x t (exitT ω) (a ω)

/-- Global expected cost
$\mathcal{C}(\x, t, a(\cdot)) = \mathbb{E}_{\mathrm{pmf}}[\int_t^{\tau_\omega}
K(\y_\omega(r), a_\omega(r))\,dr + \delta(\y_\omega(\tau_\omega))]$
(`opt_driving_under_uncert.tex:21–26`). -/
def uncertainExpectedCost (S : TrafficSignal) {n : ℕ} (pmf : PMF (Fin n)) (x : StateVec)
    (t : ℝ) (a : Fin n → ℝ → ℝ) (exitT : Fin n → ℝ) : ℝ :=
  ∫ ω, scenarioCost S x t a exitT ω ∂pmf.toMeasure

/-- Conditional expected cost given survival past $T_{i-1}$ ($\omega \ge i$). -/
def condExpectedCost (S : TrafficSignal) {n : ℕ} (pmf : PMF (Fin n)) (i : Fin n) (x : StateVec)
    (t : ℝ) (a : Fin n → ℝ → ℝ) (exitT : Fin n → ℝ) : ℝ :=
  (∑ ω : Fin n with i ≤ ω, (pmf ω).toReal * scenarioCost S x t a exitT ω) / tailProbSum pmf i

lemma scenarioCost_def (S : TrafficSignal) {n : ℕ} (x : StateVec) (t : ℝ)
    (a : Fin n → ℝ → ℝ) (exitT : Fin n → ℝ) (ω : Fin n) :
    scenarioCost S x t a exitT ω = phaseICost S (deltaCost S) x t (exitT ω) (a ω) := by
  have _ := S; rw [scenarioCost]

@[simp, grind =] lemma scenarioCost_apply (S : TrafficSignal) {n : ℕ} (x : StateVec) (t : ℝ)
    (a : Fin n → ℝ → ℝ) (exitT : Fin n → ℝ) (ω : Fin n) :
    scenarioCost S x t a exitT ω = phaseICost S (deltaCost S) x t (exitT ω) (a ω) := by
  rw [scenarioCost]

lemma uncertainExpectedCost_def (S : TrafficSignal) {n : ℕ} (pmf : PMF (Fin n)) (x : StateVec)
    (t : ℝ) (a : Fin n → ℝ → ℝ) (exitT : Fin n → ℝ) :
    uncertainExpectedCost S pmf x t a exitT =
      ∫ ω, scenarioCost S x t a exitT ω ∂pmf.toMeasure := by
  have _ := S; rw [uncertainExpectedCost]

lemma condExpectedCost_def (S : TrafficSignal) {n : ℕ} (pmf : PMF (Fin n)) (i : Fin n)
    (x : StateVec) (t : ℝ) (a : Fin n → ℝ → ℝ) (exitT : Fin n → ℝ) :
    condExpectedCost S pmf i x t a exitT =
      (∑ ω : Fin n with i ≤ ω, (pmf ω).toReal * scenarioCost S x t a exitT ω) /
        tailProbSum pmf i := by
  have _ := S; rw [condExpectedCost]

theorem uncertainExpectedCost_eq_sum (S : TrafficSignal) {n : ℕ} (pmf : PMF (Fin n))
    (x : StateVec) (t : ℝ) (a : Fin n → ℝ → ℝ) (exitT : Fin n → ℝ) :
    uncertainExpectedCost S pmf x t a exitT =
      ∑ ω : Fin n, (pmf ω).toReal * scenarioCost S x t a exitT ω := by
  rw [uncertainExpectedCost_def S, MeasureTheory.integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω), smul_eq_mul]

theorem condExpectedCost_zero_eq_uncertainExpectedCost (S : TrafficSignal) {n : ℕ} [NeZero n]
    (pmf : PMF (Fin n)) (x : StateVec) (t : ℝ) (a : Fin n → ℝ → ℝ) (exitT : Fin n → ℝ) :
    condExpectedCost S pmf 0 x t a exitT = uncertainExpectedCost S pmf x t a exitT := by
  rw [condExpectedCost_def S, tailProbSum_zero_eq_one, div_one, uncertainExpectedCost_eq_sum S]
  have hfilt : (Finset.univ.filter fun ω : Fin n ↦ (0 : Fin n) ≤ ω) = Finset.univ := by
    ext ω; simp
  rw [hfilt]

theorem condExpectedCost_nonneg {S : TrafficSignal} {n : ℕ} {T : Fin n → ℝ}
    (pmf : PMF (Fin n)) {i : Fin n} {t : ℝ} {x : StateVec} {a : Fin n → ℝ → ℝ}
    {exitT : Fin n → ℝ} (hadm : IsAdmissibleNonAnticipative S T i t x a exitT) :
    0 ≤ condExpectedCost S pmf i x t a exitT := by
  rw [condExpectedCost]
  refine div_nonneg (Finset.sum_nonneg fun ω hω ↦ mul_nonneg ENNReal.toReal_nonneg ?_) ?_
  · rw [scenarioCost_apply]
    exact phaseICost_nonneg (hadm.1 ω (Finset.mem_filter.mp hω).2) fun z _ ↦ deltaCost_nonneg S z
  · rw [tailProbSum_def]; exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private lemma condExpectedCost_eq_split {S : TrafficSignal} {n : ℕ} (pmf : PMF (Fin n))
    {i : Fin n} (h : i.val + 1 < n) (x : StateVec) (t : ℝ) (a : Fin n → ℝ → ℝ)
    (exitT : Fin n → ℝ) (hpos_i : 0 < tailProbSum pmf i)
    (hpos_n : 0 < tailProbSum pmf ⟨i.val + 1, h⟩) :
    let iNext : Fin n := ⟨i.val + 1, h⟩
    condExpectedCost S pmf i x t a exitT =
      stage3CondProb pmf i * scenarioCost S x t a exitT i +
        (1 - stage3CondProb pmf i) * condExpectedCost S pmf iNext x t a exitT := by
  intro iNext
  have htail : tailProbSum pmf i = (pmf i).toReal + tailProbSum pmf iNext :=
    tailProbSum_eq_add_succ pmf h
  have hsplit : (Finset.univ.filter fun ω : Fin n ↦ i ≤ ω) =
      insert i (Finset.univ.filter fun ω : Fin n ↦ iNext ≤ ω) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.le_iff_val_le_val, iNext]
    omega
  have hnot : i ∉ Finset.univ.filter fun ω : Fin n ↦ iNext ≤ ω := by
    simp [iNext, Fin.le_iff_val_le_val]
  rw [condExpectedCost, condExpectedCost, hsplit, Finset.sum_insert hnot, stage3CondProb_def]
  change ((pmf i).toReal * scenarioCost S x t a exitT i +
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin n ↦ iNext ≤ ω),
        (pmf ω).toReal * scenarioCost S x t a exitT ω) / tailProbSum pmf i =
    (pmf i).toReal / tailProbSum pmf i * scenarioCost S x t a exitT i +
      (1 - (pmf i).toReal / tailProbSum pmf i) *
        ((∑ ω ∈ Finset.univ.filter (fun ω : Fin n ↦ iNext ≤ ω),
          (pmf ω).toReal * scenarioCost S x t a exitT ω) / tailProbSum pmf iNext)
  have hpos_next : tailProbSum pmf iNext ≠ 0 := hpos_n.ne'
  rw [htail] at hpos_i ⊢
  field_simp [hpos_i.ne', hpos_next]
  ring

private lemma condExpectedCost_const_eq {S : TrafficSignal} {n : ℕ}
    (pmf : PMF (Fin n)) (i : Fin n) (hpos : 0 < tailProbSum pmf i) (x : StateVec) (t c : ℝ)
    {a : Fin n → ℝ → ℝ} {exitT : Fin n → ℝ}
    (hc : ∀ ω, i ≤ ω → scenarioCost S x t a exitT ω = c) :
    condExpectedCost S pmf i x t a exitT = c := by
  rw [condExpectedCost]
  have hsum : (∑ ω : Fin n with i ≤ ω, (pmf ω).toReal * scenarioCost S x t a exitT ω) =
      tailProbSum pmf i * c := by
    rw [tailProbSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    rw [hc ω (Finset.mem_filter.mp hω).2]
  rw [hsum, mul_div_cancel_left₀ _ hpos.ne']

private lemma stage3CondProb_eq_one_of_succ_zero {n : ℕ} (pmf : PMF (Fin n)) {i : Fin n}
    (h : i.val + 1 < n) (hpos : 0 < tailProbSum pmf i)
    (hzero : tailProbSum pmf ⟨i.val + 1, h⟩ = 0) :
    stage3CondProb pmf i = 1 := by
  rw [stage3CondProb_def, ← tailProbSum_def, tailProbSum_eq_add_succ pmf h, hzero, add_zero]
  rw [tailProbSum_eq_add_succ pmf h, hzero, add_zero] at hpos
  exact div_self hpos.ne'

private lemma condExpectedCost_eq_scenarioCost_of_succ_zero {S : TrafficSignal} {n : ℕ}
    (pmf : PMF (Fin n)) {i : Fin n} (h : i.val + 1 < n) (x : StateVec) (t : ℝ)
    (a : Fin n → ℝ → ℝ) (exitT : Fin n → ℝ) (hpos : 0 < tailProbSum pmf i)
    (hzero : tailProbSum pmf ⟨i.val + 1, h⟩ = 0) :
    condExpectedCost S pmf i x t a exitT = scenarioCost S x t a exitT i := by
  let iNext : Fin n := ⟨i.val + 1, h⟩
  have hsplit : (Finset.univ.filter fun ω : Fin n ↦ i ≤ ω) =
      insert i (Finset.univ.filter fun ω : Fin n ↦ iNext ≤ ω) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.le_iff_val_le_val, iNext]
    omega
  have hnot : i ∉ Finset.univ.filter fun ω : Fin n ↦ iNext ≤ ω := by
    simp [iNext, Fin.le_iff_val_le_val]
  have hpmf_zero : ∀ ω ∈ Finset.univ.filter fun ω : Fin n ↦ iNext ≤ ω,
      (pmf ω).toReal = 0 := by
    intro ω hω
    have hsum_zero : ∑ l : Fin n with iNext ≤ l, (pmf l).toReal = 0 := by
      simpa [tailProbSum_def] using hzero
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hsum_zero ω hω
  have htail : tailProbSum pmf i = (pmf i).toReal := by
    rw [tailProbSum_eq_add_succ pmf h, hzero, add_zero]
  have hpos_i : 0 < (pmf i).toReal := htail ▸ hpos
  rw [condExpectedCost, hsplit, Finset.sum_insert hnot, htail]
  have hsum_tail : ∑ ω ∈ Finset.univ.filter (fun ω : Fin n ↦ iNext ≤ ω),
      (pmf ω).toReal * scenarioCost S x t a exitT ω = 0 :=
    Finset.sum_eq_zero fun ω hω ↦ by rw [hpmf_zero ω hω, zero_mul]
  rw [hsum_tail, add_zero, mul_div_cancel_left₀ _ hpos_i.ne']

/-- **General $n$-Outcome Dynamic Programming Equivalence (`opt_driving_under_uncert.tex:56–75`)**:
assuming `StrictMono T`, `0 < tailProbSum pmf i` ($\mathbb{P}(\widetilde{T}_Y \ge T_i) > 0$), and
`v̄ / (2α) < D_Y`, for every stage `i : Fin n`, time `t ≤ T i`, and state `x ∈ spatialDomain S`,
the backward HJB value $w^i(\x, t)$ equals the infimum of conditional expected costs over all
non-anticipative adaptive control strategies. -/
theorem uncertainPhaseIValue_eq_sInf_condExpectedCost {S : TrafficSignal}
    (hDY : S.vBar / (2 * S.alpha) < S.DY) {n : ℕ} [NeZero n] {T : Fin n → ℝ} (hT : StrictMono T)
    (pmf : PMF (Fin n)) :
    ∀ (rem : ℕ) (hrem : rem < n),
      let i : Fin n := ⟨n - 1 - rem, by omega⟩
      0 < tailProbSum pmf i →
      ∀ (t : ℝ), t ≤ T i → ∀ x ∈ spatialDomain S,
        (uncertainPhaseIValue S T pmf i x t =
          sInf {c : ℝ | ∃ a exitT, IsAdmissibleNonAnticipative S T i t x a exitT ∧
            c = condExpectedCost S pmf i x t a exitT}) ∧
        (∀ ε > 0, ∃ a exitT, IsAdmissibleNonAnticipative S T i t x a exitT ∧
          condExpectedCost S pmf i x t a exitT < uncertainPhaseIValue S T pmf i x t + ε) := by
  intro rem; induction rem with
  | zero =>
    intro hrem i hpos_i t ht x hx
    have hi_last : i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := Fin.ext (by dsimp [i])
    have hpos_last : 0 < tailProbSum pmf ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
      hi_last ▸ hpos_i
    rw [hi_last] at ht ⊢
    have hset : {c : ℝ | ∃ a exitT,
        IsAdmissiblePhaseI S (T ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) t x a exitT ∧
          c = phaseICost S (deltaCost S) x t exitT a} =
        {c : ℝ | ∃ a exitT, IsAdmissibleNonAnticipative S T
            ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ t x a exitT ∧
          c = condExpectedCost S pmf
            ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ x t a exitT} := by
      ext c; constructor
      · rintro ⟨a₀, ex₀, hadm₀, rfl⟩
        refine ⟨fun _ ↦ a₀, fun _ ↦ ex₀, isAdmissibleNonAnticipative_iff.mpr ⟨fun ω hω ↦ ?_,
          fun k ω₁ ω₂ hik hk₁ hk₂ _ _ ↦ rfl⟩, ?_⟩
        · have hle : ω = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
            Fin.ext (le_antisymm (Nat.le_sub_one_of_lt ω.isLt) (Fin.le_iff_val_le_val.mp hω))
          rwa [hle]
        · exact (condExpectedCost_const_eq pmf _ hpos_last x t _ fun _ _ ↦ rfl).symm
      · rintro ⟨a, exitT, hadm, rfl⟩
        refine ⟨a _, exitT _, hadm.1 _ le_rfl, ?_⟩
        exact condExpectedCost_const_eq pmf _ hpos_last x t
          (phaseICost S (deltaCost S) x t (exitT _) (a _)) fun ω hω ↦ by
            have hle : ω = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
              Fin.ext (le_antisymm (Nat.le_sub_one_of_lt ω.isLt) (Fin.le_iff_val_le_val.mp hω))
            rw [hle, scenarioCost_apply]
    have heq : uncertainPhaseIValue S T pmf
        ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ x t =
        sInf {c : ℝ | ∃ a exitT, IsAdmissibleNonAnticipative S T
            ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ t x a exitT ∧
          c = condExpectedCost S pmf
            ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ x t a exitT} := by
      rw [uncertainPhaseIValue_last, phaseIValue_def, hset]
    refine ⟨heq, fun ε hε ↦ ?_⟩
    obtain ⟨ex₀, hadm₀⟩ := admissiblePhaseI_const_zero ht hx
    have hne : {c : ℝ | ∃ a exitT,
        IsAdmissiblePhaseI S (T ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) t x a exitT ∧
          c = phaseICost S (deltaCost S) x t exitT a}.Nonempty :=
      ⟨_, fun _ ↦ 0, ex₀, hadm₀, rfl⟩
    have hbdd : BddBelow {c : ℝ | ∃ a exitT,
        IsAdmissiblePhaseI S (T ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) t x a exitT ∧
          c = phaseICost S (deltaCost S) x t exitT a} :=
      ⟨0, fun _ ⟨_, _, hb, hc⟩ ↦ hc ▸ phaseICost_nonneg hb fun z _ ↦ deltaCost_nonneg S z⟩
    have hlt_sInf :
        phaseIValue S (T ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) (deltaCost S) x t <
          uncertainPhaseIValue S T pmf ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ x t + ε := by
      rw [uncertainPhaseIValue_last]; exact lt_add_of_pos_right _ hε
    rw [phaseIValue_def] at hlt_sInf
    obtain ⟨_, ⟨a₀, ex₁, hadm₁, rfl⟩, hlt⟩ := (csInf_lt_iff hbdd hne).mp hlt_sInf
    refine ⟨fun _ ↦ a₀, fun _ ↦ ex₁, isAdmissibleNonAnticipative_iff.mpr ⟨fun ω hω ↦ ?_,
      fun _ _ _ _ _ _ _ _ ↦ rfl⟩, ?_⟩
    · have hle : ω = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
        Fin.ext (le_antisymm (Nat.le_sub_one_of_lt ω.isLt) (Fin.le_iff_val_le_val.mp hω))
      rwa [hle]
    · rwa [condExpectedCost_const_eq pmf _ hpos_last x t _ fun _ _ ↦ rfl]
  | succ r ih =>
    intro hr1 i hpos_i t ht x hx
    have hlt_n : i.val + 1 < n := by dsimp [i]; omega
    let iNext : Fin n := ⟨i.val + 1, hlt_n⟩
    have hiNext_eq : iNext = ⟨n - 1 - r, by omega⟩ := Fin.ext (by dsimp [i, iNext]; omega)
    have hpHat := stage3CondProb_mem_Icc pmf i
    have hTi_lt : T i < T iNext := hT (Fin.lt_def.mpr (by dsimp [iNext]; omega))
    have hTi_le : T i ≤ T iNext := hTi_lt.le
    have hut_nn : ∀ z ∈ spatialDomain S, 0 ≤ uncertainTerminalCost S T pmf i z := by
      intro z hz; rw [uncertainTerminalCost, dite_eq_left hlt_n]
      exact add_nonneg (mul_nonneg hpHat.1 (deltaCost_nonneg S z))
        (mul_nonneg (sub_nonneg.mpr hpHat.2) (uncertainPhaseIValue_nonneg hDY hT pmf _ hTi_le hz))
    have hupper : ∀ ε > 0, ∃ a exitT, IsAdmissibleNonAnticipative S T i t x a exitT ∧
        condExpectedCost S pmf i x t a exitT < uncertainPhaseIValue S T pmf i x t + ε := by
      intro ε hε
      obtain ⟨ex₀_w, hadm₀_w⟩ := admissiblePhaseI_const_zero ht hx
      have hne₀ : {c : ℝ | ∃ b ex, IsAdmissiblePhaseI S (T i) t x b ex ∧
          c = phaseICost S (uncertainTerminalCost S T pmf i) x t ex b}.Nonempty :=
        ⟨_, fun _ ↦ 0, ex₀_w, hadm₀_w, rfl⟩
      have hbdd₀ : BddBelow {c : ℝ | ∃ b ex, IsAdmissiblePhaseI S (T i) t x b ex ∧
          c = phaseICost S (uncertainTerminalCost S T pmf i) x t ex b} :=
        ⟨0, fun _ ⟨_, _, hb, hc⟩ ↦ hc ▸ phaseICost_nonneg hb hut_nn⟩
      have hlt_sInf : phaseIValue S (T i) (uncertainTerminalCost S T pmf i) x t <
          uncertainPhaseIValue S T pmf i x t + ε / 2 := by
        rw [← uncertainPhaseIValue_eq_phaseIValue]; exact lt_add_of_pos_right _ (half_pos hε)
      rw [phaseIValue_def] at hlt_sInf
      obtain ⟨_, ⟨a₀, ex₀, hadm₀, rfl⟩, hlt₀⟩ := (csInf_lt_iff hbdd₀ hne₀).mp hlt_sInf
      rcases isAdmissiblePhaseI_iff.mp hadm₀ with
        ⟨ha₀_m, ha₀_c, ht_ex₀, hex₀_Ti, hexit₀, hpre₀, hsp₀⟩
      by_cases hex_eq : ex₀ = T i
      · subst hex_eq
        let y_i := odeTraj t x a₀ (T i)
        have hy_sp : y_i ∈ spatialDomain S := hsp₀ (T i) ⟨ht_ex₀, le_rfl⟩
        have hex_tail : ∃ a₁ exit₁, IsAdmissibleNonAnticipative S T iNext (T i) y_i a₁ exit₁ ∧
            (0 < tailProbSum pmf iNext →
              condExpectedCost S pmf iNext y_i (T i) a₁ exit₁ <
                uncertainPhaseIValue S T pmf iNext y_i (T i) + ε / 2) := by
          rcases eq_or_lt_of_le (tailProbSum_nonneg pmf iNext) with hzero_eq | hpos_next
          · have hex_const : ∀ ω, iNext ≤ ω →
                ∃ ex₁, IsAdmissiblePhaseI S (T ω) (T i) y_i (fun _ ↦ 0) ex₁ := fun ω hω ↦
              admissiblePhaseI_const_zero
                (hT.monotone (le_trans (Fin.le_def.mpr (by dsimp [iNext]; omega)) hω)) hy_sp
            refine ⟨fun _ _ ↦ 0,
              fun ω ↦ if hω : iNext ≤ ω then Classical.choose (hex_const ω hω) else T i,
              isAdmissibleNonAnticipative_iff.mpr ⟨fun ω hω ↦ ?_, fun _ _ _ _ _ _ _ _ ↦ rfl⟩,
              fun hpos ↦ absurd hpos (not_lt.mpr hzero_eq.symm.le)⟩
            rw [dite_eq_left hω]
            exact Classical.choose_spec (hex_const ω hω)
          · obtain ⟨a₁, exit₁, hadm₁, hcost₁⟩ :=
              (ih (Nat.lt_of_succ_lt hr1) (hiNext_eq ▸ hpos_next)
                (T i) (hiNext_eq ▸ hTi_le) y_i hy_sp).2 (ε / 2) (half_pos hε)
            rw [← hiNext_eq] at hcost₁
            exact ⟨a₁, exit₁, hiNext_eq ▸ hadm₁, fun _ ↦ hcost₁⟩
        obtain ⟨a₁, exit₁, hadm₁, hcost_tail⟩ := hex_tail
        let a : Fin n → ℝ → ℝ := fun ω s ↦
          if ω = i then a₀ s else if s < T i then a₀ s else a₁ ω s
        let exitT : Fin n → ℝ := fun ω ↦ if ω = i then T i else exit₁ ω
        have hai : a i = a₀ := funext fun _ ↦ ite_eq_left rfl
        have ha_ne : ∀ {ω : Fin n}, ω ≠ i → a ω = fun s ↦ if s < T i then a₀ s else a₁ ω s :=
          fun hω ↦ funext fun _ ↦ ite_eq_right hω
        have hna : ∀ k ω₁ ω₂, i ≤ k → k ≤ ω₁ → k ≤ ω₂ →
            ∀ s ∈ Set.Ico t (T k), a ω₁ s = a ω₂ s := by
          intro k ω₁ ω₂ hik hk₁ hk₂ s hs
          rcases eq_or_lt_of_le hik with rfl | hki
          · have h1 : a ω₁ s = a₀ s := by
              dsimp only [a]; split_ifs with hω hs_lt
              · rfl
              · rfl
              · exact absurd hs.2 hs_lt
            have h2 : a ω₂ s = a₀ s := by
              dsimp only [a]; split_ifs with hω hs_lt
              · rfl
              · rfl
              · exact absurd hs.2 hs_lt
            rw [h1, h2]
          · have hk_next : iNext ≤ k := Fin.le_def.mpr (by dsimp [iNext]; exact hki)
            have hne₁ : ω₁ ≠ i := ne_of_gt (lt_of_lt_of_le hki hk₁)
            have hne₂ : ω₂ ≠ i := ne_of_gt (lt_of_lt_of_le hki hk₂)
            rw [ha_ne hne₁, ha_ne hne₂]
            dsimp only
            by_cases hsTi : s < T i
            · rw [ite_eq_left hsTi, ite_eq_left hsTi]
            · rw [ite_eq_right hsTi, ite_eq_right hsTi]
              exact hadm₁.2 k ω₁ ω₂ hk_next hk₁ hk₂ s ⟨not_lt.mp hsTi, hs.2⟩
        have hadm_comb : IsAdmissibleNonAnticipative S T i t x a exitT := by
          refine isAdmissibleNonAnticipative_iff.mpr ⟨fun ω hω ↦ ?_, hna⟩
          rcases eq_or_lt_of_le hω with rfl | hlt_ω
          · have hex_i : exitT i = T i := ite_eq_left rfl
            rw [hai, hex_i]; exact hadm₀
          · have hω_next : iNext ≤ ω := Fin.le_def.mpr (by dsimp [iNext]; exact hlt_ω)
            have hω_ne : ω ≠ i := ne_of_gt hlt_ω
            have hadm_ω := isAdmissiblePhaseI_iff.mp (hadm₁.1 ω hω_next)
            obtain ⟨hm_s, hc_s, hs_1, hs_2⟩ := odeTraj_splice ht_ex₀ ha₀_m hadm_ω.1 ha₀_c
              hadm_ω.2.1 (x := x)
            have hex_eq : exitT ω = exit₁ ω := ite_eq_right hω_ne
            rw [ha_ne hω_ne]
            refine isAdmissiblePhaseI_mk hm_s hc_s (ht_ex₀.trans (hex_eq ▸ hadm_ω.2.2.1))
              (hex_eq ▸ hadm_ω.2.2.2.1) ?_ ?_ ?_
            · rw [hex_eq, hs_2 (exit₁ ω) hadm_ω.2.2.1]; exact hadm_ω.2.2.2.2.1
            · intro r hr; rw [hex_eq] at hr; by_cases hrTi : r ≤ T i
              · rw [hs_1 r ⟨hr.1, hrTi⟩]
                rcases eq_or_lt_of_le hrTi with rfl | hlt_r
                · have h_y := hadm_ω.2.2.2.2.2.1 (T i)
                    ⟨le_rfl, lt_of_le_of_ne hadm_ω.2.2.1 (fun h_eq ↦ by
                      rw [← h_eq] at hr; exact hr.2.ne rfl)⟩
                  rwa [odeTraj_self] at h_y
                · exact hpre₀ r ⟨hr.1, hlt_r⟩
              · rw [hs_2 r (le_of_not_ge hrTi)]
                exact hadm_ω.2.2.2.2.2.1 r ⟨le_of_not_ge hrTi, hr.2⟩
            · intro r hr; rw [hex_eq] at hr; by_cases hrTi : r ≤ T i
              · rw [hs_1 r ⟨hr.1, hrTi⟩]; exact hsp₀ r ⟨hr.1, hrTi⟩
              · rw [hs_2 r (le_of_not_ge hrTi)]
                exact hadm_ω.2.2.2.2.2.2 r ⟨le_of_not_ge hrTi, hr.2⟩
        rcases eq_or_lt_of_le (tailProbSum_nonneg pmf iNext) with hzero_eq | hpos_next
        · have hzero : tailProbSum pmf iNext = 0 := hzero_eq.symm
          have hp1 : stage3CondProb pmf i = 1 :=
            stage3CondProb_eq_one_of_succ_zero pmf hlt_n hpos_i hzero
          have hce_eq : condExpectedCost S pmf i x t a exitT =
              phaseICost S (uncertainTerminalCost S T pmf i) x t (T i) a₀ := by
            rw [condExpectedCost_eq_scenarioCost_of_succ_zero pmf hlt_n x t a exitT hpos_i hzero,
              scenarioCost_apply, phaseICost_apply, phaseICost_apply, hai,
              show exitT i = T i from ite_eq_left rfl, uncertainTerminalCost, dite_eq_left hlt_n,
              hp1]
            ring
          exact ⟨a, exitT, hadm_comb, by linarith [half_pos hε]⟩
        · have hcost₁ := hcost_tail hpos_next
          let I₀ := ∫ r in t..(T i), runningCost S (odeTraj t x a₀ r) (a₀ r)
          have hsc_i : scenarioCost S x t a exitT i = I₀ + deltaCost S y_i := by
            have hexi : exitT i = T i := ite_eq_left rfl
            rw [scenarioCost_apply, phaseICost_apply, hai, hexi]
          have hsc_next : ∀ ω, iNext ≤ ω →
              scenarioCost S x t a exitT ω = I₀ + scenarioCost S y_i (T i) a₁ exit₁ ω := by
            intro ω hω
            have hω_ne : ω ≠ i := by
              intro heq; subst heq
              exact absurd hω (not_le.mpr (Fin.lt_def.mpr (by dsimp [iNext]; omega)))
            have hadm_ω := isAdmissiblePhaseI_iff.mp (hadm₁.1 ω hω)
            obtain ⟨_, _, _, hs_2⟩ := odeTraj_splice ht_ex₀ ha₀_m hadm_ω.1 ha₀_c hadm_ω.2.1 (x := x)
            have hexω : exitT ω = exit₁ ω := ite_eq_right hω_ne
            rw [scenarioCost_apply, phaseICost_apply, scenarioCost_apply, phaseICost_apply,
              ha_ne hω_ne, hexω, hs_2 (exit₁ ω) hadm_ω.2.2.1,
              integral_runningCost_splice ht_ex₀ hadm_ω.2.2.1 x y_i ha₀_m hadm_ω.1 ha₀_c hadm_ω.2.1]
            dsimp only [I₀]; ring
          have hce_next : condExpectedCost S pmf iNext x t a exitT =
              I₀ + condExpectedCost S pmf iNext y_i (T i) a₁ exit₁ := by
            rw [condExpectedCost, condExpectedCost]
            have hsum : (∑ ω : Fin n with iNext ≤ ω,
                (pmf ω).toReal * scenarioCost S x t a exitT ω) =
                tailProbSum pmf iNext * I₀ +
                  ∑ ω : Fin n with iNext ≤ ω,
                    (pmf ω).toReal * scenarioCost S y_i (T i) a₁ exit₁ ω := by
              rw [tailProbSum_def, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ω hω ↦ ?_
              rw [hsc_next ω (Finset.mem_filter.mp hω).2]; ring
            rw [hsum, add_div, mul_div_cancel_left₀ _ hpos_next.ne']
          have hsplit := condExpectedCost_eq_split (S := S) pmf hlt_n x t a exitT hpos_i hpos_next
          change condExpectedCost S pmf i x t a exitT =
            stage3CondProb pmf i * scenarioCost S x t a exitT i +
              (1 - stage3CondProb pmf i) * condExpectedCost S pmf iNext x t a exitT at hsplit
          rw [hsc_i, hce_next] at hsplit
          have hcomb : condExpectedCost S pmf i x t a exitT ≤
              I₀ + stage3CondProb pmf i * deltaCost S y_i +
                (1 - stage3CondProb pmf i) *
                  (uncertainPhaseIValue S T pmf iNext y_i (T i) + ε / 2) := by
            rw [hsplit]
            have hle := mul_le_mul_of_nonneg_left hcost₁.le (sub_nonneg.mpr hpHat.2)
            linarith
          have hmul_eps : (1 - stage3CondProb pmf i) * (ε / 2) ≤ ε / 2 := by
            nlinarith [hpHat.1, hε]
          have hgoal_rhs : I₀ + stage3CondProb pmf i * deltaCost S y_i +
              (1 - stage3CondProb pmf i) * uncertainPhaseIValue S T pmf iNext y_i (T i) =
              phaseICost S (uncertainTerminalCost S T pmf i) x t (T i) a₀ := by
            rw [phaseICost_apply, uncertainTerminalCost, dite_eq_left hlt_n]
            dsimp only [I₀, y_i, iNext]; ring
          exact ⟨a, exitT, hadm_comb, by linarith⟩
      · have hex₀_lt : ex₀ < T i := lt_of_le_of_ne hex₀_Ti hex_eq
        have hadm_comb : IsAdmissibleNonAnticipative S T i t x (fun _ ↦ a₀) (fun _ ↦ ex₀) :=
          isAdmissibleNonAnticipative_iff.mpr ⟨fun ω hω ↦
            isAdmissiblePhaseI_mk ha₀_m ha₀_c ht_ex₀ (hex₀_Ti.trans (hT.monotone hω))
              (Or.inr (hexit₀.resolve_left hex_eq)) hpre₀ hsp₀,
            fun _ _ _ _ _ _ _ _ ↦ rfl⟩
        have hhit_ex : dCoord (odeTraj t x a₀ ex₀) = S.dStar := hexit₀.resolve_left hex_eq
        have hz_sp : odeTraj t x a₀ ex₀ ∈ spatialDomain S := hsp₀ ex₀ ⟨ht_ex₀, le_rfl⟩
        have hut_zero : uncertainTerminalCost S T pmf i (odeTraj t x a₀ ex₀) =
            deltaCost S (odeTraj t x a₀ ex₀) := by
          rw [uncertainTerminalCost, dite_eq_left hlt_n,
            deltaCost_target_eq_zero hz_sp hhit_ex,
            uncertainPhaseIValue_target_eq_zero hDY hT pmf _ (t := T i) hTi_le hz_sp hhit_ex]
          ring
        have hce_eq : condExpectedCost S pmf i x t (fun _ ↦ a₀) (fun _ ↦ ex₀) =
            phaseICost S (uncertainTerminalCost S T pmf i) x t ex₀ a₀ := by
          rw [condExpectedCost_const_eq pmf i hpos_i x t _ fun _ _ ↦ rfl,
            phaseICost_apply, hut_zero]
          rfl
        exact ⟨fun _ ↦ a₀, fun _ ↦ ex₀, hadm_comb, by rw [hce_eq]; linarith [half_pos hε]⟩
    obtain ⟨a_w, ex_w, hadm_w, _⟩ := hupper 1 zero_lt_one
    have hne_sInf : {c : ℝ | ∃ a exitT, IsAdmissibleNonAnticipative S T i t x a exitT ∧
        c = condExpectedCost S pmf i x t a exitT}.Nonempty :=
      ⟨_, a_w, ex_w, hadm_w, rfl⟩
    have hbdd_sInf : BddBelow {c : ℝ | ∃ a exitT, IsAdmissibleNonAnticipative S T i t x a exitT ∧
        c = condExpectedCost S pmf i x t a exitT} :=
      ⟨0, fun _ ⟨_, _, hb, hc⟩ ↦ hc ▸ condExpectedCost_nonneg pmf hb⟩
    refine ⟨le_antisymm ?_ ?_, hupper⟩
    · refine le_csInf hne_sInf ?_
      rintro _ ⟨a, exitT, hadm, rfl⟩
      let a₀ := a i
      let ex₀ := exitT i
      have hadm₀ := hadm.1 i le_rfl
      rcases isAdmissiblePhaseI_iff.mp hadm₀ with
        ⟨ha₀_m, ha₀_c, ht_ex₀, hex₀_Ti, hexit₀, hpre₀, hsp₀⟩
      by_cases hex_eq : ex₀ = T i
      · rcases eq_or_lt_of_le (tailProbSum_nonneg pmf iNext) with hzero_eq | hpos_next
        · have hzero : tailProbSum pmf iNext = 0 := hzero_eq.symm
          have hp1 : stage3CondProb pmf i = 1 :=
            stage3CondProb_eq_one_of_succ_zero pmf hlt_n hpos_i hzero
          rw [condExpectedCost_eq_scenarioCost_of_succ_zero pmf hlt_n x t a exitT hpos_i hzero,
            scenarioCost_apply, phaseICost_apply]
          have hval := phaseIValue_le_of_admissible hut_nn hadm₀
          rw [← uncertainPhaseIValue_eq_phaseIValue, phaseICost_apply,
            uncertainTerminalCost, dite_eq_left hlt_n, hp1] at hval
          linarith
        · let y_i := odeTraj t x a₀ (T i)
          have hy_sp : y_i ∈ spatialDomain S := hsp₀ (T i) ⟨ht, hex_eq ▸ le_rfl⟩
          have hadm_next : IsAdmissibleNonAnticipative S T iNext (T i) y_i a exitT := by
            refine isAdmissibleNonAnticipative_iff.mpr
              ⟨fun ω hω ↦ ?_, fun k ω₁ ω₂ hik hk₁ hk₂ s hs ↦ ?_⟩
            · have hi_ω : i ≤ ω := le_trans (Fin.le_def.mpr (by dsimp [iNext]; omega)) hω
              have hadm_ω := isAdmissiblePhaseI_iff.mp (hadm.1 ω hi_ω)
              have hTi_exω : T i ≤ exitT ω := by
                by_contra hlt_ex; push Not at hlt_ex
                have heq_ex := hadm.exitT_eq_of_lt hT le_rfl hi_ω le_rfl hlt_ex
                rw [heq_ex] at hlt_ex; exact hlt_ex.ne hex_eq
              have htraj_Ti : odeTraj t x (a ω) (T i) = y_i :=
                odeTraj_congr_Ico (fun s hs ↦ hadm.2 i ω i le_rfl hi_ω le_rfl s hs) (T i)
                  ⟨ht, le_rfl⟩
              have hcat : ∀ r, odeTraj (T i) y_i (a ω) r = odeTraj t x (a ω) r := fun r ↦ by
                rw [← htraj_Ti]; exact odeTraj_concat hadm_ω.1 hadm_ω.2.1
              refine isAdmissiblePhaseI_mk hadm_ω.1 hadm_ω.2.1 hTi_exω hadm_ω.2.2.2.1 ?_ ?_ ?_
              · rw [hcat]; exact hadm_ω.2.2.2.2.1
              · intro r hr; rw [hcat]; exact hadm_ω.2.2.2.2.2.1 r ⟨ht.trans hr.1, hr.2⟩
              · intro r hr; rw [hcat]; exact hadm_ω.2.2.2.2.2.2 r ⟨ht.trans hr.1, hr.2⟩
            · have hik_i : i ≤ k := le_trans (Fin.le_def.mpr (by dsimp [iNext]; omega)) hik
              exact hadm.2 k ω₁ ω₂ hik_i hk₁ hk₂ s ⟨ht.trans hs.1, hs.2⟩
          let I₀ := ∫ r in t..(T i), runningCost S (odeTraj t x a₀ r) (a₀ r)
          have hsc_i : scenarioCost S x t a exitT i = I₀ + deltaCost S y_i := by
            rw [scenarioCost_apply, phaseICost_apply, show exitT i = T i from hex_eq]
          have hsc_next : ∀ ω, iNext ≤ ω →
              scenarioCost S x t a exitT ω = I₀ + scenarioCost S y_i (T i) a exitT ω := by
            intro ω hω
            have hi_ω : i ≤ ω := le_trans (Fin.le_def.mpr (by dsimp [iNext]; omega)) hω
            have hadm_ω := isAdmissiblePhaseI_iff.mp (hadm.1 ω hi_ω)
            have hTi_exω : T i ≤ exitT ω := (hadm_next.1 ω hω).2.2.1
            have htraj_Ti : odeTraj t x (a ω) (T i) = y_i :=
              odeTraj_congr_Ico (fun s hs ↦ hadm.2 i ω i le_rfl hi_ω le_rfl s hs) (T i) ⟨ht, le_rfl⟩
            have hcat : ∀ r, odeTraj (T i) y_i (a ω) r = odeTraj t x (a ω) r := fun r ↦ by
              rw [← htraj_Ti]; exact odeTraj_concat hadm_ω.1 hadm_ω.2.1
            have hint_eq : ∫ r in t..(T i), runningCost S (odeTraj t x (a ω) r) (a ω r) = I₀ := by
              refine intervalIntegral.integral_congr_ae ?_
              filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (T i))] with s hsTi hs
              rw [Set.uIoc_of_le ht] at hs
              have hsa := hadm.2 i ω i le_rfl hi_ω le_rfl s ⟨hs.1.le, hs.2.lt_of_ne hsTi⟩
              simp only [runningCost_apply, hsa]; rfl
            rw [scenarioCost_apply, phaseICost_apply, scenarioCost_apply, phaseICost_apply,
              ← intervalIntegral.integral_add_adjacent_intervals
                (intervalIntegrable_runningCost hadm_ω.1 hadm_ω.2.1 t (T i))
                (intervalIntegrable_runningCost hadm_ω.1 hadm_ω.2.1 (T i) (exitT ω)),
              hint_eq, hcat (exitT ω)]
            simp only [runningCost_apply]; ring
          have hce_next : condExpectedCost S pmf iNext x t a exitT =
              I₀ + condExpectedCost S pmf iNext y_i (T i) a exitT := by
            rw [condExpectedCost, condExpectedCost]
            have hsum : (∑ ω : Fin n with iNext ≤ ω,
                (pmf ω).toReal * scenarioCost S x t a exitT ω) =
                tailProbSum pmf iNext * I₀ +
                  ∑ ω : Fin n with iNext ≤ ω,
                    (pmf ω).toReal * scenarioCost S y_i (T i) a exitT ω := by
              rw [tailProbSum_def, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ω hω ↦ ?_
              rw [hsc_next ω (Finset.mem_filter.mp hω).2]; ring
            rw [hsum, add_div, mul_div_cancel_left₀ _ hpos_next.ne']
          have hih_val : uncertainPhaseIValue S T pmf iNext y_i (T i) ≤
              condExpectedCost S pmf iNext y_i (T i) a exitT := by
            have h1 := (ih (Nat.lt_of_succ_lt hr1) (hiNext_eq ▸ hpos_next)
              (T i) (hiNext_eq ▸ hTi_le) y_i hy_sp).1
            rw [← hiNext_eq] at h1
            rw [h1]
            refine csInf_le ⟨0, fun _ ⟨_, _, hb, hc⟩ ↦ hc ▸ condExpectedCost_nonneg pmf hb⟩
              ⟨a, exitT, hadm_next, rfl⟩
          have hsplit := condExpectedCost_eq_split (S := S) pmf hlt_n x t a exitT hpos_i hpos_next
          change condExpectedCost S pmf i x t a exitT =
            stage3CondProb pmf i * scenarioCost S x t a exitT i +
              (1 - stage3CondProb pmf i) * condExpectedCost S pmf iNext x t a exitT at hsplit
          rw [hsc_i, hce_next] at hsplit
          have hadm₀_Ti : IsAdmissiblePhaseI S (T i) t x a₀ (T i) := hex_eq ▸ hadm₀
          have hval := phaseIValue_le_of_admissible hut_nn hadm₀_Ti
          rw [← uncertainPhaseIValue_eq_phaseIValue, phaseICost_apply, uncertainTerminalCost,
            dite_eq_left hlt_n] at hval
          nlinarith [hpHat.1, hpHat.2]
      · have hex₀_lt : ex₀ < T i := lt_of_le_of_ne hex₀_Ti hex_eq
        have hconst : ∀ ω, i ≤ ω →
            scenarioCost S x t a exitT ω = phaseICost S (deltaCost S) x t ex₀ a₀ := by
          intro ω hω
          have hex_eq_ω : exitT ω = ex₀ := (hadm.exitT_eq_of_lt hT le_rfl le_rfl hω hex₀_lt).symm
          have htr : odeTraj t x (a ω) ex₀ = odeTraj t x a₀ ex₀ :=
            odeTraj_congr_Ico
              (fun s hs ↦ hadm.2 i ω i le_rfl hω le_rfl s ⟨hs.1, hs.2.trans hex₀_lt⟩)
              ex₀ ⟨ht_ex₀, le_rfl⟩
          have hint : ∫ r in t..ex₀, runningCost S (odeTraj t x (a ω) r) (a ω r) =
              ∫ r in t..ex₀, runningCost S (odeTraj t x a₀ r) (a₀ r) := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [compl_mem_ae_iff.mpr (measure_singleton ex₀)] with s hs0 hs
            rw [Set.uIoc_of_le ht_ex₀] at hs
            have hsa := hadm.2 i ω i le_rfl hω le_rfl s
              ⟨hs.1.le, (hs.2.lt_of_ne hs0).trans hex₀_lt⟩
            simp only [runningCost_apply, hsa]; rfl
          rw [scenarioCost_apply, phaseICost_apply, hex_eq_ω, htr, hint, phaseICost_apply]
        rw [condExpectedCost_const_eq pmf i hpos_i x t _ hconst]
        have hhit_ex : dCoord (odeTraj t x a₀ ex₀) = S.dStar := hexit₀.resolve_left hex_eq
        have hz_sp : odeTraj t x a₀ ex₀ ∈ spatialDomain S := hsp₀ ex₀ ⟨ht_ex₀, le_rfl⟩
        have hut_zero : uncertainTerminalCost S T pmf i (odeTraj t x a₀ ex₀) =
            deltaCost S (odeTraj t x a₀ ex₀) := by
          rw [uncertainTerminalCost, dite_eq_left hlt_n,
            deltaCost_target_eq_zero hz_sp hhit_ex,
            uncertainPhaseIValue_target_eq_zero hDY hT pmf _ (t := T i) hTi_le hz_sp hhit_ex]
          ring
        have hval := phaseIValue_le_of_admissible hut_nn hadm₀
        rwa [← uncertainPhaseIValue_eq_phaseIValue, phaseICost_apply, hut_zero,
          ← phaseICost_apply] at hval
    · rw [le_iff_forall_pos_lt_add]
      intro ε hε
      obtain ⟨a, exitT, hadm, hlt⟩ := hupper ε hε
      exact lt_of_le_of_lt (csInf_le hbdd_sInf ⟨a, exitT, hadm, rfl⟩) hlt

/-- **Global Uncertain Expected-Cost Dynamic Programming (`opt_driving_under_uncert.tex:21–75`)**:
starting at initial time `t₀ ≤ T 0` and state `x ∈ spatialDomain S`, the first sequential backward
HJB value function $w^0(\x, t_0)$ equals the infimum of the global expected cost
$\mathcal{C}(\x, t_0, a(\cdot))$ over all non-anticipative adaptive control strategies. -/
theorem uncertainPhaseIValue_zero_eq_sInf_expectedCost {S : TrafficSignal}
    (hDY : S.vBar / (2 * S.alpha) < S.DY) {n : ℕ} [NeZero n] {T : Fin n → ℝ} (hT : StrictMono T)
    (pmf : PMF (Fin n)) {t₀ : ℝ} (ht₀ : t₀ ≤ T 0) {x : StateVec} (hx : x ∈ spatialDomain S) :
    uncertainPhaseIValue S T pmf 0 x t₀ =
      sInf {c : ℝ | ∃ a exitT, IsAdmissibleNonAnticipative S T 0 t₀ x a exitT ∧
        c = uncertainExpectedCost S pmf x t₀ a exitT} := by
  have h0_eq : (⟨n - 1 - (n - 1), Nat.sub_self (n - 1) ▸ NeZero.pos n⟩ : Fin n) = 0 :=
    Fin.ext (Nat.sub_self (n - 1))
  have hpos0 : 0 < tailProbSum pmf ⟨n - 1 - (n - 1), Nat.sub_self (n - 1) ▸ NeZero.pos n⟩ := by
    rw [h0_eq, tailProbSum_zero_eq_one]; exact zero_lt_one
  have h1 := (uncertainPhaseIValue_eq_sInf_condExpectedCost hDY hT pmf (n - 1)
    (Nat.sub_lt (NeZero.pos n) Nat.one_pos) hpos0 t₀ (by simp [ht₀]) x hx).1
  simp only [h0_eq] at h1
  rw [h1]
  congr 1; ext c
  simp only [Set.mem_ofPred_eq, condExpectedCost_zero_eq_uncertainExpectedCost]

end NonAnticipativeDP

end Papers.arxiv_2201_04521
