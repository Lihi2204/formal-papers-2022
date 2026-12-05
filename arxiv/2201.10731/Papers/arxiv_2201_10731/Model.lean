module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minling Feng, Kunpeng Wu, Shaofeng Lu, "A
   fast-solved model for energy-efficient train control based on convex optimization",
   arXiv:2201.10731 (v1), https://arxiv.org/abs/2201.10731. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Energy-Efficient Train Control Model and Nonconvexity Analysis

This module formalizes the discrete-space energy-efficient train control (EETC) optimization model,
its structural conservation and epigraph tightness laws, the nonconvexity mechanisms of the
original physical formulation, and the concrete Qingdao Metro Line 11 benchmark instance under
standard Lean axioms.

The journey of total distance $D$ is partitioned into $N$ equal segments of length $\Delta d$
connecting $N + 1$ candidate speed points $v_0, \dots, v_N$. Over each segment $i \in \{0, \dots,
N - 1\}$ connecting $v_i$ (`v i.castSucc`) to $v_{i+1}$ (`v i.succ`), the model enforces positive
speed limits, total running-time punctuality, quadratic Davis running resistance, mechanical energy
balance with variable track altitude differences, piecewise-linear traction and regenerative
braking electrical conversion bounds, motor force limits, and reciprocal-speed power limits,
minimizing net electrical energy $\sum_{i=1}^N E_i$.

## Main declarations

- **Program carrier**: `Papers.arxiv_2201_10731.TrainControlProgram`.
- **Equal-segment distance partition**: `Papers.arxiv_2201_10731.IsEqualSegmentPartition`,
  `Papers.arxiv_2201_10731.isEqualSegmentPartition_iff`,
  `Papers.arxiv_2201_10731.segLen_eq_div_of_isEqualSegmentPartition`.
- **Speed limits and convexity**: `Papers.arxiv_2201_10731.IsPositiveSpeed`,
  `Papers.arxiv_2201_10731.IsSpeedLimited`,
  `Papers.arxiv_2201_10731.convex_positiveSpeedSet`,
  `Papers.arxiv_2201_10731.convex_speedLimitedSet`.
- **Journey time and punctuality bounds**: `Papers.arxiv_2201_10731.journeyTime`,
  `Papers.arxiv_2201_10731.IsPunctual`,
  `Papers.arxiv_2201_10731.journeyTime_ge_sum_div_vMax`,
  `Papers.arxiv_2201_10731.segSpeed_ge_div_of_isPunctual`.
- **Davis drag and mechanical energy conservation**: `Papers.arxiv_2201_10731.davisDrag`,
  `Papers.arxiv_2201_10731.IsDavisDrag`,
  `Papers.arxiv_2201_10731.IsMechanicalEnergyBalanced`,
  `Papers.arxiv_2201_10731.work_eq_of_isMechanicalEnergyBalanced`,
  `Papers.arxiv_2201_10731.sum_work_eq_of_isMechanicalEnergyBalanced`.
- **Electrical conversion epigraph and convexity**:
  `Papers.arxiv_2201_10731.minSegmentElecEnergy`,
  `Papers.arxiv_2201_10731.IsElectricalEnergyBounded`,
  `Papers.arxiv_2201_10731.minSegmentElecEnergy_of_nonneg`,
  `Papers.arxiv_2201_10731.minSegmentElecEnergy_of_nonpos`,
  `Papers.arxiv_2201_10731.convexOn_minSegmentElecEnergy`,
  `Papers.arxiv_2201_10731.convex_electricalEnergyBoundedSet`.
- **Effort, power, objective, and coupled EETC problem**:
  `Papers.arxiv_2201_10731.IsEffortBounded`, `Papers.arxiv_2201_10731.IsPowerBounded`,
  `Papers.arxiv_2201_10731.netElectricalEnergy`,
  `Papers.arxiv_2201_10731.netElectricalEnergyLinearMap`,
  `Papers.arxiv_2201_10731.OrigDecision`,
  `Papers.arxiv_2201_10731.TrainControlProgram.IsOrigFeasible`,
  `Papers.arxiv_2201_10731.TrainControlProgram.origFeasibleSet`,
  `Papers.arxiv_2201_10731.TrainControlProgram.IsOrigOptimal`,
  `Papers.arxiv_2201_10731.elecEnergy_eq_minSegmentElecEnergy_of_isOrigOptimal`.
- **Nonconvexity of physical constraints**:
  `Papers.arxiv_2201_10731.journeyTime_midpoint_lt`,
  `Papers.arxiv_2201_10731.not_convex_punctualSet`,
  `Papers.arxiv_2201_10731.not_convex_powerBoundedSet`,
  `Papers.arxiv_2201_10731.not_convex_davisDragSet`,
  `Papers.arxiv_2201_10731.not_convex_mechanicalEnergyBalancedSet`.
- **Qingdao Metro Line 11 ($N = 238$) instantiation and nonconvexity witness**:
  `Papers.arxiv_2201_10731.qingdaoMetroLine11Program`,
  `Papers.arxiv_2201_10731.qingdaoMetroBenchmark`,
  `Papers.arxiv_2201_10731.qingdaoMetroBenchmark_isEqualSegmentPartition`,
  `Papers.arxiv_2201_10731.qingdaoMetroBenchmark_origFeasibleSet_nonempty`,
  `Papers.arxiv_2201_10731.exists_origFeasible_with_traction_and_braking`,
  `Papers.arxiv_2201_10731.not_convex_qingdaoMetroBenchmark_origFeasibleSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.10731v1`):
-  (Section 2.1): discrete EETC model formulation.
-  (eq. 1): `IsEqualSegmentPartition`, `isEqualSegmentPartition_iff`,
  `segLen_eq_div_of_isEqualSegmentPartition`.
-  (eq. 2): `IsPositiveSpeed`, `IsSpeedLimited`,
  `convex_positiveSpeedSet`, `convex_speedLimitedSet`.
-  (eq. 3): `journeyTime`, `IsPunctual`, `journeyTime_ge_sum_div_vMax`,
  `segSpeed_ge_div_of_isPunctual`.
-  (eq. 4): `davisDrag`, `IsDavisDrag`.
-  (eq. 5): `IsMechanicalEnergyBalanced`,
  `work_eq_of_isMechanicalEnergyBalanced`, `sum_work_eq_of_isMechanicalEnergyBalanced`.
- Traction and regenerative braking energy inequalities (Section 2.1, eqs. 6–7):
  `minSegmentElecEnergy`, `IsElectricalEnergyBounded`,
  `isElectricalEnergyBounded_iff_minSegmentElecEnergy_le`, `minSegmentElecEnergy_of_nonneg`,
  `minSegmentElecEnergy_of_nonpos`, `convexOn_minSegmentElecEnergy`,
  `convex_electricalEnergyBoundedSet`.
-  (eq. 8): `IsEffortBounded`, `convex_effortBoundedSet`.
-  (eq. 9): `IsPowerBounded`.
-  (eq. 10): `netElectricalEnergy`, `netElectricalEnergyLinearMap`,
  `convexOn_netElectricalEnergy`, `TrainControlProgram.IsOrigFeasible`,
  `TrainControlProgram.IsOrigOptimal`, `elecEnergy_eq_minSegmentElecEnergy_of_isOrigOptimal`.
- Nonconvexity analysis (Section 2.1, line 156): `journeyTime_midpoint_lt`,
  `not_convex_punctualSet`, `not_convex_powerBoundedSet`, `not_convex_davisDragSet`,
  `not_convex_mechanicalEnergyBalancedSet`.
- , ,
   (Section 3, Tables 1 & 2):
  `qingdaoMetroLine11Program`, `qingdaoMetroBenchmark`,
  `qingdaoMetroBenchmark_origFeasibleSet_nonempty`,
  `exists_origFeasible_with_traction_and_braking`,
  `not_convex_qingdaoMetroBenchmark_origFeasibleSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_10731

/-! ### Program Carrier -/

/-- Physical, route, and motor parameters for a discrete-space energy-efficient train control
problem over `N` equal track segments and `N + 1` candidate speed points. -/
@[ext]
structure TrainControlProgram (N : ℕ) where
  /-- Total route distance $D$ between two adjacent stations. -/
  totalDist : ℝ
  /-- Common length $\Delta d$ of each discrete track segment. -/
  segLen : ℝ
  /-- Target total running time $T$ between stations. -/
  targetTime : ℝ
  /-- Maximum admissible speed $V_{i,\max}$ at each candidate speed point
  $i \in \{0, \dots, N\}$. -/
  vMax : Fin (N + 1) → ℝ
  /-- Constant rolling-resistance term $A$ in the Davis drag equation. -/
  davisA : ℝ
  /-- Linear flange-resistance coefficient $B$ in the Davis drag equation. -/
  davisB : ℝ
  /-- Quadratic aerodynamic drag coefficient $C$ in the Davis drag equation. -/
  davisC : ℝ
  /-- Total train mass $M$. -/
  mass : ℝ
  /-- Gravitational acceleration $g$. -/
  gravity : ℝ
  /-- Track altitude change $\Delta H_i$ across segment $i$. -/
  altitudeDiff : Fin N → ℝ
  /-- Traction efficiency $\eta_t$ converting electrical energy into mechanical work. -/
  etaTrac : ℝ
  /-- Regenerative braking efficiency $\eta_b$ converting mechanical work into electrical energy. -/
  etaBrake : ℝ
  /-- Maximum braking force magnitude $F_{b,\max}$. -/
  fBrakeMax : ℝ
  /-- Maximum tractive force $F_{t,\max}$. -/
  fTracMax : ℝ
  /-- Maximum braking power magnitude $P_{b,\max}$. -/
  pBrakeMax : ℝ
  /-- Maximum tractive power $P_{t,\max}$. -/
  pTracMax : ℝ

/-! ### Equal-Segment Distance Partition -/

section DistancePartition

/-- Equal-segment partition relation $\sum_{i=1}^N \Delta d = D$ dividing total distance $D$ into
$N$ segments of equal length $\Delta d$. -/
def IsEqualSegmentPartition (N : ℕ) (D Δd : ℝ) : Prop :=
  (∑ _i : Fin N, Δd) = D

/-- Definitional expansion of `IsEqualSegmentPartition`. -/
lemma isEqualSegmentPartition_def (N : ℕ) (D Δd : ℝ) :
    IsEqualSegmentPartition N D Δd = ((∑ _i : Fin N, Δd) = D) := rfl

@[simp, grind =]
lemma isEqualSegmentPartition_iff (N : ℕ) (D Δd : ℝ) :
    IsEqualSegmentPartition N D Δd ↔ (N : ℝ) * Δd = D := by
  simp [IsEqualSegmentPartition]

/-- For a nonzero segment count `N ≠ 0`, an equal-segment partition uniquely determines
`Δd = D / N`. -/
theorem segLen_eq_div_of_isEqualSegmentPartition {N : ℕ} {D Δd : ℝ} (hN : N ≠ 0)
    (h : IsEqualSegmentPartition N D Δd) : Δd = D / (N : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hmul : Δd * (N : ℝ) = D := by
    rw [mul_comm]
    exact isEqualSegmentPartition_iff N D Δd |>.mp h
  exact eq_div_of_mul_eq hN' hmul

end DistancePartition

/-! ### Candidate Speed Limits and Convexity -/

section SpeedLimits

/-- Strict positivity $0 < v_i$ at every candidate speed point $i \in \{0, \dots, N\}$. -/
def IsPositiveSpeed {N : ℕ} (v : Fin (N + 1) → ℝ) : Prop :=
  ∀ i : Fin (N + 1), 0 < v i

/-- Definitional expansion of `IsPositiveSpeed`. -/
lemma isPositiveSpeed_def {N : ℕ} (v : Fin (N + 1) → ℝ) :
    IsPositiveSpeed v = ∀ i : Fin (N + 1), 0 < v i := rfl

@[simp, grind =]
lemma isPositiveSpeed_iff {N : ℕ} {v : Fin (N + 1) → ℝ} :
    IsPositiveSpeed v ↔ ∀ i : Fin (N + 1), 0 < v i := Iff.rfl

/-- Candidate speed profile constraint $0 < v_i \le V_{i,\max}$ at all $N + 1$ points. -/
def IsSpeedLimited {N : ℕ} (vMax v : Fin (N + 1) → ℝ) : Prop :=
  ∀ i : Fin (N + 1), 0 < v i ∧ v i ≤ vMax i

/-- Definitional expansion of `IsSpeedLimited`. -/
lemma isSpeedLimited_def {N : ℕ} (vMax v : Fin (N + 1) → ℝ) :
    IsSpeedLimited vMax v = ∀ i : Fin (N + 1), 0 < v i ∧ v i ≤ vMax i := rfl

@[simp, grind =]
lemma isSpeedLimited_iff {N : ℕ} {vMax v : Fin (N + 1) → ℝ} :
    IsSpeedLimited vMax v ↔ ∀ i : Fin (N + 1), 0 < v i ∧ v i ≤ vMax i := Iff.rfl

/-- Any speed-limited trajectory has strictly positive speeds at all candidate points. -/
theorem IsSpeedLimited.isPositiveSpeed {N : ℕ} {vMax v : Fin (N + 1) → ℝ}
    (h : IsSpeedLimited vMax v) : IsPositiveSpeed v :=
  fun i ↦ (h i).1

/-- Pointwise strict positivity projection from `IsSpeedLimited`. -/
theorem IsSpeedLimited.pos {N : ℕ} {vMax v : Fin (N + 1) → ℝ}
    (h : IsSpeedLimited vMax v) (i : Fin (N + 1)) : 0 < v i :=
  (h i).1

/-- Pointwise upper speed-limit projection from `IsSpeedLimited`. -/
theorem IsSpeedLimited.le_vMax {N : ℕ} {vMax v : Fin (N + 1) → ℝ}
    (h : IsSpeedLimited vMax v) (i : Fin (N + 1)) : v i ≤ vMax i :=
  (h i).2

/-- The set of strictly positive candidate speed trajectories is convex. -/
theorem convex_positiveSpeedSet {N : ℕ} :
    Convex ℝ {v : Fin (N + 1) → ℝ | IsPositiveSpeed v} := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab i
  change 0 < a * v₁ i + b * v₂ i
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hv₂ i
  · have h1 : 0 < a * v₁ i := mul_pos ha' (hv₁ i)
    have h2 : 0 ≤ b * v₂ i := mul_nonneg hb (hv₂ i).le
    linarith

/-- The set of speed-limited candidate speed trajectories is convex. -/
theorem convex_speedLimitedSet {N : ℕ} (vMax : Fin (N + 1) → ℝ) :
    Convex ℝ {v : Fin (N + 1) → ℝ | IsSpeedLimited vMax v} := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab i
  refine ⟨convex_positiveSpeedSet hv₁.isPositiveSpeed hv₂.isPositiveSpeed ha hb hab i, ?_⟩
  change a * v₁ i + b * v₂ i ≤ vMax i
  calc
    a * v₁ i + b * v₂ i ≤ a * vMax i + b * vMax i :=
      add_le_add (mul_le_mul_of_nonneg_left (hv₁.le_vMax i) ha)
        (mul_le_mul_of_nonneg_left (hv₂.le_vMax i) hb)
    _ = (a + b) * vMax i := by ring
    _ = vMax i := by rw [hab, one_mul]

end SpeedLimits

/-! ### Journey Time and Punctuality Constraint -/

section JourneyTime

/-- Total elapsed journey time $\sum_{i=1}^N \Delta d / v_i$ evaluated from segment end-point
speeds `v i.succ`. -/
noncomputable def journeyTime {N : ℕ} (Δd : ℝ) (v : Fin (N + 1) → ℝ) : ℝ :=
  ∑ i : Fin N, Δd / v i.succ

/-- Definitional expansion of `journeyTime`. -/
lemma journeyTime_def {N : ℕ} (Δd : ℝ) (v : Fin (N + 1) → ℝ) :
    journeyTime Δd v = ∑ i : Fin N, Δd / v i.succ := rfl

/-- Punctuality constraint requiring total elapsed journey time to match target running time $T$. -/
def IsPunctual {N : ℕ} (Δd T : ℝ) (v : Fin (N + 1) → ℝ) : Prop :=
  journeyTime Δd v = T

/-- Definitional expansion of `IsPunctual`. -/
lemma isPunctual_def {N : ℕ} (Δd T : ℝ) (v : Fin (N + 1) → ℝ) :
    IsPunctual Δd T v = (journeyTime Δd v = T) := rfl

@[simp, grind =]
lemma isPunctual_iff {N : ℕ} (Δd T : ℝ) (v : Fin (N + 1) → ℝ) :
    IsPunctual Δd T v ↔ journeyTime Δd v = T := Iff.rfl

/-- Under nonnegative segment length `0 ≤ Δd`, any speed-limited trajectory takes at least the
minimum running time achieved at the speed limit `vMax`. -/
theorem journeyTime_ge_sum_div_vMax {N : ℕ} {Δd : ℝ} {vMax v : Fin (N + 1) → ℝ}
    (hΔd : 0 ≤ Δd) (hv : IsSpeedLimited vMax v) :
    (∑ i : Fin N, Δd / vMax i.succ) ≤ journeyTime Δd v := by
  rw [journeyTime_def]
  exact Finset.sum_le_sum fun i _ ↦
    div_le_div_of_nonneg_left hΔd (hv.pos i.succ) (hv.le_vMax i.succ)

/-- Every positive-speed punctual trajectory with `0 < Δd` and `0 < T` has every segment speed
uniformly bounded away from zero by `Δd / T ≤ v i.succ`. -/
theorem segSpeed_ge_div_of_isPunctual {N : ℕ} {Δd T : ℝ} {v : Fin (N + 1) → ℝ}
    (hΔd : 0 < Δd) (hT : 0 < T) (hv : IsPositiveSpeed v) (hp : IsPunctual Δd T v)
    (i : Fin N) : Δd / T ≤ v i.succ := by
  have hterm_le : Δd / v i.succ ≤ T := by
    rw [← hp, journeyTime_def]
    exact Finset.single_le_sum (fun j _ ↦ div_nonneg hΔd.le (hv j.succ).le) (Finset.mem_univ i)
  have hvi : 0 < v i.succ := hv i.succ
  rw [div_le_iff₀ hT]
  have hmul : Δd ≤ T * v i.succ := by
    have h' := (div_le_iff₀ hvi).mp hterm_le
    linarith
  linarith

end JourneyTime

/-! ### Davis Drag Equation and Mechanical Energy Conservation -/

section Mechanics

/-- Quadratic Davis running resistance $A + B s + C s^2$ at speed $s$. -/
def davisDrag (A B C s : ℝ) : ℝ :=
  A + B * s + C * s ^ 2

/-- Definitional expansion of `davisDrag`. -/
lemma davisDrag_def (A B C s : ℝ) :
    davisDrag A B C s = A + B * s + C * s ^ 2 := rfl

@[simp, grind =]
lemma davisDrag_apply (A B C s : ℝ) :
    davisDrag A B C s = A + B * s + C * s ^ 2 := rfl

/-- Segmentwise Davis drag constraint $f_i = A + B v_i + C v_i^2$ evaluated at `v i.succ`. -/
def IsDavisDrag {N : ℕ} (A B C : ℝ) (v : Fin (N + 1) → ℝ) (f : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, f i = davisDrag A B C (v i.succ)

/-- Definitional expansion of `IsDavisDrag`. -/
lemma isDavisDrag_def {N : ℕ} (A B C : ℝ) (v : Fin (N + 1) → ℝ) (f : Fin N → ℝ) :
    IsDavisDrag A B C v f = ∀ i : Fin N, f i = davisDrag A B C (v i.succ) := rfl

@[simp, grind =]
lemma isDavisDrag_iff {N : ℕ} (A B C : ℝ) (v : Fin (N + 1) → ℝ) (f : Fin N → ℝ) :
    IsDavisDrag A B C v f ↔ ∀ i : Fin N, f i = davisDrag A B C (v i.succ) := Iff.rfl

/-- Segmentwise mechanical energy conservation equation balancing tractive/braking work against
kinetic energy change, drag work, and gravitational potential energy change. -/
def IsMechanicalEnergyBalanced {N : ℕ} (Δd M g : ℝ) (ΔH : Fin N → ℝ)
    (v : Fin (N + 1) → ℝ) (f F : Fin N → ℝ) : Prop :=
  ∀ i : Fin N,
    F i * Δd - (1 / 2 : ℝ) * M * ((v i.succ) ^ 2 - (v i.castSucc) ^ 2) -
      f i * Δd - M * g * ΔH i = 0

/-- Definitional expansion of `IsMechanicalEnergyBalanced`. -/
lemma isMechanicalEnergyBalanced_def {N : ℕ} (Δd M g : ℝ) (ΔH : Fin N → ℝ)
    (v : Fin (N + 1) → ℝ) (f F : Fin N → ℝ) :
    IsMechanicalEnergyBalanced Δd M g ΔH v f F =
      ∀ i : Fin N,
        F i * Δd - (1 / 2 : ℝ) * M * ((v i.succ) ^ 2 - (v i.castSucc) ^ 2) -
          f i * Δd - M * g * ΔH i = 0 := rfl

@[simp, grind =]
lemma isMechanicalEnergyBalanced_iff {N : ℕ} (Δd M g : ℝ) (ΔH : Fin N → ℝ)
    (v : Fin (N + 1) → ℝ) (f F : Fin N → ℝ) :
    IsMechanicalEnergyBalanced Δd M g ΔH v f F ↔
      ∀ i : Fin N,
        F i * Δd - (1 / 2 : ℝ) * M * ((v i.succ) ^ 2 - (v i.castSucc) ^ 2) -
          f i * Δd - M * g * ΔH i = 0 := Iff.rfl

/-- Segment mechanical work identity expressing `F i * Δd` as the sum of kinetic energy change,
drag work, and potential energy change across segment `i`. -/
theorem work_eq_of_isMechanicalEnergyBalanced {N : ℕ} {Δd M g : ℝ} {ΔH : Fin N → ℝ}
    {v : Fin (N + 1) → ℝ} {f F : Fin N → ℝ}
    (h : IsMechanicalEnergyBalanced Δd M g ΔH v f F) (i : Fin N) :
    F i * Δd =
      (1 / 2 : ℝ) * M * ((v i.succ) ^ 2 - (v i.castSucc) ^ 2) + f i * Δd + M * g * ΔH i := by
  linarith [h i]

private lemma sum_fin_succ_sub_castSucc :
    ∀ {N : ℕ} (φ : Fin (N + 1) → ℝ),
      (∑ i : Fin N, (φ i.succ - φ i.castSucc)) = φ (Fin.last N) - φ 0
  | 0, φ => by simp
  | N + 1, φ => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_succ_sub_castSucc (fun j : Fin (N + 1) ↦ φ j.castSucc)
    have hcongr :
        (∑ i : Fin N, (φ i.castSucc.succ - φ i.castSucc.castSucc)) =
          ∑ i : Fin N, (φ i.succ.castSucc - φ i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, ih, Fin.succ_last, Fin.castSucc_zero]
    ring

/-- Global telescoping mechanical energy conservation across all `N` segments: total tractive and
braking mechanical work equals net terminal-minus-initial kinetic energy plus cumulative drag work
and net gravitational potential energy change. -/
theorem sum_work_eq_of_isMechanicalEnergyBalanced {N : ℕ} {Δd M g : ℝ} {ΔH : Fin N → ℝ}
    {v : Fin (N + 1) → ℝ} {f F : Fin N → ℝ}
    (h : IsMechanicalEnergyBalanced Δd M g ΔH v f F) :
    (∑ i : Fin N, F i * Δd) =
      (1 / 2 : ℝ) * M * ((v (Fin.last N)) ^ 2 - (v 0) ^ 2) +
        (∑ i : Fin N, f i * Δd) + M * g * ∑ i : Fin N, ΔH i := by
  calc
    (∑ i : Fin N, F i * Δd)
      = ∑ i : Fin N,
          ((1 / 2 : ℝ) * M * ((v i.succ) ^ 2 - (v i.castSucc) ^ 2) +
            f i * Δd + M * g * ΔH i) :=
        Finset.sum_congr rfl fun i _ ↦ work_eq_of_isMechanicalEnergyBalanced h i
    _ = (1 / 2 : ℝ) * M * (∑ i : Fin N, ((v i.succ) ^ 2 - (v i.castSucc) ^ 2)) +
          (∑ i : Fin N, f i * Δd) + M * g * ∑ i : Fin N, ΔH i := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (1 / 2 : ℝ) * M * ((v (Fin.last N)) ^ 2 - (v 0) ^ 2) +
          (∑ i : Fin N, f i * Δd) + M * g * ∑ i : Fin N, ΔH i := by
        rw [sum_fin_succ_sub_castSucc (fun j ↦ (v j) ^ 2)]

end Mechanics

/-! ### Traction and Regenerative Braking Electrical Energy Conversion -/

section ElectricalEnergy

/-- Pointwise minimum electrical energy $\max(F_i \Delta d / \eta_t, F_i \Delta d \eta_b)$
required on a segment with mechanical effort `Fi`. -/
noncomputable def minSegmentElecEnergy (Δd ηt ηb Fi : ℝ) : ℝ :=
  max (Fi * Δd / ηt) (Fi * Δd * ηb)

/-- Definitional expansion of `minSegmentElecEnergy`. -/
lemma minSegmentElecEnergy_def (Δd ηt ηb Fi : ℝ) :
    minSegmentElecEnergy Δd ηt ηb Fi = max (Fi * Δd / ηt) (Fi * Δd * ηb) := rfl

@[simp, grind =]
lemma minSegmentElecEnergy_apply (Δd ηt ηb Fi : ℝ) :
    minSegmentElecEnergy Δd ηt ηb Fi = max (Fi * Δd / ηt) (Fi * Δd * ηb) := rfl

/-- Segmentwise epigraph inequalities $E_i \ge F_i \Delta d / \eta_t$ and
$E_i \ge F_i \Delta d \eta_b$ governing electrical traction consumption and regenerative braking
recovery. -/
def IsElectricalEnergyBounded {N : ℕ} (Δd ηt ηb : ℝ) (F E : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, F i * Δd / ηt ≤ E i ∧ F i * Δd * ηb ≤ E i

/-- Definitional expansion of `IsElectricalEnergyBounded`. -/
lemma isElectricalEnergyBounded_def {N : ℕ} (Δd ηt ηb : ℝ) (F E : Fin N → ℝ) :
    IsElectricalEnergyBounded Δd ηt ηb F E =
      ∀ i : Fin N, F i * Δd / ηt ≤ E i ∧ F i * Δd * ηb ≤ E i := rfl

@[simp, grind =]
lemma isElectricalEnergyBounded_iff {N : ℕ} (Δd ηt ηb : ℝ) (F E : Fin N → ℝ) :
    IsElectricalEnergyBounded Δd ηt ηb F E ↔
      ∀ i : Fin N, F i * Δd / ηt ≤ E i ∧ F i * Δd * ηb ≤ E i := Iff.rfl

/-- Equivalence between the pair of electrical conversion inequalities and the epigraph bound of
`minSegmentElecEnergy`. -/
theorem isElectricalEnergyBounded_iff_minSegmentElecEnergy_le {N : ℕ} (Δd ηt ηb : ℝ)
    (F E : Fin N → ℝ) :
    IsElectricalEnergyBounded Δd ηt ηb F E ↔
      ∀ i : Fin N, minSegmentElecEnergy Δd ηt ηb (F i) ≤ E i := by
  simp only [isElectricalEnergyBounded_iff, minSegmentElecEnergy_apply, max_le_iff]

/-- In traction or coasting mode (`0 ≤ Fi`) with `0 ≤ Δd`, `0 < ηt`, and `ηb * ηt ≤ 1`,
the piecewise-linear electrical energy formula evaluates to `Fi * Δd / ηt`. -/
theorem minSegmentElecEnergy_of_nonneg {Δd ηt ηb Fi : ℝ} (hΔd : 0 ≤ Δd) (hηt : 0 < ηt)
    (hη : ηb * ηt ≤ 1) (hFi : 0 ≤ Fi) :
    minSegmentElecEnergy Δd ηt ηb Fi = Fi * Δd / ηt := by
  rw [minSegmentElecEnergy_apply, max_eq_left_iff, le_div_iff₀ hηt]
  have hwork : 0 ≤ Fi * Δd := mul_nonneg hFi hΔd
  nlinarith

/-- In regenerative braking or coasting mode (`Fi ≤ 0`) with `0 ≤ Δd`, `0 < ηt`, and
`ηb * ηt ≤ 1`, the piecewise-linear electrical energy formula evaluates to `Fi * Δd * ηb`. -/
theorem minSegmentElecEnergy_of_nonpos {Δd ηt ηb Fi : ℝ} (hΔd : 0 ≤ Δd) (hηt : 0 < ηt)
    (hη : ηb * ηt ≤ 1) (hFi : Fi ≤ 0) :
    minSegmentElecEnergy Δd ηt ηb Fi = Fi * Δd * ηb := by
  rw [minSegmentElecEnergy_apply, max_eq_right_iff, div_le_iff₀ hηt]
  have hwork : Fi * Δd ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hFi hΔd
  nlinarith

/-- Pointwise convexity of `minSegmentElecEnergy Δd ηt ηb` as the maximum of two linear functions
of mechanical effort. -/
theorem convexOn_minSegmentElecEnergy (Δd ηt ηb : ℝ) :
    ConvexOn ℝ Set.univ (minSegmentElecEnergy Δd ηt ηb) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, minSegmentElecEnergy_apply, max_le_iff]
  constructor
  · have hlin : (a * x + b * y) * Δd / ηt = a * (x * Δd / ηt) + b * (y * Δd / ηt) := by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  · have hlin : (a * x + b * y) * Δd * ηb = a * (x * Δd * ηb) + b * (y * Δd * ηb) := by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

/-- Joint convexity of the electrical energy epigraph constraint set in `(F, E)`. -/
theorem convex_electricalEnergyBoundedSet {N : ℕ} (Δd ηt ηb : ℝ) :
    Convex ℝ {p : (Fin N → ℝ) × (Fin N → ℝ) | IsElectricalEnergyBounded Δd ηt ηb p.1 p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb _ i
  obtain ⟨ht₁, hb₁⟩ := hp₁ i
  obtain ⟨ht₂, hb₂⟩ := hp₂ i
  constructor
  · change (a * p₁.1 i + b * p₂.1 i) * Δd / ηt ≤ a * p₁.2 i + b * p₂.2 i
    have hlin :
        (a * p₁.1 i + b * p₂.1 i) * Δd / ηt =
          a * (p₁.1 i * Δd / ηt) + b * (p₂.1 i * Δd / ηt) := by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left ht₁ ha) (mul_le_mul_of_nonneg_left ht₂ hb)
  · change (a * p₁.1 i + b * p₂.1 i) * Δd * ηb ≤ a * p₁.2 i + b * p₂.2 i
    have hlin :
        (a * p₁.1 i + b * p₂.1 i) * Δd * ηb =
          a * (p₁.1 i * Δd * ηb) + b * (p₂.1 i * Δd * ηb) := by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left hb₁ ha) (mul_le_mul_of_nonneg_left hb₂ hb)

end ElectricalEnergy

/-! ### Motor Effort, Power Bounds, and Net Electrical Objective -/

section MotorAndObjective

/-- Segmentwise tractive and braking force limit $-F_{b,\max} \le F_i \le F_{t,\max}$. -/
def IsEffortBounded {N : ℕ} (fBrakeMax fTracMax : ℝ) (F : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, -fBrakeMax ≤ F i ∧ F i ≤ fTracMax

/-- Definitional expansion of `IsEffortBounded`. -/
lemma isEffortBounded_def {N : ℕ} (fBrakeMax fTracMax : ℝ) (F : Fin N → ℝ) :
    IsEffortBounded fBrakeMax fTracMax F =
      ∀ i : Fin N, -fBrakeMax ≤ F i ∧ F i ≤ fTracMax := rfl

@[simp, grind =]
lemma isEffortBounded_iff {N : ℕ} (fBrakeMax fTracMax : ℝ) (F : Fin N → ℝ) :
    IsEffortBounded fBrakeMax fTracMax F ↔
      ∀ i : Fin N, -fBrakeMax ≤ F i ∧ F i ≤ fTracMax := Iff.rfl

/-- Convexity of the box-constrained tractive/braking effort set. -/
theorem convex_effortBoundedSet {N : ℕ} (fBrakeMax fTracMax : ℝ) :
    Convex ℝ {F : Fin N → ℝ | IsEffortBounded fBrakeMax fTracMax F} := by
  intro F₁ hF₁ F₂ hF₂ a b ha hb hab i
  obtain ⟨hl₁, hu₁⟩ := hF₁ i
  obtain ⟨hl₂, hu₂⟩ := hF₂ i
  constructor
  · change -fBrakeMax ≤ a * F₁ i + b * F₂ i
    calc
      -fBrakeMax = a * (-fBrakeMax) + b * (-fBrakeMax) := by
        rw [← add_mul, hab, one_mul]
      _ ≤ a * F₁ i + b * F₂ i :=
        add_le_add (mul_le_mul_of_nonneg_left hl₁ ha) (mul_le_mul_of_nonneg_left hl₂ hb)
  · change a * F₁ i + b * F₂ i ≤ fTracMax
    calc
      a * F₁ i + b * F₂ i ≤ a * fTracMax + b * fTracMax :=
        add_le_add (mul_le_mul_of_nonneg_left hu₁ ha) (mul_le_mul_of_nonneg_left hu₂ hb)
      _ = fTracMax := by rw [← add_mul, hab, one_mul]

/-- Segmentwise motor power constraint $-P_{b,\max} / v_i \le F_i \le P_{t,\max} / v_i$ evaluated
at `v i.succ`. -/
def IsPowerBounded {N : ℕ} (pBrakeMax pTracMax : ℝ) (v : Fin (N + 1) → ℝ)
    (F : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, -pBrakeMax / v i.succ ≤ F i ∧ F i ≤ pTracMax / v i.succ

/-- Definitional expansion of `IsPowerBounded`. -/
lemma isPowerBounded_def {N : ℕ} (pBrakeMax pTracMax : ℝ) (v : Fin (N + 1) → ℝ)
    (F : Fin N → ℝ) :
    IsPowerBounded pBrakeMax pTracMax v F =
      ∀ i : Fin N, -pBrakeMax / v i.succ ≤ F i ∧ F i ≤ pTracMax / v i.succ := rfl

@[simp, grind =]
lemma isPowerBounded_iff {N : ℕ} (pBrakeMax pTracMax : ℝ) (v : Fin (N + 1) → ℝ)
    (F : Fin N → ℝ) :
    IsPowerBounded pBrakeMax pTracMax v F ↔
      ∀ i : Fin N, -pBrakeMax / v i.succ ≤ F i ∧ F i ≤ pTracMax / v i.succ := Iff.rfl

/-- Net electrical energy objective $\sum_{i=1}^N E_i$ across the whole journey. -/
def netElectricalEnergy {N : ℕ} (E : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, E i

/-- Definitional expansion of `netElectricalEnergy`. -/
lemma netElectricalEnergy_def {N : ℕ} (E : Fin N → ℝ) :
    netElectricalEnergy E = ∑ i : Fin N, E i := rfl

@[simp, grind =]
lemma netElectricalEnergy_apply {N : ℕ} (E : Fin N → ℝ) :
    netElectricalEnergy E = ∑ i : Fin N, E i := rfl

/-- Net electrical energy bundled as an `ℝ`-linear functional on `Fin N → ℝ`. -/
def netElectricalEnergyLinearMap (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun := netElectricalEnergy
  map_add' E₁ E₂ := by simp [Finset.sum_add_distrib]
  map_smul' c E := by simp [Finset.mul_sum]

@[simp, grind =]
lemma netElectricalEnergyLinearMap_apply {N : ℕ} (E : Fin N → ℝ) :
    netElectricalEnergyLinearMap N E = ∑ i : Fin N, E i := rfl

/-- Convexity of the linear net electrical energy objective functional on `Fin N → ℝ`. -/
theorem convexOn_netElectricalEnergy (N : ℕ) :
    ConvexOn ℝ Set.univ (netElectricalEnergy (N := N)) :=
  (netElectricalEnergyLinearMap N).convexOn convex_univ

end MotorAndObjective

/-! ### Coupled Original Nonconvex EETC Optimization Problem -/

section OriginalProblem

/-- Decision tuple `(v, f, F, E)` of the original physical EETC model over `N` segments. -/
abbrev OrigDecision (N : ℕ) : Type :=
  (Fin (N + 1) → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)

/-- Feasibility predicate for the original nonconvex EETC model coupling speed limits,
punctuality, Davis drag, mechanical energy conservation, electrical conversion inequalities,
effort bounds, and reciprocal-speed power bounds. -/
def TrainControlProgram.IsOrigFeasible {N : ℕ} (P : TrainControlProgram N)
    (v : Fin (N + 1) → ℝ) (f F E : Fin N → ℝ) : Prop :=
  IsSpeedLimited P.vMax v ∧
    IsPunctual P.segLen P.targetTime v ∧
    IsDavisDrag P.davisA P.davisB P.davisC v f ∧
    IsMechanicalEnergyBalanced P.segLen P.mass P.gravity P.altitudeDiff v f F ∧
    IsElectricalEnergyBounded P.segLen P.etaTrac P.etaBrake F E ∧
    IsEffortBounded P.fBrakeMax P.fTracMax F ∧
    IsPowerBounded P.pBrakeMax P.pTracMax v F

/-- Definitional expansion of `TrainControlProgram.IsOrigFeasible`. -/
lemma TrainControlProgram.isOrigFeasible_def {N : ℕ} (P : TrainControlProgram N)
    (v : Fin (N + 1) → ℝ) (f F E : Fin N → ℝ) :
    P.IsOrigFeasible v f F E =
      (IsSpeedLimited P.vMax v ∧
        IsPunctual P.segLen P.targetTime v ∧
        IsDavisDrag P.davisA P.davisB P.davisC v f ∧
        IsMechanicalEnergyBalanced P.segLen P.mass P.gravity P.altitudeDiff v f F ∧
        IsElectricalEnergyBounded P.segLen P.etaTrac P.etaBrake F E ∧
        IsEffortBounded P.fBrakeMax P.fTracMax F ∧
        IsPowerBounded P.pBrakeMax P.pTracMax v F) := rfl

@[simp, grind =]
lemma TrainControlProgram.isOrigFeasible_iff {N : ℕ} (P : TrainControlProgram N)
    (v : Fin (N + 1) → ℝ) (f F E : Fin N → ℝ) :
    P.IsOrigFeasible v f F E ↔
      IsSpeedLimited P.vMax v ∧
        IsPunctual P.segLen P.targetTime v ∧
        IsDavisDrag P.davisA P.davisB P.davisC v f ∧
        IsMechanicalEnergyBalanced P.segLen P.mass P.gravity P.altitudeDiff v f F ∧
        IsElectricalEnergyBounded P.segLen P.etaTrac P.etaBrake F E ∧
        IsEffortBounded P.fBrakeMax P.fTracMax F ∧
        IsPowerBounded P.pBrakeMax P.pTracMax v F := Iff.rfl

/-- Speed-limit projection from `TrainControlProgram.IsOrigFeasible`. -/
theorem TrainControlProgram.IsOrigFeasible.speedLimited {N : ℕ} {P : TrainControlProgram N}
    {v : Fin (N + 1) → ℝ} {f F E : Fin N → ℝ} (h : P.IsOrigFeasible v f F E) :
    IsSpeedLimited P.vMax v := h.1

/-- Punctuality projection from `TrainControlProgram.IsOrigFeasible`. -/
theorem TrainControlProgram.IsOrigFeasible.punctual {N : ℕ} {P : TrainControlProgram N}
    {v : Fin (N + 1) → ℝ} {f F E : Fin N → ℝ} (h : P.IsOrigFeasible v f F E) :
    IsPunctual P.segLen P.targetTime v := h.2.1

/-- Davis-drag projection from `TrainControlProgram.IsOrigFeasible`. -/
theorem TrainControlProgram.IsOrigFeasible.davisDrag {N : ℕ} {P : TrainControlProgram N}
    {v : Fin (N + 1) → ℝ} {f F E : Fin N → ℝ} (h : P.IsOrigFeasible v f F E) :
    IsDavisDrag P.davisA P.davisB P.davisC v f := h.2.2.1

/-- Mechanical energy balance projection from `TrainControlProgram.IsOrigFeasible`. -/
theorem TrainControlProgram.IsOrigFeasible.mechanicalEnergyBalanced {N : ℕ}
    {P : TrainControlProgram N} {v : Fin (N + 1) → ℝ} {f F E : Fin N → ℝ}
    (h : P.IsOrigFeasible v f F E) :
    IsMechanicalEnergyBalanced P.segLen P.mass P.gravity P.altitudeDiff v f F := h.2.2.2.1

/-- Electrical energy epigraph projection from `TrainControlProgram.IsOrigFeasible`. -/
theorem TrainControlProgram.IsOrigFeasible.electricalEnergyBounded {N : ℕ}
    {P : TrainControlProgram N} {v : Fin (N + 1) → ℝ} {f F E : Fin N → ℝ}
    (h : P.IsOrigFeasible v f F E) :
    IsElectricalEnergyBounded P.segLen P.etaTrac P.etaBrake F E := h.2.2.2.2.1

/-- Effort-limit projection from `TrainControlProgram.IsOrigFeasible`. -/
theorem TrainControlProgram.IsOrigFeasible.effortBounded {N : ℕ} {P : TrainControlProgram N}
    {v : Fin (N + 1) → ℝ} {f F E : Fin N → ℝ} (h : P.IsOrigFeasible v f F E) :
    IsEffortBounded P.fBrakeMax P.fTracMax F := h.2.2.2.2.2.1

/-- Power-limit projection from `TrainControlProgram.IsOrigFeasible`. -/
theorem TrainControlProgram.IsOrigFeasible.powerBounded {N : ℕ} {P : TrainControlProgram N}
    {v : Fin (N + 1) → ℝ} {f F E : Fin N → ℝ} (h : P.IsOrigFeasible v f F E) :
    IsPowerBounded P.pBrakeMax P.pTracMax v F := h.2.2.2.2.2.2

/-- Feasible region of the original nonconvex EETC optimization problem. -/
def TrainControlProgram.origFeasibleSet {N : ℕ} (P : TrainControlProgram N) :
    Set (OrigDecision N) :=
  {z | P.IsOrigFeasible z.1 z.2.1 z.2.2.1 z.2.2.2}

/-- Definitional expansion of `TrainControlProgram.origFeasibleSet`. -/
lemma TrainControlProgram.origFeasibleSet_def {N : ℕ} (P : TrainControlProgram N) :
    P.origFeasibleSet = {z | P.IsOrigFeasible z.1 z.2.1 z.2.2.1 z.2.2.2} := rfl

@[simp, grind =]
lemma TrainControlProgram.mem_origFeasibleSet_iff {N : ℕ} (P : TrainControlProgram N)
    (z : OrigDecision N) :
    z ∈ P.origFeasibleSet ↔ P.IsOrigFeasible z.1 z.2.1 z.2.2.1 z.2.2.2 := Iff.rfl

/-- Global optimality predicate for the original EETC problem minimizing `netElectricalEnergy`
over `origFeasibleSet`. -/
def TrainControlProgram.IsOrigOptimal {N : ℕ} (P : TrainControlProgram N)
    (z : OrigDecision N) : Prop :=
  z ∈ P.origFeasibleSet ∧
    IsMinOn (fun w : OrigDecision N ↦ netElectricalEnergy w.2.2.2) P.origFeasibleSet z

/-- Definitional expansion of `TrainControlProgram.IsOrigOptimal`. -/
lemma TrainControlProgram.isOrigOptimal_def {N : ℕ} (P : TrainControlProgram N)
    (z : OrigDecision N) :
    P.IsOrigOptimal z =
      (z ∈ P.origFeasibleSet ∧
        IsMinOn (fun w : OrigDecision N ↦ netElectricalEnergy w.2.2.2) P.origFeasibleSet z) := rfl

@[simp, grind =]
lemma TrainControlProgram.isOrigOptimal_iff {N : ℕ} (P : TrainControlProgram N)
    (z : OrigDecision N) :
    P.IsOrigOptimal z ↔
      z ∈ P.origFeasibleSet ∧
        IsMinOn (fun w : OrigDecision N ↦ netElectricalEnergy w.2.2.2) P.origFeasibleSet z :=
  Iff.rfl

/-- At every global optimum of the original EETC problem, the electrical energy epigraph
inequalities hold with segmentwise equality
`E i = minSegmentElecEnergy P.segLen P.etaTrac P.etaBrake (F i)`. -/
theorem elecEnergy_eq_minSegmentElecEnergy_of_isOrigOptimal {N : ℕ}
    {P : TrainControlProgram N} {z : OrigDecision N} (hopt : P.IsOrigOptimal z) (i : Fin N) :
    z.2.2.2 i = minSegmentElecEnergy P.segLen P.etaTrac P.etaBrake (z.2.2.1 i) := by
  obtain ⟨hz, hmin⟩ := hopt
  let EMin : Fin N → ℝ := fun j ↦
    minSegmentElecEnergy P.segLen P.etaTrac P.etaBrake (z.2.2.1 j)
  let zMin : OrigDecision N := (z.1, z.2.1, z.2.2.1, EMin)
  have hle : ∀ j : Fin N, EMin j ≤ z.2.2.2 j :=
    (isElectricalEnergyBounded_iff_minSegmentElecEnergy_le P.segLen P.etaTrac P.etaBrake
      z.2.2.1 z.2.2.2).mp hz.electricalEnergyBounded
  have hzMin : zMin ∈ P.origFeasibleSet := by
    refine ⟨hz.speedLimited, hz.punctual, hz.davisDrag, hz.mechanicalEnergyBalanced, ?_,
      hz.effortBounded, hz.powerBounded⟩
    rw [isElectricalEnergyBounded_iff_minSegmentElecEnergy_le]
    intro j
    exact le_rfl
  have hsum_le : (∑ j : Fin N, z.2.2.2 j) ≤ ∑ j : Fin N, EMin j := hmin hzMin
  have hsum_ge : (∑ j : Fin N, EMin j) ≤ ∑ j : Fin N, z.2.2.2 j :=
    Finset.sum_le_sum fun j _ ↦ hle j
  have hsum_eq : (∑ j : Fin N, EMin j) = ∑ j : Fin N, z.2.2.2 j :=
    le_antisymm hsum_ge hsum_le
  have hall := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hsum_eq
  exact (hall i (Finset.mem_univ i)).symm

end OriginalProblem

/-! ### Nonconvexity Analysis of Physical Constraints -/

section Nonconvexity

private lemma div_midpoint_diff {Δd x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Δd / x + Δd / y) / 2 - Δd / ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) =
      Δd * (x - y) ^ 2 / (2 * x * y * (x + y)) := by
  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := hy.ne'
  have hxy0 : x + y ≠ 0 := (add_pos hx hy).ne'
  have hmid0 : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y ≠ 0 := by linarith
  field_simp
  ring

private lemma div_midpoint_le {Δd x y : ℝ} (hΔd : 0 < Δd) (hx : 0 < x) (hy : 0 < y) :
    Δd / ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) ≤ (Δd / x + Δd / y) / 2 := by
  have hdiff := div_midpoint_diff (Δd := Δd) hx hy
  have hxy : 0 < x + y := add_pos hx hy
  have hnonneg : 0 ≤ Δd * (x - y) ^ 2 / (2 * x * y * (x + y)) := by positivity
  linarith

private lemma div_midpoint_lt_of_ne {Δd x y : ℝ} (hΔd : 0 < Δd) (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) :
    Δd / ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) < (Δd / x + Δd / y) / 2 := by
  have hdiff := div_midpoint_diff (Δd := Δd) hx hy
  have hxy : 0 < x + y := add_pos hx hy
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hpos : 0 < Δd * (x - y) ^ 2 / (2 * x * y * (x + y)) := by positivity
  linarith

/-- Strict Jensen midpoint inequality for `journeyTime`: whenever two positive speed profiles
differ at at least one segment end-point `i.succ` and `0 < Δd`, their midpoint speed profile has
strictly smaller journey time than the average of their journey times. -/
theorem journeyTime_midpoint_lt {N : ℕ} {Δd : ℝ} {v₁ v₂ : Fin (N + 1) → ℝ} (hΔd : 0 < Δd)
    (hv₁ : IsPositiveSpeed v₁) (hv₂ : IsPositiveSpeed v₂)
    (hne : ∃ i : Fin N, v₁ i.succ ≠ v₂ i.succ) :
    journeyTime Δd ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) <
      (journeyTime Δd v₁ + journeyTime Δd v₂) / 2 := by
  obtain ⟨i₀, hi₀⟩ := hne
  rw [journeyTime_def, journeyTime_def, journeyTime_def]
  have hlt :
      (∑ j : Fin N, Δd / ((1 / 2 : ℝ) * v₁ j.succ + (1 / 2 : ℝ) * v₂ j.succ)) <
        ∑ j : Fin N, (Δd / v₁ j.succ + Δd / v₂ j.succ) / 2 := by
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact div_midpoint_le hΔd (hv₁ j.succ) (hv₂ j.succ)
    · exact div_midpoint_lt_of_ne hΔd (hv₁ i₀.succ) (hv₂ i₀.succ) hi₀
  have hrhs :
      (∑ j : Fin N, (Δd / v₁ j.succ + Δd / v₂ j.succ) / 2) =
        ((∑ j : Fin N, Δd / v₁ j.succ) + ∑ j : Fin N, Δd / v₂ j.succ) / 2 := by
    simp only [div_eq_mul_inv _ (2 : ℝ), ← Finset.sum_mul, Finset.sum_add_distrib]
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrhs] using hlt

private lemma speedFromTau_pos_and_punctual {N : ℕ} {Δd T : ℝ} {τ : Fin N → ℝ} (hΔd : 0 < Δd)
    (hτ : ∀ j : Fin N, 0 < τ j) (hsum : (∑ j : Fin N, τ j) = T) :
    IsPositiveSpeed (Fin.cases 1 (fun j ↦ Δd / τ j)) ∧
      IsPunctual Δd T (Fin.cases 1 (fun j ↦ Δd / τ j)) := by
  refine ⟨fun k ↦ Fin.cases (by norm_num) (fun j ↦ by simpa using div_pos hΔd (hτ j)) k, ?_⟩
  rw [isPunctual_iff, journeyTime_def]
  have hcongr : (∑ j : Fin N, Δd / (Fin.cases 1 (fun j ↦ Δd / τ j) : Fin (N + 1) → ℝ) j.succ) =
      ∑ j : Fin N, τ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.cases_succ]
    have hτ0 : τ j ≠ 0 := (hτ j).ne'
    have hΔ0 : Δd ≠ 0 := hΔd.ne'
    field_simp
  rw [hcongr, hsum]

/-- For `2 ≤ N`, `0 < Δd`, and `0 < T`, the set of positive-speed trajectories satisfying the
punctuality equality constraint `journeyTime Δd v = T` is nonconvex. -/
theorem not_convex_punctualSet {N : ℕ} {Δd T : ℝ} (hN : 2 ≤ N) (hΔd : 0 < Δd) (hT : 0 < T) :
    ¬ Convex ℝ {v : Fin (N + 1) → ℝ | IsPositiveSpeed v ∧ IsPunctual Δd T v} := by
  intro hconv
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTN : 0 < T / (N : ℝ) := div_pos hT hNpos
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; norm_num [i₀, i₁] at hv
  let δ : Fin N → ℝ := fun j ↦
    if j = i₀ then -(1 / 2 : ℝ) * (T / (N : ℝ))
    else if j = i₁ then (1 / 2 : ℝ) * (T / (N : ℝ))
    else 0
  have hsum_δ : (∑ j : Fin N, δ j) = 0 := by
    have hsub : (∑ j : Fin N, δ j) = ∑ j ∈ ({i₀, i₁} : Finset (Fin N)), δ j := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [δ, hj.1, hj.2]
    rw [hsub, Finset.sum_pair hi₀₁]
    simp [δ, hi₀₁.symm]
  let τ₁ : Fin N → ℝ := fun j ↦ T / (N : ℝ) + δ j
  let τ₂ : Fin N → ℝ := fun j ↦ T / (N : ℝ) - δ j
  have hτ₁_pos : ∀ j : Fin N, 0 < τ₁ j := fun j ↦ by dsimp [τ₁, δ]; split_ifs <;> linarith
  have hτ₂_pos : ∀ j : Fin N, 0 < τ₂ j := fun j ↦ by dsimp [τ₂, δ]; split_ifs <;> linarith
  have hsum₁ : (∑ j : Fin N, τ₁ j) = T := by
    simp only [τ₁, Finset.sum_add_distrib, hsum_δ, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ T hNpos.ne']
  have hsum₂ : (∑ j : Fin N, τ₂ j) = T := by
    simp only [τ₂, Finset.sum_sub_distrib, hsum_δ, sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ T hNpos.ne']
  let v₁ : Fin (N + 1) → ℝ := Fin.cases 1 (fun j ↦ Δd / τ₁ j)
  let v₂ : Fin (N + 1) → ℝ := Fin.cases 1 (fun j ↦ Δd / τ₂ j)
  obtain ⟨hv₁_pos, hv₁_punc⟩ := speedFromTau_pos_and_punctual hΔd hτ₁_pos hsum₁
  obtain ⟨hv₂_pos, hv₂_punc⟩ := speedFromTau_pos_and_punctual hΔd hτ₂_pos hsum₂
  have hne : ∃ j : Fin N, v₁ j.succ ≠ v₂ j.succ := by
    refine ⟨i₀, ?_⟩
    simp only [v₁, v₂, Fin.cases_succ]
    intro heq
    have h1 : τ₁ i₀ ≠ 0 := (hτ₁_pos i₀).ne'
    have h2 : τ₂ i₀ ≠ 0 := (hτ₂_pos i₀).ne'
    have hΔ0 : Δd ≠ 0 := hΔd.ne'
    field_simp at heq
    have hδ0 : δ i₀ = -(1 / 2 : ℝ) * (T / (N : ℝ)) := by simp [δ]
    dsimp [τ₁, τ₂] at heq
    linarith
  have hmid_mem :=
    hconv ⟨hv₁_pos, hv₁_punc⟩ ⟨hv₂_pos, hv₂_punc⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlt := journeyTime_midpoint_lt hΔd hv₁_pos hv₂_pos hne
  have hp1 : journeyTime Δd v₁ = T := hv₁_punc
  have hp2 : journeyTime Δd v₂ = T := hv₂_punc
  have hpm : journeyTime Δd ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) = T := hmid_mem.2
  linarith

/-- For `0 < N`, `0 ≤ pBrakeMax`, and `0 < pTracMax`, the reciprocal-speed motor power constraint
set `{(v, F) | IsPositiveSpeed v ∧ IsPowerBounded pBrakeMax pTracMax v F}` is nonconvex. -/
theorem not_convex_powerBoundedSet {N : ℕ} {pBrakeMax pTracMax : ℝ} (hN : 0 < N)
    (hPb : 0 ≤ pBrakeMax) (hPt : 0 < pTracMax) :
    ¬ Convex ℝ
      {z : (Fin (N + 1) → ℝ) × (Fin N → ℝ) |
        IsPositiveSpeed z.1 ∧ IsPowerBounded pBrakeMax pTracMax z.1 z.2} := by
  intro hconv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let z₁ : (Fin (m + 2) → ℝ) × (Fin (m + 1) → ℝ) := (fun _ ↦ 1, fun _ ↦ pTracMax)
  let z₂ : (Fin (m + 2) → ℝ) × (Fin (m + 1) → ℝ) := (fun _ ↦ 3, fun _ ↦ pTracMax / 3)
  have hz₁ : z₁ ∈ {z | IsPositiveSpeed z.1 ∧ IsPowerBounded pBrakeMax pTracMax z.1 z.2} :=
    ⟨fun _ ↦ by norm_num, fun _ ↦ ⟨by simp only [z₁]; linarith, by simp only [z₁]; linarith⟩⟩
  have hz₂ : z₂ ∈ {z | IsPositiveSpeed z.1 ∧ IsPowerBounded pBrakeMax pTracMax z.1 z.2} :=
    ⟨fun _ ↦ by norm_num, fun _ ↦ ⟨by simp only [z₂]; linarith, by simp only [z₂]; linarith⟩⟩
  have hmid :=
    hconv hz₁ hz₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hup := (hmid.2 0).2
  simp only [z₁, z₂, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at hup
  linarith

/-- For `0 < N` and nonzero quadratic drag coefficient `C ≠ 0`, the Davis drag graph set
`{(v, f) | IsPositiveSpeed v ∧ IsDavisDrag A B C v f}` is nonconvex. -/
theorem not_convex_davisDragSet {N : ℕ} {A B C : ℝ} (hN : 0 < N) (hC : C ≠ 0) :
    ¬ Convex ℝ
      {z : (Fin (N + 1) → ℝ) × (Fin N → ℝ) |
        IsPositiveSpeed z.1 ∧ IsDavisDrag A B C z.1 z.2} := by
  intro hconv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let z₁ : (Fin (m + 2) → ℝ) × (Fin (m + 1) → ℝ) := (fun _ ↦ 1, fun _ ↦ davisDrag A B C 1)
  let z₂ : (Fin (m + 2) → ℝ) × (Fin (m + 1) → ℝ) := (fun _ ↦ 3, fun _ ↦ davisDrag A B C 3)
  have hz₁ : z₁ ∈ {z | IsPositiveSpeed z.1 ∧ IsDavisDrag A B C z.1 z.2} :=
    ⟨fun _ ↦ by norm_num, fun _ ↦ rfl⟩
  have hz₂ : z₂ ∈ {z | IsPositiveSpeed z.1 ∧ IsDavisDrag A B C z.1 z.2} :=
    ⟨fun _ ↦ by norm_num, fun _ ↦ rfl⟩
  have hmid :=
    hconv hz₁ hz₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq := hmid.2 0
  simp only [z₁, z₂, davisDrag_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heq
  apply hC
  linarith

/-- For `0 < N`, `Δd ≠ 0`, and `M ≠ 0`, the positive-speed mechanical energy conservation set is
nonconvex due to the quadratic kinetic-energy term `v ^ 2`. -/
theorem not_convex_mechanicalEnergyBalancedSet {N : ℕ} {Δd M g : ℝ} {ΔH : Fin N → ℝ}
    (hN : 0 < N) (hΔd : Δd ≠ 0) (hM : M ≠ 0) :
    ¬ Convex ℝ
      {z : (Fin (N + 1) → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) |
        IsPositiveSpeed z.1 ∧ IsMechanicalEnergyBalanced Δd M g ΔH z.1 z.2.1 z.2.2} := by
  intro hconv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let v₁ : Fin (m + 2) → ℝ := fun _ ↦ 1
  let v₂ : Fin (m + 2) → ℝ := fun k ↦ if k.val = 0 then 1 else 3
  let F_of : (Fin (m + 2) → ℝ) → Fin (m + 1) → ℝ := fun v i ↦
    ((1 / 2 : ℝ) * M * ((v i.succ) ^ 2 - (v i.castSucc) ^ 2) + M * g * ΔH i) / Δd
  let z₁ : (Fin (m + 2) → ℝ) × (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) := (v₁, 0, F_of v₁)
  let z₂ : (Fin (m + 2) → ℝ) × (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) := (v₂, 0, F_of v₂)
  have hbal : ∀ v : Fin (m + 2) → ℝ, IsMechanicalEnergyBalanced Δd M g ΔH v 0 (F_of v) := by
    intro v i
    dsimp [F_of]
    rw [div_mul_cancel₀ _ hΔd]
    ring
  have hz₁ :
      z₁ ∈ {z | IsPositiveSpeed z.1 ∧ IsMechanicalEnergyBalanced Δd M g ΔH z.1 z.2.1 z.2.2} :=
    ⟨fun _ ↦ by norm_num [z₁, v₁], hbal v₁⟩
  have hz₂ :
      z₂ ∈ {z | IsPositiveSpeed z.1 ∧ IsMechanicalEnergyBalanced Δd M g ΔH z.1 z.2.1 z.2.2} := by
    refine ⟨fun k ↦ ?_, hbal v₂⟩
    dsimp [z₂, v₂]
    split_ifs <;> norm_num
  have hmid :=
    hconv hz₁ hz₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq := hmid.2 0
  have hv₂_cast : v₂ (0 : Fin (m + 1)).castSucc = 1 := by simp [v₂]
  have hv₂_succ : v₂ (0 : Fin (m + 1)).succ = 3 := by simp [v₂]
  simp only [z₁, z₂, F_of, v₁, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hv₂_cast, hv₂_succ] at heq
  have hstep :
      (((1 / 2 : ℝ) * (((1 / 2 : ℝ) * M * ((1 : ℝ) ^ 2 - (1 : ℝ) ^ 2) + M * g * ΔH 0) / Δd) +
          (1 / 2 : ℝ) * (((1 / 2 : ℝ) * M * ((3 : ℝ) ^ 2 - (1 : ℝ) ^ 2) + M * g * ΔH 0) / Δd)) *
        Δd) = (2 : ℝ) * M + M * g * ΔH 0 := by
    field_simp
    ring
  rw [hstep] at heq
  apply hM
  linarith

end Nonconvexity

/-! ### Qingdao Metro Line 11 ($N = 238$) Instantiation and Nonconvexity Witness -/

section QingdaoMetroLine11

/-- Qingdao Metro Line 11 rolling-stock and route parameters (`N = 238`, `D = 2707 m`,
`T = 140 s`, `M = 144 t`) in consistent `(t, m, s, kN, kW, kJ)` units, parameterized by route
speed-limit profile `vMax` and segment altitude differences `altitudeDiff`. -/
noncomputable def qingdaoMetroLine11Program (vMax : Fin 239 → ℝ)
    (altitudeDiff : Fin 238 → ℝ) : TrainControlProgram 238 where
  totalDist := 2707
  segLen := 2707 / 238
  targetTime := 140
  vMax := vMax
  davisA := 3.0016
  davisB := 0.02016 * 3.6
  davisC := 0.00069692 * 3.6 ^ 2
  mass := 144
  gravity := 9.81
  altitudeDiff := altitudeDiff
  etaTrac := 0.9
  etaBrake := 0.6
  fBrakeMax := 230.81
  fTracMax := 230.81
  pBrakeMax := 2520
  pTracMax := 2520

/-- Variable speed-limit profile (in `m/s`) for the Qingdao Metro Line 11 benchmark: `25 m/s`
near station departure and arrival zones and `30 m/s` on the central high-speed section. -/
def qingdaoBenchmarkVMax (k : Fin 239) : ℝ :=
  if k.val < 40 ∨ 200 ≤ k.val then 25 else 30

/-- Non-flat track elevation profile (in `m` per segment) for the Qingdao Metro Line 11
benchmark, ascending `+0.01 m` per segment on the first half and descending `-0.01 m` per
segment on the second half. -/
def qingdaoBenchmarkAltitudeDiff (i : Fin 238) : ℝ :=
  if i.val < 119 then 0.01 else -0.01

/-- Concrete Qingdao Metro Line 11 benchmark `TrainControlProgram 238` with variable speed limits
and both uphill and downhill track gradients. -/
noncomputable def qingdaoMetroBenchmark : TrainControlProgram 238 :=
  qingdaoMetroLine11Program qingdaoBenchmarkVMax qingdaoBenchmarkAltitudeDiff

/-- The Qingdao Metro Line 11 benchmark satisfies the equal-segment distance partition
$\sum_{i=1}^{238} \Delta d = 2707$. -/
theorem qingdaoMetroBenchmark_isEqualSegmentPartition :
    IsEqualSegmentPartition 238 qingdaoMetroBenchmark.totalDist qingdaoMetroBenchmark.segLen := by
  rw [isEqualSegmentPartition_iff]
  norm_num [qingdaoMetroBenchmark, qingdaoMetroLine11Program]

/-- Uniform cruising speed `2707 / 140` (in `m/s`) matching `D = 2707 m` in `T = 140 s`. -/
noncomputable def qingdaoCruiseSpeed : Fin 239 → ℝ :=
  fun _ ↦ 2707 / 140

/-- Segmentwise Davis drag force along a speed profile `v` on `qingdaoMetroBenchmark`. -/
noncomputable def qingdaoDragOf (v : Fin 239 → ℝ) (i : Fin 238) : ℝ :=
  davisDrag qingdaoMetroBenchmark.davisA qingdaoMetroBenchmark.davisB
    qingdaoMetroBenchmark.davisC (v i.succ)

/-- Segmentwise mechanical effort uniquely determined by mechanical energy balance for speed
profile `v` on `qingdaoMetroBenchmark`. -/
noncomputable def qingdaoEffortOf (v : Fin 239 → ℝ) (i : Fin 238) : ℝ :=
  ((1 / 2 : ℝ) * qingdaoMetroBenchmark.mass * ((v i.succ) ^ 2 - (v i.castSucc) ^ 2) +
      qingdaoDragOf v i * qingdaoMetroBenchmark.segLen +
      qingdaoMetroBenchmark.mass * qingdaoMetroBenchmark.gravity *
        qingdaoMetroBenchmark.altitudeDiff i) /
    qingdaoMetroBenchmark.segLen

/-- Tight segmentwise electrical energy along speed profile `v` on `qingdaoMetroBenchmark`. -/
noncomputable def qingdaoElecEnergyOf (v : Fin 239 → ℝ) (i : Fin 238) : ℝ :=
  minSegmentElecEnergy qingdaoMetroBenchmark.segLen qingdaoMetroBenchmark.etaTrac
    qingdaoMetroBenchmark.etaBrake (qingdaoEffortOf v i)

/-- Complete `OrigDecision 238` generated by a candidate speed profile `v` on
`qingdaoMetroBenchmark`. -/
noncomputable def qingdaoDecisionOf (v : Fin 239 → ℝ) : OrigDecision 238 :=
  (v, qingdaoDragOf v, qingdaoEffortOf v, qingdaoElecEnergyOf v)

/-- Perturbed non-constant speed profile on `qingdaoMetroBenchmark` decelerating to `19.2 m/s` at
point `1`, accelerating to `259872 / 13345 m/s` at point `2` to preserve exact `140 s` running
time, and cruising at `2707 / 140 m/s` elsewhere. -/
noncomputable def qingdaoPerturbedSpeed (k : Fin 239) : ℝ :=
  if k.val = 1 then (96 / 5 : ℝ)
  else if k.val = 2 then (259872 / 13345 : ℝ)
  else 2707 / 140

private lemma qingdaoBenchmarkVMax_ge (k : Fin 239) : 25 ≤ qingdaoBenchmarkVMax k := by
  dsimp [qingdaoBenchmarkVMax]
  split_ifs <;> norm_num

private lemma qingdaoMechanicalAndElectrical (v : Fin 239 → ℝ) :
    IsDavisDrag qingdaoMetroBenchmark.davisA qingdaoMetroBenchmark.davisB
        qingdaoMetroBenchmark.davisC v (qingdaoDragOf v) ∧
      IsMechanicalEnergyBalanced qingdaoMetroBenchmark.segLen qingdaoMetroBenchmark.mass
        qingdaoMetroBenchmark.gravity qingdaoMetroBenchmark.altitudeDiff v (qingdaoDragOf v)
        (qingdaoEffortOf v) ∧
      IsElectricalEnergyBounded qingdaoMetroBenchmark.segLen qingdaoMetroBenchmark.etaTrac
        qingdaoMetroBenchmark.etaBrake (qingdaoEffortOf v) (qingdaoElecEnergyOf v) := by
  refine ⟨fun _ ↦ rfl, fun i ↦ ?_, ?_⟩
  · dsimp [qingdaoEffortOf]
    have hseg : qingdaoMetroBenchmark.segLen ≠ 0 := by
      norm_num [qingdaoMetroBenchmark, qingdaoMetroLine11Program]
    rw [div_mul_cancel₀ _ hseg]
    ring
  · rw [isElectricalEnergyBounded_iff_minSegmentElecEnergy_le]
    intro _
    exact le_rfl

/-- Feasibility of the uniform cruising trajectory `qingdaoDecisionOf qingdaoCruiseSpeed` for the
original nonconvex EETC model on `qingdaoMetroBenchmark`. -/
theorem qingdaoCruiseDecision_isOrigFeasible :
    qingdaoMetroBenchmark.IsOrigFeasible qingdaoCruiseSpeed (qingdaoDragOf qingdaoCruiseSpeed)
      (qingdaoEffortOf qingdaoCruiseSpeed) (qingdaoElecEnergyOf qingdaoCruiseSpeed) := by
  obtain ⟨hdavis, hmech, helec⟩ := qingdaoMechanicalAndElectrical qingdaoCruiseSpeed
  refine ⟨?_, ?_, hdavis, hmech, helec, ?_⟩
  · intro k
    have hvmax := qingdaoBenchmarkVMax_ge k
    dsimp [qingdaoCruiseSpeed, qingdaoMetroBenchmark, qingdaoMetroLine11Program]
    exact ⟨by norm_num, by linarith⟩
  · rw [isPunctual_iff, journeyTime_def]
    simp only [qingdaoCruiseSpeed, qingdaoMetroBenchmark, qingdaoMetroLine11Program,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · constructor <;> intro i <;>
      · dsimp [qingdaoEffortOf, qingdaoDragOf, qingdaoCruiseSpeed, qingdaoMetroBenchmark,
          qingdaoMetroLine11Program, qingdaoBenchmarkAltitudeDiff, davisDrag]
        split_ifs <;> norm_num

private lemma qingdaoPerturbed_effort_and_power (i : Fin 238) :
    (-qingdaoMetroBenchmark.fBrakeMax ≤ qingdaoEffortOf qingdaoPerturbedSpeed i ∧
        qingdaoEffortOf qingdaoPerturbedSpeed i ≤ qingdaoMetroBenchmark.fTracMax) ∧
      (-qingdaoMetroBenchmark.pBrakeMax / qingdaoPerturbedSpeed i.succ ≤
          qingdaoEffortOf qingdaoPerturbedSpeed i ∧
        qingdaoEffortOf qingdaoPerturbedSpeed i ≤
          qingdaoMetroBenchmark.pTracMax / qingdaoPerturbedSpeed i.succ) := by
  dsimp [qingdaoEffortOf, qingdaoDragOf, qingdaoPerturbedSpeed, qingdaoMetroBenchmark,
    qingdaoMetroLine11Program, qingdaoBenchmarkAltitudeDiff, davisDrag]
  by_cases h0 : i = ⟨0, by omega⟩
  · subst h0; norm_num
  · by_cases h1 : i = ⟨1, by omega⟩
    · subst h1; norm_num
    · by_cases h2 : i = ⟨2, by omega⟩
      · subst h2; norm_num
      · have hv1 : i.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
        have hv2 : i.val ≠ 2 := fun h ↦ h2 (Fin.ext h)
        have hs1 : i.val + 1 ≠ 1 := by
          have : i.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
          omega
        have hs2 : i.val + 1 ≠ 2 := by omega
        simp only [hs1, hs2, hv1, hv2, ↓reduceIte]
        split_ifs <;> norm_num

/-- Feasibility of the perturbed trajectory `qingdaoDecisionOf qingdaoPerturbedSpeed` for the
original nonconvex EETC model on `qingdaoMetroBenchmark`. -/
theorem qingdaoPerturbedDecision_isOrigFeasible :
    qingdaoMetroBenchmark.IsOrigFeasible qingdaoPerturbedSpeed
      (qingdaoDragOf qingdaoPerturbedSpeed) (qingdaoEffortOf qingdaoPerturbedSpeed)
      (qingdaoElecEnergyOf qingdaoPerturbedSpeed) := by
  obtain ⟨hdavis, hmech, helec⟩ := qingdaoMechanicalAndElectrical qingdaoPerturbedSpeed
  refine ⟨?_, ?_, hdavis, hmech, helec, fun i ↦ (qingdaoPerturbed_effort_and_power i).1,
    fun i ↦ (qingdaoPerturbed_effort_and_power i).2⟩
  · intro k
    have hvmax := qingdaoBenchmarkVMax_ge k
    dsimp [qingdaoPerturbedSpeed, qingdaoMetroBenchmark, qingdaoMetroLine11Program]
    split_ifs <;> refine ⟨by norm_num, by linarith⟩
  · rw [isPunctual_iff, journeyTime_def]
    let j₀ : Fin 238 := ⟨0, by omega⟩
    let j₁ : Fin 238 := ⟨1, by omega⟩
    have hj₀₁ : j₀ ≠ j₁ := by
      intro h
      have hv := congrArg Fin.val h
      norm_num [j₀, j₁] at hv
    let diff : Fin 238 → ℝ := fun i ↦
      qingdaoMetroBenchmark.segLen / qingdaoPerturbedSpeed i.succ -
        qingdaoMetroBenchmark.segLen / qingdaoCruiseSpeed i.succ
    have hdiff_zero : (∑ i : Fin 238, diff i) = 0 := by
      have hsub : (∑ i : Fin 238, diff i) = ∑ i ∈ ({j₀, j₁} : Finset (Fin 238)), diff i := by
        refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hi0 : i.val ≠ 0 := fun h0 ↦ hi.1 (Fin.ext h0)
        have hi1 : i.val ≠ 1 := fun h1 ↦ hi.2 (Fin.ext h1)
        have hs1 : i.val + 1 ≠ 1 := by omega
        have hs2 : i.val + 1 ≠ 2 := by omega
        dsimp [diff, qingdaoPerturbedSpeed, qingdaoCruiseSpeed]
        simp only [hs1, hs2, ↓reduceIte, sub_self]
      rw [hsub, Finset.sum_pair hj₀₁]
      dsimp [diff, j₀, j₁, qingdaoPerturbedSpeed, qingdaoCruiseSpeed, qingdaoMetroBenchmark,
        qingdaoMetroLine11Program]
      norm_num
    have hsum_cruise :
        (∑ i : Fin 238, qingdaoMetroBenchmark.segLen / qingdaoCruiseSpeed i.succ) =
          qingdaoMetroBenchmark.targetTime :=
      qingdaoCruiseDecision_isOrigFeasible.punctual
    have hsplit :
        (∑ i : Fin 238, qingdaoMetroBenchmark.segLen / qingdaoPerturbedSpeed i.succ) -
          (∑ i : Fin 238, qingdaoMetroBenchmark.segLen / qingdaoCruiseSpeed i.succ) =
          ∑ i : Fin 238, diff i := by
      rw [← Finset.sum_sub_distrib]
    linarith

/-- On the feasible perturbed trajectory `qingdaoPerturbedSpeed`, segment `0` operates in
regenerative braking (`F < 0` and `E < 0`) while segment `1` operates in traction (`F > 0` and
`E > 0`). -/
theorem qingdaoPerturbedEffort_traction_and_braking :
    qingdaoEffortOf qingdaoPerturbedSpeed ⟨0, by omega⟩ < 0 ∧
      0 < qingdaoEffortOf qingdaoPerturbedSpeed ⟨1, by omega⟩ ∧
      qingdaoElecEnergyOf qingdaoPerturbedSpeed ⟨0, by omega⟩ < 0 ∧
      0 < qingdaoElecEnergyOf qingdaoPerturbedSpeed ⟨1, by omega⟩ := by
  dsimp [qingdaoElecEnergyOf, minSegmentElecEnergy, qingdaoEffortOf, qingdaoDragOf,
    qingdaoPerturbedSpeed, qingdaoMetroBenchmark, qingdaoMetroLine11Program,
    qingdaoBenchmarkAltitudeDiff, davisDrag]
  norm_num

/-- Nonemptiness of the original EETC feasible region on the concrete 238-segment Qingdao Metro
Line 11 benchmark. -/
theorem qingdaoMetroBenchmark_origFeasibleSet_nonempty :
    qingdaoMetroBenchmark.origFeasibleSet.Nonempty :=
  ⟨qingdaoDecisionOf qingdaoCruiseSpeed, qingdaoCruiseDecision_isOrigFeasible⟩

/-- Existence of a genuine feasible trajectory in `qingdaoMetroBenchmark.origFeasibleSet`
exhibiting both regenerative braking (`F < 0`) and active traction (`F > 0`) segments. -/
theorem exists_origFeasible_with_traction_and_braking :
    ∃ z ∈ qingdaoMetroBenchmark.origFeasibleSet,
      (∃ i : Fin 238, z.2.2.1 i < 0 ∧ z.2.2.2 i < 0) ∧
      (∃ j : Fin 238, 0 < z.2.2.1 j ∧ 0 < z.2.2.2 j) := by
  obtain ⟨hF0, hF1, hE0, hE1⟩ := qingdaoPerturbedEffort_traction_and_braking
  exact ⟨qingdaoDecisionOf qingdaoPerturbedSpeed, qingdaoPerturbedDecision_isOrigFeasible,
    ⟨⟨0, by omega⟩, hF0, hE0⟩, ⟨⟨1, by omega⟩, hF1, hE1⟩⟩

/-- Nonconvexity of the coupled original EETC feasible set `qingdaoMetroBenchmark.origFeasibleSet`
on the 238-segment Qingdao Metro Line 11 benchmark. -/
theorem not_convex_qingdaoMetroBenchmark_origFeasibleSet :
    ¬ Convex ℝ qingdaoMetroBenchmark.origFeasibleSet := by
  intro hconv
  let z₁ := qingdaoDecisionOf qingdaoCruiseSpeed
  let z₂ := qingdaoDecisionOf qingdaoPerturbedSpeed
  have hz₁ : z₁ ∈ qingdaoMetroBenchmark.origFeasibleSet := qingdaoCruiseDecision_isOrigFeasible
  have hz₂ : z₂ ∈ qingdaoMetroBenchmark.origFeasibleSet := qingdaoPerturbedDecision_isOrigFeasible
  have hmid :=
    hconv hz₁ hz₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hΔd : 0 < qingdaoMetroBenchmark.segLen := by
    norm_num [qingdaoMetroBenchmark, qingdaoMetroLine11Program]
  have hne : ∃ i : Fin 238, z₁.1 i.succ ≠ z₂.1 i.succ := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    dsimp [z₁, z₂, qingdaoDecisionOf, qingdaoCruiseSpeed, qingdaoPerturbedSpeed]
    norm_num
  have hlt :=
    journeyTime_midpoint_lt hΔd hz₁.speedLimited.isPositiveSpeed
      hz₂.speedLimited.isPositiveSpeed hne
  have hp1 : journeyTime qingdaoMetroBenchmark.segLen z₁.1 = qingdaoMetroBenchmark.targetTime :=
    hz₁.punctual
  have hp2 : journeyTime qingdaoMetroBenchmark.segLen z₂.1 = qingdaoMetroBenchmark.targetTime :=
    hz₂.punctual
  have hpm :
      journeyTime qingdaoMetroBenchmark.segLen
        (((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂).1) = qingdaoMetroBenchmark.targetTime :=
    hmid.punctual
  change journeyTime qingdaoMetroBenchmark.segLen ((1 / 2 : ℝ) • z₁.1 + (1 / 2 : ℝ) • z₂.1) =
    qingdaoMetroBenchmark.targetTime at hpm
  linarith

end QingdaoMetroLine11

end Papers.arxiv_2201_10731
