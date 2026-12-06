module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishant Shah, Kalpesh Bharvad, Dipsha
   Bhadrecha, Aashi Maratha, Jaita Sharma, Dhanesh Patel, "T-Controllability of Evolution
   Systems having Non-instantaneous Impulses", arXiv:2202.06267,
   https://arxiv.org/abs/2202.06267. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Non-Instantaneous Impulsive Evolution Systems and Controllability

Foundational definitions for non-instantaneous impulsive semilinear evolution systems on a real
Banach space `X`:

* `x'(τ) = A x(τ) + F(τ, x(τ)) + W₁(τ)` on `[sₖ, tₖ₊₁)` (`k = 0, …, p`)
* `x'(τ) = A x(τ) + G(τ, x(τ)) + W₂(τ)` on `[tₖ, sₖ)` (`k = 1, …, p`)

with either a classical initial condition `x(0) = x₀` or a nonlocal condition `x(0) = h(x)`.

## Main declarations

* `Papers.arxiv_2202_06267.IsImpulsePartition`, `impulseGridPoint`: switching-time partition
  `0 = s₀ < t₁ < s₁ < ⋯ < tₚ < sₚ < tₚ₊₁ = T₀` and its indexed grid points.
* `Papers.arxiv_2202_06267.restrictIcc`: restriction of a continuous trajectory on `[0, T₀]` to
  the Banach space `C(Set.Icc (0 : ℝ) T₀, X)`.
* `Papers.arxiv_2202_06267.IsPiecewiseContinuousControl`: admissibility of switching controls
  `(W₁, W₂)` continuous on each active closed subinterval.
* `Papers.arxiv_2202_06267.IsImpulsiveClassicalSolution`, `IsImpulsiveMildSolution`,
  `IsImpulsiveClassicalSolutionNonlocal`, `IsImpulsiveMildSolutionNonlocal`: classical and
  Duhamel mild solutions for classical and nonlocal initial conditions.
* `Papers.arxiv_2202_06267.IsAdmissibleTrajectory`, `IsAdmissibleTrajectoryNonlocal`:
  admissible reference trajectories `u ∈ C_T`.
* `Papers.arxiv_2202_06267.IsCompletelyControllable`, `IsCompletelyControllableNonlocal`,
  `IsTrajectoryControllable`, `IsTrajectoryControllableInBall`,
  `IsTrajectoryControllableNonlocal`, `IsTrajectoryControllableNonlocalInBall`: complete and
  trajectory controllability notions, plus `completelyControllable_of_trajectoryControllableInBall`,
  `completelyControllable_of_trajectoryControllable`, and
  `completelyControllableNonlocal_of_trajectoryControllableNonlocal`.

## Source correspondence

* `main.tex` (`arXiv:2202.06267v1`):
  - Section 1: Eq. (1.1)
  - Section 2: Definitions 2.1 and 2.2, and the implication from trajectory
    controllability to complete controllability
  - Section 3: Eq. (3.1)
  - Section 4: Eqs. (4.1) and (4.2)

## Formalization notes

* Eq. (4.2) (`main.tex`, lines 254–261) writes `T(τ) x(tₖ)` and `T(τ) x(sₖ)`
  rather than `T(τ - tₖ) x(tₖ)` and `T(τ - sₖ) x(sₖ)`; `IsImpulsiveMildSolution` and
  `IsImpulsiveMildSolutionNonlocal` use the corrected restart operators
  `S.realOperator (τ - tₖ)` and `S.realOperator (τ - sₖ)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2202_06267

open TauCeti.Semigroups

/-! ### Impulse Partitions and Grid Geometry -/

section Partition

/-- A non-instantaneous impulse switching partition `0 = s₀ < t₁ < s₁ < ⋯ < tₚ < sₚ < tₚ₊₁ = T₀`
on `[0, T₀]` (`T₀ > 0`). Subintervals `[s k, t (k + 1)]` (`k ≤ p`) carry the evolution drift `F`,
while `[t k, s k]` (`1 ≤ k ≤ p`) carry the impulsive-interval drift `G`. -/
structure IsImpulsePartition (T₀ : ℝ) (p : ℕ) (s t : ℕ → ℝ) : Prop where
  /-- Positivity of the time horizon `T₀`. -/
  T₀_pos : 0 < T₀
  /-- Initial time `s 0 = 0`. -/
  s_zero : s 0 = 0
  /-- Terminal time `t (p + 1) = T₀`. -/
  t_last : t (p + 1) = T₀
  /-- Strict ordering `s k < t (k + 1)` on each `F`-active subinterval (`k ≤ p`). -/
  s_lt_t : ∀ k ≤ p, s k < t (k + 1)
  /-- Strict ordering `t k < s k` on each `G`-active subinterval (`1 ≤ k ≤ p`). -/
  t_lt_s : ∀ k, 1 ≤ k → k ≤ p → t k < s k

/-- Logical unfolding of `IsImpulsePartition`. -/
theorem isImpulsePartition_iff (T₀ : ℝ) (p : ℕ) (s t : ℕ → ℝ) :
    IsImpulsePartition T₀ p s t ↔
      0 < T₀ ∧ s 0 = 0 ∧ t (p + 1) = T₀ ∧
        (∀ k ≤ p, s k < t (k + 1)) ∧ (∀ k, 1 ≤ k → k ≤ p → t k < s k) :=
  ⟨fun h ↦ ⟨h.T₀_pos, h.s_zero, h.t_last, h.s_lt_t, h.t_lt_s⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Interleaved sequence of impulse partition grid points `0 = s₀, t₁, s₁, t₂, …, sₚ, tₚ₊₁ = T₀`
indexed by `0, 1, …, 2 * p + 1`. -/
@[nolint defsWithUnderscore]
def impulseGridPoint (s t : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m % 2 = 0 then s (m / 2) else t (m / 2 + 1)

/-- Definitional unfolding of `impulseGridPoint`. -/
theorem impulseGridPoint_def (s t : ℕ → ℝ) (m : ℕ) :
    impulseGridPoint s t m = if m % 2 = 0 then s (m / 2) else t (m / 2 + 1) := by
  rw [impulseGridPoint]

/-- Evaluation of `impulseGridPoint` at even indices `2 * k`. -/
@[simp]
theorem impulseGridPoint_two_mul (s t : ℕ → ℝ) (k : ℕ) :
    impulseGridPoint s t (2 * k) = s k := by
  simp [impulseGridPoint]

/-- Evaluation of `impulseGridPoint` at odd indices `2 * k + 1`. -/
@[simp]
theorem impulseGridPoint_two_mul_add_one (s t : ℕ → ℝ) (k : ℕ) :
    impulseGridPoint s t (2 * k + 1) = t (k + 1) := by
  simp [impulseGridPoint, Nat.add_div]

namespace IsImpulsePartition

/-- At index `0`, the grid point equals `0`. -/
theorem impulseGridPoint_zero {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ}
    (hp : IsImpulsePartition T₀ p s t) : impulseGridPoint s t 0 = 0 := by
  rw [show (0 : ℕ) = 2 * 0 by omega, impulseGridPoint_two_mul, hp.s_zero]

/-- At index `2 * p + 1`, the grid point equals `T₀`. -/
theorem impulseGridPoint_last {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ}
    (hp : IsImpulsePartition T₀ p s t) : impulseGridPoint s t (2 * p + 1) = T₀ := by
  rw [impulseGridPoint_two_mul_add_one, hp.t_last]

/-- Adjacent grid points are strictly ordered for `m ≤ 2 * p`. -/
theorem impulseGridPoint_lt_succ {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ}
    (hp : IsImpulsePartition T₀ p s t) {m : ℕ} (hm : m ≤ 2 * p) :
    impulseGridPoint s t m < impulseGridPoint s t (m + 1) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, impulseGridPoint_two_mul, impulseGridPoint_two_mul_add_one]
    exact hp.s_lt_t k (by omega)
  · rw [impulseGridPoint_two_mul_add_one,
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega, impulseGridPoint_two_mul]
    exact hp.t_lt_s (k + 1) (by omega) (by omega)

/-- Monotonicity of `impulseGridPoint` on indices `≤ 2 * p + 1`. -/
theorem impulseGridPoint_mono {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ}
    (hp : IsImpulsePartition T₀ p s t) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * p + 1) :
    impulseGridPoint s t i ≤ impulseGridPoint s t j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := (hp.impulseGridPoint_lt_succ (m := i + d) (by omega)).le
    simpa [Nat.add_assoc] using h1.trans h2

/-- Strict monotonicity of `impulseGridPoint` on indices `≤ 2 * p + 1`. -/
theorem impulseGridPoint_strictMono {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ}
    (hp : IsImpulsePartition T₀ p s t) {i j : ℕ} (hij : i < j) (hj : j ≤ 2 * p + 1) :
    impulseGridPoint s t i < impulseGridPoint s t j := by
  have h1 := hp.impulseGridPoint_lt_succ (m := i) (by omega)
  have h2 := hp.impulseGridPoint_mono (Nat.succ_le_of_lt hij) hj
  exact h1.trans_le h2

/-- Every grid point `m ≤ 2 * p + 1` lies in `[0, T₀]`. -/
theorem impulseGridPoint_mem_Icc {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ}
    (hp : IsImpulsePartition T₀ p s t) {m : ℕ} (hm : m ≤ 2 * p + 1) :
    impulseGridPoint s t m ∈ Set.Icc 0 T₀ := by
  refine ⟨?_, ?_⟩
  · exact (hp.impulseGridPoint_zero).symm ▸ hp.impulseGridPoint_mono (Nat.zero_le m) hm
  · exact (hp.impulseGridPoint_last).symm ▸ hp.impulseGridPoint_mono hm le_rfl

/-- Every `F`-subinterval `[s k, t (k + 1)]` (`k ≤ p`) is contained in `[0, T₀]`. -/
theorem Icc_F_subset_Icc {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ}
    (hp : IsImpulsePartition T₀ p s t) {k : ℕ} (hk : k ≤ p) :
    Set.Icc (s k) (t (k + 1)) ⊆ Set.Icc 0 T₀ := by
  intro τ hτ
  have hs0 := (hp.impulseGridPoint_mem_Icc (m := 2 * k) (by omega)).1
  have htT := (hp.impulseGridPoint_mem_Icc (m := 2 * k + 1) (by omega)).2
  simp only [impulseGridPoint_two_mul, impulseGridPoint_two_mul_add_one] at hs0 htT
  exact ⟨hs0.trans hτ.1, hτ.2.trans htT⟩

/-- Every `G`-subinterval `[t k, s k]` (`1 ≤ k ≤ p`) is contained in `[0, T₀]`. -/
theorem Icc_G_subset_Icc {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ}
    (hp : IsImpulsePartition T₀ p s t) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    Set.Icc (t k) (s k) ⊆ Set.Icc 0 T₀ := by
  intro τ hτ
  have ht0 := (hp.impulseGridPoint_mem_Icc (m := 2 * (k - 1) + 1) (by omega)).1
  have hsT := (hp.impulseGridPoint_mem_Icc (m := 2 * k) (by omega)).2
  simp only [impulseGridPoint_two_mul_add_one, impulseGridPoint_two_mul,
    Nat.sub_add_cancel hk1] at ht0 hsT
  exact ⟨ht0.trans hτ.1, hτ.2.trans hsT⟩

/-- Distinct `F`-subintervals `[s j, t (j + 1)]` and `[s k, t (k + 1)]` are disjoint. -/
theorem disjoint_Icc_F {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ}
    (hp : IsImpulsePartition T₀ p s t) {j k : ℕ} (hj : j ≤ p) (hk : k ≤ p) (hjk : j ≠ k) :
    Disjoint (Set.Icc (s j) (t (j + 1))) (Set.Icc (s k) (t (k + 1))) := by
  rw [Set.disjoint_iff]
  intro τ ⟨hτj, hτk⟩
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hlt' := hp.impulseGridPoint_strictMono (i := 2 * j + 1) (j := 2 * k)
      (by omega) (by omega)
    simp only [impulseGridPoint_two_mul_add_one, impulseGridPoint_two_mul] at hlt'
    linarith [hτj.2, hτk.1]
  · have hlt' := hp.impulseGridPoint_strictMono (i := 2 * k + 1) (j := 2 * j)
      (by omega) (by omega)
    simp only [impulseGridPoint_two_mul_add_one, impulseGridPoint_two_mul] at hlt'
    linarith [hτk.2, hτj.1]

/-- Distinct `G`-subintervals `[t j, s j]` and `[t k, s k]` are disjoint. -/
theorem disjoint_Icc_G {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ}
    (hp : IsImpulsePartition T₀ p s t) {j k : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hjk : j ≠ k) :
    Disjoint (Set.Icc (t j) (s j)) (Set.Icc (t k) (s k)) := by
  rw [Set.disjoint_iff]
  intro τ ⟨hτj, hτk⟩
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hlt' := hp.impulseGridPoint_strictMono (i := 2 * j) (j := 2 * (k - 1) + 1)
      (by omega) (by omega)
    simp only [impulseGridPoint_two_mul, impulseGridPoint_two_mul_add_one,
      Nat.sub_add_cancel hk1] at hlt'
    linarith [hτj.2, hτk.1]
  · have hlt' := hp.impulseGridPoint_strictMono (i := 2 * k) (j := 2 * (j - 1) + 1)
      (by omega) (by omega)
    simp only [impulseGridPoint_two_mul, impulseGridPoint_two_mul_add_one,
      Nat.sub_add_cancel hj1] at hlt'
    linarith [hτk.2, hτj.1]

/-- Every point `τ ∈ [0, T₀]` lies in an adjacent grid subinterval `[g m, g (m + 1)]` for some
`m ≤ 2 * p`. -/
theorem exists_mem_impulseGridInterval {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ}
    (hp : IsImpulsePartition T₀ p s t) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T₀) :
    ∃ m ≤ 2 * p, τ ∈ Set.Icc (impulseGridPoint s t m) (impulseGridPoint s t (m + 1)) := by
  have hex : ∃ m ≤ 2 * p, τ ≤ impulseGridPoint s t (m + 1) :=
    ⟨2 * p, le_rfl, (hp.impulseGridPoint_last).symm ▸ hτ.2⟩
  classical
  let m := Nat.find hex
  have hm_spec : m ≤ 2 * p ∧ τ ≤ impulseGridPoint s t (m + 1) := Nat.find_spec hex
  refine ⟨m, hm_spec.1, ?_, hm_spec.2⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [hm0, hp.impulseGridPoint_zero]
    exact hτ.1
  · have hm_pred : ¬ (m - 1 ≤ 2 * p ∧ τ ≤ impulseGridPoint s t ((m - 1) + 1)) :=
      Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
    rw [Nat.sub_add_cancel hm_pos] at hm_pred
    push Not at hm_pred
    exact (hm_pred (by omega)).le

end IsImpulsePartition

end Partition

/-! ### Continuous Function Restriction on `[0, T₀]` and Admissible Controls -/

section Restriction

variable {X : Type*} [NormedAddCommGroup X]

/-- Restrict a trajectory `x : ℝ → X` continuous on `[0, T₀]` to the Banach space
`C(Set.Icc (0 : ℝ) T₀, X)` equipped with the supremum norm. -/
@[nolint defsWithUnderscore]
def restrictIcc {T₀ : ℝ} {x : ℝ → X} (hx : ContinuousOn x (Set.Icc 0 T₀)) :
    C(Set.Icc (0 : ℝ) T₀, X) :=
  ⟨fun τ ↦ x τ, continuousOn_iff_continuous_domRestrict.mp hx⟩

/-- Pointwise evaluation of `restrictIcc`. -/
@[simp]
theorem restrictIcc_apply {T₀ : ℝ} {x : ℝ → X} (hx : ContinuousOn x (Set.Icc 0 T₀))
    (τ : Set.Icc (0 : ℝ) T₀) : restrictIcc hx τ = x τ := by
  dsimp [restrictIcc]
  rfl

/-- Two restrictions of functions agreeing on `[0, T₀]` coincide in `C(Set.Icc (0 : ℝ) T₀, X)`. -/
theorem restrictIcc_congr {T₀ : ℝ} {x y : ℝ → X}
    (hx : ContinuousOn x (Set.Icc 0 T₀)) (hy : ContinuousOn y (Set.Icc 0 T₀))
    (hxy : Set.EqOn x y (Set.Icc 0 T₀)) : restrictIcc hx = restrictIcc hy := by
  ext τ
  exact hxy τ.2

/-- Pointwise norm bound `‖x τ - y τ‖ ≤ ‖restrictIcc hx - restrictIcc hy‖` for `τ ∈ [0, T₀]`. -/
theorem norm_sub_le_norm_restrictIcc_sub {T₀ : ℝ} {x y : ℝ → X}
    (hx : ContinuousOn x (Set.Icc 0 T₀)) (hy : ContinuousOn y (Set.Icc 0 T₀))
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T₀) :
    ‖x τ - y τ‖ ≤ ‖restrictIcc hx - restrictIcc hy‖ := by
  simpa [ContinuousMap.sub_apply] using
    ContinuousMap.norm_coe_le_norm (restrictIcc hx - restrictIcc hy) ⟨τ, hτ⟩

/-- Uniform bound on `‖restrictIcc hx - restrictIcc hy‖` from a pointwise bound on `[0, T₀]`. -/
theorem norm_restrictIcc_sub_le {T₀ : ℝ} {x y : ℝ → X}
    (hx : ContinuousOn x (Set.Icc 0 T₀)) (hy : ContinuousOn y (Set.Icc 0 T₀))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ τ ∈ Set.Icc 0 T₀, ‖x τ - y τ‖ ≤ C) :
    ‖restrictIcc hx - restrictIcc hy‖ ≤ C := by
  refine (ContinuousMap.norm_le _ hC).mpr fun τ ↦ ?_
  simpa [ContinuousMap.sub_apply] using hbound τ.1 τ.2

/-- Admissible switching controls `(W₁, W₂)`: `W₁` is continuous on every closed `F`-active
subinterval `[s k, t (k + 1)]` (`k ≤ p`), and `W₂` is continuous on every closed `G`-active
subinterval `[t k, s k]` (`1 ≤ k ≤ p`). -/
@[nolint defsWithUnderscore]
def IsPiecewiseContinuousControl (p : ℕ) (s t : ℕ → ℝ) (W₁ W₂ : ℝ → X) : Prop :=
  (∀ k ≤ p, ContinuousOn W₁ (Set.Icc (s k) (t (k + 1)))) ∧
    (∀ k, 1 ≤ k → k ≤ p → ContinuousOn W₂ (Set.Icc (t k) (s k)))

/-- Logical unfolding of `IsPiecewiseContinuousControl`. -/
theorem isPiecewiseContinuousControl_iff (p : ℕ) (s t : ℕ → ℝ) (W₁ W₂ : ℝ → X) :
    IsPiecewiseContinuousControl p s t W₁ W₂ ↔
      (∀ k ≤ p, ContinuousOn W₁ (Set.Icc (s k) (t (k + 1)))) ∧
        (∀ k, 1 ≤ k → k ≤ p → ContinuousOn W₂ (Set.Icc (t k) (s k))) := Iff.rfl

end Restriction

/-! ### Systems, Solutions, Admissible Trajectories, and Controllability Definitions -/

section ControllabilityDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Mild solution of the classical non-instantaneous impulsive semilinear system on `[0, T₀]`
with initial condition `x(0) = x₀`: `X` is complete, `x` is continuous on `[0, T₀]`, `x(0) = x₀`,
and `x` satisfies Duhamel's variation-of-constants equation on every `F`-subinterval
`[s k, t (k + 1)]` and every `G`-subinterval `[t k, s k]`. -/
@[nolint defsWithUnderscore]
def IsImpulsiveMildSolution (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (p : ℕ) (s t : ℕ → ℝ) (W₁ W₂ : ℝ → X) (x₀ : X) (x : ℝ → X) : Prop :=
  CompleteSpace X ∧ ContinuousOn x (Set.Icc 0 T₀) ∧ x 0 = x₀ ∧
    (∀ k ≤ p, ∀ τ ∈ Set.Icc (s k) (t (k + 1)),
      x τ = S.realOperator (τ - s k) (x (s k)) +
        ∫ ζ in s k..τ, S.realOperator (τ - ζ) (F ζ (x ζ) + W₁ ζ)) ∧
    (∀ k, 1 ≤ k → k ≤ p → ∀ τ ∈ Set.Icc (t k) (s k),
      x τ = S.realOperator (τ - t k) (x (t k)) +
        ∫ ζ in t k..τ, S.realOperator (τ - ζ) (G ζ (x ζ) + W₂ ζ))

/-- Logical unfolding of `IsImpulsiveMildSolution`. -/
theorem isImpulsiveMildSolution_iff (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (p : ℕ) (s t : ℕ → ℝ) (W₁ W₂ : ℝ → X) (x₀ : X) (x : ℝ → X) :
    IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ x ↔
      CompleteSpace X ∧ ContinuousOn x (Set.Icc 0 T₀) ∧ x 0 = x₀ ∧
        (∀ k ≤ p, ∀ τ ∈ Set.Icc (s k) (t (k + 1)),
          x τ = S.realOperator (τ - s k) (x (s k)) +
            ∫ ζ in s k..τ, S.realOperator (τ - ζ) (F ζ (x ζ) + W₁ ζ)) ∧
        (∀ k, 1 ≤ k → k ≤ p → ∀ τ ∈ Set.Icc (t k) (s k),
          x τ = S.realOperator (τ - t k) (x (t k)) +
            ∫ ζ in t k..τ, S.realOperator (τ - ζ) (G ζ (x ζ) + W₂ ζ)) := Iff.rfl

/-- Classical solution of the non-instantaneous impulsive semilinear system on `[0, T₀]` with
initial condition `x(0) = x₀`. -/
@[nolint defsWithUnderscore]
def IsImpulsiveClassicalSolution (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (p : ℕ) (s t : ℕ → ℝ) (W₁ W₂ : ℝ → X) (x₀ : X) (x : ℝ → X) : Prop :=
  CompleteSpace X ∧ ContinuousOn x (Set.Icc 0 T₀) ∧ x 0 = x₀ ∧
    (∀ k ≤ p, ∃ x' : ℝ → X, ContinuousOn x' (Set.Icc (s k) (t (k + 1))) ∧
      ∀ τ ∈ Set.Icc (s k) (t (k + 1)), ∃ hτ : x τ ∈ S.domain,
        HasDerivWithinAt x (x' τ) (Set.Icc (s k) (t (k + 1))) τ ∧
          x' τ = S.generator ⟨x τ, S.generator_domain.symm ▸ hτ⟩ + F τ (x τ) + W₁ τ) ∧
    (∀ k, 1 ≤ k → k ≤ p → ∃ x' : ℝ → X, ContinuousOn x' (Set.Icc (t k) (s k)) ∧
      ∀ τ ∈ Set.Icc (t k) (s k), ∃ hτ : x τ ∈ S.domain,
        HasDerivWithinAt x (x' τ) (Set.Icc (t k) (s k)) τ ∧
          x' τ = S.generator ⟨x τ, S.generator_domain.symm ▸ hτ⟩ + G τ (x τ) + W₂ τ)

/-- Logical unfolding of `IsImpulsiveClassicalSolution`. -/
theorem isImpulsiveClassicalSolution_iff (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (p : ℕ) (s t : ℕ → ℝ) (W₁ W₂ : ℝ → X) (x₀ : X) (x : ℝ → X) :
    IsImpulsiveClassicalSolution S F G T₀ p s t W₁ W₂ x₀ x ↔
      CompleteSpace X ∧ ContinuousOn x (Set.Icc 0 T₀) ∧ x 0 = x₀ ∧
        (∀ k ≤ p, ∃ x' : ℝ → X, ContinuousOn x' (Set.Icc (s k) (t (k + 1))) ∧
          ∀ τ ∈ Set.Icc (s k) (t (k + 1)), ∃ hτ : x τ ∈ S.domain,
            HasDerivWithinAt x (x' τ) (Set.Icc (s k) (t (k + 1))) τ ∧
              x' τ = S.generator ⟨x τ, S.generator_domain.symm ▸ hτ⟩ + F τ (x τ) + W₁ τ) ∧
        (∀ k, 1 ≤ k → k ≤ p → ∃ x' : ℝ → X, ContinuousOn x' (Set.Icc (t k) (s k)) ∧
          ∀ τ ∈ Set.Icc (t k) (s k), ∃ hτ : x τ ∈ S.domain,
            HasDerivWithinAt x (x' τ) (Set.Icc (t k) (s k)) τ ∧
              x' τ = S.generator ⟨x τ, S.generator_domain.symm ▸ hτ⟩ + G τ (x τ) + W₂ τ) := Iff.rfl

/-- Mild solution of the nonlocal non-instantaneous impulsive semilinear system on `[0, T₀]`
with `x(0) = h(x)`, using the Duhamel restart terms `S.realOperator (τ - t k)` and
`S.realOperator (τ - s k)`. -/
@[nolint defsWithUnderscore]
def IsImpulsiveMildSolutionNonlocal (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (h : C(Set.Icc (0 : ℝ) T₀, X) → X) (p : ℕ) (s t : ℕ → ℝ)
    (W₁ W₂ : ℝ → X) (x : ℝ → X) : Prop :=
  ∃ hx : ContinuousOn x (Set.Icc 0 T₀),
    IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ (h (restrictIcc hx)) x

/-- Logical unfolding of `IsImpulsiveMildSolutionNonlocal`. -/
theorem isImpulsiveMildSolutionNonlocal_iff (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (h : C(Set.Icc (0 : ℝ) T₀, X) → X) (p : ℕ) (s t : ℕ → ℝ)
    (W₁ W₂ : ℝ → X) (x : ℝ → X) :
    IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ x ↔
      ∃ hx : ContinuousOn x (Set.Icc 0 T₀),
        IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ (h (restrictIcc hx)) x := Iff.rfl

/-- Classical solution of the nonlocal non-instantaneous impulsive semilinear system on `[0, T₀]`
with `x(0) = h(x)`. -/
@[nolint defsWithUnderscore]
def IsImpulsiveClassicalSolutionNonlocal (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (h : C(Set.Icc (0 : ℝ) T₀, X) → X) (p : ℕ) (s t : ℕ → ℝ)
    (W₁ W₂ : ℝ → X) (x : ℝ → X) : Prop :=
  ∃ hx : ContinuousOn x (Set.Icc 0 T₀),
    IsImpulsiveClassicalSolution S F G T₀ p s t W₁ W₂ (h (restrictIcc hx)) x

/-- Logical unfolding of `IsImpulsiveClassicalSolutionNonlocal`. -/
theorem isImpulsiveClassicalSolutionNonlocal_iff (S : StronglyContinuousSemigroup X)
    (F G : ℝ → X → X) (T₀ : ℝ) (h : C(Set.Icc (0 : ℝ) T₀, X) → X) (p : ℕ) (s t : ℕ → ℝ)
    (W₁ W₂ : ℝ → X) (x : ℝ → X) :
    IsImpulsiveClassicalSolutionNonlocal S F G T₀ h p s t W₁ W₂ x ↔
      ∃ hx : ContinuousOn x (Set.Icc 0 T₀),
        IsImpulsiveClassicalSolution S F G T₀ p s t W₁ W₂ (h (restrictIcc hx)) x := Iff.rfl

/-- Admissible target trajectory `u` steering from `x₀` to `x₁` over `[0, T₀]`:
`u` is continuous on `[0, T₀]`, matches endpoints `u(0) = x₀` and `u(T₀) = x₁`, lies in `S.domain`
with continuous `S.generator (u τ)` and continuous derivative within each active closed
subinterval `[s k, t (k + 1)]` (`k ≤ p`) and `[t k, s k]` (`1 ≤ k ≤ p`). -/
@[nolint defsWithUnderscore]
def IsAdmissibleTrajectory (S : StronglyContinuousSemigroup X) (T₀ : ℝ) (p : ℕ) (s t : ℕ → ℝ)
    (x₀ x₁ : X) (u : ℝ → X) : Prop :=
  ContinuousOn u (Set.Icc 0 T₀) ∧ u 0 = x₀ ∧ u T₀ = x₁ ∧
    (∀ k ≤ p, ∃ u' : ℝ → X, ContinuousOn u' (Set.Icc (s k) (t (k + 1))) ∧
      ∃ Au : ℝ → X, ContinuousOn Au (Set.Icc (s k) (t (k + 1))) ∧
        ∀ τ ∈ Set.Icc (s k) (t (k + 1)), ∃ hτ : u τ ∈ S.domain,
          HasDerivWithinAt u (u' τ) (Set.Icc (s k) (t (k + 1))) τ ∧
            Au τ = S.generator ⟨u τ, S.generator_domain.symm ▸ hτ⟩) ∧
    (∀ k, 1 ≤ k → k ≤ p → ∃ u' : ℝ → X, ContinuousOn u' (Set.Icc (t k) (s k)) ∧
      ∃ Au : ℝ → X, ContinuousOn Au (Set.Icc (t k) (s k)) ∧
        ∀ τ ∈ Set.Icc (t k) (s k), ∃ hτ : u τ ∈ S.domain,
          HasDerivWithinAt u (u' τ) (Set.Icc (t k) (s k)) τ ∧
            Au τ = S.generator ⟨u τ, S.generator_domain.symm ▸ hτ⟩)

/-- Logical unfolding of `IsAdmissibleTrajectory`. -/
theorem isAdmissibleTrajectory_iff (S : StronglyContinuousSemigroup X) (T₀ : ℝ) (p : ℕ)
    (s t : ℕ → ℝ) (x₀ x₁ : X) (u : ℝ → X) :
    IsAdmissibleTrajectory S T₀ p s t x₀ x₁ u ↔
      ContinuousOn u (Set.Icc 0 T₀) ∧ u 0 = x₀ ∧ u T₀ = x₁ ∧
        (∀ k ≤ p, ∃ u' : ℝ → X, ContinuousOn u' (Set.Icc (s k) (t (k + 1))) ∧
          ∃ Au : ℝ → X, ContinuousOn Au (Set.Icc (s k) (t (k + 1))) ∧
            ∀ τ ∈ Set.Icc (s k) (t (k + 1)), ∃ hτ : u τ ∈ S.domain,
              HasDerivWithinAt u (u' τ) (Set.Icc (s k) (t (k + 1))) τ ∧
                Au τ = S.generator ⟨u τ, S.generator_domain.symm ▸ hτ⟩) ∧
        (∀ k, 1 ≤ k → k ≤ p → ∃ u' : ℝ → X, ContinuousOn u' (Set.Icc (t k) (s k)) ∧
          ∃ Au : ℝ → X, ContinuousOn Au (Set.Icc (t k) (s k)) ∧
            ∀ τ ∈ Set.Icc (t k) (s k), ∃ hτ : u τ ∈ S.domain,
              HasDerivWithinAt u (u' τ) (Set.Icc (t k) (s k)) τ ∧
                Au τ = S.generator ⟨u τ, S.generator_domain.symm ▸ hτ⟩) := Iff.rfl

/-- Constructor for `IsAdmissibleTrajectory` from a globally `C¹` curve on `[0, T₀]` into
`S.domain` with continuous generator image. -/
theorem isAdmissibleTrajectory_of_hasDerivWithinAt_Icc (S : StronglyContinuousSemigroup X)
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    {x₀ x₁ : X} {u u' Au : ℝ → X}
    (hu_cont : ContinuousOn u (Set.Icc 0 T₀)) (hu0 : u 0 = x₀) (huT : u T₀ = x₁)
    (hu' : ContinuousOn u' (Set.Icc 0 T₀)) (hAu : ContinuousOn Au (Set.Icc 0 T₀))
    (hderiv : ∀ τ ∈ Set.Icc 0 T₀, ∃ hτ : u τ ∈ S.domain,
      HasDerivWithinAt u (u' τ) (Set.Icc 0 T₀) τ ∧
        Au τ = S.generator ⟨u τ, S.generator_domain.symm ▸ hτ⟩) :
    IsAdmissibleTrajectory S T₀ p s t x₀ x₁ u := by
  refine ⟨hu_cont, hu0, huT, fun k hk ↦ ?_, fun k hk1 hkp ↦ ?_⟩
  · have hsub := hp.Icc_F_subset_Icc hk
    refine ⟨u', hu'.mono hsub, Au, hAu.mono hsub, fun τ hτ ↦ ?_⟩
    obtain ⟨hdom, hd, hA⟩ := hderiv τ (hsub hτ)
    exact ⟨hdom, hd.mono hsub, hA⟩
  · have hsub := hp.Icc_G_subset_Icc hk1 hkp
    refine ⟨u', hu'.mono hsub, Au, hAu.mono hsub, fun τ hτ ↦ ?_⟩
    obtain ⟨hdom, hd, hA⟩ := hderiv τ (hsub hτ)
    exact ⟨hdom, hd.mono hsub, hA⟩

/-- Admissible target trajectory for the nonlocal impulsive system: an admissible trajectory
starting at its own nonlocal value `u(0) = h(u)` and ending at `u(T₀) = x₁`. -/
@[nolint defsWithUnderscore]
def IsAdmissibleTrajectoryNonlocal (S : StronglyContinuousSemigroup X)
    (T₀ : ℝ) (h : C(Set.Icc (0 : ℝ) T₀, X) → X) (p : ℕ) (s t : ℕ → ℝ)
    (x₁ : X) (u : ℝ → X) : Prop :=
  ∃ hu : ContinuousOn u (Set.Icc 0 T₀),
    IsAdmissibleTrajectory S T₀ p s t (h (restrictIcc hu)) x₁ u

/-- Logical unfolding of `IsAdmissibleTrajectoryNonlocal`. -/
theorem isAdmissibleTrajectoryNonlocal_iff (S : StronglyContinuousSemigroup X)
    (T₀ : ℝ) (h : C(Set.Icc (0 : ℝ) T₀, X) → X) (p : ℕ) (s t : ℕ → ℝ)
    (x₁ : X) (u : ℝ → X) :
    IsAdmissibleTrajectoryNonlocal S T₀ h p s t x₁ u ↔
      ∃ hu : ContinuousOn u (Set.Icc 0 T₀),
        IsAdmissibleTrajectory S T₀ p s t (h (restrictIcc hu)) x₁ u := Iff.rfl

/-- The classical impulsive evolution system is completely controllable on `[0, T₀]` for states in
`D ⊆ X` if for all `x₀, x₁ ∈ D`, there exist admissible switching controls `(W₁, W₂)` whose mild
solutions exist and steer from `x₀` to `x₁`. -/
@[nolint defsWithUnderscore]
def IsCompletelyControllable (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (p : ℕ) (s t : ℕ → ℝ) (D : Set X) : Prop :=
  ∀ x₀ ∈ D, ∀ x₁ ∈ D, ∃ W₁ W₂ : ℝ → X,
    IsPiecewiseContinuousControl p s t W₁ W₂ ∧
      (∃ x : ℝ → X, IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ x ∧ x T₀ = x₁) ∧
      (∀ x : ℝ → X, IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ x → x T₀ = x₁)

/-- Nonlocal complete controllability to target states `x₁ ∈ D` under `x(0) = h(x)`. -/
@[nolint defsWithUnderscore]
def IsCompletelyControllableNonlocal (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (h : C(Set.Icc (0 : ℝ) T₀, X) → X) (p : ℕ) (s t : ℕ → ℝ) (D : Set X) : Prop :=
  ∀ x₁ ∈ D, ∃ W₁ W₂ : ℝ → X,
    IsPiecewiseContinuousControl p s t W₁ W₂ ∧
      (∃ x : ℝ → X, IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ x ∧ x T₀ = x₁) ∧
      (∀ x : ℝ → X, IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ x → x T₀ = x₁)

/-- The classical impulsive evolution system is trajectory controllable on `[0, T₀]` if for every
`x₀, x₁ ∈ X` and every admissible trajectory `u` from `x₀` to `x₁`, there exist admissible controls
`(W₁, W₂)` such that `u` is the unique mild solution on `[0, T₀]`. -/
@[nolint defsWithUnderscore]
def IsTrajectoryControllable (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (p : ℕ) (s t : ℕ → ℝ) : Prop :=
  ∀ x₀ x₁ : X, ∀ u : ℝ → X, IsAdmissibleTrajectory S T₀ p s t x₀ x₁ u →
    ∃ W₁ W₂ : ℝ → X, IsPiecewiseContinuousControl p s t W₁ W₂ ∧
      IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ u ∧
      ∀ x : ℝ → X, IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ x →
        ∀ τ ∈ Set.Icc 0 T₀, x τ = u τ

/-- Ball-restricted classical trajectory controllability for trajectories `u` lying in
`Metric.ball 0 r₀`. -/
@[nolint defsWithUnderscore]
def IsTrajectoryControllableInBall (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (p : ℕ) (s t : ℕ → ℝ) (r₀ : ℝ) : Prop :=
  ∀ x₀ x₁ : X, ∀ u : ℝ → X, IsAdmissibleTrajectory S T₀ p s t x₀ x₁ u →
    (∀ τ ∈ Set.Icc 0 T₀, ‖u τ‖ < r₀) →
    ∃ W₁ W₂ : ℝ → X, IsPiecewiseContinuousControl p s t W₁ W₂ ∧
      IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ u ∧
      ∀ x : ℝ → X, IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ x →
        ∀ τ ∈ Set.Icc 0 T₀, x τ = u τ

/-- Nonlocal trajectory controllability on `[0, T₀]` for all admissible nonlocal trajectories `u`
with `u(0) = h(u)`. -/
@[nolint defsWithUnderscore]
def IsTrajectoryControllableNonlocal (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (h : C(Set.Icc (0 : ℝ) T₀, X) → X) (p : ℕ) (s t : ℕ → ℝ) : Prop :=
  ∀ x₁ : X, ∀ u : ℝ → X, IsAdmissibleTrajectoryNonlocal S T₀ h p s t x₁ u →
    ∃ W₁ W₂ : ℝ → X, IsPiecewiseContinuousControl p s t W₁ W₂ ∧
      IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ u ∧
      ∀ x : ℝ → X, IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ x →
        ∀ τ ∈ Set.Icc 0 T₀, x τ = u τ

/-- Ball-restricted nonlocal trajectory controllability on `Metric.ball 0 r₀` for both `u` and
solutions `x` lying in `Metric.ball 0 r₀`. -/
@[nolint defsWithUnderscore]
def IsTrajectoryControllableNonlocalInBall (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (h : C(Set.Icc (0 : ℝ) T₀, X) → X) (p : ℕ) (s t : ℕ → ℝ) (r₀ : ℝ) : Prop :=
  ∀ x₁ : X, ∀ u : ℝ → X, IsAdmissibleTrajectoryNonlocal S T₀ h p s t x₁ u →
    (∀ τ ∈ Set.Icc 0 T₀, ‖u τ‖ < r₀) →
    ∃ W₁ W₂ : ℝ → X, IsPiecewiseContinuousControl p s t W₁ W₂ ∧
      IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ u ∧
      ∀ x : ℝ → X, IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ x →
        (∀ τ ∈ Set.Icc 0 T₀, ‖x τ‖ < r₀) →
        ∀ τ ∈ Set.Icc 0 T₀, x τ = u τ

/-- Logical unfolding of `IsCompletelyControllable`. -/
theorem isCompletelyControllable_iff (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (p : ℕ) (s t : ℕ → ℝ) (D : Set X) :
    IsCompletelyControllable S F G T₀ p s t D ↔
      ∀ x₀ ∈ D, ∀ x₁ ∈ D, ∃ W₁ W₂ : ℝ → X,
        IsPiecewiseContinuousControl p s t W₁ W₂ ∧
          (∃ x : ℝ → X, IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ x ∧ x T₀ = x₁) ∧
          (∀ x : ℝ → X, IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ x → x T₀ = x₁) := Iff.rfl

/-- Logical unfolding of `IsCompletelyControllableNonlocal`. -/
theorem isCompletelyControllableNonlocal_iff (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (h : C(Set.Icc (0 : ℝ) T₀, X) → X) (p : ℕ) (s t : ℕ → ℝ) (D : Set X) :
    IsCompletelyControllableNonlocal S F G T₀ h p s t D ↔
      ∀ x₁ ∈ D, ∃ W₁ W₂ : ℝ → X,
        IsPiecewiseContinuousControl p s t W₁ W₂ ∧
          (∃ x : ℝ → X, IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ x ∧ x T₀ = x₁) ∧
          (∀ x : ℝ → X, IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ x → x T₀ = x₁) :=
  Iff.rfl

/-- Logical unfolding of `IsTrajectoryControllable`. -/
theorem isTrajectoryControllable_iff (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (p : ℕ) (s t : ℕ → ℝ) :
    IsTrajectoryControllable S F G T₀ p s t ↔
      ∀ x₀ x₁ : X, ∀ u : ℝ → X, IsAdmissibleTrajectory S T₀ p s t x₀ x₁ u →
        ∃ W₁ W₂ : ℝ → X, IsPiecewiseContinuousControl p s t W₁ W₂ ∧
          IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ u ∧
          ∀ x : ℝ → X, IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ x →
            ∀ τ ∈ Set.Icc 0 T₀, x τ = u τ := Iff.rfl

/-- Logical unfolding of `IsTrajectoryControllableInBall`. -/
theorem isTrajectoryControllableInBall_iff (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (p : ℕ) (s t : ℕ → ℝ) (r₀ : ℝ) :
    IsTrajectoryControllableInBall S F G T₀ p s t r₀ ↔
      ∀ x₀ x₁ : X, ∀ u : ℝ → X, IsAdmissibleTrajectory S T₀ p s t x₀ x₁ u →
        (∀ τ ∈ Set.Icc 0 T₀, ‖u τ‖ < r₀) →
        ∃ W₁ W₂ : ℝ → X, IsPiecewiseContinuousControl p s t W₁ W₂ ∧
          IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ u ∧
          ∀ x : ℝ → X, IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ x →
            ∀ τ ∈ Set.Icc 0 T₀, x τ = u τ := Iff.rfl

/-- Logical unfolding of `IsTrajectoryControllableNonlocal`. -/
theorem isTrajectoryControllableNonlocal_iff (S : StronglyContinuousSemigroup X) (F G : ℝ → X → X)
    (T₀ : ℝ) (h : C(Set.Icc (0 : ℝ) T₀, X) → X) (p : ℕ) (s t : ℕ → ℝ) :
    IsTrajectoryControllableNonlocal S F G T₀ h p s t ↔
      ∀ x₁ : X, ∀ u : ℝ → X, IsAdmissibleTrajectoryNonlocal S T₀ h p s t x₁ u →
        ∃ W₁ W₂ : ℝ → X, IsPiecewiseContinuousControl p s t W₁ W₂ ∧
          IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ u ∧
          ∀ x : ℝ → X, IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ x →
            ∀ τ ∈ Set.Icc 0 T₀, x τ = u τ := Iff.rfl

/-- Logical unfolding of `IsTrajectoryControllableNonlocalInBall`. -/
theorem isTrajectoryControllableNonlocalInBall_iff (S : StronglyContinuousSemigroup X)
    (F G : ℝ → X → X) (T₀ : ℝ) (h : C(Set.Icc (0 : ℝ) T₀, X) → X) (p : ℕ) (s t : ℕ → ℝ)
    (r₀ : ℝ) :
    IsTrajectoryControllableNonlocalInBall S F G T₀ h p s t r₀ ↔
      ∀ x₁ : X, ∀ u : ℝ → X, IsAdmissibleTrajectoryNonlocal S T₀ h p s t x₁ u →
        (∀ τ ∈ Set.Icc 0 T₀, ‖u τ‖ < r₀) →
        ∃ W₁ W₂ : ℝ → X, IsPiecewiseContinuousControl p s t W₁ W₂ ∧
          IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ u ∧
          ∀ x : ℝ → X, IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ x →
            (∀ τ ∈ Set.Icc 0 T₀, ‖x τ‖ < r₀) →
            ∀ τ ∈ Set.Icc 0 T₀, x τ = u τ := Iff.rfl

/-- Global trajectory controllability implies ball-restricted trajectory controllability for any
radius `r₀`. -/
theorem IsTrajectoryControllable.isTrajectoryControllableInBall
    {S : StronglyContinuousSemigroup X} {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (htraj : IsTrajectoryControllable S F G T₀ p s t) (r₀ : ℝ) :
    IsTrajectoryControllableInBall S F G T₀ p s t r₀ :=
  fun x₀ x₁ u hu _ ↦ htraj x₀ x₁ u hu

/-- For any states `x₀, x₁ ∈ Metric.ball 0 r₀ ∩ S.domain`, the straight-line trajectory
`(1 - τ / T₀) • x₀ + (τ / T₀) • x₁` is admissible and stays in `Metric.ball 0 r₀`, so ball
trajectory controllability implies complete controllability on `Metric.ball 0 r₀ ∩ S.domain`. -/
theorem completelyControllable_of_trajectoryControllableInBall
    (S : StronglyContinuousSemigroup X) {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t) {r₀ : ℝ}
    (htraj : IsTrajectoryControllableInBall S F G T₀ p s t r₀) :
    IsCompletelyControllable S F G T₀ p s t (Metric.ball (0 : X) r₀ ∩ S.domain) := by
  intro x₀ hx₀ x₁ hx₁
  let u : ℝ → X := fun τ ↦ (1 - τ / T₀) • x₀ + (τ / T₀) • x₁
  let u' : ℝ → X := fun _ ↦ T₀⁻¹ • (x₁ - x₀)
  let z₀ : X := S.generator ⟨x₀, by rw [S.generator_domain]; exact hx₀.2⟩
  let z₁ : X := S.generator ⟨x₁, by rw [S.generator_domain]; exact hx₁.2⟩
  let Au : ℝ → X := fun τ ↦ (1 - τ / T₀) • z₀ + (τ / T₀) • z₁
  have hT₀ : T₀ ≠ 0 := hp.T₀_pos.ne'
  have hu_cont : ContinuousOn u (Set.Icc 0 T₀) :=
    (((continuous_const.sub (continuous_id.div_const T₀)).smul continuous_const).add
      ((continuous_id.div_const T₀).smul continuous_const)).continuousOn
  have hAu_cont : ContinuousOn Au (Set.Icc 0 T₀) :=
    (((continuous_const.sub (continuous_id.div_const T₀)).smul continuous_const).add
      ((continuous_id.div_const T₀).smul continuous_const)).continuousOn
  have hu_adm : IsAdmissibleTrajectory S T₀ p s t x₀ x₁ u := by
    refine isAdmissibleTrajectory_of_hasDerivWithinAt_Icc S hp hu_cont (by simp [u])
      (by simp [u, div_self hT₀]) (continuousOn_const : ContinuousOn u' (Set.Icc 0 T₀))
      hAu_cont fun τ _ ↦ ?_
    have hdom : u τ ∈ S.domain := S.domain.add_mem
      (S.domain.smul_mem _ hx₀.2) (S.domain.smul_mem _ hx₁.2)
    refine ⟨hdom, ?_, ?_⟩
    · have hd1 : HasDerivAt (fun r : ℝ ↦ (1 - r / T₀) • x₀) (-T₀⁻¹ • x₀) τ := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_const τ (1 : ℝ)).sub ((hasDerivAt_id' τ).div_const T₀)).smul_const x₀
      have hd2 : HasDerivAt (fun r : ℝ ↦ (r / T₀) • x₁) (T₀⁻¹ • x₁) τ := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id' τ).div_const T₀).smul_const x₁
      exact (hd1.add hd2).hasDerivWithinAt.congr_deriv (by
        simp only [smul_sub, neg_smul]; abel)
    · have hdom' : u τ ∈ S.generator.domain := S.generator_domain.symm ▸ hdom
      have hx₀' : x₀ ∈ S.generator.domain := S.generator_domain.symm ▸ hx₀.2
      have hx₁' : x₁ ∈ S.generator.domain := S.generator_domain.symm ▸ hx₁.2
      have hmk : (⟨u τ, hdom'⟩ : S.generator.domain) =
          (1 - τ / T₀) • ⟨x₀, hx₀'⟩ + (τ / T₀) • ⟨x₁, hx₁'⟩ := Subtype.ext rfl
      rw [hmk, S.generator.map_add, S.generator.map_smul, S.generator.map_smul]
  have hu_ball : ∀ τ ∈ Set.Icc 0 T₀, ‖u τ‖ < r₀ := fun τ hτ ↦ by
    have h0 : 0 ≤ τ / T₀ := div_nonneg hτ.1 hp.T₀_pos.le
    have h1 : 0 ≤ 1 - τ / T₀ := sub_nonneg.mpr ((div_le_one hp.T₀_pos).mpr hτ.2)
    have hx₀_lt : ‖x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hx₀.1
    have hx₁_lt : ‖x₁‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hx₁.1
    calc ‖u τ‖ ≤ ‖(1 - τ / T₀) • x₀‖ + ‖(τ / T₀) • x₁‖ := norm_add_le _ _
      _ = (1 - τ / T₀) * ‖x₀‖ + (τ / T₀) * ‖x₁‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h0]
      _ ≤ (1 - τ / T₀) * max ‖x₀‖ ‖x₁‖ + (τ / T₀) * max ‖x₀‖ ‖x₁‖ := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max ‖x₀‖ ‖x₁‖ := by ring
      _ < r₀ := max_lt hx₀_lt hx₁_lt
  obtain ⟨W₁, W₂, hW, hu_sol, huniq⟩ := htraj x₀ x₁ u hu_adm hu_ball
  have hT₀_mem : T₀ ∈ Set.Icc 0 T₀ := ⟨hp.T₀_pos.le, le_rfl⟩
  exact ⟨W₁, W₂, hW, ⟨u, hu_sol, by simp [u, div_self hT₀]⟩,
    fun x hx ↦ (huniq x hx T₀ hT₀_mem).trans (by simp [u, div_self hT₀])⟩

/-- Global trajectory controllability implies complete controllability on `S.domain`. -/
theorem completelyControllable_of_trajectoryControllable
    (S : StronglyContinuousSemigroup X) {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (htraj : IsTrajectoryControllable S F G T₀ p s t) :
    IsCompletelyControllable S F G T₀ p s t S.domain := by
  intro x₀ hx₀ x₁ hx₁
  let r₀ : ℝ := max ‖x₀‖ ‖x₁‖ + 1
  have hball : IsCompletelyControllable S F G T₀ p s t (Metric.ball (0 : X) r₀ ∩ S.domain) :=
    completelyControllable_of_trajectoryControllableInBall S hp
      (htraj.isTrajectoryControllableInBall r₀)
  refine hball x₀ ⟨?_, hx₀⟩ x₁ ⟨?_, hx₁⟩
  · simpa [Metric.mem_ball, dist_zero_right, r₀] using
      lt_add_of_le_of_pos (le_max_left ‖x₀‖ ‖x₁‖) zero_lt_one
  · simpa [Metric.mem_ball, dist_zero_right, r₀] using
      lt_add_of_le_of_pos (le_max_right ‖x₀‖ ‖x₁‖) zero_lt_one

/-- If `h` admits an initial state `x₀ ∈ S.domain` for each target `x₁ ∈ D` along the
straight-line trajectory `(1 - τ / T₀) • x₀ + (τ / T₀) • x₁`, then nonlocal trajectory
controllability implies nonlocal complete controllability on `D`. -/
theorem completelyControllableNonlocal_of_trajectoryControllableNonlocal
    (S : StronglyContinuousSemigroup X) {F G : ℝ → X → X}
    {T₀ : ℝ} {h : C(Set.Icc (0 : ℝ) T₀, X) → X} {p : ℕ} {s t : ℕ → ℝ}
    (hp : IsImpulsePartition T₀ p s t) {D : Set X} (hD : D ⊆ S.domain)
    (hh_fixed : ∀ x₁ ∈ D, ∃ x₀ ∈ S.domain,
      ∀ hcont : ContinuousOn (fun τ : ℝ ↦ (1 - τ / T₀) • x₀ + (τ / T₀) • x₁) (Set.Icc 0 T₀),
        h (restrictIcc hcont) = x₀)
    (htraj : IsTrajectoryControllableNonlocal S F G T₀ h p s t) :
    IsCompletelyControllableNonlocal S F G T₀ h p s t D := by
  intro x₁ hx₁
  obtain ⟨x₀, hx₀_dom, hx₀_fix⟩ := hh_fixed x₁ hx₁
  have hx₁_dom : x₁ ∈ S.domain := hD hx₁
  let u : ℝ → X := fun τ ↦ (1 - τ / T₀) • x₀ + (τ / T₀) • x₁
  let u' : ℝ → X := fun _ ↦ T₀⁻¹ • (x₁ - x₀)
  let z₀ : X := S.generator ⟨x₀, by rw [S.generator_domain]; exact hx₀_dom⟩
  let z₁ : X := S.generator ⟨x₁, by rw [S.generator_domain]; exact hx₁_dom⟩
  let Au : ℝ → X := fun τ ↦ (1 - τ / T₀) • z₀ + (τ / T₀) • z₁
  have hT₀ : T₀ ≠ 0 := hp.T₀_pos.ne'
  have hu_cont : ContinuousOn u (Set.Icc 0 T₀) :=
    (((continuous_const.sub (continuous_id.div_const T₀)).smul continuous_const).add
      ((continuous_id.div_const T₀).smul continuous_const)).continuousOn
  have hAu_cont : ContinuousOn Au (Set.Icc 0 T₀) :=
    (((continuous_const.sub (continuous_id.div_const T₀)).smul continuous_const).add
      ((continuous_id.div_const T₀).smul continuous_const)).continuousOn
  have hu_adm : IsAdmissibleTrajectory S T₀ p s t x₀ x₁ u := by
    refine isAdmissibleTrajectory_of_hasDerivWithinAt_Icc S hp hu_cont (by simp [u])
      (by simp [u, div_self hT₀]) (continuousOn_const : ContinuousOn u' (Set.Icc 0 T₀))
      hAu_cont fun τ _ ↦ ?_
    have hdom : u τ ∈ S.domain := S.domain.add_mem
      (S.domain.smul_mem _ hx₀_dom) (S.domain.smul_mem _ hx₁_dom)
    refine ⟨hdom, ?_, ?_⟩
    · have hd1 : HasDerivAt (fun r : ℝ ↦ (1 - r / T₀) • x₀) (-T₀⁻¹ • x₀) τ := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_const τ (1 : ℝ)).sub ((hasDerivAt_id' τ).div_const T₀)).smul_const x₀
      have hd2 : HasDerivAt (fun r : ℝ ↦ (r / T₀) • x₁) (T₀⁻¹ • x₁) τ := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id' τ).div_const T₀).smul_const x₁
      exact (hd1.add hd2).hasDerivWithinAt.congr_deriv (by
        simp only [smul_sub, neg_smul]; abel)
    · have hdom' : u τ ∈ S.generator.domain := S.generator_domain.symm ▸ hdom
      have hx₀' : x₀ ∈ S.generator.domain := S.generator_domain.symm ▸ hx₀_dom
      have hx₁' : x₁ ∈ S.generator.domain := S.generator_domain.symm ▸ hx₁_dom
      have hmk : (⟨u τ, hdom'⟩ : S.generator.domain) =
          (1 - τ / T₀) • ⟨x₀, hx₀'⟩ + (τ / T₀) • ⟨x₁, hx₁'⟩ := Subtype.ext rfl
      rw [hmk, S.generator.map_add, S.generator.map_smul, S.generator.map_smul]
  have hu_nonlocal : IsAdmissibleTrajectoryNonlocal S T₀ h p s t x₁ u :=
    ⟨hu_cont, by rw [hx₀_fix hu_cont]; exact hu_adm⟩
  obtain ⟨W₁, W₂, hW, hu_sol, huniq⟩ := htraj x₁ u hu_nonlocal
  have hT₀_mem : T₀ ∈ Set.Icc 0 T₀ := ⟨hp.T₀_pos.le, le_rfl⟩
  exact ⟨W₁, W₂, hW, ⟨u, hu_sol, by simp [u, div_self hT₀]⟩,
    fun x hx ↦ (huniq x hx T₀ hT₀_mem).trans (by simp [u, div_self hT₀])⟩

end ControllabilityDefs

end Papers.arxiv_2202_06267
