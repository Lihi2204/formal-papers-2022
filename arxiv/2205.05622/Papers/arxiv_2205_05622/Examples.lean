module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Decardi-Nelson, Jinfeng Liu,
   "Computing control invariant sets of nonlinear systems: decomposition and distributed
   computing", arXiv:2205.05622 (v1), https://arxiv.org/abs/2205.05622. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05622.DistributedAlgorithm

/-!
# Benchmark Dynamical Systems and Analytical Invariant Set Characterizations

Formalization of Examples 1--2 (Section 3.1) and the three benchmark case studies in Section 5
(`arXiv:2205.05622v1`):
1. Example 1: 2D decoupled unstable linear system on `[-5, 5]²`,
   proving exact equality $R_X = [-1, 1] \times [-1, 1] = R_{X_1} \times R_{X_2}$.
2. Example 2: 2D coupled cascade linear system on `[-5, 5]²`,
   proving $R_{X_1} = [-1, 1]$, $R_{X_2} = [-2, 2]$ when $\tilde{x}_1$ acts as a control input,
   strict inclusion $R_X \subsetneq R_{X_1} \times R_{X_2}$ (`(1, 2) ∉ R_X`), and emptiness
   $R_{X_2}^{\mathrm{rob}} = \emptyset$ when $\tilde{x}_1$ acts as an adversarial disturbance.
3. Section 5.1 (--): 3D linear
   cascade system, its 4D overlapping expansion, consistency, and sharp analytical bounds on $R_X$.
4. Section 5.2 (--): 3D nonlinear
   quadratic cascade system, its 4D overlapping expansion, consistency, and invariance bounds.
5. Section 5.3 (--): single
   dimensionless CSTR ODE ($\mathrm{Da}_1 = 1, \mathrm{Da}_2 = 2$), 6D three-CSTR cascade ODE and
   its forward-Euler discretization ($\Delta t = 1$) on $[0, 1]^6$, overlapping 4D decomposition,
   and invariance properties.

## Main declarations

- `closedBall_zero_prod_eq_Icc`, `closedBall_zero_prod3_eq_Icc`
- `ex1Step`, `ex1SubStep`, `ex1_sub_largestCIS_eq`, `ex1_largestCIS_eq_prod`,
  `ex1_largestCIS_closedBall`
- `ex2Step`, `ex2Sub2InputStep`, `ex2Sub2DisturbanceStep`, `ex2_sub2_input_largestCIS_eq`,
  `ex2_zero_mem_largestCIS`, `ex2_largestCIS_ssubset_prod`, `ex2_largestCIS_closedBall_ssubset`,
  `ex2_sub2_robust_largestCIS_eq_empty`, `ex2_robust_prod_subset_largestCIS`
- `sec51Step`, `sec51Step_eq_cascadeStep`, `sec51ExpandedStep`, `sec51Sub1Step`,
  `sec51Sub2StepExact`, `sec51_consistentOverlappingDecomp`, `sec51_largestCIS_bounds`,
  `sec51_largestCIS_closedBall_bounds`, `sec51_zero_mem_and_point_not_mem_largestCIS`
- `sec52Step`, `sec52ExpandedStep`, `sec52Sub1Step`, `sec52Sub2Step`,
  `sec52_consistentOverlappingDecomp`, `sec52_largestCIS_x1_bound`,
  `sec52_zero_mem_and_point_not_mem_largestCIS`
- `cstrSingleRHS`, `cstrSeriesRHS`, `cstrSeriesEulerStep`, `cstrSeriesEulerStep_eq`,
  `cstrSub1EulerStep`, `cstrSub2EulerStep`, `cstr_consistentOverlappingDecomp`,
  `cstr_zero_mem_and_boundary_not_mem_largestCIS`

## Source correspondence

In `main.tex` (`arXiv:2205.05622v1`):
- $\ell_\infty$ constraint boxes (`main.tex:317, 381, 626, 707`):
  `closedBall_zero_prod_eq_Icc`, `closedBall_zero_prod3_eq_Icc`.
- , : `ex1Step`,
  `ex1SubStep`, `ex1_sub_largestCIS_eq`, `ex1_largestCIS_eq_prod`, `ex1_largestCIS_closedBall`.
- , : `ex2Step`,
  `ex2Sub2InputStep`, `ex2Sub2DisturbanceStep`, `ex2_sub2_input_largestCIS_eq`,
  `ex2_zero_mem_largestCIS`, `ex2_largestCIS_ssubset_prod`, `ex2_largestCIS_closedBall_ssubset`,
  `ex2_sub2_robust_largestCIS_eq_empty`, `ex2_robust_prod_subset_largestCIS`.
- --: `sec51Step`,
  `sec51Step_eq_cascadeStep`, `sec51ExpandedStep`, `sec51Sub1Step`, `sec51Sub2StepExact`,
  `sec51_consistentOverlappingDecomp`, `sec51_largestCIS_bounds`,
  `sec51_largestCIS_closedBall_bounds`, `sec51_zero_mem_and_point_not_mem_largestCIS`.
- --: `sec52Step`,
  `sec52ExpandedStep`, `sec52Sub1Step`, `sec52Sub2Step`,
  `sec52_consistentOverlappingDecomp`, `sec52_largestCIS_x1_bound`,
  `sec52_zero_mem_and_point_not_mem_largestCIS`.
- , : `cstrSingleRHS`,
  `cstrSeriesRHS`, `cstrSeriesEulerStep`, `cstrSeriesEulerStep_eq`, `cstrSub1EulerStep`,
  `cstrSub2EulerStep`, `cstr_consistentOverlappingDecomp`,
  `cstr_zero_mem_and_boundary_not_mem_largestCIS`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_05622

section ScalarEscapeHelpers

private lemma exists_two_pow_gt (B : ℝ) : ∃ N : ℕ, B < (2 : ℝ) ^ N := by
  have hpow : ∀ k : ℕ, (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_two_pow
      have hmul : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt B
  exact ⟨N, by linarith [hpow N]⟩

private lemma scalar_double_plus_shift_escape {a M : ℝ}
    (g : ℕ → ℝ) (hd : ℕ → ℝ) (hd_bound : ∀ k, -a ≤ hd k ∧ hd k ≤ a)
    (hstep : ∀ k, g (k + 1) = 2 * g k + hd k) (hbound : ∀ k, -M ≤ g k ∧ g k ≤ M) :
    -a ≤ g 0 ∧ g 0 ≤ a := by
  constructor
  · by_contra hlt
    push Not at hlt
    set δ : ℝ := -a - g 0
    have hδ : 0 < δ := by linarith
    have hgrow : ∀ k : ℕ, g k ≤ -a - δ * (2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => simp [δ]
      | succ k ih =>
        have hk := hstep k
        have hdk := (hd_bound k).2
        have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
        rw [hk, hpow]
        linarith
    obtain ⟨N, hN⟩ := exists_two_pow_gt ((M - a) / δ)
    have hmul : M - a < δ * (2 : ℝ) ^ N := by
      have := (div_lt_iff₀ hδ).mp hN
      linarith
    have hle := hgrow N
    have hlo := (hbound N).1
    linarith
  · by_contra hgt
    push Not at hgt
    set δ : ℝ := g 0 - a
    have hδ : 0 < δ := by linarith
    have hgrow : ∀ k : ℕ, a + δ * (2 : ℝ) ^ k ≤ g k := by
      intro k
      induction k with
      | zero => simp [δ]
      | succ k ih =>
        have hk := hstep k
        have hdk := (hd_bound k).1
        have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
        rw [hk, hpow]
        linarith
    obtain ⟨N, hN⟩ := exists_two_pow_gt ((M - a) / δ)
    have hmul : M - a < δ * (2 : ℝ) ^ N := by
      have := (div_lt_iff₀ hδ).mp hN
      linarith
    have hle := hgrow N
    have hhi := (hbound N).2
    linarith

private lemma scalar_double_plus_unit_mem {x : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) :
    ∃ u ∈ Set.Icc (-1 : ℝ) 1, 2 * x + u ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hneg : x ≤ -1 / 2
  · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;> linarith
  · by_cases hpos : 1 / 2 ≤ x
    · refine ⟨-1, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;> linarith
    · refine ⟨-2 * x, ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> linarith

end ScalarEscapeHelpers

/-- The $\ell_\infty$ closed ball of radius `r` around `0` in `ℝ × ℝ` equals `[-r, r]²`. -/
theorem closedBall_zero_prod_eq_Icc (r : ℝ) :
    Metric.closedBall (0 : ℝ × ℝ) r = Set.Icc (-r) r ×ˢ Set.Icc (-r) r := by
  ext ⟨x₁, x₂⟩
  simp [Metric.mem_closedBall, abs_le]
  tauto

/-- The $\ell_\infty$ closed ball of radius `r` around `0` in `ℝ × ℝ × ℝ` equals `[-r, r]³`. -/
theorem closedBall_zero_prod3_eq_Icc (r : ℝ) :
    Metric.closedBall (0 : ℝ × ℝ × ℝ) r = Set.Icc (-r) r ×ˢ Set.Icc (-r) r ×ˢ Set.Icc (-r) r := by
  ext ⟨x₁, x₂, x₃⟩
  simp [Metric.mem_closedBall, abs_le]
  tauto

section Example1Disjoint

/-- Scalar subsystem dynamics $x_i^+ = 2 x_i + u_i$ for Example 1. -/
def ex1SubStep (x u : ℝ) : ℝ := 2 * x + u

/-- Full 2D decoupled linear dynamics $x^+ = \mathrm{diag}(2, 2) x + u$ for Example 1. -/
def ex1Step (x u : ℝ × ℝ) : ℝ × ℝ :=
  (ex1SubStep x.1 u.1, ex1SubStep x.2 u.2)

/-- For each 1D subsystem $x_i^+ = 2 x_i + u_i$ with $X_i = [-5, 5]$ and $U_i = [-1, 1]$,
the largest control invariant set is $R_{X_i} = [-1, 1]$. -/
theorem ex1_sub_largestCIS_eq :
    largestControlInvariantSet ex1SubStep (Set.Icc (-5 : ℝ) 5) (Set.Icc (-1 : ℝ) 1) =
      Set.Icc (-1 : ℝ) 1 := by
  ext x₀
  rw [mem_largestControlInvariantSet_iff_exists_trajectory]
  constructor
  · rintro ⟨u, huU, htraj⟩
    have h0 : Dynamics.stateRollout (fun _ ↦ ex1SubStep) x₀ u 0 = x₀ := rfl
    rw [← h0]
    exact scalar_double_plus_shift_escape
      (Dynamics.stateRollout (fun _ ↦ ex1SubStep) x₀ u) u
      (fun k ↦ huU k) (fun _ ↦ rfl) (fun k ↦ htraj k)
  · intro hx₀
    have hinv : Dynamics.IsControlInvariantSet ex1SubStep
        (Set.Icc (-5 : ℝ) 5) (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := by
      refine ⟨fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun x hx ↦ ?_⟩
      exact scalar_double_plus_unit_mem hx
    exact (mem_largestControlInvariantSet_iff_exists_trajectory.mp
      (subset_largestControlInvariantSet hinv hx₀))

/-- **Example 1 exact product identity**:
for $x^+ = \mathrm{diag}(2, 2) x + u$ on $X = [-5, 5]^2$, $U = [-1, 1]^2$,
$R_X = [-1, 1] \times [-1, 1] = R_{X_1} \times R_{X_2}$. -/
theorem ex1_largestCIS_eq_prod :
    largestControlInvariantSet ex1Step
        (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) =
      largestControlInvariantSet ex1SubStep (Set.Icc (-5 : ℝ) 5) (Set.Icc (-1 : ℝ) 1) ×ˢ
        largestControlInvariantSet ex1SubStep (Set.Icc (-5 : ℝ) 5) (Set.Icc (-1 : ℝ) 1) := by
  rw [ex1_sub_largestCIS_eq]
  ext ⟨x₁, x₂⟩
  simp only [Set.mem_prod, Set.mem_Icc]
  constructor
  · intro h
    rw [mem_largestControlInvariantSet_iff_exists_trajectory] at h
    obtain ⟨u, huU, htraj⟩ := h
    have hproj₁ : ∀ k, (Dynamics.stateRollout (fun _ ↦ ex1Step) (x₁, x₂) u k).1 =
        Dynamics.stateRollout (fun _ ↦ ex1SubStep) x₁ (fun j ↦ (u j).1) k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [Dynamics.stateRollout_succ, ex1Step, ih]
    have hproj₂ : ∀ k, (Dynamics.stateRollout (fun _ ↦ ex1Step) (x₁, x₂) u k).2 =
        Dynamics.stateRollout (fun _ ↦ ex1SubStep) x₂ (fun j ↦ (u j).2) k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [Dynamics.stateRollout_succ, ex1Step, ih]
    refine ⟨?_, ?_⟩
    · have h1 : x₁ ∈ largestControlInvariantSet ex1SubStep
          (Set.Icc (-5 : ℝ) 5) (Set.Icc (-1 : ℝ) 1) :=
        mem_largestControlInvariantSet_iff_exists_trajectory.mpr
          ⟨fun j ↦ (u j).1, fun j ↦ (huU j).1, fun k ↦ by rw [← hproj₁ k]; exact (htraj k).1⟩
      rwa [ex1_sub_largestCIS_eq] at h1
    · have h2 : x₂ ∈ largestControlInvariantSet ex1SubStep
          (Set.Icc (-5 : ℝ) 5) (Set.Icc (-1 : ℝ) 1) :=
        mem_largestControlInvariantSet_iff_exists_trajectory.mpr
          ⟨fun j ↦ (u j).2, fun j ↦ (huU j).2, fun k ↦ by rw [← hproj₂ k]; exact (htraj k).2⟩
      rwa [ex1_sub_largestCIS_eq] at h2
  · rintro ⟨hx₁, hx₂⟩
    have hinv : Dynamics.IsControlInvariantSet ex1Step
        (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
      refine ⟨fun x hx ↦ ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
        ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩, fun x hx ↦ ?_⟩
      obtain ⟨u₁, hu₁, hs₁⟩ := scalar_double_plus_unit_mem hx.1
      obtain ⟨u₂, hu₂, hs₂⟩ := scalar_double_plus_unit_mem hx.2
      exact ⟨(u₁, u₂), ⟨hu₁, hu₂⟩, ⟨hs₁, hs₂⟩⟩
    exact subset_largestControlInvariantSet hinv ⟨hx₁, hx₂⟩

/-- **Example 1 $\ell_\infty$-ball corollary** (, line 317):
for $X = \{x \in \mathbb{R}^2 : \|x\|_\infty \le 5\}$ and
$U = \{u \in \mathbb{R}^2 : \|u\|_\infty \le 1\}$,
$R_X = \{x \in \mathbb{R}^2 : \|x\|_\infty \le 1\}$. -/
theorem ex1_largestCIS_closedBall :
    largestControlInvariantSet ex1Step (Metric.closedBall 0 5) (Metric.closedBall 0 1) =
      Metric.closedBall 0 1 := by
  simp only [closedBall_zero_prod_eq_Icc, ex1_largestCIS_eq_prod, ex1_sub_largestCIS_eq]

end Example1Disjoint

section Example2Connected

/-- Full 2D series linear dynamics $x^+ = [[2, 0], [1, 2]] x + u$ for Example 2. -/
def ex2Step (x u : ℝ × ℝ) : ℝ × ℝ :=
  (2 * x.1 + u.1, x.1 + 2 * x.2 + u.2)

/-- Subsystem 2 dynamics $x_2^+ = 2 x_2 + \tilde{x}_1 + u_2$ when $\tilde{x}_1 \in [-1, 1]$ is
treated as an auxiliary control input. -/
def ex2Sub2InputStep (x₂ : ℝ) (ux : ℝ × ℝ) : ℝ :=
  2 * x₂ + ux.1 + ux.2

/-- Subsystem 2 dynamics $x_2^+ = 2 x_2 + u_2 + w$ when $\tilde{x}_1 = w \in [-1, 1]$ is treated
as an adversarial disturbance. -/
def ex2Sub2DisturbanceStep (x₂ u₂ w : ℝ) : ℝ :=
  2 * x₂ + u₂ + w

/-- When $\tilde{x}_1 \in [-1, 1]$ is treated as an input in Subsystem 2, the largest control
invariant set of $S_2$ inside $[-5, 5]$ is $R_{X_2} = [-2, 2]$. -/
theorem ex2_sub2_input_largestCIS_eq :
    largestControlInvariantSet ex2Sub2InputStep
        (Set.Icc (-5 : ℝ) 5) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) =
      Set.Icc (-2 : ℝ) 2 := by
  ext x₀
  rw [mem_largestControlInvariantSet_iff_exists_trajectory]
  constructor
  · rintro ⟨ux, hux, htraj⟩
    have h0 : Dynamics.stateRollout (fun _ ↦ ex2Sub2InputStep) x₀ ux 0 = x₀ := rfl
    rw [← h0]
    refine scalar_double_plus_shift_escape
      (Dynamics.stateRollout (fun _ ↦ ex2Sub2InputStep) x₀ ux)
      (fun k ↦ (ux k).1 + (ux k).2) (fun k ↦ ?_) (fun _ ↦ by simp [ex2Sub2InputStep]; ring)
      (fun k ↦ htraj k)
    have h1 := (hux k).1
    have h2 := (hux k).2
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  · intro hx₀
    have hinv : Dynamics.IsControlInvariantSet ex2Sub2InputStep
        (Set.Icc (-5 : ℝ) 5) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)
        (Set.Icc (-2 : ℝ) 2) := by
      refine ⟨fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun x hx ↦ ?_⟩
      by_cases hneg : x ≤ -1
      · refine ⟨(1, 1), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_, ?_⟩ <;>
          simp [ex2Sub2InputStep] <;> linarith [hx.1, hx.2]
      · by_cases hpos : 1 ≤ x
        · refine ⟨(-1, -1), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_, ?_⟩ <;>
            simp [ex2Sub2InputStep] <;> linarith [hx.1, hx.2]
        · refine ⟨(-x, -x), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩ <;>
            simp only [ex2Sub2InputStep] <;> linarith
    exact mem_largestControlInvariantSet_iff_exists_trajectory.mp
      (subset_largestControlInvariantSet hinv hx₀)

/-- **Example 2 strict inclusion**:
$R_X \subsetneq R_{X_1} \times R_{X_2} = [-1, 1] \times [-2, 2]$, witnessed by $(1, 2) \notin R_X$.
-/
theorem ex2_largestCIS_ssubset_prod :
    largestControlInvariantSet ex2Step
        (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ⊂
      largestControlInvariantSet ex1SubStep (Set.Icc (-5 : ℝ) 5) (Set.Icc (-1 : ℝ) 1) ×ˢ
        largestControlInvariantSet ex2Sub2InputStep
          (Set.Icc (-5 : ℝ) 5) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
  rw [ex1_sub_largestCIS_eq, ex2_sub2_input_largestCIS_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨x₁, x₂⟩ hx
    rw [mem_largestControlInvariantSet_iff_exists_trajectory] at hx
    obtain ⟨u, huU, htraj⟩ := hx
    have hx₁ : x₁ ∈ Set.Icc (-1 : ℝ) 1 := by
      have h0 : (Dynamics.stateRollout (fun _ ↦ ex2Step) (x₁, x₂) u 0).1 = x₁ := rfl
      rw [← h0]
      exact scalar_double_plus_shift_escape
        (fun k ↦ (Dynamics.stateRollout (fun _ ↦ ex2Step) (x₁, x₂) u k).1)
        (fun k ↦ (u k).1) (fun k ↦ (huU k).1)
        (fun _ ↦ rfl) (fun k ↦ (htraj k).1)
    have htraj₁ : ∀ k, (Dynamics.stateRollout (fun _ ↦ ex2Step) (x₁, x₂) u k).1 ∈
        Set.Icc (-1 : ℝ) 1 := by
      intro k
      have hmem_k : Dynamics.stateRollout (fun _ ↦ ex2Step) (x₁, x₂) u k ∈
          largestControlInvariantSet ex2Step
            (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5)
            (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
        rw [mem_largestControlInvariantSet_iff_exists_trajectory]
        refine ⟨fun j ↦ u (k + j), fun j ↦ huU (k + j), fun j ↦ ?_⟩
        have hsh := Dynamics.stateRollout_add (fun _ ↦ ex2Step) (x₁, x₂) u k j
        rw [← hsh]
        exact htraj (k + j)
      obtain ⟨w, hwU, hwtraj⟩ := mem_largestControlInvariantSet_iff_exists_trajectory.mp hmem_k
      have h0' : (Dynamics.stateRollout (fun _ ↦ ex2Step)
          (Dynamics.stateRollout (fun _ ↦ ex2Step) (x₁, x₂) u k) w 0).1 =
          (Dynamics.stateRollout (fun _ ↦ ex2Step) (x₁, x₂) u k).1 := rfl
      rw [← h0']
      exact scalar_double_plus_shift_escape
        (fun j ↦ (Dynamics.stateRollout (fun _ ↦ ex2Step)
          (Dynamics.stateRollout (fun _ ↦ ex2Step) (x₁, x₂) u k) w j).1)
        (fun j ↦ (w j).1) (fun j ↦ (hwU j).1) (fun _ ↦ rfl) (fun j ↦ (hwtraj j).1)
    have hx₂ : x₂ ∈ Set.Icc (-2 : ℝ) 2 := by
      have h0 : (Dynamics.stateRollout (fun _ ↦ ex2Step) (x₁, x₂) u 0).2 = x₂ := rfl
      rw [← h0]
      refine scalar_double_plus_shift_escape
        (fun k ↦ (Dynamics.stateRollout (fun _ ↦ ex2Step) (x₁, x₂) u k).2)
        (fun k ↦ (Dynamics.stateRollout (fun _ ↦ ex2Step) (x₁, x₂) u k).1 + (u k).2)
        (fun k ↦ ?_) (fun _ ↦ by simp [Dynamics.stateRollout_succ, ex2Step]; ring)
        (fun k ↦ (htraj k).2)
      have h1 := htraj₁ k
      have h2 := (huU k).2
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    exact ⟨hx₁, hx₂⟩
  · intro hnot
    have hmem : ((1 : ℝ), (2 : ℝ)) ∈
        largestControlInvariantSet ex2Step
          (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5)
          (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
      hnot ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    rw [mem_largestControlInvariantSet_iff_exists_trajectory] at hmem
    obtain ⟨u, huU, htraj⟩ := hmem
    have h1 := htraj 1
    have h2 := htraj 2
    have hu0_1 := (huU 0).1
    have hu0_2 := (huU 0).2
    have hu1_2 := (huU 1).2
    simp only [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero, ex2Step,
      Set.mem_prod, Set.mem_Icc] at h1 h2
    linarith [h2.2.2, hu0_1.1, hu0_2.1, hu1_2.1]

/-- **Example 2 $\ell_\infty$-ball corollary** (, line 381):
for $X = \{x \in \mathbb{R}^2 : \|x\|_\infty \le 5\}$ and
$U = \{u \in \mathbb{R}^2 : \|u\|_\infty \le 1\}$,
$R_X \subsetneq [-1, 1] \times [-2, 2] = R_{X_1} \times R_{X_2}$. -/
theorem ex2_largestCIS_closedBall_ssubset :
    largestControlInvariantSet ex2Step (Metric.closedBall 0 5) (Metric.closedBall 0 1) ⊂
      Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-2 : ℝ) 2 := by
  simpa only [closedBall_zero_prod_eq_Icc, ex1_sub_largestCIS_eq,
    ex2_sub2_input_largestCIS_eq] using ex2_largestCIS_ssubset_prod

/-- **Example 2 conservative robust CIS** (, line 396):
when $\tilde{x}_1 \in [-1, 1]$ is treated as an adversarial disturbance $w \in [-1, 1]$,
$R_{X_2}^{\mathrm{rob}} = \emptyset$. -/
theorem ex2_sub2_robust_largestCIS_eq_empty :
    largestRobustControlInvariantSet ex2Sub2DisturbanceStep
        (Set.Icc (-5 : ℝ) 5) (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) = ∅ := by
  ext x₀
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  rcases Set.mem_sUnion.mp hx with ⟨R, hR, hx₀⟩
  change Dynamics.IsRobustControlInvariantSet ex2Sub2DisturbanceStep
    (Set.Icc (-5 : ℝ) 5) (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) R at hR
  have hpos_escape : ∀ y ∈ R, 0 < y → False := by
    intro y hyR hy_pos
    obtain ⟨μ, hμU, _, hμstep⟩ :=
      hasFeedbackLawRobustInvariant_iff_isRobustControlInvariantSet.mpr hR
    let seq : ℕ → ℝ := Nat.rec y fun _ z ↦ ex2Sub2DisturbanceStep z (μ z) 1
    have hw1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hseq_mem : ∀ k, seq k ∈ R := by
      intro k; induction k with
      | zero => exact hyR
      | succ k ih => exact hμstep _ ih 1 hw1
    have hseq_grow : ∀ k, y * (2 : ℝ) ^ k ≤ seq k := by
      intro k; induction k with
      | zero => simp [seq]
      | succ k ih =>
        have huk := (hμU _ (hseq_mem k)).1
        have hpow : y * (2 : ℝ) ^ (k + 1) = 2 * (y * (2 : ℝ) ^ k) := by ring
        have hstep_seq : seq (k + 1) = 2 * seq k + μ (seq k) + 1 := rfl
        rw [hstep_seq, hpow]
        linarith
    obtain ⟨N, hN⟩ := exists_two_pow_gt (5 / y)
    have hmul : 5 < y * (2 : ℝ) ^ N := by
      have := (div_lt_iff₀ hy_pos).mp hN
      linarith
    have hle := (hR.1 (hseq_mem N)).2
    have hge := hseq_grow N
    linarith
  have hneg_escape : ∀ y ∈ R, y < 0 → False := by
    intro y hyR hy_neg
    have hy_pos : 0 < -y := by linarith
    obtain ⟨μ, hμU, _, hμstep⟩ :=
      hasFeedbackLawRobustInvariant_iff_isRobustControlInvariantSet.mpr hR
    let seq : ℕ → ℝ := Nat.rec y fun _ z ↦ ex2Sub2DisturbanceStep z (μ z) (-1)
    have hwm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hseq_mem : ∀ k, seq k ∈ R := by
      intro k; induction k with
      | zero => exact hyR
      | succ k ih => exact hμstep _ ih (-1) hwm1
    have hseq_grow : ∀ k, seq k ≤ y * (2 : ℝ) ^ k := by
      intro k; induction k with
      | zero => simp [seq]
      | succ k ih =>
        have huk := (hμU _ (hseq_mem k)).2
        have hpow : y * (2 : ℝ) ^ (k + 1) = 2 * (y * (2 : ℝ) ^ k) := by ring
        have hstep_seq : seq (k + 1) = 2 * seq k + μ (seq k) + (-1) := rfl
        rw [hstep_seq, hpow]
        linarith
    obtain ⟨N, hN⟩ := exists_two_pow_gt (5 / (-y))
    have hmul : 5 < (-y) * (2 : ℝ) ^ N := by
      have := (div_lt_iff₀ hy_pos).mp hN
      linarith
    have hge := (hR.1 (hseq_mem N)).1
    have hle := hseq_grow N
    linarith
  rcases lt_trichotomy x₀ 0 with hlt | rfl | hgt
  · exact hneg_escape x₀ hx₀ hlt
  · obtain ⟨u₀, hu₀, hstep₀⟩ := hR.2 0 hx₀
    by_cases hu_nonneg : 0 ≤ u₀
    · have hx₁ := hstep₀ 1 ⟨by norm_num, by norm_num⟩
      have hpos : 0 < ex2Sub2DisturbanceStep 0 u₀ 1 := by
        simp only [ex2Sub2DisturbanceStep]; linarith
      exact hpos_escape _ hx₁ hpos
    · push Not at hu_nonneg
      have hx₁ := hstep₀ (-1) ⟨by norm_num, by norm_num⟩
      have hneg : ex2Sub2DisturbanceStep 0 u₀ (-1) < 0 := by
        simp only [ex2Sub2DisturbanceStep]; linarith
      exact hneg_escape _ hx₁ hneg
  · exact hpos_escape x₀ hx₀ hgt

/-- The origin `(0, 0)` belongs to $R_X$ for Example 2,
witnessing that $R_X$ is nonempty while strictly contained in $R_{X_1} \times R_{X_2}$. -/
theorem ex2_zero_mem_largestCIS :
    ((0 : ℝ), (0 : ℝ)) ∈ largestControlInvariantSet ex2Step
      (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
  have hinv : Dynamics.IsControlInvariantSet ex2Step
      (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) {((0 : ℝ), (0 : ℝ))} := by
    refine ⟨by rintro _ rfl; simp, by
      rintro _ rfl
      exact ⟨((0 : ℝ), (0 : ℝ)), by simp, by simp [ex2Step]⟩⟩
  exact subset_largestControlInvariantSet hinv rfl

/-- **Example 2 conservative robust inner approximation**:
instantiating `series_prod_robust_subset_largestControlInvariantSet` yields
$R_{X_1} \times R_{X_2}^{\mathrm{rob}} \subseteq R_X$ (with $R_{X_2}^{\mathrm{rob}} = \emptyset$).
-/
theorem ex2_robust_prod_subset_largestCIS :
    largestControlInvariantSet ex1SubStep (Set.Icc (-5 : ℝ) 5) (Set.Icc (-1 : ℝ) 1) ×ˢ
      largestRobustControlInvariantSet ex2Sub2DisturbanceStep (Set.Icc (-5 : ℝ) 5)
        (Set.Icc (-1 : ℝ) 1)
        (largestControlInvariantSet ex1SubStep (Set.Icc (-5 : ℝ) 5) (Set.Icc (-1 : ℝ) 1)) ⊆
      largestControlInvariantSet ex2Step
        (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
  have hstep : (fun (x : ℝ × ℝ) (u : ℝ × ℝ) ↦
      (ex1SubStep x.1 u.1, ex2Sub2DisturbanceStep x.2 u.2 x.1)) = ex2Step := by
    funext x u
    exact Prod.ext rfl (by simp only [ex2Sub2DisturbanceStep, ex2Step]; ring)
  rw [← hstep]
  exact series_prod_robust_subset_largestControlInvariantSet ex1SubStep ex2Sub2DisturbanceStep
    (Set.Icc (-5 : ℝ) 5) (Set.Icc (-5 : ℝ) 5) (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)

end Example2Connected

section Section51Linear

/-- 3D cascade LTI dynamics:
$x_1^+ = 2 x_1 + u$, $x_2^+ = x_1 + 2 x_2$, $x_3^+ = x_2 + 2 x_3$. -/
def sec51Step (x : ℝ × ℝ × ℝ) (u : ℝ) : ℝ × ℝ × ℝ :=
  (2 * x.1 + u, x.1 + 2 * x.2.1, x.2.1 + 2 * x.2.2)

/-- `sec51Step` instantiates the general cascade dynamics `cascadeStep` (`N = 3`,
`X_sub _ = U_sub _ = ℝ`) coordinatewise on `(x 0, x 1, x 2)`. -/
theorem sec51Step_eq_cascadeStep (x u : Fin 3 → ℝ) :
    let f_loc : ∀ _ : Fin 3, ℝ → ℝ → ℝ :=
      fun i xi ui ↦ if i = 0 then 2 * xi + ui else 2 * xi
    let g_cpl : ∀ (k : ℕ) (_ : k + 1 < 3), ℝ → ℝ := fun _ _ xk ↦ xk
    let y := cascadeStep (X_sub := fun _ : Fin 3 ↦ ℝ) (U_sub := fun _ : Fin 3 ↦ ℝ)
      f_loc g_cpl x u
    sec51Step (x 0, x 1, x 2) (u 0) = (y 0, y 1, y 2) := by
  intro f_loc g_cpl y
  have h1 : y 1 = cascadeStep (X_sub := fun _ : Fin 3 ↦ ℝ) (U_sub := fun _ : Fin 3 ↦ ℝ)
      f_loc g_cpl x u ⟨0 + 1, by decide⟩ := rfl
  have h2 : y 2 = cascadeStep (X_sub := fun _ : Fin 3 ↦ ℝ) (U_sub := fun _ : Fin 3 ↦ ℝ)
      f_loc g_cpl x u ⟨1 + 1, by decide⟩ := rfl
  rw [h1, h2]
  simp only [y, sec51Step, cascadeStep_zero, cascadeStep_succ, f_loc, g_cpl]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (simp; ring)

/-- Overlapping subsystem `S₁` for Section 5.1. -/
def sec51Sub1Step (z₁ : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  (2 * z₁.1 + u, z₁.1 + 2 * z₁.2)

/-- Exact overlapping subsystem `S₂` matching :
$z_2^+ = [[2, 0], [1, 2]] z_2 + [1, 0]^T x_1$. -/
def sec51Sub2StepExact (z₂ : ℝ × ℝ) (_u : ℝ) (x₁ : ℝ) : ℝ × ℝ :=
  (2 * z₂.1 + x₁, z₂.1 + 2 * z₂.2)

/-- Expanded 4D LTI system for Section 5.1. -/
def sec51ExpandedStep (z : (ℝ × ℝ) × (ℝ × ℝ)) (u : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (sec51Sub1Step z.1 u, sec51Sub2StepExact z.2 u z.1.1)

/-- `sec51Sub1Step` and `sec51Sub2StepExact` form a consistent overlapping decomposition of
`sec51Step`. -/
theorem sec51_consistentOverlappingDecomp :
    IsConsistentOverlappingDecomp sec51Step sec51Sub1Step sec51Sub2StepExact := by
  rw [isConsistentOverlappingDecomp_iff]
  intro x₁ x₂ x₃ u
  refine ⟨rfl, Prod.ext ?_ rfl⟩
  simp [sec51Step, sec51Sub2StepExact, add_comm]

/-- `sec51ExpandedStep` is semiconjugate to `sec51Step` under `overlapLift`. -/
theorem sec51ExpandedStep_overlapLift (x : ℝ × ℝ × ℝ) (u : ℝ) :
    sec51ExpandedStep (overlapLift x) u = overlapLift (sec51Step x u) := by
  simp only [overlapLift_apply, sec51ExpandedStep, sec51Sub1Step, sec51Sub2StepExact, sec51Step]
  exact Prod.ext (Prod.ext rfl rfl) (Prod.ext (add_comm _ _) rfl)

/-- Every state `x = (x₁, x₂, x₃)` in the largest control invariant set of Section 5.1 inside
`[-5, 5]³` under `U = [-1, 1]` satisfies `x ∈ [-1, 1]³`. -/
theorem sec51_largestCIS_bounds {x : ℝ × ℝ × ℝ}
    (hx : x ∈ largestControlInvariantSet sec51Step
      (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5)
      (Set.Icc (-1 : ℝ) 1)) :
    x ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  rw [mem_largestControlInvariantSet_iff_exists_trajectory] at hx
  obtain ⟨u, huU, htraj⟩ := hx
  have htraj₁ : ∀ k, (Dynamics.stateRollout (fun _ ↦ sec51Step) x u k).1 ∈
      Set.Icc (-1 : ℝ) 1 := by
    intro k
    have h0 : (Dynamics.stateRollout (fun _ ↦ sec51Step)
        (Dynamics.stateRollout (fun _ ↦ sec51Step) x u k) (fun j ↦ u (k + j)) 0).1 =
        (Dynamics.stateRollout (fun _ ↦ sec51Step) x u k).1 := rfl
    rw [← h0]
    refine scalar_double_plus_shift_escape (M := 5)
      (fun j ↦ (Dynamics.stateRollout (fun _ ↦ sec51Step)
        (Dynamics.stateRollout (fun _ ↦ sec51Step) x u k) (fun j ↦ u (k + j)) j).1)
      (fun j ↦ u (k + j)) (fun j ↦ huU (k + j)) (fun _ ↦ rfl) (fun j ↦ ?_)
    have hsh := Dynamics.stateRollout_add (fun _ ↦ sec51Step) x u k j
    rw [← hsh]
    exact (htraj (k + j)).1
  have htraj₂ : ∀ k, (Dynamics.stateRollout (fun _ ↦ sec51Step) x u k).2.1 ∈
      Set.Icc (-1 : ℝ) 1 := by
    intro k
    have h0 : (Dynamics.stateRollout (fun _ ↦ sec51Step)
        (Dynamics.stateRollout (fun _ ↦ sec51Step) x u k) (fun j ↦ u (k + j)) 0).2.1 =
        (Dynamics.stateRollout (fun _ ↦ sec51Step) x u k).2.1 := rfl
    rw [← h0]
    refine scalar_double_plus_shift_escape (M := 5)
      (fun j ↦ (Dynamics.stateRollout (fun _ ↦ sec51Step)
        (Dynamics.stateRollout (fun _ ↦ sec51Step) x u k) (fun j ↦ u (k + j)) j).2.1)
      (fun j ↦ (Dynamics.stateRollout (fun _ ↦ sec51Step)
        (Dynamics.stateRollout (fun _ ↦ sec51Step) x u k) (fun j ↦ u (k + j)) j).1)
      (fun j ↦ ?_) (fun _ ↦ by simp [Dynamics.stateRollout_succ, sec51Step]; ring)
      (fun j ↦ ?_)
    · have hsh := Dynamics.stateRollout_add (fun _ ↦ sec51Step) x u k j
      rw [← hsh]
      exact htraj₁ (k + j)
    · have hsh := Dynamics.stateRollout_add (fun _ ↦ sec51Step) x u k j
      rw [← hsh]
      exact (htraj (k + j)).2.1
  have hx₃ : x.2.2 ∈ Set.Icc (-1 : ℝ) 1 := by
    have h0 : (Dynamics.stateRollout (fun _ ↦ sec51Step) x u 0).2.2 = x.2.2 := rfl
    rw [← h0]
    exact scalar_double_plus_shift_escape
      (fun k ↦ (Dynamics.stateRollout (fun _ ↦ sec51Step) x u k).2.2)
      (fun k ↦ (Dynamics.stateRollout (fun _ ↦ sec51Step) x u k).2.1)
      htraj₂ (fun _ ↦ by simp [Dynamics.stateRollout_succ, sec51Step]; ring)
      (fun k ↦ (htraj k).2.2)
  exact ⟨htraj₁ 0, htraj₂ 0, hx₃⟩

/-- **Section 5.1 $\ell_\infty$-ball corollary** (, line 626):
for $X = \{x \in \mathbb{R}^3 : \|x\|_\infty \le 5\}$ and $U = [-1, 1]$,
$R_X \subseteq \{x \in \mathbb{R}^3 : \|x\|_\infty \le 1\}$. -/
theorem sec51_largestCIS_closedBall_bounds :
    largestControlInvariantSet sec51Step (Metric.closedBall 0 5) (Set.Icc (-1 : ℝ) 1) ⊆
      Metric.closedBall 0 1 := by
  intro x hx
  rw [closedBall_zero_prod3_eq_Icc] at hx ⊢
  exact sec51_largestCIS_bounds hx

/-- The equilibrium `(0, 0, 0)` lies in $R_X$ while `(1, 0, 0)` lies outside $R_X$ for
Section 5.1 (`x₂(3) = 7 > 5`). -/
theorem sec51_zero_mem_and_point_not_mem_largestCIS :
    ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ largestControlInvariantSet sec51Step
      (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5)
      (Set.Icc (-1 : ℝ) 1) ∧
    ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ largestControlInvariantSet sec51Step
      (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5)
      (Set.Icc (-1 : ℝ) 1) := by
  refine ⟨?_, ?_⟩
  · have hinv : Dynamics.IsControlInvariantSet sec51Step
        (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5)
        (Set.Icc (-1 : ℝ) 1) {((0 : ℝ), (0 : ℝ), (0 : ℝ))} := by
      refine ⟨?_, ?_⟩
      · rintro _ rfl; simp
      · rintro _ rfl
        refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
        simp [sec51Step]
    exact subset_largestControlInvariantSet hinv rfl
  · intro hmem
    rw [mem_largestControlInvariantSet_iff_exists_trajectory] at hmem
    obtain ⟨u, huU, htraj⟩ := hmem
    have h1 := htraj 1
    have h2 := htraj 2
    have h3 := htraj 3
    have hu0 := huU 0
    have hu1 := huU 1
    simp only [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero, sec51Step,
      Set.mem_prod, Set.mem_Icc] at h1 h2 h3
    linarith [h3.2.1.2, hu0.1, hu1.1]

end Section51Linear

section Section52Nonlinear

/-- 3D nonlinear cascade dynamics:
$x_1^+ = x_1^2 + u$, $x_2^+ = x_2^2 + x_1$, $x_3^+ = x_3^2 + x_2$. -/
def sec52Step (x : ℝ × ℝ × ℝ) (u : ℝ) : ℝ × ℝ × ℝ :=
  (x.1 ^ 2 + u, x.2.1 ^ 2 + x.1, x.2.2 ^ 2 + x.2.1)

/-- Overlapping subsystem `S₁` for Section 5.2. -/
def sec52Sub1Step (z₁ : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  (z₁.1 ^ 2 + u, z₁.2 ^ 2 + z₁.1)

/-- Overlapping subsystem `S₂` for Section 5.2. -/
def sec52Sub2Step (z₂ : ℝ × ℝ) (_u : ℝ) (x₁ : ℝ) : ℝ × ℝ :=
  (z₂.1 ^ 2 + x₁, z₂.2 ^ 2 + z₂.1)

/-- Expanded 4D nonlinear cascade system. -/
def sec52ExpandedStep (z : (ℝ × ℝ) × (ℝ × ℝ)) (u : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (sec52Sub1Step z.1 u, sec52Sub2Step z.2 u z.1.1)

/-- Consistency of the overlapping decomposition for Section 5.2. -/
theorem sec52_consistentOverlappingDecomp :
    IsConsistentOverlappingDecomp sec52Step sec52Sub1Step sec52Sub2Step := by
  rw [isConsistentOverlappingDecomp_iff]
  intro _ _ _ _
  exact ⟨rfl, rfl⟩

/-- `sec52ExpandedStep` is semiconjugate to `sec52Step` under `overlapLift`. -/
theorem sec52ExpandedStep_overlapLift (x : ℝ × ℝ × ℝ) (u : ℝ) :
    sec52ExpandedStep (overlapLift x) u = overlapLift (sec52Step x u) := by
  simp only [overlapLift_apply, sec52ExpandedStep, sec52Sub1Step, sec52Sub2Step, sec52Step]

/-- Analytical bound on the first coordinate of $R_X$ for Section 5.2: every state `x ∈ R_X`
inside `[-5, 5]³` under `U = [-1, 1]` satisfies `-2 < x.1 ∧ x.1 < 2`. -/
theorem sec52_largestCIS_x1_bound {x : ℝ × ℝ × ℝ}
    (hx : x ∈ largestControlInvariantSet sec52Step
      (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5)
      (Set.Icc (-1 : ℝ) 1)) :
    -2 < x.1 ∧ x.1 < 2 := by
  rw [mem_largestControlInvariantSet_iff_exists_trajectory] at hx
  obtain ⟨u, huU, htraj⟩ := hx
  have h2 := htraj 2
  have hu0 := huU 0
  have hu1 := huU 1
  simp only [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero, sec52Step,
    Set.mem_prod, Set.mem_Icc] at h2
  have hsq_lt : x.1 ^ 2 < 4 := by
    by_contra hge
    push Not at hge
    have hx₁_ge : 3 ≤ x.1 ^ 2 + u 0 := by linarith [hu0.1]
    have hsq2_ge : 9 ≤ (x.1 ^ 2 + u 0) ^ 2 := by nlinarith
    linarith [h2.1.2, hu1.1]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Invariance of `(0, 0, 0)` and finite-time escape of `(2, 0, 0)` for Section 5.2 inside
`[-5, 5]³` under `U = [-1, 1]`. -/
theorem sec52_zero_mem_and_point_not_mem_largestCIS :
    ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ largestControlInvariantSet sec52Step
      (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5)
      (Set.Icc (-1 : ℝ) 1) ∧
    ((2 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ largestControlInvariantSet sec52Step
      (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5)
      (Set.Icc (-1 : ℝ) 1) := by
  refine ⟨?_, fun hmem ↦ by linarith [(sec52_largestCIS_x1_bound hmem).2]⟩
  have hinv : Dynamics.IsControlInvariantSet sec52Step
      (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5)
      (Set.Icc (-1 : ℝ) 1) {((0 : ℝ), (0 : ℝ), (0 : ℝ))} := by
    refine ⟨by rintro _ rfl; simp, ?_⟩
    rintro _ rfl
    exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp [sec52Step]⟩
  exact subset_largestControlInvariantSet hinv rfl

end Section52Nonlinear

section Section53ThreeCSTR

/-- Single dimensionless CSTR continuous-time vector field with $\mathrm{Da}_1 = 1$ and
$\mathrm{Da}_2 = 2$:
$\dot{x}_1 = -x_1 + x_1 + u_1$, $\dot{x}_2 = -x_2 + 2 x_2^2 - x_1$. -/
def cstrSingleRHS (x : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  (-x.1 + 1 * x.1 + u, -x.2 + 2 * x.2 ^ 2 - 1 * x.1)

/-- 6D three-CSTR cascade continuous-time vector field decomposed into
three reactor pairs `r₁ = (x₁, x₂)`, `r₂ = (x₃, x₄)`, `r₃ = (x₅, x₆)`. -/
def cstrSeriesRHS (x : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (u : ℝ) :
    (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  (cstrSingleRHS x.1 u,
   (cstrSingleRHS x.2.1 x.1.1).1 |> fun dx₃ ↦ (dx₃, (cstrSingleRHS x.2.1 0).2 + x.1.2),
   (cstrSingleRHS x.2.2 x.2.1.1).1 |> fun dx₅ ↦ (dx₅, (cstrSingleRHS x.2.2 0).2 + x.2.1.2))

/-- Forward-Euler discretization of the 6D three-CSTR cascade with
sampling step size $\Delta t = 1$. -/
def cstrSeriesEulerStep (x : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (u : ℝ) :
    (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  ((x.1.1 + (cstrSeriesRHS x u).1.1, x.1.2 + (cstrSeriesRHS x u).1.2),
   ((x.2.1.1 + (cstrSeriesRHS x u).2.1.1, x.2.1.2 + (cstrSeriesRHS x u).2.1.2),
    (x.2.2.1 + (cstrSeriesRHS x u).2.2.1, x.2.2.2 + (cstrSeriesRHS x u).2.2.2)))

/-- Explicit algebraic form of `cstrSeriesEulerStep` after simplifying the residence terms with
$\mathrm{Da}_1 = 1$, $\mathrm{Da}_2 = 2$, and $\Delta t = 1$. -/
theorem cstrSeriesEulerStep_eq (x : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (u : ℝ) :
    cstrSeriesEulerStep x u =
      ((x.1.1 + u, 2 * x.1.2 ^ 2 - x.1.1),
       ((x.2.1.1 + x.1.1, 2 * x.2.1.2 ^ 2 - x.2.1.1 + x.1.2),
        (x.2.2.1 + x.2.1.1, 2 * x.2.2.2 ^ 2 - x.2.2.1 + x.2.1.2))) := by
  simp only [cstrSeriesEulerStep, cstrSeriesRHS, cstrSingleRHS]
  ext <;> ring

/-- Overlapping 4D subsystem `S₁` (Reactors 1 and 2) for the Euler-discretized CSTR cascade. -/
def cstrSub1EulerStep (z₁ : (ℝ × ℝ) × (ℝ × ℝ)) (u : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let r₁ := z₁.1
  let r₂ := z₁.2
  ((r₁.1 + (-r₁.1 + r₁.1 + u), r₁.2 + (-r₁.2 + 2 * r₁.2 ^ 2 - r₁.1)),
   (r₂.1 + (-r₂.1 + r₂.1 + r₁.1), r₂.2 + (-r₂.2 + 2 * r₂.2 ^ 2 - r₂.1 + r₁.2)))

/-- Overlapping 4D subsystem `S₂` (Reactors 2 and 3 driven by Reactor 1 as missing state). -/
def cstrSub2EulerStep (z₂ : (ℝ × ℝ) × (ℝ × ℝ)) (_u : ℝ) (r₁ : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let r₂ := z₂.1
  let r₃ := z₂.2
  ((r₂.1 + (-r₂.1 + r₂.1 + r₁.1), r₂.2 + (-r₂.2 + 2 * r₂.2 ^ 2 - r₂.1 + r₁.2)),
   (r₃.1 + (-r₃.1 + r₃.1 + r₂.1), r₃.2 + (-r₃.2 + 2 * r₃.2 ^ 2 - r₃.1 + r₂.2)))

/-- Consistency of the overlapping 4D decomposition for the 6D three-CSTR Euler system. -/
theorem cstr_consistentOverlappingDecomp :
    IsConsistentOverlappingDecomp cstrSeriesEulerStep cstrSub1EulerStep cstrSub2EulerStep := by
  rw [isConsistentOverlappingDecomp_iff]
  intro r₁ r₂ r₃ u
  refine ⟨?_, ?_⟩ <;> ext <;> simp [cstrSeriesEulerStep, cstrSeriesRHS, cstrSingleRHS,
    cstrSub1EulerStep, cstrSub2EulerStep]

/-- Unit hypercube constraint set `[0, 1]⁶` for the three-CSTR cascade. -/
def cstrConstraintSet : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

/-- Invariance of the zero steady state `((0, 0), (0, 0), (0, 0))` under `u = 0` and immediate
escape of `((0, 1), (0, 0), (0, 0))` (`x₂⁺ = 2 > 1`) for the Euler-discretized three-CSTR cascade
on `[0, 1]⁶` under `U = [0, 1]`. -/
theorem cstr_zero_mem_and_boundary_not_mem_largestCIS :
    (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) ∈
      largestControlInvariantSet cstrSeriesEulerStep cstrConstraintSet (Set.Icc (0 : ℝ) 1) ∧
    (((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) ∉
      largestControlInvariantSet cstrSeriesEulerStep cstrConstraintSet (Set.Icc (0 : ℝ) 1) := by
  refine ⟨?_, ?_⟩
  · have hinv : Dynamics.IsControlInvariantSet cstrSeriesEulerStep
        cstrConstraintSet (Set.Icc (0 : ℝ) 1)
        {(((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)))} := by
      refine ⟨by rintro _ rfl; simp [cstrConstraintSet], by
        rintro _ rfl
        refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
        simp [cstrSeriesEulerStep, cstrSeriesRHS, cstrSingleRHS]⟩
    exact subset_largestControlInvariantSet hinv rfl
  · intro hmem
    rw [mem_largestControlInvariantSet_iff_exists_trajectory] at hmem
    obtain ⟨u, _, htraj⟩ := hmem
    have h1 := htraj 1
    simp only [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero, cstrSeriesEulerStep,
      cstrSeriesRHS, cstrSingleRHS, cstrConstraintSet, Set.mem_prod, Set.mem_Icc] at h1
    linarith [h1.1.2.2]

end Section53ThreeCSTR

end Papers.arxiv_2205_05622
