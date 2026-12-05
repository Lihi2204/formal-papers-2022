module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei A. Avdonin, Aleksander S. Mikhaylov,
   Victor S. Mikhaylov, Abdon E. Choque-Rivero, "Discretization of the wave equation on a metric
   graph", arXiv:2210.09274, https://arxiv.org/abs/2210.09274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Wave Equation on a Finite Interval

This module formalizes the initial-boundary value problem and D'Alembert reflection series
for the discrete wave equation on a finite interval `{0, ..., N}` (a single-edge metric graph
discretized into `N + 1` vertices).

## Main declarations

- `IsIntervalWaveSolution`: predicate characterizing discrete wave solutions on `{0, ..., N}`
  with boundary controls `f` at `j = 0` and `g` at `j = N` and zero initial data at `t = 0, -1`.
- `intervalWaveSolution_unique`: uniqueness of discrete interval wave solutions on `j ≤ N`, `0 ≤ t`.
- `leftBoundaryWave`: D'Alembert reflection series for boundary control `f` at `j = 0` and
  homogeneous Dirichlet data at `j = N`.
- `rightBoundaryWave`: D'Alembert reflection series for boundary control `g` at `j = N` and
  homogeneous Dirichlet data at `j = 0`.
- `rightBoundaryWave_eq_leftBoundaryWave_sub`: spatial reflection identity relating
  `rightBoundaryWave N g j t` and `leftBoundaryWave N g (N - j) t`.
- `leftBoundaryWave_isIntervalWaveSolution`, `rightBoundaryWave_isIntervalWaveSolution`:
  verification that the reflection series solve the left- and right-controlled discrete wave
  initial-boundary value problems.
- `leftBoundaryWave_shortTime`, `rightBoundaryWave_shortTime`: finite-speed-of-propagation
  formulas on the short-time horizon `0 ≤ t < N`.
- `erratum_rightBoundaryWave_shortTime`: counterexample demonstrating that the short-time
  threshold for `rightBoundaryWave` is `t < N - j` rather than `t < j`.

## Source correspondence

Formalizes Section 5, Subsection 5.1 ("Finite interval") of Avdonin, Mikhaylov, Mikhaylov, and
Choque-Rivero, *Discretization of the wave equation on a metric graph* (`arXiv:2210.09274`):
- Left-controlled discrete wave system and reflection formula (`leftBoundaryWave`,
  `leftBoundaryWave_isIntervalWaveSolution`, `leftBoundaryWave_shortTime`).
- Right-controlled discrete wave system and reflection formula (`rightBoundaryWave`,
  `rightBoundaryWave_isIntervalWaveSolution`, `rightBoundaryWave_shortTime`).

## Formalization Notes

- In Subsection 5.1, the short-time formula (`T < N`) for the right-controlled solution
  `u^{g+}_{j,t}` writes the zero-value case as `0 < t < j` and the active case as `j ≤ t`
  instead of `0 ≤ t < N - j` and `N - j ≤ t`. Since the boundary control `g` enters at `x = N`,
  the wave reaches site `j` after `N - j` time steps; `erratum_rightBoundaryWave_shortTime`
  gives an explicit counterexample at `N = 3`, `j = 2`, `t = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2210_09274

/-- Predicate asserting that `u : ℕ → ℤ → ℝ` solves the discrete wave equation on the finite
interval `{0, ..., N}` with boundary controls `f` at `j = 0` and `g` at `j = N` and vanishing
initial data at `t = 0` and `t = -1`. -/
def IsIntervalWaveSolution (N : ℕ) (f g : ℤ → ℝ) (u : ℕ → ℤ → ℝ) : Prop :=
  (∀ j, 1 ≤ j → j ≤ N - 1 → ∀ t : ℤ, 0 ≤ t →
    u j (t + 1) + u j (t - 1) - u (j + 1) t - u (j - 1) t = 0) ∧
  (∀ t : ℤ, 0 ≤ t → u 0 t = f t ∧ u N t = g t) ∧
  (∀ j, 1 ≤ j → j ≤ N - 1 → u j 0 = 0 ∧ u j (-1) = 0)

/-- Unfolding lemma for `IsIntervalWaveSolution`. -/
theorem isIntervalWaveSolution_def (N : ℕ) (f g : ℤ → ℝ) (u : ℕ → ℤ → ℝ) :
    IsIntervalWaveSolution N f g u ↔
      (∀ j, 1 ≤ j → j ≤ N - 1 → ∀ t : ℤ, 0 ≤ t →
        u j (t + 1) + u j (t - 1) - u (j + 1) t - u (j - 1) t = 0) ∧
      (∀ t : ℤ, 0 ≤ t → u 0 t = f t ∧ u N t = g t) ∧
      (∀ j, 1 ≤ j → j ≤ N - 1 → u j 0 = 0 ∧ u j (-1) = 0) :=
  Iff.rfl

/-- Interior discrete wave equation extracted from `IsIntervalWaveSolution`. -/
theorem IsIntervalWaveSolution.wave_eq {N : ℕ} {f g : ℤ → ℝ} {u : ℕ → ℤ → ℝ}
    (hu : IsIntervalWaveSolution N f g u) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ N - 1)
    {t : ℤ} (ht : 0 ≤ t) :
    u j (t + 1) + u j (t - 1) - u (j + 1) t - u (j - 1) t = 0 :=
  hu.1 j hj1 hj2 t ht

/-- Left boundary condition `u 0 t = f t` extracted from `IsIntervalWaveSolution`. -/
theorem IsIntervalWaveSolution.boundary_left {N : ℕ} {f g : ℤ → ℝ} {u : ℕ → ℤ → ℝ}
    (hu : IsIntervalWaveSolution N f g u) {t : ℤ} (ht : 0 ≤ t) :
    u 0 t = f t :=
  (hu.2.1 t ht).1

/-- Right boundary condition `u N t = g t` extracted from `IsIntervalWaveSolution`. -/
theorem IsIntervalWaveSolution.boundary_right {N : ℕ} {f g : ℤ → ℝ} {u : ℕ → ℤ → ℝ}
    (hu : IsIntervalWaveSolution N f g u) {t : ℤ} (ht : 0 ≤ t) :
    u N t = g t :=
  (hu.2.1 t ht).2

/-- Initial condition `u j 0 = 0` extracted from `IsIntervalWaveSolution`. -/
theorem IsIntervalWaveSolution.initial_zero {N : ℕ} {f g : ℤ → ℝ} {u : ℕ → ℤ → ℝ}
    (hu : IsIntervalWaveSolution N f g u) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ N - 1) :
    u j 0 = 0 :=
  (hu.2.2 j hj1 hj2).1

/-- Initial condition `u j (-1) = 0` extracted from `IsIntervalWaveSolution`. -/
theorem IsIntervalWaveSolution.initial_neg_one {N : ℕ} {f g : ℤ → ℝ} {u : ℕ → ℤ → ℝ}
    (hu : IsIntervalWaveSolution N f g u) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ N - 1) :
    u j (-1) = 0 :=
  (hu.2.2 j hj1 hj2).2

/-- Linearity of `IsIntervalWaveSolution` under addition of controls and solutions. -/
theorem IsIntervalWaveSolution.add {N : ℕ} {f₁ g₁ f₂ g₂ : ℤ → ℝ} {u₁ u₂ : ℕ → ℤ → ℝ}
    (hu₁ : IsIntervalWaveSolution N f₁ g₁ u₁) (hu₂ : IsIntervalWaveSolution N f₂ g₂ u₂) :
    IsIntervalWaveSolution N (f₁ + f₂) (g₁ + g₂) (fun j t => u₁ j t + u₂ j t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj1 hj2 t ht
    have h1 := hu₁.wave_eq hj1 hj2 ht
    have h2 := hu₂.wave_eq hj1 hj2 ht
    linarith
  · intro t ht
    exact ⟨by simp [hu₁.boundary_left ht, hu₂.boundary_left ht],
      by simp [hu₁.boundary_right ht, hu₂.boundary_right ht]⟩
  · intro j hj1 hj2
    exact ⟨by simp [hu₁.initial_zero hj1 hj2, hu₂.initial_zero hj1 hj2],
      by simp [hu₁.initial_neg_one hj1 hj2, hu₂.initial_neg_one hj1 hj2]⟩

/-- Two solutions of the discrete wave initial-boundary value problem on `{0, ..., N}` with the
same boundary controls `f` and `g` coincide at all grid sites `j ≤ N` and times `0 ≤ t`. -/
theorem intervalWaveSolution_unique {N : ℕ} {f g : ℤ → ℝ} {u₁ u₂ : ℕ → ℤ → ℝ}
    (hu₁ : IsIntervalWaveSolution N f g u₁) (hu₂ : IsIntervalWaveSolution N f g u₂) :
    ∀ j ≤ N, ∀ t : ℤ, 0 ≤ t → u₁ j t = u₂ j t := by
  have hnat : ∀ k : ℕ, ∀ j ≤ N, u₁ j (k : ℤ) = u₂ j (k : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        rw [hu₁.boundary_left (Nat.cast_nonneg k), hu₂.boundary_left (Nat.cast_nonneg k)]
      · by_cases hjN : j = N
        · subst hjN
          rw [hu₁.boundary_right (Nat.cast_nonneg k), hu₂.boundary_right (Nat.cast_nonneg k)]
        · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
          have hj2 : j ≤ N - 1 := by omega
          rcases k with _ | _ | m
          · rw [Nat.cast_zero, hu₁.initial_zero hj1 hj2, hu₂.initial_zero hj1 hj2]
          · have h1 := hu₁.wave_eq hj1 hj2 (le_refl (0 : ℤ))
            have h2 := hu₂.wave_eq hj1 hj2 (le_refl (0 : ℤ))
            have hinit1 := hu₁.initial_neg_one hj1 hj2
            have hinit2 := hu₂.initial_neg_one hj1 hj2
            have hplus := ih 0 (by omega) (j + 1) (by omega)
            have hminus := ih 0 (by omega) (j - 1) (by omega)
            norm_num at h1 h2 hplus hminus ⊢
            linarith
          · have ht0 : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := Nat.cast_nonneg (m + 1)
            have h1 := hu₁.wave_eq hj1 hj2 ht0
            have h2 := hu₂.wave_eq hj1 hj2 ht0
            have hsucc : (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
            have hpred : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
            rw [hsucc, hpred] at h1 h2
            have hplus := ih (m + 1) (by omega) (j + 1) (by omega)
            have hminus := ih (m + 1) (by omega) (j - 1) (by omega)
            have hprev := ih m (by omega) j hj
            linarith
  intro j hj t ht
  lift t to ℕ using ht
  exact hnat t j hj

/-- Interior uniqueness on `-1 ≤ t`: two discrete interval wave solutions agree for all
`1 ≤ j ≤ N - 1` and `-1 ≤ t`. -/
theorem intervalWaveSolution_unique_interior {N : ℕ} {f g : ℤ → ℝ} {u₁ u₂ : ℕ → ℤ → ℝ}
    (hu₁ : IsIntervalWaveSolution N f g u₁) (hu₂ : IsIntervalWaveSolution N f g u₂)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ N - 1) {t : ℤ} (ht : -1 ≤ t) :
    u₁ j t = u₂ j t := by
  by_cases ht0 : 0 ≤ t
  · exact intervalWaveSolution_unique hu₁ hu₂ j (by omega) t ht0
  · have htm1 : t = -1 := by omega
    subst htm1
    rw [hu₁.initial_neg_one hj1 hj2, hu₂.initial_neg_one hj1 hj2]

/-- Left-controlled D'Alembert reflection series on the discrete interval `{0, ..., N}` with
boundary data `f` at `j = 0` and homogeneous Dirichlet condition at `j = N`. -/
def leftBoundaryWave (N : ℕ) (f : ℤ → ℝ) (j : ℕ) (t : ℤ) : ℝ :=
  ∑ n ∈ Finset.Icc (0 : ℤ) ((t - (j : ℤ)) / (2 * (N : ℤ))),
    f (t - (j : ℤ) - 2 * n * (N : ℤ)) -
  ∑ n ∈ Finset.Icc (1 : ℤ) ((t + (j : ℤ)) / (2 * (N : ℤ))),
    f (t + (j : ℤ) - 2 * n * (N : ℤ))

/-- Right-controlled D'Alembert reflection series on the discrete interval `{0, ..., N}` with
boundary data `g` at `j = N` and homogeneous Dirichlet condition at `j = 0`. -/
def rightBoundaryWave (N : ℕ) (g : ℤ → ℝ) (j : ℕ) (t : ℤ) : ℝ :=
  ∑ n ∈ Finset.Icc (0 : ℤ) ((t + (j : ℤ) - (N : ℤ)) / (2 * (N : ℤ))),
    g (t + (j : ℤ) - (2 * n + 1) * (N : ℤ)) -
  ∑ n ∈ Finset.Icc (0 : ℤ) ((t - (j : ℤ) - (N : ℤ)) / (2 * (N : ℤ))),
    g (t - (j : ℤ) - (2 * n + 1) * (N : ℤ))

@[simp]
theorem leftBoundaryWave_zero (N : ℕ) (j : ℕ) (t : ℤ) :
    leftBoundaryWave N 0 j t = 0 := by
  simp [leftBoundaryWave]

@[simp]
theorem rightBoundaryWave_zero (N : ℕ) (j : ℕ) (t : ℤ) :
    rightBoundaryWave N 0 j t = 0 := by
  simp [rightBoundaryWave]

theorem leftBoundaryWave_add (N : ℕ) (f₁ f₂ : ℤ → ℝ) (j : ℕ) (t : ℤ) :
    leftBoundaryWave N (f₁ + f₂) j t =
      leftBoundaryWave N f₁ j t + leftBoundaryWave N f₂ j t := by
  simp only [leftBoundaryWave, Pi.add_apply, Finset.sum_add_distrib]
  ring

theorem leftBoundaryWave_smul (N : ℕ) (c : ℝ) (f : ℤ → ℝ) (j : ℕ) (t : ℤ) :
    leftBoundaryWave N (c • f) j t = c * leftBoundaryWave N f j t := by
  simp only [leftBoundaryWave, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem rightBoundaryWave_add (N : ℕ) (g₁ g₂ : ℤ → ℝ) (j : ℕ) (t : ℤ) :
    rightBoundaryWave N (g₁ + g₂) j t =
      rightBoundaryWave N g₁ j t + rightBoundaryWave N g₂ j t := by
  simp only [rightBoundaryWave, Pi.add_apply, Finset.sum_add_distrib]
  ring

theorem rightBoundaryWave_smul (N : ℕ) (c : ℝ) (g : ℤ → ℝ) (j : ℕ) (t : ℤ) :
    rightBoundaryWave N (c • g) j t = c * rightBoundaryWave N g j t := by
  simp only [rightBoundaryWave, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private lemma shift_Icc_sum (K : ℤ) (F : ℤ → ℝ) :
    ∑ n ∈ Finset.Icc (1 : ℤ) (K + 1), F n =
      ∑ m ∈ Finset.Icc (0 : ℤ) K, F (m + 1) := by
  refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    omega
  · intro n₁ _ n₂ _ h
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨m + 1, ?_, by ring⟩
    rw [Finset.mem_Icc]
    omega
  · intro n _
    have h : n - 1 + 1 = n := by ring
    rw [h]

private lemma ediv_add_two_mul_self (X N : ℤ) (hN : 0 < N) :
    (X + 2 * N) / (2 * N) = X / (2 * N) + 1 := by
  have h2N : 2 * N ≠ 0 := by omega
  have h1 : X + 2 * N = X + (2 * N) * 1 := by ring
  rw [h1, Int.add_mul_ediv_left X 1 h2N]

private lemma sum_Icc_ediv_eq_sum_Icc_of_le {N : ℕ} (hN : 1 ≤ N) {f : ℤ → ℝ}
    (hf : ∀ s < 0, f s = 0) (a X K : ℤ) (hK : X / (2 * (N : ℤ)) ≤ K) :
    ∑ n ∈ Finset.Icc a (X / (2 * (N : ℤ))), f (X - 2 * n * (N : ℤ)) =
      ∑ n ∈ Finset.Icc a K, f (X - 2 * n * (N : ℤ)) := by
  have h2N : (0 : ℤ) < 2 * (N : ℤ) := by omega
  have hsub : Finset.Icc a (X / (2 * (N : ℤ))) ⊆ Finset.Icc a K :=
    Finset.Icc_subset_Icc_right hK
  refine Finset.sum_subset hsub ?_
  intro n hn hn'
  rw [Finset.mem_Icc] at hn hn'
  have hgt : X / (2 * (N : ℤ)) < n := by omega
  have hmul : X < n * (2 * (N : ℤ)) := by
    by_contra hle
    push Not at hle
    have : n ≤ X / (2 * (N : ℤ)) := (Int.le_ediv_iff_mul_le h2N).mpr hle
    omega
  exact hf _ (by nlinarith)

/-- Spatial reflection identity: for `1 ≤ N` and `j ≤ N`, the right-controlled wave at site `j`
coincides with the left-controlled wave at site `N - j`. -/
theorem rightBoundaryWave_eq_leftBoundaryWave_sub {N : ℕ} (hN : 1 ≤ N) (g : ℤ → ℝ)
    {j : ℕ} (hj : j ≤ N) (t : ℤ) :
    rightBoundaryWave N g j t = leftBoundaryWave N g (N - j) t := by
  have hNpos : (0 : ℤ) < (N : ℤ) := by omega
  have hsub : ((N - j : ℕ) : ℤ) = (N : ℤ) - (j : ℤ) := Nat.cast_sub hj
  simp only [rightBoundaryWave, leftBoundaryWave, hsub]
  congr 1
  · have harg : t - ((N : ℤ) - (j : ℤ)) = t + (j : ℤ) - (N : ℤ) := by ring
    rw [harg]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    ring
  · have harg : t + ((N : ℤ) - (j : ℤ)) = (t - (j : ℤ) - (N : ℤ)) + 2 * (N : ℤ) := by ring
    rw [harg, ediv_add_two_mul_self _ _ hNpos, shift_Icc_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    ring

/-- The left-controlled D'Alembert reflection series `leftBoundaryWave N f` solves the discrete
wave equation on `{0, ..., N}` with boundary control `f` at `j = 0`, homogeneous Dirichlet data
at `j = N`, and vanishing initial conditions at `t = 0, -1`. -/
theorem leftBoundaryWave_isIntervalWaveSolution {N : ℕ} (hN : 1 ≤ N) {f : ℤ → ℝ}
    (hf : ∀ s < 0, f s = 0) :
    IsIntervalWaveSolution N f 0 (leftBoundaryWave N f) := by
  have hNpos : (0 : ℤ) < (N : ℤ) := by omega
  have h2N : (0 : ℤ) < 2 * (N : ℤ) := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro j hj1 hj2 t _
    have hjm1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := Nat.cast_sub hj1
    have hjp1 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := Nat.cast_add_one j
    simp only [leftBoundaryWave, hjm1, hjp1]
    have ha1 : t + 1 - (j : ℤ) = t - ((j : ℤ) - 1) := by ring
    have ha2 : t - 1 - (j : ℤ) = t - ((j : ℤ) + 1) := by ring
    have hb1 : t + 1 + (j : ℤ) = t + ((j : ℤ) + 1) := by ring
    have hb2 : t - 1 + (j : ℤ) = t + ((j : ℤ) - 1) := by ring
    rw [ha1, ha2, hb1, hb2]
    ring
  · intro t ht
    refine ⟨?_, ?_⟩
    · simp only [leftBoundaryWave, Nat.cast_zero, sub_zero, add_zero]
      have hnonneg : (0 : ℤ) ≤ t / (2 * (N : ℤ)) := Int.ediv_nonneg ht (le_of_lt h2N)
      have hIcc : Finset.Icc (0 : ℤ) (t / (2 * (N : ℤ))) =
          insert 0 (Finset.Icc (1 : ℤ) (t / (2 * (N : ℤ)))) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simp only [mul_zero, zero_mul, sub_zero, add_sub_cancel_right]
    · simp only [leftBoundaryWave, Pi.zero_apply]
      have harg : t + (N : ℤ) = (t - (N : ℤ)) + 2 * (N : ℤ) := by ring
      rw [harg, ediv_add_two_mul_self _ _ hNpos, shift_Icc_sum]
      have hsum :
          ∑ m ∈ Finset.Icc (0 : ℤ) ((t - (N : ℤ)) / (2 * (N : ℤ))),
            f (t - (N : ℤ) - 2 * m * (N : ℤ)) =
          ∑ m ∈ Finset.Icc (0 : ℤ) ((t - (N : ℤ)) / (2 * (N : ℤ))),
            f (t - (N : ℤ) + 2 * (N : ℤ) - 2 * (m + 1) * (N : ℤ)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        ring
      rw [hsum, sub_self]
  · intro j hj1 hj2
    refine ⟨?_, ?_⟩
    · simp only [leftBoundaryWave, zero_sub, zero_add]
      have hle1 : (-(j : ℤ)) / (2 * (N : ℤ)) ≤ 0 := by
        have hlt : (-(j : ℤ)) / (2 * (N : ℤ)) < 1 :=
          (Int.ediv_lt_iff_lt_mul h2N).mpr (by omega)
        omega
      have hle2 : (j : ℤ) / (2 * (N : ℤ)) ≤ 0 := by
        have hlt : (j : ℤ) / (2 * (N : ℤ)) < 1 := (Int.ediv_lt_iff_lt_mul h2N).mpr (by omega)
        omega
      rw [sum_Icc_ediv_eq_sum_Icc_of_le hN hf 0 (-(j : ℤ)) 0 hle1,
        sum_Icc_ediv_eq_sum_Icc_of_le hN hf 1 (j : ℤ) 0 hle2]
      have hemp : Finset.Icc (1 : ℤ) 0 = ∅ := Finset.Icc_eq_empty (by omega)
      simp only [Finset.Icc_self, Finset.sum_singleton, hemp, Finset.sum_empty, sub_zero]
      exact hf (-(j : ℤ) - 2 * 0 * (N : ℤ)) (by omega)
    · simp only [leftBoundaryWave]
      have hle1 : (-1 - (j : ℤ)) / (2 * (N : ℤ)) ≤ 0 := by
        have hlt : (-1 - (j : ℤ)) / (2 * (N : ℤ)) < 1 :=
          (Int.ediv_lt_iff_lt_mul h2N).mpr (by omega)
        omega
      have hle2 : (-1 + (j : ℤ)) / (2 * (N : ℤ)) ≤ 0 := by
        have hlt : (-1 + (j : ℤ)) / (2 * (N : ℤ)) < 1 :=
          (Int.ediv_lt_iff_lt_mul h2N).mpr (by omega)
        omega
      rw [sum_Icc_ediv_eq_sum_Icc_of_le hN hf 0 (-1 - (j : ℤ)) 0 hle1,
        sum_Icc_ediv_eq_sum_Icc_of_le hN hf 1 (-1 + (j : ℤ)) 0 hle2]
      have hemp : Finset.Icc (1 : ℤ) 0 = ∅ := Finset.Icc_eq_empty (by omega)
      simp only [Finset.Icc_self, Finset.sum_singleton, hemp, Finset.sum_empty, sub_zero]
      exact hf (-1 - (j : ℤ) - 2 * 0 * (N : ℤ)) (by omega)

/-- The right-controlled D'Alembert reflection series `rightBoundaryWave N g` solves the discrete
wave equation on `{0, ..., N}` with homogeneous Dirichlet data at `j = 0`, boundary control `g`
at `j = N`, and vanishing initial conditions at `t = 0, -1`. -/
theorem rightBoundaryWave_isIntervalWaveSolution {N : ℕ} (hN : 1 ≤ N) {g : ℤ → ℝ}
    (hg : ∀ s < 0, g s = 0) :
    IsIntervalWaveSolution N 0 g (rightBoundaryWave N g) := by
  have hleft := leftBoundaryWave_isIntervalWaveSolution hN hg
  refine ⟨?_, ?_, ?_⟩
  · intro j hj1 hj2 t ht
    rw [rightBoundaryWave_eq_leftBoundaryWave_sub hN g (by omega) (t + 1),
      rightBoundaryWave_eq_leftBoundaryWave_sub hN g (by omega) (t - 1),
      rightBoundaryWave_eq_leftBoundaryWave_sub hN g (by omega) t,
      rightBoundaryWave_eq_leftBoundaryWave_sub hN g (by omega) t]
    have hsub1 : N - (j + 1) = (N - j) - 1 := by omega
    have hsub2 : N - (j - 1) = (N - j) + 1 := by omega
    rw [hsub1, hsub2]
    have hw := hleft.wave_eq (j := N - j) (by omega) (by omega) ht
    linarith
  · intro t ht
    rw [rightBoundaryWave_eq_leftBoundaryWave_sub hN g (Nat.zero_le N) t,
      rightBoundaryWave_eq_leftBoundaryWave_sub hN g (le_refl N) t,
      Nat.sub_zero, Nat.sub_self]
    exact ⟨hleft.boundary_right ht, hleft.boundary_left ht⟩
  · intro j hj1 hj2
    rw [rightBoundaryWave_eq_leftBoundaryWave_sub hN g (by omega) 0,
      rightBoundaryWave_eq_leftBoundaryWave_sub hN g (by omega) (-1)]
    exact ⟨hleft.initial_zero (by omega) (by omega), hleft.initial_neg_one (by omega) (by omega)⟩

/-- Superposition of `leftBoundaryWave N f` and `rightBoundaryWave N g` solves the general
two-sided discrete wave initial-boundary value problem on `{0, ..., N}`. -/
theorem leftBoundaryWave_add_rightBoundaryWave_isIntervalWaveSolution {N : ℕ} (hN : 1 ≤ N)
    {f g : ℤ → ℝ} (hf : ∀ s < 0, f s = 0) (hg : ∀ s < 0, g s = 0) :
    IsIntervalWaveSolution N f g
      (fun j t => leftBoundaryWave N f j t + rightBoundaryWave N g j t) := by
  have hadd := (leftBoundaryWave_isIntervalWaveSolution hN hf).add
    (rightBoundaryWave_isIntervalWaveSolution hN hg)
  simpa only [add_zero, zero_add] using hadd

/-- Representation of any discrete interval wave solution on `{0, ..., N}` as the sum of the
left- and right-controlled D'Alembert reflection series. -/
theorem eq_leftBoundaryWave_add_rightBoundaryWave {N : ℕ} (hN : 1 ≤ N)
    {f g : ℤ → ℝ} (hf : ∀ s < 0, f s = 0) (hg : ∀ s < 0, g s = 0) {u : ℕ → ℤ → ℝ}
    (hu : IsIntervalWaveSolution N f g u) {j : ℕ} (hj : j ≤ N) {t : ℤ} (ht : 0 ≤ t) :
    u j t = leftBoundaryWave N f j t + rightBoundaryWave N g j t :=
  intervalWaveSolution_unique hu
    (leftBoundaryWave_add_rightBoundaryWave_isIntervalWaveSolution hN hf hg) j hj t ht

/-- Short-time causal formula for the left-controlled discrete wave (`0 ≤ t < N`): before any
boundary reflection from `x = N` can return, `leftBoundaryWave N f j t` vanishes for `t < j`
and equals `f (t - j)` for `j ≤ t`. -/
theorem leftBoundaryWave_shortTime {N : ℕ} (hN : 1 ≤ N) {f : ℤ → ℝ} (hf : ∀ s < 0, f s = 0)
    {j : ℕ} (hj : j ≤ N) {t : ℤ} (ht0 : 0 ≤ t) (htN : t < (N : ℤ)) :
    leftBoundaryWave N f j t = if t < (j : ℤ) then 0 else f (t - (j : ℤ)) := by
  have h2N : (0 : ℤ) < 2 * (N : ℤ) := by omega
  have hup2 : (t + (j : ℤ)) / (2 * (N : ℤ)) = 0 := by
    have hnonneg : (0 : ℤ) ≤ (t + (j : ℤ)) / (2 * (N : ℤ)) :=
      Int.ediv_nonneg (by omega) (le_of_lt h2N)
    have hlt : (t + (j : ℤ)) / (2 * (N : ℤ)) < 1 :=
      (Int.ediv_lt_iff_lt_mul h2N).mpr (by omega)
    omega
  have hup1 : (t - (j : ℤ)) / (2 * (N : ℤ)) ≤ 0 := by
    have hlt : (t - (j : ℤ)) / (2 * (N : ℤ)) < 1 :=
      (Int.ediv_lt_iff_lt_mul h2N).mpr (by omega)
    omega
  simp only [leftBoundaryWave, hup2]
  rw [sum_Icc_ediv_eq_sum_Icc_of_le hN hf 0 (t - (j : ℤ)) 0 hup1]
  have hemp : Finset.Icc (1 : ℤ) 0 = ∅ := Finset.Icc_eq_empty (by omega)
  simp only [Finset.Icc_self, Finset.sum_singleton, hemp, Finset.sum_empty, sub_zero,
    mul_zero, zero_mul]
  split_ifs with htj
  · exact hf (t - (j : ℤ)) (by omega)
  · rfl

/-- Repaired short-time causal formula for the right-controlled discrete wave (`0 ≤ t < N`):
since the control enters at `x = N`, `rightBoundaryWave N g j t` vanishes for `t < N - j`
and equals `g (t - N + j)` for `N - j ≤ t`. -/
theorem rightBoundaryWave_shortTime {N : ℕ} (hN : 1 ≤ N) {g : ℤ → ℝ} (hg : ∀ s < 0, g s = 0)
    {j : ℕ} (hj : j ≤ N) {t : ℤ} (ht0 : 0 ≤ t) (htN : t < (N : ℤ)) :
    rightBoundaryWave N g j t = if t < (N : ℤ) - (j : ℤ) then 0 else g (t - (N : ℤ) + (j : ℤ)) := by
  rw [rightBoundaryWave_eq_leftBoundaryWave_sub hN g hj t,
    leftBoundaryWave_shortTime hN hg (Nat.sub_le N j) ht0 htN]
  have hsub : ((N - j : ℕ) : ℤ) = (N : ℤ) - (j : ℤ) := Nat.cast_sub hj
  have harg : t - ((N : ℤ) - (j : ℤ)) = t - (N : ℤ) + (j : ℤ) := by ring
  rw [hsub, harg]

/-- Counterexample to the unshifted short-time threshold `t < j` stated in Subsection 5.1 for
the right-controlled wave: for `N = 3`, unit impulse `g 0 = 1`, `j = 2`, and `t = 1 < 3`,
the exact solution satisfies `rightBoundaryWave 3 g 2 1 = 1`, whereas the unshifted formula
`if t < j then 0 else g (t - N + j)` evaluates to `0`. -/
theorem erratum_rightBoundaryWave_shortTime :
    let g : ℤ → ℝ := fun s => if s = 0 then 1 else 0
    (∀ s < 0, g s = 0) ∧
    IsIntervalWaveSolution 3 0 g (rightBoundaryWave 3 g) ∧
    rightBoundaryWave 3 g 2 1 = 1 ∧
    (if (1 : ℤ) < (2 : ℤ) then (0 : ℝ) else g (1 - (3 : ℤ) + 2)) = 0 ∧
    rightBoundaryWave 3 g 2 1 ≠ if (1 : ℤ) < (2 : ℤ) then (0 : ℝ) else g (1 - (3 : ℤ) + 2) := by
  intro g
  have hg : ∀ s < 0, g s = 0 := by
    intro s hs
    simp [g, show s ≠ 0 by omega]
  have hsol : IsIntervalWaveSolution 3 0 g (rightBoundaryWave 3 g) :=
    rightBoundaryWave_isIntervalWaveSolution (by omega) hg
  have hval : rightBoundaryWave 3 g 2 1 = 1 := by
    rw [rightBoundaryWave_shortTime (by omega) hg (by omega) (by omega) (by omega)]
    norm_num [g]
  refine ⟨hg, hsol, hval, ?_, ?_⟩
  · norm_num
  · rw [hval]
    norm_num

end Papers.arxiv_2210_09274
