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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2210_09274.IntervalWave

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Forward Solution and Boundary Shape Control on a Discrete 3-Star Graph

This module formalizes Subsections 5.2 ("Star-shaped graph") and 5.3 ("Shape control problem") of
Avdonin, Mikhaylov, Mikhaylov, and Choque-Rivero, *Discretization of the wave equation on a metric
graph* (`arXiv:2210.09274`), together with exact repairs and counterexamples for two boundary-range
and index-shift slips in those subsections.

## Main declarations

- `IsThreeStarWaveSolution`: predicate characterizing discrete wave solutions on a `3`-star graph
  with edge subdivision counts `N : Fin 3 → ℕ`, outer controls `f₁` at `v₁`, `f₂` at `v₂`,
  homogeneous Dirichlet data at `v₃`, continuity and Kirchhoff balance at the central vertex, and
  vanishing initial data at `t = 0, -1`.
- `threeStarWaveSolution_unique`: uniqueness of discrete `3`-star wave solutions on `j ≤ N i` and
  `0 ≤ t`.
- `threeStarCenterTrace`, `threeStarWave`, `threeStarWave_isSolution`: recursive construction of
  the central vertex trace `g_t` from the Kirchhoff condition and superposition representation of
  the forward solution via `leftBoundaryWave` and `rightBoundaryWave`.
- `threeStarCenterTrace_eq_two_thirds`: repaired short-time formula
  `g_t = (2 / 3) * (f₁ (t - N 0) + f₂ (t - N 1))` valid for
  `t < min (N 0) (N 1) + 2 * min (N 0) (min (N 1) (N 2))`.
- `erratum_threeStarCenterTrace_bound`: explicit counterexample at `N = ![1, 3, 4]` and `t = 3`
  showing that the paper's threshold `N₁ + N₂ + N₃ + min - max` exceeds the true validity range.
- `optimalControlTime`, `equalStarControl1`, `equalStarControl2`, `equalStarExplicitControl_solves`:
  optimal control horizon `T = min (max (N 0 + N 2) (N 1)) (max (N 0) (N 1 + N 2))` and repaired
  explicit boundary controls steering an equal-length `3`-star (`N i = N`) from rest to any
  compatible target profile `φ` in time `T = 2 * N`.
- `paperUnshiftedControl1`, `paperUnshiftedControl2`, `erratum_equalStarExplicitControl`:
  explicit counterexample at `N = 2` demonstrating the off-by-one shift in the paper's equal-length
  control formulas.
- `exists_threeStarShapeControl`: exact boundary shape controllability in optimal time
  `optimalControlTime N` for arbitrary positive edge subdivision counts `N : Fin 3 → ℕ`.

## Source correspondence

- `wileyNJD-AMA.tex` (`arXiv:2210.09274`):
  - Subsection 5.2 (–, ,
    ): `IsThreeStarWaveSolution`, `threeStarWaveSolution_unique`,
    `threeStarCenterTrace`, `threeStarWave`, `threeStarWave_isSolution`,
    `threeStarCenterTrace_eq_two_thirds`.
  - Subsection 5.3: `optimalControlTime`,
    `equalStarControl1`, `equalStarControl2`, `equalStarExplicitControl_solves`,
    `exists_threeStarShapeControl`.

## Formalization Notes

- In Subsection 5.2, the validity threshold for `g_t = (2 / 3) (f^1_{t - N_1} + f^2_{t - N_2})` is
  stated as `t < N_1 + N_2 + N_3 + min{N_1, N_2, N_3} - max{N_1, N_2, N_3}`. The first boundary
  reflection returning to the central vertex arrives at `t = min{N_1, N_2} + 2 min{N_1, N_2, N_3}`.
  For `N = (1, 3, 4)`, `f^1_0 = 1` (else `0`), `f^2 = 0`, and `t = 3`, we have
  `3 < 1 + 3 + 4 + 1 - 4 = 5`, yet `g_3 = 2 / 9 ≠ 0` (`erratum_threeStarCenterTrace_bound`).
- In Subsection 5.3, the explicit equal-length (`N_1 = N_2 = N_3 = N`) controls write
  `φ^3_{j + 1}` for `j = 0, ..., N - 1` and `φ^i_{2N - j - 1}` for `j = N, ..., 2N - 1`, omitting
  the index `j = 2N` and shifting indices by `1`. For `N = 2` and `φ^1_1 = 1` (all other entries
  `0`), the unshifted formulas produce `u^1_{1, 4} = 0 ≠ 1` and `u^1_{2, 4} = 2 / 3 ≠ 0`
  (`erratum_equalStarExplicitControl`).
-/

@[expose] public section

namespace Papers.arxiv_2210_09274

noncomputable section

section ForwardProblem

/-- Predicate asserting that `u : Fin 3 → ℕ → ℤ → ℝ` solves the discrete wave initial-boundary
value problem on a `3`-star graph with edge lengths `N : Fin 3 → ℕ`, boundary controls `f₁` and
`f₂` at outer vertices `0` and `1`, homogeneous Dirichlet data at outer vertex `2`, continuity and
Kirchhoff balance at the central vertex, and zero initial data at `t = 0, -1`. -/
def IsThreeStarWaveSolution (N : Fin 3 → ℕ) (f₁ f₂ : ℤ → ℝ) (u : Fin 3 → ℕ → ℤ → ℝ) : Prop :=
  (∀ i : Fin 3, ∀ j, 1 ≤ j → j ≤ N i - 1 → ∀ t : ℤ, 0 ≤ t →
    u i j (t + 1) + u i j (t - 1) - u i (j + 1) t - u i (j - 1) t = 0) ∧
  (∀ t : ℤ, 0 ≤ t → u 0 (N 0) t = u 1 (N 1) t ∧ u 0 (N 0) t = u 2 (N 2) t) ∧
  (∀ t : ℤ, 0 ≤ t →
    -(3 / 2 : ℝ) * u 0 (N 0) (t + 1) - (3 / 2 : ℝ) * u 0 (N 0) (t - 1) +
      u 0 (N 0 - 1) t + u 1 (N 1 - 1) t + u 2 (N 2 - 1) t = 0) ∧
  (∀ t : ℤ, 0 ≤ t → u 0 0 t = f₁ t ∧ u 1 0 t = f₂ t ∧ u 2 0 t = 0) ∧
  (∀ i : Fin 3, ∀ j, 1 ≤ j → j ≤ N i → u i j 0 = 0 ∧ u i j (-1) = 0)

/-- Unfolding lemma for `IsThreeStarWaveSolution`. -/
theorem isThreeStarWaveSolution_def (N : Fin 3 → ℕ) (f₁ f₂ : ℤ → ℝ) (u : Fin 3 → ℕ → ℤ → ℝ) :
    IsThreeStarWaveSolution N f₁ f₂ u ↔
      (∀ i : Fin 3, ∀ j, 1 ≤ j → j ≤ N i - 1 → ∀ t : ℤ, 0 ≤ t →
        u i j (t + 1) + u i j (t - 1) - u i (j + 1) t - u i (j - 1) t = 0) ∧
      (∀ t : ℤ, 0 ≤ t → u 0 (N 0) t = u 1 (N 1) t ∧ u 0 (N 0) t = u 2 (N 2) t) ∧
      (∀ t : ℤ, 0 ≤ t →
        -(3 / 2 : ℝ) * u 0 (N 0) (t + 1) - (3 / 2 : ℝ) * u 0 (N 0) (t - 1) +
          u 0 (N 0 - 1) t + u 1 (N 1 - 1) t + u 2 (N 2 - 1) t = 0) ∧
      (∀ t : ℤ, 0 ≤ t → u 0 0 t = f₁ t ∧ u 1 0 t = f₂ t ∧ u 2 0 t = 0) ∧
      (∀ i : Fin 3, ∀ j, 1 ≤ j → j ≤ N i → u i j 0 = 0 ∧ u i j (-1) = 0) :=
  Iff.rfl

/-- Interior discrete wave equation on edge `i` extracted from `IsThreeStarWaveSolution`. -/
theorem IsThreeStarWaveSolution.wave_eq {N : Fin 3 → ℕ} {f₁ f₂ : ℤ → ℝ} {u : Fin 3 → ℕ → ℤ → ℝ}
    (hu : IsThreeStarWaveSolution N f₁ f₂ u) {i : Fin 3} {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ N i - 1) {t : ℤ} (ht : 0 ≤ t) :
    u i j (t + 1) + u i j (t - 1) - u i (j + 1) t - u i (j - 1) t = 0 :=
  hu.1 i j hj1 hj2 t ht

/-- Continuity at the central vertex extracted from `IsThreeStarWaveSolution`. -/
theorem IsThreeStarWaveSolution.center_cont {N : Fin 3 → ℕ} {f₁ f₂ : ℤ → ℝ}
    {u : Fin 3 → ℕ → ℤ → ℝ} (hu : IsThreeStarWaveSolution N f₁ f₂ u) {t : ℤ} (ht : 0 ≤ t) :
    u 0 (N 0) t = u 1 (N 1) t ∧ u 0 (N 0) t = u 2 (N 2) t :=
  hu.2.1 t ht

/-- Kirchhoff nodal equation at the central vertex extracted from `IsThreeStarWaveSolution`. -/
theorem IsThreeStarWaveSolution.kirchhoff {N : Fin 3 → ℕ} {f₁ f₂ : ℤ → ℝ}
    {u : Fin 3 → ℕ → ℤ → ℝ} (hu : IsThreeStarWaveSolution N f₁ f₂ u) {t : ℤ} (ht : 0 ≤ t) :
    -(3 / 2 : ℝ) * u 0 (N 0) (t + 1) - (3 / 2 : ℝ) * u 0 (N 0) (t - 1) +
      u 0 (N 0 - 1) t + u 1 (N 1 - 1) t + u 2 (N 2 - 1) t = 0 :=
  hu.2.2.1 t ht

/-- Outer boundary conditions extracted from `IsThreeStarWaveSolution`. -/
theorem IsThreeStarWaveSolution.boundary_outer {N : Fin 3 → ℕ} {f₁ f₂ : ℤ → ℝ}
    {u : Fin 3 → ℕ → ℤ → ℝ} (hu : IsThreeStarWaveSolution N f₁ f₂ u) {t : ℤ} (ht : 0 ≤ t) :
    u 0 0 t = f₁ t ∧ u 1 0 t = f₂ t ∧ u 2 0 t = 0 :=
  hu.2.2.2.1 t ht

/-- Initial condition at `t = 0` extracted from `IsThreeStarWaveSolution`. -/
theorem IsThreeStarWaveSolution.initial_zero {N : Fin 3 → ℕ} {f₁ f₂ : ℤ → ℝ}
    {u : Fin 3 → ℕ → ℤ → ℝ} (hu : IsThreeStarWaveSolution N f₁ f₂ u) {i : Fin 3} {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ N i) : u i j 0 = 0 :=
  (hu.2.2.2.2 i j hj1 hj2).1

/-- Initial condition at `t = -1` extracted from `IsThreeStarWaveSolution`. -/
theorem IsThreeStarWaveSolution.initial_neg_one {N : Fin 3 → ℕ} {f₁ f₂ : ℤ → ℝ}
    {u : Fin 3 → ℕ → ℤ → ℝ} (hu : IsThreeStarWaveSolution N f₁ f₂ u) {i : Fin 3} {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ N i) : u i j (-1) = 0 :=
  (hu.2.2.2.2 i j hj1 hj2).2

/-- Uniqueness of solutions to the discrete `3`-star wave initial-boundary value problem for
`1 ≤ N i`, `j ≤ N i`, and `0 ≤ t`. -/
theorem threeStarWaveSolution_unique {N : Fin 3 → ℕ} (hN : ∀ i, 1 ≤ N i)
    {f₁ f₂ : ℤ → ℝ} {u₁ u₂ : Fin 3 → ℕ → ℤ → ℝ}
    (hu₁ : IsThreeStarWaveSolution N f₁ f₂ u₁)
    (hu₂ : IsThreeStarWaveSolution N f₁ f₂ u₂) :
    ∀ i : Fin 3, ∀ j ≤ N i, ∀ t : ℤ, 0 ≤ t → u₁ i j t = u₂ i j t := by
  have hnat : ∀ k : ℕ, ∀ i : Fin 3, ∀ j ≤ N i, u₁ i j (k : ℤ) = u₂ i j (k : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | m
      · intro i j hj
        by_cases hj0 : j = 0
        · subst hj0
          have hb1 := hu₁.boundary_outer (le_refl (0 : ℤ))
          have hb2 := hu₂.boundary_outer (le_refl (0 : ℤ))
          fin_cases i <;> simp_all
        · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
          rw [Nat.cast_zero, hu₁.initial_zero hj1 hj, hu₂.initial_zero hj1 hj]
      · have hcenter : u₁ 0 (N 0) ((m + 1 : ℕ) : ℤ) = u₂ 0 (N 0) ((m + 1 : ℕ) : ℤ) := by
          have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
          have hk1 := hu₁.kirchhoff hm0
          have hk2 := hu₂.kirchhoff hm0
          have hsucc : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hsucc] at hk1 hk2
          have he0 := ih m (by omega) 0 (N 0 - 1) (by omega)
          have he1 := ih m (by omega) 1 (N 1 - 1) (by omega)
          have he2 := ih m (by omega) 2 (N 2 - 1) (by omega)
          have hprev : u₁ 0 (N 0) ((m : ℤ) - 1) = u₂ 0 (N 0) ((m : ℤ) - 1) := by
            rcases m with _ | r
            · norm_num [hu₁.initial_neg_one (hN 0) (le_refl _),
                hu₂.initial_neg_one (hN 0) (le_refl _)]
            · have hpred : (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) := by push_cast; ring
              rw [hpred]
              exact ih r (by omega) 0 (N 0) (le_refl _)
          linarith
        intro i j hj
        by_cases hj0 : j = 0
        · subst hj0
          have hb1 := hu₁.boundary_outer (Nat.cast_nonneg (m + 1))
          have hb2 := hu₂.boundary_outer (Nat.cast_nonneg (m + 1))
          fin_cases i <;> simp_all
        · by_cases hjN : j = N i
          · subst hjN
            have hc1 := hu₁.center_cont (Nat.cast_nonneg (m + 1))
            have hc2 := hu₂.center_cont (Nat.cast_nonneg (m + 1))
            fin_cases i <;> simp_all
          · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
            have hj2 : j ≤ N i - 1 := by omega
            have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
            have hw1 := hu₁.wave_eq hj1 hj2 hm0
            have hw2 := hu₂.wave_eq hj1 hj2 hm0
            have hsucc : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [hsucc] at hw1 hw2
            have hplus := ih m (by omega) i (j + 1) (by omega)
            have hminus := ih m (by omega) i (j - 1) (by omega)
            have hprev : u₁ i j ((m : ℤ) - 1) = u₂ i j ((m : ℤ) - 1) := by
              rcases m with _ | r
              · norm_num [hu₁.initial_neg_one hj1 hj, hu₂.initial_neg_one hj1 hj]
              · have hpred : (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) := by push_cast; ring
                rw [hpred]
                exact ih r (by omega) i j hj
            linarith
  intro i j hj t ht
  lift t to ℕ using ht
  exact hnat t i j hj

/-- Outer boundary control assigned to edge `i : Fin 3`. -/
def threeStarEdgeCtrl (f₁ f₂ : ℤ → ℝ) (i : Fin 3) : ℤ → ℝ :=
  if i = 0 then f₁ else if i = 1 then f₂ else 0

@[simp] private lemma threeStarEdgeCtrl_zero (f₁ f₂ : ℤ → ℝ) :
    threeStarEdgeCtrl f₁ f₂ 0 = f₁ := rfl

@[simp] private lemma threeStarEdgeCtrl_one (f₁ f₂ : ℤ → ℝ) :
    threeStarEdgeCtrl f₁ f₂ 1 = f₂ := rfl

@[simp] private lemma threeStarEdgeCtrl_two (f₁ f₂ : ℤ → ℝ) :
    threeStarEdgeCtrl f₁ f₂ 2 = 0 := rfl

/-- Natural-number time recursion computing the central vertex trace `g (m : ℤ)` from the
Kirchhoff nodal condition on a `3`-star graph. -/
def threeStarCenterTraceNat (N : Fin 3 → ℕ) (f₁ f₂ : ℤ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    let g : ℤ → ℝ := fun r =>
      if 0 ≤ r ∧ r.toNat ≤ m then threeStarCenterTraceNat N f₁ f₂ r.toNat else 0;
    -g ((m : ℤ) - 1) + (2 / 3 : ℝ) *
      ∑ i : Fin 3,
        (leftBoundaryWave (N i) (threeStarEdgeCtrl f₁ f₂ i) (N i - 1) (m : ℤ) +
          rightBoundaryWave (N i) g (N i - 1) (m : ℤ))
termination_by m => m
decreasing_by omega

/-- Central vertex trace `g : ℤ → ℝ` of the discrete `3`-star wave solution with outer boundary
controls `f₁` and `f₂`, vanishing for `t ≤ 0` and determined recursively for `t = (m + 1 : ℕ)`
by the Kirchhoff condition at `s = (m : ℤ)`. -/
def threeStarCenterTrace (N : Fin 3 → ℕ) (f₁ f₂ : ℤ → ℝ) (t : ℤ) : ℝ :=
  if 0 ≤ t then threeStarCenterTraceNat N f₁ f₂ t.toNat else 0

theorem threeStarCenterTrace_nonpos (N : Fin 3 → ℕ) (f₁ f₂ : ℤ → ℝ) {t : ℤ} (ht : t ≤ 0) :
    threeStarCenterTrace N f₁ f₂ t = 0 := by
  by_cases ht0 : t = 0
  · subst ht0; simp [threeStarCenterTrace, threeStarCenterTraceNat]
  · simp [threeStarCenterTrace, show ¬ (0 : ℤ) ≤ t by omega]

private lemma leftBoundaryWave_eq (N : ℕ) (f : ℤ → ℝ) (j : ℕ) (t : ℤ) :
    leftBoundaryWave N f j t =
      ∑ n ∈ Finset.Icc (0 : ℤ) ((t - (j : ℤ)) / (2 * (N : ℤ))),
        f (t - (j : ℤ) - 2 * n * (N : ℤ)) -
      ∑ n ∈ Finset.Icc (1 : ℤ) ((t + (j : ℤ)) / (2 * (N : ℤ))),
        f (t + (j : ℤ) - 2 * n * (N : ℤ)) :=
  rfl

private lemma rightBoundaryWave_eq (N : ℕ) (g : ℤ → ℝ) (j : ℕ) (t : ℤ) :
    rightBoundaryWave N g j t =
      ∑ n ∈ Finset.Icc (0 : ℤ) ((t + (j : ℤ) - (N : ℤ)) / (2 * (N : ℤ))),
        g (t + (j : ℤ) - (2 * n + 1) * (N : ℤ)) -
      ∑ n ∈ Finset.Icc (0 : ℤ) ((t - (j : ℤ) - (N : ℤ)) / (2 * (N : ℤ))),
        g (t - (j : ℤ) - (2 * n + 1) * (N : ℤ)) :=
  rfl

theorem threeStarCenterTrace_succ (N : Fin 3 → ℕ) (f₁ f₂ : ℤ → ℝ) {s : ℤ} (hs : 0 ≤ s) :
    threeStarCenterTrace N f₁ f₂ (s + 1) =
      -threeStarCenterTrace N f₁ f₂ (s - 1) + (2 / 3 : ℝ) *
        ∑ i : Fin 3,
          (leftBoundaryWave (N i) (threeStarEdgeCtrl f₁ f₂ i) (N i - 1) s +
            rightBoundaryWave (N i) (threeStarCenterTrace N f₁ f₂) (N i - 1) s) := by
  lift s to ℕ using hs
  have hcast : ((s : ℤ) + 1) = ((s + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hcast]
  simp only [threeStarCenterTrace, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  rw [threeStarCenterTraceNat]
  dsimp only
  have hprev :
      (if 0 ≤ (s : ℤ) - 1 ∧ ((s : ℤ) - 1).toNat ≤ s then
        threeStarCenterTraceNat N f₁ f₂ ((s : ℤ) - 1).toNat else 0) =
      if 0 ≤ (s : ℤ) - 1 then threeStarCenterTraceNat N f₁ f₂ ((s : ℤ) - 1).toNat else 0 := by
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · rfl
  have hright : ∀ i : Fin 3,
      rightBoundaryWave (N i)
        (fun r => if 0 ≤ r ∧ r.toNat ≤ s then threeStarCenterTraceNat N f₁ f₂ r.toNat else 0)
        (N i - 1) (s : ℤ) =
      rightBoundaryWave (N i)
        (fun r => if 0 ≤ r then threeStarCenterTraceNat N f₁ f₂ r.toNat else 0)
        (N i - 1) (s : ℤ) := by
    intro i
    simp only [rightBoundaryWave_eq]
    congr 1 <;> refine Finset.sum_congr rfl fun n hn => ?_ <;>
      (rw [Finset.mem_Icc] at hn
       have hsub : ((N i - 1 : ℕ) : ℤ) ≤ (N i : ℤ) := by omega
       have hprod : (N i : ℤ) ≤ (2 * n + 1) * (N i : ℤ) := by nlinarith
       split_ifs with h1 h2 <;> first | rfl | omega)
  have hfn :
      (fun r : ℤ => if 0 ≤ r then threeStarCenterTraceNat N f₁ f₂ r.toNat else 0) =
        threeStarCenterTrace N f₁ f₂ := rfl
  simp only [hprev, hright, hfn]

/-- Forward solution on the discrete `3`-star graph expressed as the superposition of the
outer-controlled and center-controlled finite-interval reflection series on each edge. -/
def threeStarWave (N : Fin 3 → ℕ) (f₁ f₂ : ℤ → ℝ) (i : Fin 3) (j : ℕ) (t : ℤ) : ℝ :=
  leftBoundaryWave (N i) (threeStarEdgeCtrl f₁ f₂ i) j t +
    rightBoundaryWave (N i) (threeStarCenterTrace N f₁ f₂) j t

private lemma sum_Icc_zero_eq_add_succ {K : ℤ} (hK : 0 ≤ K) (F : ℤ → ℝ) :
    ∑ n ∈ Finset.Icc (0 : ℤ) K, F n = F 0 + ∑ n ∈ Finset.Icc (1 : ℤ) K, F n := by
  have hIcc : Finset.Icc (0 : ℤ) K = insert 0 (Finset.Icc (1 : ℤ) K) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert (by simp)]

private lemma ediv_add_two_mul_self' (X N : ℤ) (hN : 0 < N) :
    (X + 2 * N) / (2 * N) = X / (2 * N) + 1 := by
  have h2N : 2 * N ≠ 0 := by omega
  have h1 : X + 2 * N = X + (2 * N) * 1 := by ring
  rw [h1, Int.add_mul_ediv_left X 1 h2N]

private lemma shift_Icc_sum' (K : ℤ) (F : ℤ → ℝ) :
    ∑ n ∈ Finset.Icc (1 : ℤ) (K + 1), F n = ∑ m ∈ Finset.Icc (0 : ℤ) K, F (m + 1) := by
  refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
  · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
  · intro n₁ _ n₂ _ h; omega
  · intro m hm; rw [Finset.mem_Icc] at hm; refine ⟨m + 1, ?_, by ring⟩; rw [Finset.mem_Icc]; omega
  · intro n _; congr 1; ring

private lemma leftBoundaryWave_right_end_eq_zero {N : ℕ} (hN : 1 ≤ N) (f : ℤ → ℝ) (t : ℤ) :
    leftBoundaryWave N f N t = 0 := by
  have hNpos : (0 : ℤ) < (N : ℤ) := by omega
  simp only [leftBoundaryWave_eq]
  have harg : t + (N : ℤ) = (t - (N : ℤ)) + 2 * (N : ℤ) := by ring
  rw [harg, ediv_add_two_mul_self' _ _ hNpos, shift_Icc_sum']
  have hsum :
      ∑ m ∈ Finset.Icc (0 : ℤ) ((t - (N : ℤ)) / (2 * (N : ℤ))),
        f (t - (N : ℤ) - 2 * m * (N : ℤ)) =
      ∑ m ∈ Finset.Icc (0 : ℤ) ((t - (N : ℤ)) / (2 * (N : ℤ))),
        f (t - (N : ℤ) + 2 * (N : ℤ) - 2 * (m + 1) * (N : ℤ)) :=
    Finset.sum_congr rfl fun m _ => by congr 1; ring
  rw [hsum, sub_self]

private lemma leftBoundaryWave_left_end_eq {N : ℕ} (hN : 1 ≤ N) {f : ℤ → ℝ}
    (hf : ∀ s < 0, f s = 0) (t : ℤ) : leftBoundaryWave N f 0 t = f t := by
  have h2N : (0 : ℤ) < 2 * (N : ℤ) := by omega
  simp only [leftBoundaryWave_eq, Nat.cast_zero, sub_zero, add_zero]
  by_cases ht : 0 ≤ t
  · rw [sum_Icc_zero_eq_add_succ (Int.ediv_nonneg ht (le_of_lt h2N))]
    simp only [mul_zero, zero_mul, sub_zero, add_sub_cancel_right]
  · have hlt : t / (2 * (N : ℤ)) < 0 := Int.ediv_neg_of_neg_of_pos (by omega) h2N
    rw [Finset.Icc_eq_empty (show ¬ (0 : ℤ) ≤ t / (2 * (N : ℤ)) by omega),
      Finset.Icc_eq_empty (show ¬ (1 : ℤ) ≤ t / (2 * (N : ℤ)) by omega),
      Finset.sum_empty, hf t (by omega)]
    ring

private lemma rightBoundaryWave_right_end_eq {N : ℕ} (hN : 1 ≤ N) {g : ℤ → ℝ}
    (hg : ∀ s < 0, g s = 0) (t : ℤ) : rightBoundaryWave N g N t = g t := by
  rw [rightBoundaryWave_eq_leftBoundaryWave_sub hN g (le_refl N) t, Nat.sub_self,
    leftBoundaryWave_left_end_eq hN hg t]

private lemma rightBoundaryWave_left_end_eq_zero {N : ℕ} (hN : 1 ≤ N) (g : ℤ → ℝ) (t : ℤ) :
    rightBoundaryWave N g 0 t = 0 := by
  rw [rightBoundaryWave_eq_leftBoundaryWave_sub hN g (Nat.zero_le N) t, Nat.sub_zero,
    leftBoundaryWave_right_end_eq_zero hN]

private lemma rightBoundaryWave_congr_le {N : ℕ} {g₁ g₂ : ℤ → ℝ} {j : ℕ}
    (t : ℤ) (h : ∀ r ≤ t + (j : ℤ) - (N : ℤ), g₁ r = g₂ r) :
    rightBoundaryWave N g₁ j t = rightBoundaryWave N g₂ j t := by
  simp only [rightBoundaryWave_eq]
  congr 1 <;> refine Finset.sum_congr rfl fun n hn => ?_ <;>
    (rw [Finset.mem_Icc] at hn; exact h _ (by nlinarith))

private lemma leftBoundaryWave_congr_near_right {N : ℕ} (hN : 1 ≤ N) {f₁ f₂ : ℤ → ℝ} (t : ℤ)
    (h : ∀ r ≤ t + 1 - (N : ℤ), f₁ r = f₂ r) :
    leftBoundaryWave N f₁ (N - 1) t = leftBoundaryWave N f₂ (N - 1) t := by
  have hsub : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Nat.cast_sub hN
  simp only [leftBoundaryWave_eq, hsub]
  congr 1 <;> refine Finset.sum_congr rfl fun n hn => ?_ <;>
    (rw [Finset.mem_Icc] at hn; exact h _ (by nlinarith))

/-- Verification that `threeStarWave N f₁ f₂` solves the discrete `3`-star wave problem whenever
all edge subdivision counts are positive and `f₁`, `f₂` vanish for `s < 0`. -/
theorem threeStarWave_isSolution {N : Fin 3 → ℕ} (hN : ∀ i, 1 ≤ N i)
    {f₁ f₂ : ℤ → ℝ} (hf₁ : ∀ s < 0, f₁ s = 0) (hf₂ : ∀ s < 0, f₂ s = 0) :
    IsThreeStarWaveSolution N f₁ f₂ (threeStarWave N f₁ f₂) := by
  have hg : ∀ s < 0, threeStarCenterTrace N f₁ f₂ s = 0 :=
    fun s hs => threeStarCenterTrace_nonpos N f₁ f₂ (le_of_lt hs)
  have hctrl : ∀ i : Fin 3, ∀ s < 0, threeStarEdgeCtrl f₁ f₂ i s = 0 := by
    intro i s hs; fin_cases i <;> simp [threeStarEdgeCtrl, hf₁ s hs, hf₂ s hs]
  have hsol : ∀ i : Fin 3, IsIntervalWaveSolution (N i) (threeStarEdgeCtrl f₁ f₂ i)
      (threeStarCenterTrace N f₁ f₂) (threeStarWave N f₁ f₂ i) :=
    fun i => leftBoundaryWave_add_rightBoundaryWave_isIntervalWaveSolution (hN i) (hctrl i) hg
  have hcenter : ∀ i : Fin 3, ∀ r : ℤ,
      threeStarWave N f₁ f₂ i (N i) r = threeStarCenterTrace N f₁ f₂ r := fun i r => by
    simp [threeStarWave, leftBoundaryWave_right_end_eq_zero (hN i),
      rightBoundaryWave_right_end_eq (hN i) hg]
  refine ⟨fun i j hj1 hj2 t ht => (hsol i).wave_eq hj1 hj2 ht,
    fun t _ => ⟨by rw [hcenter 0 t, hcenter 1 t], by rw [hcenter 0 t, hcenter 2 t]⟩,
    fun t ht => ?_, fun t _ => ?_, fun i j hj1 hj2 => ?_⟩
  · rw [hcenter 0 (t + 1), hcenter 0 (t - 1), threeStarCenterTrace_succ N f₁ f₂ ht]
    simp only [threeStarWave, Fin.sum_univ_three]
    ring
  · exact ⟨by simp [threeStarWave, threeStarEdgeCtrl, leftBoundaryWave_left_end_eq (hN 0) hf₁ t,
        rightBoundaryWave_left_end_eq_zero (hN 0)],
      by simp [threeStarWave, threeStarEdgeCtrl, leftBoundaryWave_left_end_eq (hN 1) hf₂ t,
        rightBoundaryWave_left_end_eq_zero (hN 1)],
      by simp [threeStarWave, threeStarEdgeCtrl, rightBoundaryWave_left_end_eq_zero (hN 2)]⟩
  · by_cases hjN : j = N i
    · subst hjN
      rw [hcenter i 0, hcenter i (-1), threeStarCenterTrace_nonpos N f₁ f₂ (le_refl 0),
        threeStarCenterTrace_nonpos N f₁ f₂ (by omega)]
      exact ⟨rfl, rfl⟩
    · exact ⟨(hsol i).initial_zero hj1 (by omega), (hsol i).initial_neg_one hj1 (by omega)⟩

private lemma leftBoundaryWave_near_right_short {M : ℕ} (hM : 1 ≤ M) {c : ℤ → ℝ}
    (hc : ∀ s < 0, c s = 0) {m : ℤ} (hm3 : m + 1 < 3 * (M : ℤ)) :
    leftBoundaryWave M c (M - 1) m = c (m + 1 - (M : ℤ)) - c (m - 1 - (M : ℤ)) := by
  have h2M : (0 : ℤ) < 2 * (M : ℤ) := by omega
  have hsub : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := Nat.cast_sub hM
  simp only [leftBoundaryWave_eq, hsub]
  congr 1
  · by_cases hge : (M : ℤ) - 1 ≤ m
    · rw [sum_Icc_zero_eq_add_succ (Int.ediv_nonneg (by omega) (le_of_lt h2M))]
      have hsum : ∑ n ∈ Finset.Icc (1 : ℤ) ((m - ((M : ℤ) - 1)) / (2 * (M : ℤ))),
          c (m - ((M : ℤ) - 1) - 2 * n * (M : ℤ)) = 0 :=
        Finset.sum_eq_zero fun n hn => by rw [Finset.mem_Icc] at hn; exact hc _ (by nlinarith)
      rw [hsum, add_zero]
      congr 1; ring
    · have hlt0 : (m - ((M : ℤ) - 1)) / (2 * (M : ℤ)) < 0 :=
        Int.ediv_neg_of_neg_of_pos (by omega) h2M
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, hc _ (by omega)]
  · rw [Finset.sum_eq_single
      (f := fun n : ℤ => c (m + ((M : ℤ) - 1) - 2 * n * (M : ℤ))) (1 : ℤ)
      (fun n hn hn1 => ?_) (fun hnot => ?_)]
    · congr 1; ring
    · rw [Finset.mem_Icc] at hn
      have hn2 : 2 ≤ n := by omega
      exact hc _ (by nlinarith)
    · rw [Finset.mem_Icc] at hnot
      by_cases hle : (1 : ℤ) ≤ (m + ((M : ℤ) - 1)) / (2 * (M : ℤ))
      · exact False.elim (hnot ⟨le_refl 1, hle⟩)
      · have hlt1 : m + ((M : ℤ) - 1) < 1 * (2 * (M : ℤ)) :=
          (Int.ediv_lt_iff_lt_mul h2M).mp (by omega)
        exact hc (m + ((M : ℤ) - 1) - 2 * 1 * (M : ℤ)) (by omega)

/-- Repaired short-time formula for the central vertex trace `threeStarCenterTrace`: for all
`t < min (N 0) (N 1) + 2 * min (N 0) (min (N 1) (N 2))`, before any boundary reflection from an
outer vertex can return to the center, `g_t = (2 / 3) * (f₁ (t - N 0) + f₂ (t - N 1))`. -/
theorem threeStarCenterTrace_eq_two_thirds {N : Fin 3 → ℕ} (hN : ∀ i, 1 ≤ N i)
    {f₁ f₂ : ℤ → ℝ} (hf₁ : ∀ s < 0, f₁ s = 0) (hf₂ : ∀ s < 0, f₂ s = 0)
    {t : ℤ}
    (ht : t < (min (N 0) (N 1) : ℤ) + 2 * (min (N 0) (min (N 1) (N 2)) : ℤ)) :
    threeStarCenterTrace N f₁ f₂ t = (2 / 3 : ℝ) * (f₁ (t - (N 0 : ℤ)) + f₂ (t - (N 1 : ℤ))) := by
  have hnat : ∀ k : ℕ,
      (k : ℤ) < (min (N 0) (N 1) : ℤ) + 2 * (min (N 0) (min (N 1) (N 2)) : ℤ) →
      threeStarCenterTrace N f₁ f₂ (k : ℤ) =
        (2 / 3 : ℝ) * (f₁ ((k : ℤ) - (N 0 : ℤ)) + f₂ ((k : ℤ) - (N 1 : ℤ))) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases k with _ | m
      · rw [Nat.cast_zero, threeStarCenterTrace_nonpos N f₁ f₂ (le_refl 0),
          hf₁ _ (by have := hN 0; omega), hf₂ _ (by have := hN 1; omega)]
        ring
      · have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
        have hsucc : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
        rw [hsucc, threeStarCenterTrace_succ N f₁ f₂ hm0]
        have hk0 : ((m + 1 : ℕ) : ℤ) < 3 * (N 0 : ℤ) := by omega
        have hk1 : ((m + 1 : ℕ) : ℤ) < 3 * (N 1 : ℤ) := by omega
        have hk2 : ((m + 1 : ℕ) : ℤ) < (N 0 : ℤ) + 2 * (N 2 : ℤ) := by omega
        have hprev_eq : threeStarCenterTrace N f₁ f₂ ((m : ℤ) - 1) =
            (2 / 3 : ℝ) * (f₁ ((m : ℤ) - 1 - (N 0 : ℤ)) + f₂ ((m : ℤ) - 1 - (N 1 : ℤ))) := by
          rcases m with _ | r
          · have h0m : ((0 : ℕ) : ℤ) - 1 = -1 := by ring
            rw [h0m, threeStarCenterTrace_nonpos N f₁ f₂ (by omega),
              hf₁ _ (by have := hN 0; omega), hf₂ _ (by have := hN 1; omega)]
            ring
          · have hpred : (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) := by push_cast; ring
            rw [hpred]
            exact ih r (by omega) (by omega)
        have hzero_of_lt : ∀ r : ℤ, r ≤ (m : ℤ) - 1 → r < (min (N 0) (N 1) : ℤ) →
            threeStarCenterTrace N f₁ f₂ r = 0 := by
          intro r hrm hrmin
          by_cases hr0 : 0 ≤ r
          · lift r to ℕ using hr0
            rw [ih r (by omega) (by omega), hf₁ _ (by omega), hf₂ _ (by omega)]
            ring
          · exact threeStarCenterTrace_nonpos N f₁ f₂ (by omega)
        have hright_eq : ∀ i : Fin 3,
            rightBoundaryWave (N i) (threeStarCenterTrace N f₁ f₂) (N i - 1) (m : ℤ) =
              threeStarCenterTrace N f₁ f₂ ((m : ℤ) - 1) := by
          intro i
          have hsub : ((N i - 1 : ℕ) : ℤ) = (N i : ℤ) - 1 := Nat.cast_sub (hN i)
          have h2M : (0 : ℤ) < 2 * (N i : ℤ) := by have := hN i; omega
          have hm_bound : (m : ℤ) + 1 < (min (N 0) (N 1) : ℤ) + 2 * (N i : ℤ) := by
            fin_cases i
            · change (m : ℤ) + 1 < (min (N 0) (N 1) : ℤ) + 2 * (N 0 : ℤ); omega
            · change (m : ℤ) + 1 < (min (N 0) (N 1) : ℤ) + 2 * (N 1 : ℤ); omega
            · change (m : ℤ) + 1 < (min (N 0) (N 1) : ℤ) + 2 * (N 2 : ℤ); omega
          simp only [rightBoundaryWave_eq, hsub]
          have hsum1 :
              ∑ n ∈ Finset.Icc (0 : ℤ) (((m : ℤ) + ((N i : ℤ) - 1) - (N i : ℤ)) / (2 * (N i : ℤ))),
                threeStarCenterTrace N f₁ f₂ ((m : ℤ) + ((N i : ℤ) - 1) - (2 * n + 1) * (N i : ℤ)) =
              threeStarCenterTrace N f₁ f₂ ((m : ℤ) - 1) := by
            by_cases hm1 : 0 ≤ (m : ℤ) - 1
            · rw [sum_Icc_zero_eq_add_succ (Int.ediv_nonneg (by omega) (le_of_lt h2M))]
              have hrest :
                  ∑ n ∈ Finset.Icc (1 : ℤ)
                      (((m : ℤ) + ((N i : ℤ) - 1) - (N i : ℤ)) / (2 * (N i : ℤ))),
                    threeStarCenterTrace N f₁ f₂
                      ((m : ℤ) + ((N i : ℤ) - 1) - (2 * n + 1) * (N i : ℤ)) = 0 :=
                Finset.sum_eq_zero fun n hn => by
                  rw [Finset.mem_Icc] at hn
                  have hNi : (1 : ℤ) ≤ (N i : ℤ) := by exact_mod_cast hN i
                  exact hzero_of_lt _ (by nlinarith) (by nlinarith)
              rw [hrest, add_zero]
              congr 1; ring
            · have hneg : ((m : ℤ) + ((N i : ℤ) - 1) - (N i : ℤ)) / (2 * (N i : ℤ)) < 0 :=
                Int.ediv_neg_of_neg_of_pos (by omega) h2M
              rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty,
                threeStarCenterTrace_nonpos N f₁ f₂ (by omega)]
          have hsum2 :
              ∑ n ∈ Finset.Icc (0 : ℤ) (((m : ℤ) - ((N i : ℤ) - 1) - (N i : ℤ)) / (2 * (N i : ℤ))),
                threeStarCenterTrace N f₁ f₂
                  ((m : ℤ) - ((N i : ℤ) - 1) - (2 * n + 1) * (N i : ℤ)) = 0 :=
            Finset.sum_eq_zero fun n hn => by
              rw [Finset.mem_Icc] at hn
              have hNi : (1 : ℤ) ≤ (N i : ℤ) := by exact_mod_cast hN i
              exact hzero_of_lt _ (by nlinarith) (by nlinarith)
          rw [hsum1, hsum2, sub_zero]
        have hl0 : leftBoundaryWave (N 0) (threeStarEdgeCtrl f₁ f₂ 0) (N 0 - 1) (m : ℤ) =
            f₁ ((m : ℤ) + 1 - (N 0 : ℤ)) - f₁ ((m : ℤ) - 1 - (N 0 : ℤ)) := by
          simpa [threeStarEdgeCtrl] using leftBoundaryWave_near_right_short (hN 0) hf₁ hk0
        have hl1 : leftBoundaryWave (N 1) (threeStarEdgeCtrl f₁ f₂ 1) (N 1 - 1) (m : ℤ) =
            f₂ ((m : ℤ) + 1 - (N 1 : ℤ)) - f₂ ((m : ℤ) - 1 - (N 1 : ℤ)) := by
          simpa [threeStarEdgeCtrl] using leftBoundaryWave_near_right_short (hN 1) hf₂ hk1
        have hl2 : leftBoundaryWave (N 2) (threeStarEdgeCtrl f₁ f₂ 2) (N 2 - 1) (m : ℤ) = 0 := by
          simp [threeStarEdgeCtrl]
        simp only [Fin.sum_univ_three, hl0, hl1, hl2, hright_eq]
        rw [hprev_eq]
        ring
  by_cases ht0 : 0 ≤ t
  · lift t to ℕ using ht0; exact hnat t ht
  · rw [threeStarCenterTrace_nonpos N f₁ f₂ (by omega),
      hf₁ _ (by have := hN 0; omega), hf₂ _ (by have := hN 1; omega)]
    ring

/-- Counterexample showing that the validity bound
`t < N₁ + N₂ + N₃ + min{N₁, N₂, N₃} - max{N₁, N₂, N₃}` stated in Subsection 5.2 is too large:
for `N = ![1, 3, 4]`, unit impulse `f₁ 0 = 1`, `f₂ = 0`, and `t = 3`, we have
`3 < 1 + 3 + 4 + 1 - 4 = 5`, yet `threeStarCenterTrace N f₁ f₂ 3 = 2 / 9 ≠ 0`. -/
theorem erratum_threeStarCenterTrace_bound :
    let N : Fin 3 → ℕ := ![1, 3, 4]
    let f₁ : ℤ → ℝ := fun s => if s = 0 then 1 else 0
    let f₂ : ℤ → ℝ := 0
    (3 : ℤ) < (N 0 : ℤ) + (N 1 : ℤ) + (N 2 : ℤ) +
      (min (N 0) (min (N 1) (N 2)) : ℤ) - (max (N 0) (max (N 1) (N 2)) : ℤ) ∧
    threeStarCenterTrace N f₁ f₂ 3 = 2 / 9 ∧
    (2 / 3 : ℝ) * (f₁ (3 - (N 0 : ℤ)) + f₂ (3 - (N 1 : ℤ))) = 0 ∧
    threeStarCenterTrace N f₁ f₂ 3 ≠
      (2 / 3 : ℝ) * (f₁ (3 - (N 0 : ℤ)) + f₂ (3 - (N 1 : ℤ))) := by
  intro N f₁ f₂
  have hN : ∀ i, 1 ≤ N i := by intro i; fin_cases i <;> decide
  have hf₁ : ∀ s < 0, f₁ s = 0 := by intro s hs; simp [f₁, show s ≠ 0 by omega]
  have hf₂ : ∀ s < 0, f₂ s = 0 := fun _ _ => rfl
  have hg1 : threeStarCenterTrace N f₁ f₂ 1 = 2 / 3 := by
    rw [threeStarCenterTrace_eq_two_thirds hN hf₁ hf₂ (by simp [N])]; norm_num [N, f₁, f₂]
  have hg2 : threeStarCenterTrace N f₁ f₂ 2 = 0 := by
    rw [threeStarCenterTrace_eq_two_thirds hN hf₁ hf₂ (by simp [N])]; norm_num [N, f₁, f₂]
  have hg3 : threeStarCenterTrace N f₁ f₂ 3 = 2 / 9 := by
    have h3 : (3 : ℤ) = (2 : ℤ) + 1 := by norm_num
    have hcard0 : ({x ∈ Finset.Icc (0 : ℤ) 1 | 2 - 2 * x = 0} : Finset ℤ).card = 1 := by decide
    have hg1' :
        threeStarCenterTrace ![1, 3, 4] (fun s => if s = 0 then 1 else 0) 0 1 = 2 / 3 := hg1
    rw [h3, threeStarCenterTrace_succ N f₁ f₂ (by norm_num)]
    simp only [Fin.sum_univ_three, N, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Nat.reduceSub, threeStarEdgeCtrl,
      leftBoundaryWave_eq, rightBoundaryWave_eq]
    norm_num [hcard0, Finset.filter_singleton, hg1', f₁, f₂]
  refine ⟨by norm_num [N], hg3, by norm_num [N, f₁, f₂], ?_⟩
  rw [hg3]; norm_num [N, f₁, f₂]

end ForwardProblem

section EqualLengthControl

/-- Optimal shape-control time `T = min (max (N 0 + N 2) (N 1)) (max (N 0) (N 1 + N 2))` for a
`3`-star graph controlled from outer vertices `0` and `1`. -/
def optimalControlTime (N : Fin 3 → ℕ) : ℕ :=
  min (max (N 0 + N 2) (N 1)) (max (N 0) (N 1 + N 2))

/-- Repaired explicit boundary control `f₁` steering an equal-length `3`-star (`N i = N`) from
rest to the target state `φ` at time `T = 2 * N`. -/
def equalStarControl1 (N : ℕ) (φ : Fin 3 → ℕ → ℝ) (s : ℤ) : ℝ :=
  if 0 ≤ s ∧ s < (N : ℤ) then
    (3 / 2 : ℝ) * φ 2 s.toNat
  else if (N : ℤ) ≤ s ∧ s ≤ 2 * (N : ℤ) then
    φ 0 (2 * N - s.toNat) + (1 / 2 : ℝ) * φ 2 (2 * N - s.toNat)
  else 0

/-- Repaired explicit boundary control `f₂` steering an equal-length `3`-star (`N i = N`) from
rest to the target state `φ` at time `T = 2 * N`. -/
def equalStarControl2 (N : ℕ) (φ : Fin 3 → ℕ → ℝ) (s : ℤ) : ℝ :=
  if (N : ℤ) ≤ s ∧ s ≤ 2 * (N : ℤ) then
    φ 1 (2 * N - s.toNat) - φ 2 (2 * N - s.toNat)
  else 0

private lemma leftBoundaryWave_at_double {N : ℕ} (hN : 1 ≤ N) (f : ℤ → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ N) :
    leftBoundaryWave N f k (2 * (N : ℤ)) = f (2 * (N : ℤ) - (k : ℤ)) - f (k : ℤ) := by
  have h2N : (0 : ℤ) < 2 * (N : ℤ) := by omega
  simp only [leftBoundaryWave_eq]
  have hup1 : (2 * (N : ℤ) - (k : ℤ)) / (2 * (N : ℤ)) = 0 := by
    have := Int.ediv_nonneg (by omega : 0 ≤ 2 * (N : ℤ) - (k : ℤ)) (le_of_lt h2N)
    have := (Int.ediv_lt_iff_lt_mul h2N).mpr
      (by omega : 2 * (N : ℤ) - (k : ℤ) < 1 * (2 * (N : ℤ)))
    omega
  have hup2 : (2 * (N : ℤ) + (k : ℤ)) / (2 * (N : ℤ)) = 1 := by
    have := (Int.le_ediv_iff_mul_le h2N).mpr
      (by omega : 1 * (2 * (N : ℤ)) ≤ 2 * (N : ℤ) + (k : ℤ))
    have := (Int.ediv_lt_iff_lt_mul h2N).mpr
      (by omega : 2 * (N : ℤ) + (k : ℤ) < 2 * (2 * (N : ℤ)))
    omega
  rw [hup1, hup2, Finset.Icc_self, Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton]
  congr 1 <;> (congr 1; ring)

private lemma rightBoundaryWave_at_double {N : ℕ} (hN : 1 ≤ N) {g : ℤ → ℝ}
    (hg : ∀ s < 0, g s = 0) (hg0 : g 0 = 0) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ N) :
    rightBoundaryWave N g k (2 * (N : ℤ)) = g ((N : ℤ) + (k : ℤ)) - g ((N : ℤ) - (k : ℤ)) := by
  rw [rightBoundaryWave_eq_leftBoundaryWave_sub hN g hk2 (2 * (N : ℤ))]
  rcases eq_or_ne N k with rfl | hkN
  · rw [Nat.sub_self, leftBoundaryWave_left_end_eq hN hg (2 * (N : ℤ)), sub_self, hg0, sub_zero]
    congr 1; ring
  · rw [leftBoundaryWave_at_double hN g (by omega) (Nat.sub_le N k)]
    have hsub : ((N - k : ℕ) : ℤ) = (N : ℤ) - (k : ℤ) := Nat.cast_sub hk2
    have harg : 2 * (N : ℤ) - ((N : ℤ) - (k : ℤ)) = (N : ℤ) + (k : ℤ) := by ring
    rw [hsub, harg]

/-- Verification that `equalStarControl1` and `equalStarControl2` steer the equal-length `3`-star
graph (`N i = N`) from rest to any compatible target shape `φ` at time `T = 2 * N`. -/
theorem equalStarExplicitControl_solves {N : ℕ} (hN : 1 ≤ N) {φ : Fin 3 → ℕ → ℝ}
    (hφ₀ : φ 0 0 = 0) (hφ₁ : φ 1 0 = 0) (hφ₂ : φ 2 0 = 0)
    (hφ₀₂ : φ 0 N = φ 2 N) (hφ₁₂ : φ 1 N = φ 2 N) :
    ∀ i : Fin 3, ∀ k ≤ N,
      threeStarWave (fun _ => N) (equalStarControl1 N φ) (equalStarControl2 N φ) i k
        (2 * (N : ℤ)) = φ i k := by
  let f₁ := equalStarControl1 N φ
  let f₂ := equalStarControl2 N φ
  let g := threeStarCenterTrace (fun _ => N) f₁ f₂
  have hf₁0 : ∀ s < 0, f₁ s = 0 := fun s hs => by
    simp [f₁, equalStarControl1, show ¬ 0 ≤ s by omega, show ¬ (N : ℤ) ≤ s by omega]
  have hf₂0 : ∀ s < 0, f₂ s = 0 := fun s hs => by
    simp [f₂, equalStarControl2, show ¬ (N : ℤ) ≤ s by omega]
  have hg_neg : ∀ s < 0, g s = 0 := fun s hs => threeStarCenterTrace_nonpos _ f₁ f₂ (le_of_lt hs)
  have hg_val : ∀ t : ℤ, t ≤ 2 * (N : ℤ) →
      g t = if (N : ℤ) ≤ t ∧ t ≤ 2 * (N : ℤ) then φ 2 (t - (N : ℤ)).toNat else 0 := by
    intro t ht
    dsimp only [g]
    rw [threeStarCenterTrace_eq_two_thirds (fun _ => hN) hf₁0 hf₂0 (by simp; omega)]
    split_ifs with hNt
    · rcases eq_or_ne t (2 * (N : ℤ)) with rfl | ht2
      · have hsub : 2 * (N : ℤ) - (N : ℤ) = (N : ℤ) := by ring
        rw [hsub, Int.toNat_natCast]
        simp only [f₁, f₂, equalStarControl1, equalStarControl2, Int.toNat_natCast]
        split_ifs <;> try omega
        rw [show 2 * N - N = N by omega, hφ₀₂, hφ₁₂]
        ring
      · simp only [f₁, f₂, equalStarControl1, equalStarControl2]
        split_ifs <;> try omega
        ring
    · rw [hf₁0 _ (by omega), hf₂0 _ (by omega)]; ring
  have hg0 : g 0 = 0 := threeStarCenterTrace_nonpos _ f₁ f₂ (le_refl 0)
  intro i k hk
  rcases eq_or_ne k 0 with rfl | hk0
  · have h2N_toNat : (2 * (N : ℤ)).toNat = 2 * N := by
      have hcast : 2 * (N : ℤ) = ((2 * N : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, Int.toNat_natCast]
    fin_cases i
    · change threeStarWave (fun _ => N) f₁ f₂ 0 0 (2 * (N : ℤ)) = φ 0 0
      rw [threeStarWave, threeStarEdgeCtrl_zero,
        leftBoundaryWave_left_end_eq hN hf₁0 (2 * (N : ℤ)),
        rightBoundaryWave_left_end_eq_zero hN, add_zero]
      simp [f₁, equalStarControl1, show ¬ 2 * (N : ℤ) < (N : ℤ) by omega, h2N_toNat, hφ₀, hφ₂]
    · change threeStarWave (fun _ => N) f₁ f₂ 1 0 (2 * (N : ℤ)) = φ 1 0
      rw [threeStarWave, threeStarEdgeCtrl_one,
        leftBoundaryWave_left_end_eq hN hf₂0 (2 * (N : ℤ)),
        rightBoundaryWave_left_end_eq_zero hN, add_zero]
      simp [f₂, equalStarControl2, h2N_toNat, hφ₁, hφ₂]
    · change threeStarWave (fun _ => N) f₁ f₂ 2 0 (2 * (N : ℤ)) = φ 2 0
      rw [threeStarWave, threeStarEdgeCtrl_two, leftBoundaryWave_zero,
        rightBoundaryWave_left_end_eq_zero hN, add_zero, hφ₂]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hrg : rightBoundaryWave N g k (2 * (N : ℤ)) = φ 2 k := by
      rw [rightBoundaryWave_at_double hN hg_neg hg0 hk1 hk,
        hg_val ((N : ℤ) + (k : ℤ)) (by omega), hg_val ((N : ℤ) - (k : ℤ)) (by omega)]
      split_ifs with h1 h2
      · omega
      · have harg : (N : ℤ) + (k : ℤ) - (N : ℤ) = (k : ℤ) := by ring
        rw [harg, Int.toNat_natCast, sub_zero]
      · omega
      · omega
    fin_cases i
    · change threeStarWave (fun _ => N) f₁ f₂ 0 k (2 * (N : ℤ)) = φ 0 k
      rw [threeStarWave, threeStarEdgeCtrl_zero, leftBoundaryWave_at_double hN f₁ hk1 hk, hrg]
      rcases eq_or_ne k N with rfl | hkN
      · ring_nf; exact hφ₀₂.symm
      · have htoNat : (2 * (N : ℤ) - (k : ℤ)).toNat = 2 * N - k := by
          have hcast : 2 * (N : ℤ) - (k : ℤ) = ((2 * N - k : ℕ) : ℤ) := by omega
          rw [hcast, Int.toNat_natCast]
        have hhi : f₁ (2 * (N : ℤ) - (k : ℤ)) = φ 0 k + (1 / 2 : ℝ) * φ 2 k := by
          simp [f₁, equalStarControl1, show ¬ 2 * (N : ℤ) - (k : ℤ) < (N : ℤ) by omega,
            show (N : ℤ) ≤ 2 * (N : ℤ) - (k : ℤ) by omega,
            show 2 * (N : ℤ) - (k : ℤ) ≤ 2 * (N : ℤ) by omega, htoNat,
            show 2 * N - (2 * N - k) = k by omega]
        have hlo : f₁ (k : ℤ) = (3 / 2 : ℝ) * φ 2 k := by
          simp [f₁, equalStarControl1, show (k : ℤ) < (N : ℤ) by omega]
        rw [hhi, hlo]; ring
    · change threeStarWave (fun _ => N) f₁ f₂ 1 k (2 * (N : ℤ)) = φ 1 k
      rw [threeStarWave, threeStarEdgeCtrl_one, leftBoundaryWave_at_double hN f₂ hk1 hk, hrg]
      rcases eq_or_ne k N with rfl | hkN
      · ring_nf; exact hφ₁₂.symm
      · have htoNat : (2 * (N : ℤ) - (k : ℤ)).toNat = 2 * N - k := by
          have hcast : 2 * (N : ℤ) - (k : ℤ) = ((2 * N - k : ℕ) : ℤ) := by omega
          rw [hcast, Int.toNat_natCast]
        have hhi : f₂ (2 * (N : ℤ) - (k : ℤ)) = φ 1 k - φ 2 k := by
          simp [f₂, equalStarControl2, show (N : ℤ) ≤ 2 * (N : ℤ) - (k : ℤ) by omega,
            show 2 * (N : ℤ) - (k : ℤ) ≤ 2 * (N : ℤ) by omega, htoNat,
            show 2 * N - (2 * N - k) = k by omega]
        have hlo : f₂ (k : ℤ) = 0 := by
          simp [f₂, equalStarControl2, show ¬ (N : ℤ) ≤ (k : ℤ) by omega]
        rw [hhi, hlo]; ring
    · change threeStarWave (fun _ => N) f₁ f₂ 2 k (2 * (N : ℤ)) = φ 2 k
      rw [threeStarWave, threeStarEdgeCtrl_two, leftBoundaryWave_zero, zero_add, hrg]

/-- Unshifted equal-length boundary control `f₁` written in Subsection 5.3 of the source paper. -/
def paperUnshiftedControl1 (N : ℕ) (φ : Fin 3 → ℕ → ℝ) (s : ℤ) : ℝ :=
  if 0 ≤ s ∧ s < (N : ℤ) then
    (3 / 2 : ℝ) * φ 2 (s.toNat + 1)
  else if (N : ℤ) ≤ s ∧ s < 2 * (N : ℤ) then
    φ 0 (2 * N - s.toNat - 1) + (1 / 2 : ℝ) * φ 2 (2 * N - s.toNat - 1)
  else 0

/-- Unshifted equal-length boundary control `f₂` written in Subsection 5.3 of the source paper. -/
def paperUnshiftedControl2 (N : ℕ) (φ : Fin 3 → ℕ → ℝ) (s : ℤ) : ℝ :=
  if (N : ℤ) ≤ s ∧ s < 2 * (N : ℤ) then
    φ 1 (2 * N - s.toNat - 1) - φ 2 (2 * N - s.toNat - 1)
  else 0

/-- Counterexample demonstrating the index-shift discrepancy in the equal-length control formulas
of Subsection 5.3: for `N = 2` and target state `φ 0 1 = 1` (with all other entries `0`), the
unshifted controls produce `u 0 1 4 = 0 ≠ 1` and `u 0 2 4 = 2 / 3 ≠ 0`. -/
theorem erratum_equalStarExplicitControl :
    let φ : Fin 3 → ℕ → ℝ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
    let u := threeStarWave (fun _ => 2) (paperUnshiftedControl1 2 φ) (paperUnshiftedControl2 2 φ)
    u 0 1 4 = 0 ∧ u 0 1 4 ≠ φ 0 1 ∧ u 0 2 4 = 2 / 3 ∧ u 0 2 4 ≠ φ 0 2 := by
  intro φ u
  let f₁ := paperUnshiftedControl1 2 φ
  let f₂ := paperUnshiftedControl2 2 φ
  have hN : ∀ _ : Fin 3, 1 ≤ (2 : ℕ) := fun _ => by decide
  have hf₁0 : ∀ s < 0, f₁ s = 0 := fun s hs => by
    simp [f₁, paperUnshiftedControl1, show ¬ 0 ≤ s by omega, show ¬ (2 : ℤ) ≤ s by omega]
  have hf₂0 : ∀ s < 0, f₂ s = 0 := fun s hs => by
    simp [f₂, paperUnshiftedControl2, show ¬ (2 : ℤ) ≤ s by omega]
  have hg_lt : ∀ t : ℤ, t ≤ 4 →
      threeStarCenterTrace (fun _ => 2) f₁ f₂ t = (2 / 3 : ℝ) * (f₁ (t - 2) + f₂ (t - 2)) :=
    fun t ht => threeStarCenterTrace_eq_two_thirds hN hf₁0 hf₂0 (by simp; omega)
  have hg0 : threeStarCenterTrace (fun _ => 2) f₁ f₂ 0 = 0 :=
    threeStarCenterTrace_nonpos _ f₁ f₂ (le_refl 0)
  have hg1 : threeStarCenterTrace (fun _ => 2) f₁ f₂ 1 = 0 := by
    rw [hg_lt 1 (by omega)]; norm_num [f₁, f₂, paperUnshiftedControl1, paperUnshiftedControl2]
  have hg3 : threeStarCenterTrace (fun _ => 2) f₁ f₂ 3 = 0 := by
    rw [hg_lt 3 (by omega)]; norm_num [f₁, f₂, paperUnshiftedControl1, paperUnshiftedControl2, φ]
  have hg4 : threeStarCenterTrace (fun _ => 2) f₁ f₂ 4 = 2 / 3 := by
    rw [hg_lt 4 (by omega)]; norm_num [f₁, f₂, paperUnshiftedControl1, paperUnshiftedControl2, φ]
  have hneg : ∀ s < 0, threeStarCenterTrace (fun _ => 2) f₁ f₂ s = 0 :=
    fun s hs => threeStarCenterTrace_nonpos _ f₁ f₂ (le_of_lt hs)
  have hu01 : u 0 1 4 = 0 := by
    have h4 : (4 : ℤ) = 2 * (2 : ℕ) := by norm_num
    dsimp only [u]; rw [h4, threeStarWave, threeStarEdgeCtrl_zero,
      leftBoundaryWave_at_double (by decide : 1 ≤ 2) f₁ (by decide) (by decide),
      rightBoundaryWave_at_double (by decide : 1 ≤ 2) hneg hg0 (by decide) (by decide)]
    norm_num [hg1, hg3, f₁, paperUnshiftedControl1, φ]
  have hu02 : u 0 2 4 = 2 / 3 := by
    dsimp only [u]; rw [threeStarWave, threeStarEdgeCtrl_zero,
      leftBoundaryWave_right_end_eq_zero (by decide : 1 ≤ 2), zero_add,
      rightBoundaryWave_right_end_eq (by decide : 1 ≤ 2) hneg]
    exact hg4
  refine ⟨hu01, ?_, hu02, ?_⟩
  · rw [hu01]; norm_num [φ]
  · rw [hu02]; norm_num [φ]

end EqualLengthControl

section GeneralShapeControl

private def edge2TargetTrace (N₂ T : ℕ) (φ₂ : ℕ → ℝ) (t : ℤ) : ℝ :=
  if (T : ℤ) - (N₂ : ℤ) ≤ t ∧ t ≤ (T : ℤ) then φ₂ (N₂ - ((T : ℤ) - t).toNat) else 0

private lemma edge2TargetTrace_lt {N₂ T : ℕ} (φ₂ : ℕ → ℝ) {t : ℤ}
    (ht : t < (T : ℤ) - (N₂ : ℤ)) : edge2TargetTrace N₂ T φ₂ t = 0 := by
  simp [edge2TargetTrace, show ¬ ((T : ℤ) - (N₂ : ℤ) ≤ t) by omega]

private lemma edge2TargetTrace_neg {N₂ T : ℕ} (hNT : N₂ ≤ T) (φ₂ : ℕ → ℝ) {t : ℤ} (ht : t < 0) :
    edge2TargetTrace N₂ T φ₂ t = 0 :=
  edge2TargetTrace_lt φ₂ (by omega)

private lemma rightBoundaryWave_edge2TargetTrace {N₂ T : ℕ} (hN₂ : 1 ≤ N₂) (hNT : N₂ ≤ T)
    (φ₂ : ℕ → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ N₂) :
    rightBoundaryWave N₂ (edge2TargetTrace N₂ T φ₂) j (T : ℤ) = φ₂ j := by
  rcases eq_or_ne j N₂ with rfl | hjN
  · rw [rightBoundaryWave_right_end_eq hN₂ (fun s hs => edge2TargetTrace_neg hNT φ₂ hs) (T : ℤ)]
    simp [edge2TargetTrace]
  · have h2N : (0 : ℤ) < 2 * (N₂ : ℤ) := by omega
    simp only [rightBoundaryWave_eq]
    rw [sum_Icc_zero_eq_add_succ (Int.ediv_nonneg (by omega) (le_of_lt h2N))]
    have hsum1 :
        ∑ n ∈ Finset.Icc (1 : ℤ) (((T : ℤ) + (j : ℤ) - (N₂ : ℤ)) / (2 * (N₂ : ℤ))),
          edge2TargetTrace N₂ T φ₂ ((T : ℤ) + (j : ℤ) - (2 * n + 1) * (N₂ : ℤ)) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        rw [Finset.mem_Icc] at hn; exact edge2TargetTrace_lt φ₂ (by nlinarith)
    have hsum2 :
        ∑ n ∈ Finset.Icc (0 : ℤ) (((T : ℤ) - (j : ℤ) - (N₂ : ℤ)) / (2 * (N₂ : ℤ))),
          edge2TargetTrace N₂ T φ₂ ((T : ℤ) - (j : ℤ) - (2 * n + 1) * (N₂ : ℤ)) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        rw [Finset.mem_Icc] at hn; exact edge2TargetTrace_lt φ₂ (by nlinarith)
    rw [hsum1, hsum2, add_zero, sub_zero]
    have harg : (T : ℤ) + (j : ℤ) - (2 * 0 + 1) * (N₂ : ℤ) = (T : ℤ) + (j : ℤ) - (N₂ : ℤ) := by
      ring
    rw [harg]
    dsimp only [edge2TargetTrace]
    split_ifs with h
    · have hcast : (T : ℤ) - ((T : ℤ) + (j : ℤ) - (N₂ : ℤ)) = ((N₂ - j : ℕ) : ℤ) := by omega
      rw [hcast, Int.toNat_natCast, show N₂ - (N₂ - j) = j by omega]
    · omega

private lemma leftBoundaryWave_diag_of_support_after {M T : ℕ} (hM : 1 ≤ M) (hMT : M ≤ T)
    {f : ℤ → ℝ} (hf : ∀ s ≤ (T : ℤ) - (M : ℤ), f s = 0) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ M - 1) :
    leftBoundaryWave M f j (T : ℤ) = f ((T : ℤ) - (j : ℤ)) := by
  have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  simp only [leftBoundaryWave_eq]
  rw [sum_Icc_zero_eq_add_succ (Int.ediv_nonneg (by omega) (by omega))]
  have hsum1 :
      ∑ n ∈ Finset.Icc (1 : ℤ) (((T : ℤ) - (j : ℤ)) / (2 * (M : ℤ))),
        f ((T : ℤ) - (j : ℤ) - 2 * n * (M : ℤ)) = 0 :=
    Finset.sum_eq_zero fun n hn => by
      rw [Finset.mem_Icc] at hn; have hn1 : (1 : ℤ) ≤ n := hn.1
      have h2 : 2 * (M : ℤ) ≤ 2 * n * (M : ℤ) := by nlinarith
      exact hf _ (by omega)
  have hsum2 :
      ∑ n ∈ Finset.Icc (1 : ℤ) (((T : ℤ) + (j : ℤ)) / (2 * (M : ℤ))),
        f ((T : ℤ) + (j : ℤ) - 2 * n * (M : ℤ)) = 0 :=
    Finset.sum_eq_zero fun n hn => by
      rw [Finset.mem_Icc] at hn; have hn1 : (1 : ℤ) ≤ n := hn.1
      have h2 : 2 * (M : ℤ) ≤ 2 * n * (M : ℤ) := by nlinarith
      exact hf _ (by omega)
  rw [hsum1, hsum2, add_zero, sub_zero]
  simp only [mul_zero, zero_mul, sub_zero]

private def kirchhoffCoeff (N : Fin 3 → ℕ) (T : ℕ) (g : ℤ → ℝ) : ℕ → ℝ
  | k =>
    if k ≤ T - N 0 then
      let m : ℤ := (k : ℤ) + (N 0 : ℤ) - 1
      let f₁Prev : ℤ → ℝ := fun r =>
        if 0 ≤ r ∧ r.toNat < k then kirchhoffCoeff N T g r.toNat else 0
      (3 / 2 : ℝ) * g (m + 1) + (3 / 2 : ℝ) * g (m - 1) -
        leftBoundaryWave (N 0) f₁Prev (N 0 - 1) m -
        ∑ i : Fin 3, rightBoundaryWave (N i) g (N i - 1) m
    else 0
termination_by k => k
decreasing_by omega

private lemma leftBoundaryWave_kirchhoffCoeff_step {N : Fin 3 → ℕ} (hN0 : 1 ≤ N 0) {T k : ℕ}
    (g : ℤ → ℝ) {f₁ : ℤ → ℝ}
    (hf₁ : ∀ r : ℤ, r ≤ (k : ℤ) → f₁ r = if 0 ≤ r then kirchhoffCoeff N T g r.toNat else 0) :
    let m : ℤ := (k : ℤ) + (N 0 : ℤ) - 1
    let f₁Prev : ℤ → ℝ := fun r =>
      if 0 ≤ r ∧ r.toNat < k then kirchhoffCoeff N T g r.toNat else 0
    leftBoundaryWave (N 0) f₁ (N 0 - 1) m =
      kirchhoffCoeff N T g k + leftBoundaryWave (N 0) f₁Prev (N 0 - 1) m := by
  intro m f₁Prev
  let δ : ℤ → ℝ := fun r => if r = (k : ℤ) then kirchhoffCoeff N T g k else 0
  have hcongr : leftBoundaryWave (N 0) f₁ (N 0 - 1) m =
      leftBoundaryWave (N 0) (f₁Prev + δ) (N 0 - 1) m := by
    refine leftBoundaryWave_congr_near_right hN0 m fun r hr => ?_
    have hrk : r ≤ (k : ℤ) := by dsimp [m] at hr; omega
    rw [hf₁ r hrk]
    rcases eq_or_ne r (k : ℤ) with rfl | heq
    · simp [f₁Prev, δ]
    · by_cases hr0 : 0 ≤ r
      · simp [f₁Prev, δ, hr0, show r.toNat < k by omega, heq]
      · simp [f₁Prev, δ, hr0, heq]
  have hdelta : leftBoundaryWave (N 0) δ (N 0 - 1) m = kirchhoffCoeff N T g k := by
    have h2M : (0 : ℤ) < 2 * (N 0 : ℤ) := by omega
    have hsub : ((N 0 - 1 : ℕ) : ℤ) = (N 0 : ℤ) - 1 := Nat.cast_sub hN0
    have hm_sub : m - ((N 0 : ℤ) - 1) = (k : ℤ) := by dsimp [m]; ring
    simp only [leftBoundaryWave_eq, hsub, hm_sub]
    rw [sum_Icc_zero_eq_add_succ (Int.ediv_nonneg (Nat.cast_nonneg k) (le_of_lt h2M))]
    have hsum1 :
        ∑ n ∈ Finset.Icc (1 : ℤ) ((k : ℤ) / (2 * (N 0 : ℤ))),
          δ ((k : ℤ) - 2 * n * (N 0 : ℤ)) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        rw [Finset.mem_Icc] at hn; simp [δ, show (k : ℤ) - 2 * n * (N 0 : ℤ) ≠ (k : ℤ) by nlinarith]
    have hsum2 :
        ∑ n ∈ Finset.Icc (1 : ℤ) ((m + ((N 0 : ℤ) - 1)) / (2 * (N 0 : ℤ))),
          δ (m + ((N 0 : ℤ) - 1) - 2 * n * (N 0 : ℤ)) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        rw [Finset.mem_Icc] at hn
        simp [δ, show m + ((N 0 : ℤ) - 1) - 2 * n * (N 0 : ℤ) ≠ (k : ℤ) by dsimp [m]; nlinarith]
    rw [hsum1, hsum2, add_zero, sub_zero]
    simp [δ]
  rw [hcongr, leftBoundaryWave_add, hdelta]
  ring

private theorem exists_threeStarShapeControl_of_le {N : Fin 3 → ℕ} (hN : ∀ i, 1 ≤ N i)
    (hL : max (N 0 + N 2) (N 1) ≤ max (N 0) (N 1 + N 2))
    {φ : Fin 3 → ℕ → ℝ} (hφ₀₂ : φ 0 (N 0) = φ 2 (N 2)) (hφ₁₂ : φ 1 (N 1) = φ 2 (N 2)) :
    ∃ f₁ f₂ : ℤ → ℝ,
      (∀ s : ℤ, s < 0 → f₁ s = 0 ∧ f₂ s = 0) ∧
      (∀ s : ℤ, (optimalControlTime N : ℤ) < s → f₁ s = 0 ∧ f₂ s = 0) ∧
      ∀ i : Fin 3, ∀ j, 1 ≤ j → j ≤ N i →
        threeStarWave N f₁ f₂ i j (optimalControlTime N : ℤ) = φ i j := by
  let T : ℕ := optimalControlTime N
  have hT_eq : T = max (N 0 + N 2) (N 1) := Nat.min_eq_left hL
  have hN02T : N 0 + N 2 ≤ T := by omega
  have hN1T : N 1 ≤ T := by omega
  have hN0T : N 0 ≤ T := by omega
  have hN2T : N 2 ≤ T := by omega
  let g : ℤ → ℝ := edge2TargetTrace (N 2) T (φ 2)
  let f₂ : ℤ → ℝ := fun s =>
    if (T : ℤ) - (N 1 : ℤ) < s ∧ s < (T : ℤ) then
      φ 1 ((T : ℤ) - s).toNat - rightBoundaryWave (N 1) g ((T : ℤ) - s).toNat (T : ℤ)
    else 0
  let f₁Base : ℤ → ℝ := fun s =>
    if 0 ≤ s ∧ s ≤ (T : ℤ) - (N 0 : ℤ) then kirchhoffCoeff N T g s.toNat else 0
  let f₁High : ℤ → ℝ := fun s =>
    if (T : ℤ) - (N 0 : ℤ) < s ∧ s < (T : ℤ) then
      φ 0 ((T : ℤ) - s).toNat - leftBoundaryWave (N 0) f₁Base ((T : ℤ) - s).toNat (T : ℤ) -
        rightBoundaryWave (N 0) g ((T : ℤ) - s).toNat (T : ℤ)
    else 0
  let f₁ : ℤ → ℝ := f₁Base + f₁High
  have hf₁_neg : ∀ s < 0, f₁ s = 0 := fun s hs => by
    simp [f₁, f₁Base, f₁High, show ¬ 0 ≤ s by omega, show ¬ ((T : ℤ) - (N 0 : ℤ) < s) by omega]
  have hf₂_neg : ∀ s < 0, f₂ s = 0 := fun s hs => by
    simp [f₂, show ¬ ((T : ℤ) - (N 1 : ℤ) < s) by omega]
  have hf₁_gt : ∀ s : ℤ, (T : ℤ) < s → f₁ s = 0 := fun s hs => by
    simp [f₁, f₁Base, f₁High, show ¬ (s ≤ (T : ℤ) - (N 0 : ℤ)) by omega,
      show ¬ (s < (T : ℤ)) by omega]
  have hf₂_gt : ∀ s : ℤ, (T : ℤ) < s → f₂ s = 0 := fun s hs => by
    simp [f₂, show ¬ (s < (T : ℤ)) by omega]
  have hg_trace : ∀ t : ℤ, t ≤ (T : ℤ) → threeStarCenterTrace N f₁ f₂ t = g t := by
    have hnat : ∀ m : ℕ, m ≤ T → threeStarCenterTrace N f₁ f₂ (m : ℤ) = g (m : ℤ) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hmT
        rcases m with _ | r
        · rw [Nat.cast_zero, threeStarCenterTrace_nonpos N f₁ f₂ (le_refl 0)]
          exact (edge2TargetTrace_lt (N₂ := N 2) (T := T) (φ 2)
            (by have := hN 0; have := hN 2; omega)).symm
        · have hr0 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
          have hsucc : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; ring
          rw [hsucc, threeStarCenterTrace_succ N f₁ f₂ hr0]
          have hprev : threeStarCenterTrace N f₁ f₂ ((r : ℤ) - 1) = g ((r : ℤ) - 1) := by
            rcases r with _ | q
            · rw [show ((0 : ℕ) : ℤ) - 1 = -1 by ring,
                threeStarCenterTrace_nonpos N f₁ f₂ (by omega)]
              exact (edge2TargetTrace_neg (T := T) hN2T (φ 2) (by omega)).symm
            · have hpred : (((q + 1 : ℕ) : ℤ) - 1) = (q : ℤ) := by push_cast; ring
              rw [hpred]; exact ih q (by omega) (by omega)
          have hr_eq : ∀ i : Fin 3,
              rightBoundaryWave (N i) (threeStarCenterTrace N f₁ f₂) (N i - 1) (r : ℤ) =
                rightBoundaryWave (N i) g (N i - 1) (r : ℤ) := fun i =>
            rightBoundaryWave_congr_le (r : ℤ) fun s hs => by
              by_cases hs0 : 0 ≤ s
              · lift s to ℕ using hs0; exact ih s (by omega) (by omega)
              · rw [threeStarCenterTrace_nonpos N f₁ f₂ (by omega)]
                exact (edge2TargetTrace_neg (T := T) hN2T (φ 2) (by omega)).symm
          have hl1 : leftBoundaryWave (N 1) (threeStarEdgeCtrl f₁ f₂ 1) (N 1 - 1) (r : ℤ) = 0 := by
            have hcongr := leftBoundaryWave_congr_near_right (hN 1) (r : ℤ)
              (f₁ := f₂) (f₂ := 0) fun s hs => by
                simp only [f₂, Pi.zero_apply]
                split_ifs
                · omega
                · rfl
            rw [threeStarEdgeCtrl_one, hcongr, leftBoundaryWave_zero]
          have hl2 : leftBoundaryWave (N 2) (threeStarEdgeCtrl f₁ f₂ 2) (N 2 - 1) (r : ℤ) = 0 := by
            rw [threeStarEdgeCtrl_two, leftBoundaryWave_zero]
          simp only [Fin.sum_univ_three, hl1, hl2, hr_eq, hprev]
          by_cases hrN0 : r + 1 < N 0
          · have hl0 :
                leftBoundaryWave (N 0) (threeStarEdgeCtrl f₁ f₂ 0) (N 0 - 1) (r : ℤ) = 0 := by
              have hcongr := leftBoundaryWave_congr_near_right (hN 0) (r : ℤ)
                (f₁ := f₁) (f₂ := 0) fun s hs => hf₁_neg s (by omega)
              rw [threeStarEdgeCtrl_zero, hcongr, leftBoundaryWave_zero]
            have hg_p : g ((r : ℤ) + 1) = 0 :=
              edge2TargetTrace_lt (N₂ := N 2) (T := T) (φ 2) (by omega)
            have hg_m : g ((r : ℤ) - 1) = 0 :=
              edge2TargetTrace_lt (N₂ := N 2) (T := T) (φ 2) (by omega)
            have hrg0 : ∀ i : Fin 3, rightBoundaryWave (N i) g (N i - 1) (r : ℤ) = 0 := fun i => by
              rw [rightBoundaryWave_congr_le (r : ℤ)
                (g₁ := g) (g₂ := 0) fun s hs =>
                  edge2TargetTrace_lt (N₂ := N 2) (T := T) (φ 2) (by omega),
                rightBoundaryWave_zero]
            rw [hl0, hg_p, hg_m, hrg0 0, hrg0 1, hrg0 2]; ring
          · set k : ℕ := r + 1 - N 0
            have hk : k ≤ T - N 0 := by omega
            have hr_def : (r : ℤ) = (k : ℤ) + (N 0 : ℤ) - 1 := by omega
            have hl0_step := leftBoundaryWave_kirchhoffCoeff_step (hN 0) (T := T) (k := k) g
              (f₁ := f₁) fun s hs => by
                by_cases hs0 : 0 ≤ s
                · simp [f₁, f₁Base, f₁High, hs0, show s ≤ (T : ℤ) - (N 0 : ℤ) by omega,
                    show ¬ ((T : ℤ) - (N 0 : ℤ) < s) by omega]
                · simp [f₁, f₁Base, f₁High, hs0, show ¬ ((T : ℤ) - (N 0 : ℤ) < s) by omega]
            dsimp only at hl0_step
            rw [← hr_def] at hl0_step
            have hcoeff : kirchhoffCoeff N T g k =
                (3 / 2 : ℝ) * g ((r : ℤ) + 1) + (3 / 2 : ℝ) * g ((r : ℤ) - 1) -
                  leftBoundaryWave (N 0)
                    (fun s => if 0 ≤ s ∧ s.toNat < k then kirchhoffCoeff N T g s.toNat else 0)
                    (N 0 - 1) (r : ℤ) -
                  ∑ i : Fin 3, rightBoundaryWave (N i) g (N i - 1) (r : ℤ) := by
              conv_lhs => rw [kirchhoffCoeff]
              rw [ite_eq_left_iff.mpr fun h => False.elim (h hk), ← hr_def]
            have hl0 : leftBoundaryWave (N 0) (threeStarEdgeCtrl f₁ f₂ 0) (N 0 - 1) (r : ℤ) =
                (3 / 2 : ℝ) * g ((r : ℤ) + 1) + (3 / 2 : ℝ) * g ((r : ℤ) - 1) -
                  (rightBoundaryWave (N 0) g (N 0 - 1) (r : ℤ) +
                    rightBoundaryWave (N 1) g (N 1 - 1) (r : ℤ) +
                    rightBoundaryWave (N 2) g (N 2 - 1) (r : ℤ)) := by
              rw [threeStarEdgeCtrl_zero, hl0_step, hcoeff, Fin.sum_univ_three]; ring
            rw [hl0]; ring
    intro t ht
    by_cases ht0 : 0 ≤ t
    · lift t to ℕ using ht0; exact hnat t (by exact_mod_cast ht)
    · rw [threeStarCenterTrace_nonpos N f₁ f₂ (by omega)]
      exact (edge2TargetTrace_neg (T := T) hN2T (φ 2) (by omega)).symm
  have hrg_T : ∀ i : Fin 3, ∀ j ≤ N i,
      rightBoundaryWave (N i) (threeStarCenterTrace N f₁ f₂) j (T : ℤ) =
        rightBoundaryWave (N i) g j (T : ℤ) := fun i j hj =>
    rightBoundaryWave_congr_le (T : ℤ) fun s hs => hg_trace s (by omega)
  refine ⟨f₁, f₂, fun s hs => ⟨hf₁_neg s hs, hf₂_neg s hs⟩,
    fun s hs => ⟨hf₁_gt s hs, hf₂_gt s hs⟩, ?_⟩
  intro i j hj1 hj2
  fin_cases i
  · change j ≤ N 0 at hj2
    change threeStarWave N f₁ f₂ 0 j (T : ℤ) = φ 0 j
    rw [threeStarWave, threeStarEdgeCtrl_zero, hrg_T 0 j hj2]
    rcases eq_or_ne j (N 0) with rfl | hjN
    · rw [leftBoundaryWave_right_end_eq_zero (hN 0), zero_add,
        rightBoundaryWave_right_end_eq (hN 0) (fun s hs => edge2TargetTrace_neg hN2T (φ 2) hs)]
      simp [edge2TargetTrace, hφ₀₂]
    · change leftBoundaryWave (N 0) (f₁Base + f₁High) j (T : ℤ) +
        rightBoundaryWave (N 0) g j (T : ℤ) = φ 0 j
      rw [leftBoundaryWave_add,
        leftBoundaryWave_diag_of_support_after (hN 0) hN0T (f := f₁High)
          (fun s hs => by
            simp only [f₁High]
            split_ifs
            · omega
            · rfl) hj1 (by omega)]
      simp only [f₁High]
      split_ifs with h
      · have htoNat : ((T : ℤ) - ((T : ℤ) - (j : ℤ))).toNat = j := by
          have hcast : (T : ℤ) - ((T : ℤ) - (j : ℤ)) = (j : ℤ) := by ring
          rw [hcast, Int.toNat_natCast]
        rw [htoNat]; ring
      · omega
  · change j ≤ N 1 at hj2
    change threeStarWave N f₁ f₂ 1 j (T : ℤ) = φ 1 j
    rw [threeStarWave, threeStarEdgeCtrl_one, hrg_T 1 j hj2]
    rcases eq_or_ne j (N 1) with rfl | hjN
    · rw [leftBoundaryWave_right_end_eq_zero (hN 1), zero_add,
        rightBoundaryWave_right_end_eq (hN 1) (fun s hs => edge2TargetTrace_neg hN2T (φ 2) hs)]
      simp [edge2TargetTrace, hφ₁₂]
    · rw [leftBoundaryWave_diag_of_support_after (hN 1) hN1T (f := f₂)
        (fun s hs => by
          simp only [f₂]
          split_ifs
          · omega
          · rfl) hj1 (by omega)]
      simp only [f₂]
      split_ifs with h
      · have htoNat : ((T : ℤ) - ((T : ℤ) - (j : ℤ))).toNat = j := by
          have hcast : (T : ℤ) - ((T : ℤ) - (j : ℤ)) = (j : ℤ) := by ring
          rw [hcast, Int.toNat_natCast]
        rw [htoNat]; ring
      · omega
  · change j ≤ N 2 at hj2
    change threeStarWave N f₁ f₂ 2 j (T : ℤ) = φ 2 j
    rw [threeStarWave, threeStarEdgeCtrl_two, leftBoundaryWave_zero, zero_add, hrg_T 2 j hj2]
    exact rightBoundaryWave_edge2TargetTrace (hN 2) hN2T (φ 2) hj1 hj2

private lemma threeStarWave_swap01 {N : Fin 3 → ℕ} (hN : ∀ i, 1 ≤ N i)
    {f₁ f₂ : ℤ → ℝ} (hf₁ : ∀ s < 0, f₁ s = 0) (hf₂ : ∀ s < 0, f₂ s = 0)
    (j : ℕ) (t : ℤ) (ht : 0 ≤ t) :
    let N' : Fin 3 → ℕ := ![N 1, N 0, N 2]
    (j ≤ N 0 → threeStarWave N f₁ f₂ 0 j t = threeStarWave N' f₂ f₁ 1 j t) ∧
    (j ≤ N 1 → threeStarWave N f₁ f₂ 1 j t = threeStarWave N' f₂ f₁ 0 j t) ∧
    (j ≤ N 2 → threeStarWave N f₁ f₂ 2 j t = threeStarWave N' f₂ f₁ 2 j t) := by
  intro N'
  have hN' : ∀ i, 1 ≤ N' i := by intro i; fin_cases i <;> simp [N', hN 0, hN 1, hN 2]
  have hN'0 : N' 0 = N 1 := rfl
  have hN'1 : N' 1 = N 0 := rfl
  have hN'2 : N' 2 = N 2 := rfl
  have hsol' := threeStarWave_isSolution hN' hf₂ hf₁
  let uSwap : Fin 3 → ℕ → ℤ → ℝ := fun i =>
    if i = 0 then threeStarWave N' f₂ f₁ 1
    else if i = 1 then threeStarWave N' f₂ f₁ 0
    else threeStarWave N' f₂ f₁ 2
  have huSwap : IsThreeStarWaveSolution N f₁ f₂ uSwap := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i k hk1 hk2 s hs
      fin_cases i
      · exact hsol'.wave_eq (i := 1) hk1 (by simpa [hN'1] using hk2) hs
      · exact hsol'.wave_eq (i := 0) hk1 (by simpa [hN'0] using hk2) hs
      · exact hsol'.wave_eq (i := 2) hk1 (by simpa [hN'2] using hk2) hs
    · intro s hs
      have hc := hsol'.center_cont hs
      rw [hN'0, hN'1, hN'2] at hc
      simp only [uSwap, ↓reduceIte, Fin.reduceEq]
      exact ⟨hc.1.symm, hc.1.symm.trans hc.2⟩
    · intro s hs
      have hk := hsol'.kirchhoff hs
      have hc1 := hsol'.center_cont (by omega : 0 ≤ s + 1)
      have hc2 : threeStarWave N' f₂ f₁ 0 (N' 0) (s - 1) =
          threeStarWave N' f₂ f₁ 1 (N' 1) (s - 1) := by
        rcases eq_or_ne s 0 with rfl | hs0
        · norm_num [hsol'.initial_neg_one (i := 0) (hN' 0) (le_refl _),
            hsol'.initial_neg_one (i := 1) (hN' 1) (le_refl _)]
        · exact (hsol'.center_cont (by omega : 0 ≤ s - 1)).1
      rw [hN'0, hN'1, hN'2] at hk hc1
      rw [hN'0, hN'1] at hc2
      simp only [uSwap, ↓reduceIte, Fin.reduceEq]
      linarith
    · intro s hs
      have hb := hsol'.boundary_outer hs
      simp only [uSwap, ↓reduceIte, Fin.reduceEq]
      exact ⟨hb.2.1, hb.1, hb.2.2⟩
    · intro i k hk1 hk2
      fin_cases i
      · exact ⟨hsol'.initial_zero (i := 1) hk1 (by simpa [hN'1] using hk2),
          hsol'.initial_neg_one (i := 1) hk1 (by simpa [hN'1] using hk2)⟩
      · exact ⟨hsol'.initial_zero (i := 0) hk1 (by simpa [hN'0] using hk2),
          hsol'.initial_neg_one (i := 0) hk1 (by simpa [hN'0] using hk2)⟩
      · exact ⟨hsol'.initial_zero (i := 2) hk1 (by simpa [hN'2] using hk2),
          hsol'.initial_neg_one (i := 2) hk1 (by simpa [hN'2] using hk2)⟩
  have huniq := threeStarWaveSolution_unique hN (threeStarWave_isSolution hN hf₁ hf₂) huSwap
  exact ⟨fun hj => by simpa [uSwap] using huniq 0 j hj t ht,
    fun hj => by simpa [uSwap] using huniq 1 j hj t ht,
    fun hj => by simpa [uSwap] using huniq 2 j hj t ht⟩

/-- Exact boundary shape controllability on a discrete `3`-star graph: for any positive edge
subdivision counts `N : Fin 3 → ℕ` and any target profile `φ` compatible at the central vertex
(`φ 0 (N 0) = φ 2 (N 2)` and `φ 1 (N 1) = φ 2 (N 2)`), there exist boundary controls `f₁, f₂`
supported on `0 ≤ s ≤ optimalControlTime N` driving the rest state to `φ` at time
`T = optimalControlTime N`. -/
theorem exists_threeStarShapeControl {N : Fin 3 → ℕ} (hN : ∀ i, 1 ≤ N i)
    {φ : Fin 3 → ℕ → ℝ} (hφ₀₂ : φ 0 (N 0) = φ 2 (N 2)) (hφ₁₂ : φ 1 (N 1) = φ 2 (N 2)) :
    ∃ f₁ f₂ : ℤ → ℝ,
      (∀ s : ℤ, s < 0 → f₁ s = 0 ∧ f₂ s = 0) ∧
      (∀ s : ℤ, (optimalControlTime N : ℤ) < s → f₁ s = 0 ∧ f₂ s = 0) ∧
      ∀ i : Fin 3, ∀ j, 1 ≤ j → j ≤ N i →
        threeStarWave N f₁ f₂ i j (optimalControlTime N : ℤ) = φ i j := by
  by_cases hL : max (N 0 + N 2) (N 1) ≤ max (N 0) (N 1 + N 2)
  · exact exists_threeStarShapeControl_of_le hN hL hφ₀₂ hφ₁₂
  · let N' : Fin 3 → ℕ := ![N 1, N 0, N 2]
    let φ' : Fin 3 → ℕ → ℝ := ![φ 1, φ 0, φ 2]
    have hN' : ∀ i, 1 ≤ N' i := by intro i; fin_cases i <;> simp [N', hN 0, hN 1, hN 2]
    have hN'0 : N' 0 = N 1 := rfl
    have hN'1 : N' 1 = N 0 := rfl
    have hN'2 : N' 2 = N 2 := rfl
    have hφ'0 : φ' 0 = φ 1 := rfl
    have hφ'1 : φ' 1 = φ 0 := rfl
    have hφ'2 : φ' 2 = φ 2 := rfl
    have hL' : max (N' 0 + N' 2) (N' 1) ≤ max (N' 0) (N' 1 + N' 2) := by
      rw [hN'0, hN'1, hN'2]; omega
    have hT' : optimalControlTime N' = optimalControlTime N := by
      rw [optimalControlTime, optimalControlTime, hN'0, hN'1, hN'2,
        Nat.max_comm (N 1 + N 2) (N 0), Nat.max_comm (N 1) (N 0 + N 2)]
      exact Nat.min_comm _ _
    obtain ⟨f₁', f₂', hneg', hgt', hsol'⟩ :=
      exists_threeStarShapeControl_of_le (φ := φ') hN' hL'
        (by rw [hφ'0, hN'0, hφ'2, hN'2]; exact hφ₁₂)
        (by rw [hφ'1, hN'1, hφ'2, hN'2]; exact hφ₀₂)
    rw [hT'] at hgt' hsol'
    refine ⟨f₂', f₁', fun s hs => ⟨(hneg' s hs).2, (hneg' s hs).1⟩,
      fun s hs => ⟨(hgt' s hs).2, (hgt' s hs).1⟩, ?_⟩
    have hswap := threeStarWave_swap01 hN
      (fun s hs => (hneg' s hs).2) (fun s hs => (hneg' s hs).1)
    intro i j hj1 hj2
    fin_cases i
    · change j ≤ N 0 at hj2
      change threeStarWave N f₂' f₁' 0 j (optimalControlTime N : ℤ) = φ 0 j
      rw [(hswap j (optimalControlTime N : ℤ) (Nat.cast_nonneg _)).1 hj2]
      simpa [φ'] using hsol' 1 j hj1 (by rw [hN'1]; exact hj2)
    · change j ≤ N 1 at hj2
      change threeStarWave N f₂' f₁' 1 j (optimalControlTime N : ℤ) = φ 1 j
      rw [(hswap j (optimalControlTime N : ℤ) (Nat.cast_nonneg _)).2.1 hj2]
      simpa [φ'] using hsol' 0 j hj1 (by rw [hN'0]; exact hj2)
    · change j ≤ N 2 at hj2
      change threeStarWave N f₂' f₁' 2 j (optimalControlTime N : ℤ) = φ 2 j
      rw [(hswap j (optimalControlTime N : ℤ) (Nat.cast_nonneg _)).2.2 hj2]
      simpa [φ'] using hsol' 2 j hj1 (by rw [hN'2]; exact hj2)

end GeneralShapeControl

end

end Papers.arxiv_2210_09274
