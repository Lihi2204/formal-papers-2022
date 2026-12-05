module

/- Source paper attribution (adapted work):
   Title: Mathematical analysis and numerical simulation of the Guyer–Krumhansl heat equation
   Creators: A. J. A. Ramos, R. Kovács, M. M. Freitas, and D. S. Almeida Júnior
   Source: arXiv:2207.05716 (2022-07-12), https://arxiv.org/abs/2207.05716
   Copyright: Copyright © 2022 A. J. A. Ramos, R. Kovács, M. M. Freitas, D. S. Almeida Júnior
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Papers.arxiv_2207_05716.Defs

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fully Discrete Finite Difference Scheme, Energy Dissipation, and Vectorial Matrix Form

Formalization of Sections 5 and 6 of A. J. A. Ramos, R. Kovács, M. M. Freitas, and
D. S. Almeida Júnior, *Mathematical analysis and numerical simulation of the Guyer–Krumhansl heat
equation* (`arXiv:2207.05716`, `2022-07-12`):

1. **Implicit finite difference discretization (Section 5)**:
   staggered-grid equations – with discrete
   energy  (`discreteEnergy`), establishing the discrete energy
   dissipation law (Theorem , repaired to hold on `j = 0..J`,
   `n = 1..N+1`, all `Δx, Δt > 0`, with nonstrict `≤ 0`).
2. **Vectorial matrix reformulation (Section 6)**:
   discrete Laplacian `gkLaplacianMatrix` (`\mathbf{L} = -T_J`), divergence/gradient trapezoidal
   matrices `gkAqMatrix` (`\mathbf{A}_q`) and `gkATMatrix` (`\mathbf{A}_T`), symmetric positive
   definite mass matrices `gkMassB` (`\mathbf{B}`) and `gkImplicitB` (`\widetilde{\mathbf{B}}`),
   exact equivalence between the componentwise finite difference scheme and the corrected
   implicit vectorial recursion, and unique solvability for arbitrary initial data.
3. **Section 6 Case I benchmark**:
   instantiation at `l = 0.1`, `Δx = 2e-4` (`J = 499`), `Δt = 1.2e-2`, `ρ = 2000`, `c = 500`,
   `k = 2000`, `T_b = 15`, `T_f = 30`, covering both the Guyer–Krumhansl parameters
   (`τ_q = 8e-3`, `μ² = 2.8e-3`) and the Fourier limit `(τ_q, μ²) = (0, 0)`.

## Main declarations

* `Papers.arxiv_2207_05716.meshDx`, `Papers.arxiv_2207_05716.meshDt`,
  `Papers.arxiv_2207_05716.IsDiscreteBoundary`, `Papers.arxiv_2207_05716.IsDiscreteInitial`,
  `Papers.arxiv_2207_05716.IsDiscreteTempStep`, `Papers.arxiv_2207_05716.IsDiscreteFluxStep`,
  `Papers.arxiv_2207_05716.IsDiscreteSolution`,
  `Papers.arxiv_2207_05716.IsPrintedDiscreteSolution`.
* `Papers.arxiv_2207_05716.discreteEnergy`, `Papers.arxiv_2207_05716.discreteEnergy_step_le`,
  `Papers.arxiv_2207_05716.discreteEnergy_step_nonpos`,
  `Papers.arxiv_2207_05716.discreteEnergy_le_initial`,
  `Papers.arxiv_2207_05716.sum_discreteTemp_step_eq`,
  `Papers.arxiv_2207_05716.sum_discreteTemp_eq_initial`.
* `Papers.arxiv_2207_05716.gkLaplacianMatrix`, `Papers.arxiv_2207_05716.gkAqMatrix`,
  `Papers.arxiv_2207_05716.gkATMatrix`, `Papers.arxiv_2207_05716.gkMassB`,
  `Papers.arxiv_2207_05716.gkImplicitB`, `Papers.arxiv_2207_05716.gkImplicitC`,
  `Papers.arxiv_2207_05716.gkImplicitD`, `Papers.arxiv_2207_05716.gkPrintedC`,
  `Papers.arxiv_2207_05716.gkPrintedD`.
* `Papers.arxiv_2207_05716.posDef_gkMassB`, `Papers.arxiv_2207_05716.posDef_gkImplicitB`,
  `Papers.arxiv_2207_05716.isDiscreteSolution_iff_vectorial`,
  `Papers.arxiv_2207_05716.existsUnique_discreteSolution`.
* `Papers.arxiv_2207_05716.section6TempInit`,
  `Papers.arxiv_2207_05716.section6TempInit_sum_pos`,
  `Papers.arxiv_2207_05716.section6_gk_discrete_wellPosed`,
  `Papers.arxiv_2207_05716.section6_fourier_discrete_wellPosed`.

## Source correspondence

Anchored to `GK_model_V10.tex`:
* Section 5 (`lines 490–568`): , ,
  , ,
  , Theorem .
* Section 6 (`lines 572–674`): `\mathbf{L}`, `\mathbf{A}_q`, `\mathbf{A}_T`, `\mathbf{B}`,
  `\mathbf{C}`, `\mathbf{D}`, , , Case I.

## Formalization notes

See `Errata.lean` and `README.md` for compiling counterexamples regarding:
1. `< 0` vs `≤ 0` in Theorem  (line 531);
2. Omitted `j = 0` and `n = N + 1` indices in – (line 503);
3. Missing `Δt` in `\mathbf{C}` (line 617) and explicit `𝕋^{n-1}` in
   (lines 623–625).
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2207_05716

/-! ### 1. Spatial-Temporal Mesh and Discrete Equations (`Eq.num1`–`CIDiscretEqDiscret.Total.`) -/

/-- Uniform spatial step `Δx = l / (J + 1)`. -/
def meshDx (l : ℝ) (J : ℕ) : ℝ := l / ((J : ℝ) + 1)

theorem meshDx_def (l : ℝ) (J : ℕ) : meshDx l J = l / ((J : ℝ) + 1) := rfl

theorem meshDx_pos {l : ℝ} (hl : 0 < l) (J : ℕ) : 0 < meshDx l J := by
  rw [meshDx_def]; positivity

/-- Uniform temporal step `Δt = T_final / (N + 1)`. -/
def meshDt (tFinal : ℝ) (N : ℕ) : ℝ := tFinal / ((N : ℝ) + 1)

theorem meshDt_def (tFinal : ℝ) (N : ℕ) : meshDt tFinal N = tFinal / ((N : ℝ) + 1) := rfl

theorem meshDt_pos {tFinal : ℝ} (ht : 0 < tFinal) (N : ℕ) : 0 < meshDt tFinal N := by
  rw [meshDt_def]; positivity

/-- Discrete homogeneous Dirichlet boundary condition on the heat flux:
`q_0^n = q_{J+1}^n = 0` for all `n = 0, …, N + 1`. -/
def IsDiscreteBoundary {J N : ℕ} (q : Fin (N + 2) → Fin (J + 2) → ℝ) : Prop :=
  ∀ n : Fin (N + 2), q n 0 = 0 ∧ q n (Fin.last (J + 1)) = 0

theorem isDiscreteBoundary_iff {J N : ℕ} (q : Fin (N + 2) → Fin (J + 2) → ℝ) :
    IsDiscreteBoundary q ↔ ∀ n : Fin (N + 2), q n 0 = 0 ∧ q n (Fin.last (J + 1)) = 0 :=
  Iff.rfl

/-- Discrete initial data `T_j^0 = T_{0j}` (`j = 0, …, J`) and `q_j^0 = q_{0j}`
(`j = 0, …, J + 1`). -/
def IsDiscreteInitial {J N : ℕ} (T₀ : Fin (J + 1) → ℝ) (q₀ : Fin (J + 2) → ℝ)
    (T : Fin (N + 2) → Fin (J + 1) → ℝ) (q : Fin (N + 2) → Fin (J + 2) → ℝ) : Prop :=
  (∀ j : Fin (J + 1), T 0 j = T₀ j) ∧ (∀ j : Fin (J + 2), q 0 j = q₀ j)

theorem isDiscreteInitial_iff {J N : ℕ} (T₀ : Fin (J + 1) → ℝ) (q₀ : Fin (J + 2) → ℝ)
    (T : Fin (N + 2) → Fin (J + 1) → ℝ) (q : Fin (N + 2) → Fin (J + 2) → ℝ) :
    IsDiscreteInitial T₀ q₀ T q ↔
      (∀ j : Fin (J + 1), T 0 j = T₀ j) ∧ (∀ j : Fin (J + 2), q 0 j = q₀ j) :=
  Iff.rfl

/-- One implicit discrete energy-balance step across all cell indices
`j = 0, …, J`: `ρ c (T_j^n - T_j^{n-1}) / Δt + (q_{j+1}^n - q_j^n) / Δx = 0`. -/
def IsDiscreteTempStep (p : DiscreteGKParams) (dx dt : ℝ) {J : ℕ}
    (Tprev Tnext : Fin (J + 1) → ℝ) (qnext : Fin (J + 2) → ℝ) : Prop :=
  ∀ j : Fin (J + 1),
    p.ρ * p.c * ((Tnext j - Tprev j) / dt) + (qnext j.succ - qnext j.castSucc) / dx = 0

theorem isDiscreteTempStep_iff (p : DiscreteGKParams) (dx dt : ℝ) {J : ℕ}
    (Tprev Tnext : Fin (J + 1) → ℝ) (qnext : Fin (J + 2) → ℝ) :
    IsDiscreteTempStep p dx dt Tprev Tnext qnext ↔
      ∀ j : Fin (J + 1),
        p.ρ * p.c * ((Tnext j - Tprev j) / dt) + (qnext j.succ - qnext j.castSucc) / dx = 0 :=
  Iff.rfl

/-- One implicit discrete constitutive step across interior flux nodes
`j = 1, …, J` (indexed by `k : Fin J` at `k + 1`):
`τ_q (q_j^n - q_j^{n-1}) / Δt + q_j^n - μ² (q_{j+1}^n - 2 q_j^n + q_{j-1}^n) / Δx² +
  k (T_j^n - T_{j-1}^n) / Δx = 0`. -/
def IsDiscreteFluxStep (p : DiscreteGKParams) (dx dt : ℝ) {J : ℕ}
    (Tnext : Fin (J + 1) → ℝ) (qprev qnext : Fin (J + 2) → ℝ) : Prop :=
  ∀ j : Fin J,
    p.tauQ * ((qnext j.succ.castSucc - qprev j.succ.castSucc) / dt) + qnext j.succ.castSucc -
      p.muSq * ((qnext j.succ.succ - 2 * qnext j.succ.castSucc + qnext j.castSucc.castSucc) /
        dx ^ 2) + p.k * ((Tnext j.succ - Tnext j.castSucc) / dx) = 0

theorem isDiscreteFluxStep_iff (p : DiscreteGKParams) (dx dt : ℝ) {J : ℕ}
    (Tnext : Fin (J + 1) → ℝ) (qprev qnext : Fin (J + 2) → ℝ) :
    IsDiscreteFluxStep p dx dt Tnext qprev qnext ↔
      ∀ j : Fin J,
        p.tauQ * ((qnext j.succ.castSucc - qprev j.succ.castSucc) / dt) +
            qnext j.succ.castSucc -
          p.muSq * ((qnext j.succ.succ - 2 * qnext j.succ.castSucc + qnext j.castSucc.castSucc) /
            dx ^ 2) + p.k * ((Tnext j.succ - Tnext j.castSucc) / dx) = 0 :=
  Iff.rfl

/-- Full repaired implicit finite difference solution of
– for all `n = 1, …, N + 1` and
`j = 0, …, J` in the temperature balance. -/
def IsDiscreteSolution (p : DiscreteGKParams) {J N : ℕ} (dx dt : ℝ)
    (T : Fin (N + 2) → Fin (J + 1) → ℝ) (q : Fin (N + 2) → Fin (J + 2) → ℝ) : Prop :=
  IsDiscreteBoundary q ∧
    ∀ n : Fin (N + 1),
      IsDiscreteTempStep p dx dt (T n.castSucc) (T n.succ) (q n.succ) ∧
      IsDiscreteFluxStep p dx dt (T n.succ) (q n.castSucc) (q n.succ)

theorem isDiscreteSolution_iff (p : DiscreteGKParams) {J N : ℕ} (dx dt : ℝ)
    (T : Fin (N + 2) → Fin (J + 1) → ℝ) (q : Fin (N + 2) → Fin (J + 2) → ℝ) :
    IsDiscreteSolution p dx dt T q ↔
      IsDiscreteBoundary q ∧
        ∀ n : Fin (N + 1),
          IsDiscreteTempStep p dx dt (T n.castSucc) (T n.succ) (q n.succ) ∧
          IsDiscreteFluxStep p dx dt (T n.succ) (q n.castSucc) (q n.succ) :=
  Iff.rfl

/-- Literal printed index range from line 503 (`j = 1, …, J` and `n = 1, …, N`), recorded solely to
state the `README.md` (`Errata.lean`) counterexample showing why `j = 0` and `n = N + 1` are
required. -/
def IsPrintedDiscreteSolution (p : DiscreteGKParams) {J N : ℕ} (dx dt : ℝ)
    (T : Fin (N + 2) → Fin (J + 1) → ℝ) (q : Fin (N + 2) → Fin (J + 2) → ℝ) : Prop :=
  IsDiscreteBoundary q ∧
    ∀ n : Fin N,
      (∀ j : Fin J,
        p.ρ * p.c * ((T n.succ.castSucc j.succ - T n.castSucc.castSucc j.succ) / dt) +
          (q n.succ.castSucc j.succ.succ - q n.succ.castSucc j.succ.castSucc) / dx = 0) ∧
      IsDiscreteFluxStep p dx dt (T n.succ.castSucc) (q n.castSucc.castSucc) (q n.succ.castSucc)

theorem isPrintedDiscreteSolution_iff (p : DiscreteGKParams) {J N : ℕ} (dx dt : ℝ)
    (T : Fin (N + 2) → Fin (J + 1) → ℝ) (q : Fin (N + 2) → Fin (J + 2) → ℝ) :
    IsPrintedDiscreteSolution p dx dt T q ↔
      IsDiscreteBoundary q ∧
        ∀ n : Fin N,
          (∀ j : Fin J,
            p.ρ * p.c * ((T n.succ.castSucc j.succ - T n.castSucc.castSucc j.succ) / dt) +
              (q n.succ.castSucc j.succ.succ - q n.succ.castSucc j.succ.castSucc) / dx = 0) ∧
          IsDiscreteFluxStep p dx dt (T n.succ.castSucc) (q n.castSucc.castSucc)
            (q n.succ.castSucc) :=
  Iff.rfl

/-! ### 2. Discrete Energy and Dissipation Law (Theorem ) -/

/-- Discrete functional energy `\mathbf{E}^n` at time level `n`:
`ρ c (Δx / 2) ∑_{j=0}^J |T_j^n|² + (τ_q / k) (Δx / 2) ∑_{j=0}^J |q_j^n|²`. -/
def discreteEnergy (p : DiscreteGKParams) {J : ℕ} (dx : ℝ)
    (T : Fin (J + 1) → ℝ) (q : Fin (J + 2) → ℝ) : ℝ :=
  p.ρ * p.c * (dx / 2) * (∑ j : Fin (J + 1), T j ^ 2) +
    (p.tauQ / p.k) * (dx / 2) * (∑ j : Fin (J + 1), q j.castSucc ^ 2)

theorem discreteEnergy_def (p : DiscreteGKParams) {J : ℕ} (dx : ℝ)
    (T : Fin (J + 1) → ℝ) (q : Fin (J + 2) → ℝ) :
    discreteEnergy p dx T q =
      p.ρ * p.c * (dx / 2) * (∑ j : Fin (J + 1), T j ^ 2) +
        (p.tauQ / p.k) * (dx / 2) * (∑ j : Fin (J + 1), q j.castSucc ^ 2) := rfl

theorem discreteEnergy_nonneg (p : DiscreteGKParams) {J : ℕ} {dx : ℝ} (hdx : 0 ≤ dx)
    (T : Fin (J + 1) → ℝ) (q : Fin (J + 2) → ℝ) :
    0 ≤ discreteEnergy p dx T q := by
  rw [discreteEnergy_def]
  have hp1 : 0 ≤ p.ρ * p.c * (dx / 2) := mul_nonneg p.rho_mul_c_pos.le (by positivity)
  have hp2 : 0 ≤ (p.tauQ / p.k) * (dx / 2) :=
    mul_nonneg (div_nonneg p.tauQ_nonneg p.k_pos.le) (by positivity)
  exact add_nonneg (mul_nonneg hp1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg hp2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma young_backward_diff (a b : ℝ) : (a ^ 2 - b ^ 2) / 2 ≤ (a - b) * a := by
  nlinarith [sq_nonneg (a - b)]

private lemma sum_discrete_laplacian_mul {J : ℕ} (q : Fin (J + 2) → ℝ)
    (hq0 : q 0 = 0) (hqL : q (Fin.last (J + 1)) = 0) :
    -∑ j : Fin J, (q j.succ.succ - 2 * q j.succ.castSucc + q j.castSucc.castSucc) *
        q j.succ.castSucc =
      ∑ j : Fin (J + 1), (q j.succ - q j.castSucc) ^ 2 := by
  have hL : (∑ j : Fin J, (q j.succ.succ - q j.succ.castSucc) * q j.succ.castSucc) =
      ∑ j : Fin (J + 1), (q j.succ - q j.castSucc) * q j.castSucc := by
    rw [Fin.sum_univ_succ]
    simp [hq0]
  have hR : (∑ j : Fin J, (q j.succ.castSucc - q j.castSucc.castSucc) * q j.succ.castSucc) =
      ∑ j : Fin (J + 1), (q j.succ - q j.castSucc) * q j.succ := by
    rw [Fin.sum_univ_castSucc]
    simp [hqL]
  have hsplit : (∑ j : Fin J, (q j.succ.succ - 2 * q j.succ.castSucc + q j.castSucc.castSucc) *
      q j.succ.castSucc) =
      (∑ j : Fin J, (q j.succ.succ - q j.succ.castSucc) * q j.succ.castSucc) -
      (∑ j : Fin J, (q j.succ.castSucc - q j.castSucc.castSucc) * q j.succ.castSucc) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit, hL, hR]
  rw [neg_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma sum_discrete_ibp {J : ℕ} (T : Fin (J + 1) → ℝ) (q : Fin (J + 2) → ℝ)
    (hq0 : q 0 = 0) (hqL : q (Fin.last (J + 1)) = 0) :
    ∑ j : Fin J, (T j.succ - T j.castSucc) * q j.succ.castSucc =
      -∑ j : Fin (J + 1), T j * (q j.succ - q j.castSucc) := by
  have h1 : (∑ j : Fin J, T j.succ * q j.succ.castSucc) =
      ∑ j : Fin (J + 1), T j * q j.castSucc := by
    rw [Fin.sum_univ_succ]
    simp [hq0]
  have h2 : (∑ j : Fin J, T j.castSucc * q j.succ.castSucc) =
      ∑ j : Fin (J + 1), T j * q j.succ := by
    rw [Fin.sum_univ_castSucc]
    simp [hqL]
  have hsplit : (∑ j : Fin J, (T j.succ - T j.castSucc) * q j.succ.castSucc) =
      (∑ j : Fin J, T j.succ * q j.succ.castSucc) -
      (∑ j : Fin J, T j.castSucc * q j.succ.castSucc) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit, h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Discrete energy dissipation law** (Theorem , repaired):
for every `Δx, Δt > 0` and every full implicit solution `(T, q)` (`j = 0, …, J` in
and `n = 1, …, N + 1`),
`(\mathbf{E}^n - \mathbf{E}^{n-1}) / Δt ≤ -k⁻¹ Δx ∑_{j=0}^J (q_j^n)² -
  (μ² / k) Δx ∑_{j=0}^J ((q_{j+1}^n - q_j^n) / Δx)²`. -/
theorem discreteEnergy_step_le (p : DiscreteGKParams) {J N : ℕ} {dx dt : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) {T : Fin (N + 2) → Fin (J + 1) → ℝ}
    {q : Fin (N + 2) → Fin (J + 2) → ℝ} (hsol : IsDiscreteSolution p dx dt T q)
    (n : Fin (N + 1)) :
    (discreteEnergy p dx (T n.succ) (q n.succ) -
        discreteEnergy p dx (T n.castSucc) (q n.castSucc)) / dt ≤
      -(1 / p.k) * dx * (∑ j : Fin (J + 1), q n.succ j.castSucc ^ 2) -
        (p.muSq / p.k) * dx *
          (∑ j : Fin (J + 1), ((q n.succ j.succ - q n.succ j.castSucc) / dx) ^ 2) := by
  obtain ⟨hbc, hstep⟩ := hsol
  obtain ⟨hTstep, hqstep⟩ := hstep n
  have hq0_next : q n.succ 0 = 0 := (hbc n.succ).1
  have hqL_next : q n.succ (Fin.last (J + 1)) = 0 := (hbc n.succ).2
  have hT_eq : (∑ j : Fin (J + 1),
      (p.ρ * p.c * dx * ((T n.succ j - T n.castSucc j) / dt) * T n.succ j +
        (q n.succ j.succ - q n.succ j.castSucc) * T n.succ j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := hTstep j
    have hmul : dx * (p.ρ * p.c * ((T n.succ j - T n.castSucc j) / dt) +
        (q n.succ j.succ - q n.succ j.castSucc) / dx) = 0 := by rw [hj, mul_zero]
    have hdx_ne : dx ≠ 0 := hdx.ne'
    calc p.ρ * p.c * dx * ((T n.succ j - T n.castSucc j) / dt) * T n.succ j +
          (q n.succ j.succ - q n.succ j.castSucc) * T n.succ j
        = T n.succ j * (dx * (p.ρ * p.c * ((T n.succ j - T n.castSucc j) / dt) +
            (q n.succ j.succ - q n.succ j.castSucc) / dx)) := by field_simp [hdx_ne]
      _ = 0 := by rw [hmul, mul_zero]
  have hT_ineq : p.ρ * p.c * (dx / (2 * dt)) *
        ((∑ j : Fin (J + 1), T n.succ j ^ 2) - (∑ j : Fin (J + 1), T n.castSucc j ^ 2)) +
      ∑ j : Fin (J + 1), T n.succ j * (q n.succ j.succ - q n.succ j.castSucc) ≤ 0 := by
    have h1 : p.ρ * p.c * (dx / (2 * dt)) *
        ((∑ j : Fin (J + 1), T n.succ j ^ 2) - (∑ j : Fin (J + 1), T n.castSucc j ^ 2)) ≤
        ∑ j : Fin (J + 1), p.ρ * p.c * dx * ((T n.succ j - T n.castSucc j) / dt) * T n.succ j := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hy := young_backward_diff (T n.succ j) (T n.castSucc j)
      have hcoef : 0 ≤ p.ρ * p.c * dx / dt :=
        div_nonneg (mul_nonneg p.rho_mul_c_pos.le hdx.le) hdt.le
      calc p.ρ * p.c * (dx / (2 * dt)) * (T n.succ j ^ 2 - T n.castSucc j ^ 2)
          = (p.ρ * p.c * dx / dt) * ((T n.succ j ^ 2 - T n.castSucc j ^ 2) / 2) := by ring
        _ ≤ (p.ρ * p.c * dx / dt) * ((T n.succ j - T n.castSucc j) * T n.succ j) :=
            mul_le_mul_of_nonneg_left hy hcoef
        _ = p.ρ * p.c * dx * ((T n.succ j - T n.castSucc j) / dt) * T n.succ j := by ring
    have h2 : ∑ j : Fin (J + 1), T n.succ j * (q n.succ j.succ - q n.succ j.castSucc) =
        ∑ j : Fin (J + 1), (q n.succ j.succ - q n.succ j.castSucc) * T n.succ j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [Finset.sum_add_distrib] at hT_eq
    linarith [h1, h2, hT_eq]
  have hq_eq : ∑ j : Fin J,
      ((p.tauQ / p.k) * dx * ((q n.succ j.succ.castSucc - q n.castSucc j.succ.castSucc) / dt) *
          q n.succ j.succ.castSucc +
        (dx / p.k) * q n.succ j.succ.castSucc ^ 2 -
        (p.muSq / p.k) / dx *
          (q n.succ j.succ.succ - 2 * q n.succ j.succ.castSucc + q n.succ j.castSucc.castSucc) *
          q n.succ j.succ.castSucc +
        (T n.succ j.succ - T n.succ j.castSucc) * q n.succ j.succ.castSucc) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := hqstep j
    have hk_ne : p.k ≠ 0 := p.k_pos.ne'
    have hdx_ne : dx ≠ 0 := hdx.ne'
    have hmul : (dx / p.k) * q n.succ j.succ.castSucc *
        (p.tauQ * ((q n.succ j.succ.castSucc - q n.castSucc j.succ.castSucc) / dt) +
            q n.succ j.succ.castSucc -
          p.muSq * ((q n.succ j.succ.succ - 2 * q n.succ j.succ.castSucc +
              q n.succ j.castSucc.castSucc) / dx ^ 2) +
          p.k * ((T n.succ j.succ - T n.succ j.castSucc) / dx)) = 0 := by
      rw [hj, mul_zero]
    calc (p.tauQ / p.k) * dx * ((q n.succ j.succ.castSucc - q n.castSucc j.succ.castSucc) / dt) *
            q n.succ j.succ.castSucc +
          (dx / p.k) * q n.succ j.succ.castSucc ^ 2 -
          (p.muSq / p.k) / dx *
            (q n.succ j.succ.succ - 2 * q n.succ j.succ.castSucc + q n.succ j.castSucc.castSucc) *
            q n.succ j.succ.castSucc +
          (T n.succ j.succ - T n.succ j.castSucc) * q n.succ j.succ.castSucc
        = (dx / p.k) * q n.succ j.succ.castSucc *
            (p.tauQ * ((q n.succ j.succ.castSucc - q n.castSucc j.succ.castSucc) / dt) +
                q n.succ j.succ.castSucc -
              p.muSq * ((q n.succ j.succ.succ - 2 * q n.succ j.succ.castSucc +
                  q n.succ j.castSucc.castSucc) / dx ^ 2) +
              p.k * ((T n.succ j.succ - T n.succ j.castSucc) / dx)) := by
            field_simp [hk_ne, hdx_ne]
      _ = 0 := hmul
  have hq_norm_sum : ∑ j : Fin J, q n.succ j.succ.castSucc ^ 2 =
      ∑ j : Fin (J + 1), q n.succ j.castSucc ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp [hq0_next]
  have hq_diff_bound : (p.tauQ / p.k) * (dx / (2 * dt)) *
        ((∑ j : Fin (J + 1), q n.succ j.castSucc ^ 2) -
          (∑ j : Fin (J + 1), q n.castSucc j.castSucc ^ 2)) ≤
      ∑ j : Fin J, (p.tauQ / p.k) * dx *
        ((q n.succ j.succ.castSucc - q n.castSucc j.succ.castSucc) / dt) *
        q n.succ j.succ.castSucc := by
    have h0 : ∑ j : Fin J, (q n.succ j.succ.castSucc ^ 2 - q n.castSucc j.succ.castSucc ^ 2) =
        (∑ j : Fin (J + 1), q n.succ j.castSucc ^ 2) -
          (∑ j : Fin (J + 1), q n.castSucc j.castSucc ^ 2) := by
      rw [Finset.sum_sub_distrib]
      have ha : ∑ j : Fin J, q n.succ j.succ.castSucc ^ 2 =
          ∑ j : Fin (J + 1), q n.succ j.castSucc ^ 2 := hq_norm_sum
      have hb : ∑ j : Fin J, q n.castSucc j.succ.castSucc ^ 2 =
          ∑ j : Fin (J + 1), q n.castSucc j.castSucc ^ 2 := by
        rw [Fin.sum_univ_succ]
        simp [(hbc n.castSucc).1]
      rw [ha, hb]
    rw [← h0, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hy := young_backward_diff (q n.succ j.succ.castSucc) (q n.castSucc j.succ.castSucc)
    have hcoef : 0 ≤ (p.tauQ / p.k) * dx / dt :=
      div_nonneg (mul_nonneg (div_nonneg p.tauQ_nonneg p.k_pos.le) hdx.le) hdt.le
    calc (p.tauQ / p.k) * (dx / (2 * dt)) *
          (q n.succ j.succ.castSucc ^ 2 - q n.castSucc j.succ.castSucc ^ 2)
        = ((p.tauQ / p.k) * dx / dt) *
            ((q n.succ j.succ.castSucc ^ 2 - q n.castSucc j.succ.castSucc ^ 2) / 2) := by ring
      _ ≤ ((p.tauQ / p.k) * dx / dt) *
            ((q n.succ j.succ.castSucc - q n.castSucc j.succ.castSucc) *
              q n.succ j.succ.castSucc) := mul_le_mul_of_nonneg_left hy hcoef
      _ = (p.tauQ / p.k) * dx * ((q n.succ j.succ.castSucc - q n.castSucc j.succ.castSucc) / dt) *
            q n.succ j.succ.castSucc := by ring
  have hlap := sum_discrete_laplacian_mul (q n.succ) hq0_next hqL_next
  have hibp := sum_discrete_ibp (T n.succ) (q n.succ) hq0_next hqL_next
  have hq_exp : (∑ j : Fin J,
      ((p.tauQ / p.k) * dx * ((q n.succ j.succ.castSucc - q n.castSucc j.succ.castSucc) / dt) *
          q n.succ j.succ.castSucc +
        (dx / p.k) * q n.succ j.succ.castSucc ^ 2 -
        (p.muSq / p.k) / dx *
          (q n.succ j.succ.succ - 2 * q n.succ j.succ.castSucc + q n.succ j.castSucc.castSucc) *
          q n.succ j.succ.castSucc +
        (T n.succ j.succ - T n.succ j.castSucc) * q n.succ j.succ.castSucc)) =
      (∑ j : Fin J, (p.tauQ / p.k) * dx *
          ((q n.succ j.succ.castSucc - q n.castSucc j.succ.castSucc) / dt) *
          q n.succ j.succ.castSucc) +
        (dx / p.k) * (∑ j : Fin (J + 1), q n.succ j.castSucc ^ 2) +
        ((p.muSq / p.k) / dx) * (∑ j : Fin (J + 1), (q n.succ j.succ - q n.succ j.castSucc) ^ 2) -
        ∑ j : Fin (J + 1), T n.succ j * (q n.succ j.succ - q n.succ j.castSucc) := by
    have hsplit : ∀ j : Fin J,
        (p.tauQ / p.k) * dx * ((q n.succ j.succ.castSucc - q n.castSucc j.succ.castSucc) / dt) *
            q n.succ j.succ.castSucc +
          (dx / p.k) * q n.succ j.succ.castSucc ^ 2 -
          (p.muSq / p.k) / dx *
            (q n.succ j.succ.succ - 2 * q n.succ j.succ.castSucc + q n.succ j.castSucc.castSucc) *
            q n.succ j.succ.castSucc +
          (T n.succ j.succ - T n.succ j.castSucc) * q n.succ j.succ.castSucc =
        ((p.tauQ / p.k) * dx * ((q n.succ j.succ.castSucc - q n.castSucc j.succ.castSucc) / dt) *
            q n.succ j.succ.castSucc +
          (dx / p.k) * q n.succ j.succ.castSucc ^ 2) +
          ((p.muSq / p.k) / dx) * (-(q n.succ j.succ.succ - 2 * q n.succ j.succ.castSucc +
            q n.succ j.castSucc.castSucc) * q n.succ j.succ.castSucc) +
          (T n.succ j.succ - T n.succ j.castSucc) * q n.succ j.succ.castSucc := fun _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlap' : ∑ x : Fin J, -(q n.succ x.succ.succ - 2 * q n.succ x.succ.castSucc +
          q n.succ x.castSucc.castSucc) * q n.succ x.succ.castSucc =
        ∑ j : Fin (J + 1), (q n.succ j.succ - q n.succ j.castSucc) ^ 2 := by
      simpa only [neg_mul, Finset.sum_neg_distrib] using hlap
    rw [hq_norm_sum, hlap', hibp]
    ring
  have hdiv_rewrite : (discreteEnergy p dx (T n.succ) (q n.succ) -
        discreteEnergy p dx (T n.castSucc) (q n.castSucc)) / dt =
      p.ρ * p.c * (dx / (2 * dt)) *
        ((∑ j : Fin (J + 1), T n.succ j ^ 2) - (∑ j : Fin (J + 1), T n.castSucc j ^ 2)) +
      (p.tauQ / p.k) * (dx / (2 * dt)) *
        ((∑ j : Fin (J + 1), q n.succ j.castSucc ^ 2) -
          (∑ j : Fin (J + 1), q n.castSucc j.castSucc ^ 2)) := by
    simp only [discreteEnergy_def]
    ring
  have hrhs_rewrite : -(1 / p.k) * dx * (∑ j : Fin (J + 1), q n.succ j.castSucc ^ 2) -
        (p.muSq / p.k) * dx *
          (∑ j : Fin (J + 1), ((q n.succ j.succ - q n.succ j.castSucc) / dx) ^ 2) =
      -((dx / p.k) * (∑ j : Fin (J + 1), q n.succ j.castSucc ^ 2) +
        ((p.muSq / p.k) / dx) *
          (∑ j : Fin (J + 1), (q n.succ j.succ - q n.succ j.castSucc) ^ 2)) := by
    have hsum_div : (∑ j : Fin (J + 1), ((q n.succ j.succ - q n.succ j.castSucc) / dx) ^ 2) =
        (∑ j : Fin (J + 1), (q n.succ j.succ - q n.succ j.castSucc) ^ 2) / dx ^ 2 := by
      simp_rw [div_pow, ← Finset.sum_div]
    rw [hsum_div]
    have hdx_ne : dx ≠ 0 := hdx.ne'
    field_simp [hdx_ne]
    ring
  rw [hdiv_rewrite, hrhs_rewrite]
  linarith [hT_ineq, hq_diff_bound, hq_eq, hq_exp]

/-- Nonpositivity of the discrete energy increment for all `Δx, Δt > 0`. -/
theorem discreteEnergy_step_nonpos (p : DiscreteGKParams) {J N : ℕ} {dx dt : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) {T : Fin (N + 2) → Fin (J + 1) → ℝ}
    {q : Fin (N + 2) → Fin (J + 2) → ℝ} (hsol : IsDiscreteSolution p dx dt T q)
    (n : Fin (N + 1)) :
    discreteEnergy p dx (T n.succ) (q n.succ) ≤
      discreteEnergy p dx (T n.castSucc) (q n.castSucc) := by
  have hle := discreteEnergy_step_le p hdx hdt hsol n
  have hk_pos : 0 < p.k := p.k_pos
  have hmu_nonneg : 0 ≤ p.muSq := p.muSq_nonneg
  have hrhs : -(1 / p.k) * dx * (∑ j : Fin (J + 1), q n.succ j.castSucc ^ 2) -
      (p.muSq / p.k) * dx *
        (∑ j : Fin (J + 1), ((q n.succ j.succ - q n.succ j.castSucc) / dx) ^ 2) ≤ 0 := by
    have h1 : 0 ≤ (1 / p.k) * dx * (∑ j : Fin (J + 1), q n.succ j.castSucc ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 : 0 ≤ (p.muSq / p.k) * dx *
        (∑ j : Fin (J + 1), ((q n.succ j.succ - q n.succ j.castSucc) / dx) ^ 2) :=
      mul_nonneg (mul_nonneg (div_nonneg hmu_nonneg hk_pos.le) hdx.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hdiv : (discreteEnergy p dx (T n.succ) (q n.succ) -
      discreteEnergy p dx (T n.castSucc) (q n.castSucc)) / dt ≤ 0 := hle.trans hrhs
  have hsub : discreteEnergy p dx (T n.succ) (q n.succ) -
      discreteEnergy p dx (T n.castSucc) (q n.castSucc) ≤ 0 := by
    simpa [zero_mul] using (div_le_iff₀ hdt).mp hdiv
  linarith

/-- Energy stability `\mathbf{E}^n ≤ \mathbf{E}^0` for all `n = 0, …, N + 1`
(Theorem ). -/
theorem discreteEnergy_le_initial (p : DiscreteGKParams) {J N : ℕ} {dx dt : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) {T : Fin (N + 2) → Fin (J + 1) → ℝ}
    {q : Fin (N + 2) → Fin (J + 2) → ℝ} (hsol : IsDiscreteSolution p dx dt T q)
    (n : Fin (N + 2)) :
    discreteEnergy p dx (T n) (q n) ≤ discreteEnergy p dx (T 0) (q 0) := by
  rcases n with ⟨k, hk⟩
  induction k with
  | zero => exact le_rfl
  | succ m ih =>
    have hstep := discreteEnergy_step_nonpos p hdx hdt hsol ⟨m, by omega⟩
    exact hstep.trans (ih (by omega))

/-- One-step discrete thermal-mass conservation under adiabatic boundary conditions
`q_0 = q_{J+1} = 0`: the spatial sum `∑_{j=0}^J T_j` is preserved across each implicit
energy-balance step. -/
theorem sum_discreteTemp_step_eq (p : DiscreteGKParams) {J : ℕ} {dx dt : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) {Tprev Tnext : Fin (J + 1) → ℝ}
    {qnext : Fin (J + 2) → ℝ} (hq0 : qnext 0 = 0) (hqL : qnext (Fin.last (J + 1)) = 0)
    (hstep : IsDiscreteTempStep p dx dt Tprev Tnext qnext) :
    ∑ j : Fin (J + 1), Tnext j = ∑ j : Fin (J + 1), Tprev j := by
  have htele : ∑ j : Fin (J + 1), (qnext j.succ - qnext j.castSucc) = 0 := by
    have hs1 : ∑ i : Fin (J + 2), qnext i = qnext 0 + ∑ j : Fin (J + 1), qnext j.succ :=
      Fin.sum_univ_succ qnext
    have hs2 : ∑ i : Fin (J + 2), qnext i =
        (∑ j : Fin (J + 1), qnext j.castSucc) + qnext (Fin.last (J + 1)) :=
      Fin.sum_univ_castSucc qnext
    rw [Finset.sum_sub_distrib]
    linarith [hs1, hs2, hq0, hqL]
  have hdx_ne : dx ≠ 0 := hdx.ne'
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have hsum : ∑ j : Fin (J + 1),
      (p.ρ * p.c * dx * (Tnext j - Tprev j) + dt * (qnext j.succ - qnext j.castSucc)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := hstep j
    have hmul : dt * dx * (p.ρ * p.c * ((Tnext j - Tprev j) / dt) +
        (qnext j.succ - qnext j.castSucc) / dx) = 0 := by rw [hj, mul_zero]
    have hcalc : dt * dx * (p.ρ * p.c * ((Tnext j - Tprev j) / dt) +
        (qnext j.succ - qnext j.castSucc) / dx) =
        p.ρ * p.c * dx * (Tnext j - Tprev j) + dt * (qnext j.succ - qnext j.castSucc) := by
      field_simp [hdx_ne, hdt_ne]
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htele, mul_zero, add_zero,
    Finset.sum_sub_distrib] at hsum
  have hcoef : p.ρ * p.c * dx ≠ 0 := mul_ne_zero p.rho_mul_c_pos.ne' hdx_ne
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hcoef)

/-- Discrete thermal-mass conservation across all time levels `n = 0, …, N + 1`:
adiabatic boundary conditions preserve the total discrete internal energy content
`∑_{j=0}^J T_j^n = ∑_{j=0}^J T_j^0`. -/
theorem sum_discreteTemp_eq_initial (p : DiscreteGKParams) {J N : ℕ} {dx dt : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) {T : Fin (N + 2) → Fin (J + 1) → ℝ}
    {q : Fin (N + 2) → Fin (J + 2) → ℝ} (hsol : IsDiscreteSolution p dx dt T q)
    (n : Fin (N + 2)) :
    ∑ j : Fin (J + 1), T n j = ∑ j : Fin (J + 1), T 0 j := by
  rcases n with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ m ih =>
    have hbc := hsol.1 ⟨m + 1, hk⟩
    have hstep := (hsol.2 ⟨m, by omega⟩).1
    have heq := sum_discreteTemp_step_eq p hdx hdt hbc.1 hbc.2 hstep
    exact heq.trans (ih (by omega))

/-! ### 3. Section 6 Vectorial Matrix Reformulation -/

/-- The `J × J` tridiagonal discrete Dirichlet Laplacian matrix `\mathbf{L} = -T_J` (`2` on
sub/super-diagonals `1`, `-2` on diagonal). -/
def gkLaplacianMatrix (J : ℕ) : Matrix (Fin J) (Fin J) ℝ :=
  -Matrix.poissonTridiag J

theorem gkLaplacianMatrix_def (J : ℕ) :
    gkLaplacianMatrix J = -Matrix.poissonTridiag J := rfl

@[simp, grind =]
theorem gkLaplacianMatrix_apply (J : ℕ) (i j : Fin J) :
    gkLaplacianMatrix J i j =
      if i.1 = j.1 then -2
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
      else 0 := by
  simp only [gkLaplacianMatrix_def, Matrix.neg_apply, Matrix.poissonTridiag_apply]
  split_ifs <;> norm_num

/-- The `(J + 1) × J` forward-difference trapezoidal matrix `\mathbf{A}_q` (Section 6, line 598). -/
def gkAqMatrix (J : ℕ) : Matrix (Fin (J + 1)) (Fin J) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else if i.1 = j.1 + 1 then -1 else 0

theorem gkAqMatrix_def (J : ℕ) :
    gkAqMatrix J = Matrix.of fun i j ↦
      if i.1 = j.1 then 1 else if i.1 = j.1 + 1 then -1 else 0 := rfl

@[simp, grind =]
theorem gkAqMatrix_apply (J : ℕ) (i : Fin (J + 1)) (j : Fin J) :
    gkAqMatrix J i j = if i.1 = j.1 then 1 else if i.1 = j.1 + 1 then -1 else 0 := rfl

/-- The `J × (J + 1)` backward-difference trapezoidal matrix `\mathbf{A}_T`
(Section 6, line 606). -/
def gkATMatrix (J : ℕ) : Matrix (Fin J) (Fin (J + 1)) ℝ :=
  Matrix.of fun i j ↦ if j.1 = i.1 then -1 else if j.1 = i.1 + 1 then 1 else 0

theorem gkATMatrix_def (J : ℕ) :
    gkATMatrix J = Matrix.of fun i j ↦
      if j.1 = i.1 then -1 else if j.1 = i.1 + 1 then 1 else 0 := rfl

@[simp, grind =]
theorem gkATMatrix_apply (J : ℕ) (i : Fin J) (j : Fin (J + 1)) :
    gkATMatrix J i j = if j.1 = i.1 then -1 else if j.1 = i.1 + 1 then 1 else 0 := rfl

/-- Skew-transpose identity `\mathbf{A}_T = -\mathbf{A}_q^\top`. -/
theorem gkATMatrix_eq_neg_transpose (J : ℕ) :
    gkATMatrix J = -(gkAqMatrix J)ᵀ := by
  ext i j
  simp only [gkATMatrix_apply, Matrix.neg_apply, Matrix.transpose_apply, gkAqMatrix_apply]
  by_cases h1 : j.1 = i.1
  · simp [h1]
  · by_cases h2 : j.1 = i.1 + 1
    · simp [h2]
    · simp [h1, h2]

/-- Matrix factorization `\mathbf{A}_T \mathbf{A}_q = \mathbf{L}`. -/
theorem gkATMatrix_mul_gkAqMatrix (J : ℕ) :
    gkATMatrix J * gkAqMatrix J = gkLaplacianMatrix J := by
  ext i j
  rw [Matrix.mul_apply, gkLaplacianMatrix_apply]
  have hcol : ∀ r : Fin (J + 1), gkATMatrix J i r * gkAqMatrix J r j =
      (if r.1 = i.1 then -1 else if r.1 = i.1 + 1 then 1 else 0) *
        (if r.1 = j.1 then 1 else if r.1 = j.1 + 1 then -1 else 0) := fun r ↦ by
    simp only [gkATMatrix_apply, gkAqMatrix_apply]
  simp_rw [hcol]
  have hsum : (∑ r : Fin (J + 1),
      ((if r.1 = i.1 then (-1 : ℝ) else if r.1 = i.1 + 1 then 1 else 0) *
        (if r.1 = j.1 then 1 else if r.1 = j.1 + 1 then -1 else 0))) =
      (if i.1 = j.1 then (-1 : ℝ) else if i.1 = j.1 + 1 then 1 else 0) +
      (if i.1 + 1 = j.1 then 1 else if i.1 + 1 = j.1 + 1 then -1 else 0) := by
    let f : Fin (J + 1) → ℝ := fun r ↦
      (if r.1 = i.1 then (-1 : ℝ) else if r.1 = i.1 + 1 then 1 else 0) *
        (if r.1 = j.1 then 1 else if r.1 = j.1 + 1 then -1 else 0)
    have hzero : ∀ r : Fin (J + 1), r ≠ i.castSucc → r ≠ i.succ → f r = 0 := fun r hr1 hr2 ↦ by
      have h1 : r.1 ≠ i.1 := fun h ↦ hr1 (Fin.ext h)
      have h2 : r.1 ≠ i.1 + 1 := fun h ↦ hr2 (Fin.ext h)
      simp [f, h1, h2]
    have hne : i.castSucc ≠ i.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    calc ∑ r : Fin (J + 1), f r
        = f i.castSucc + f i.succ := by
          rw [← Finset.add_sum_erase _ f (Finset.mem_univ i.castSucc),
            ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i.succ⟩),
            Finset.sum_eq_zero (fun r hr ↦ by
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr
              exact hzero r hr.2 hr.1),
            add_zero]
      _ = (if i.1 = j.1 then (-1 : ℝ) else if i.1 = j.1 + 1 then 1 else 0) +
            (if i.1 + 1 = j.1 then 1 else if i.1 + 1 = j.1 + 1 then -1 else 0) := by
          simp only [f, Fin.val_castSucc, Fin.val_succ, ↓reduceIte, neg_mul, one_mul,
            show i.1 + 1 ≠ i.1 by omega]
          split_ifs <;> norm_num
  refine hsum.trans ?_
  by_cases h1 : i.1 = j.1
  · simp [h1]; norm_num
  · by_cases h2 : i.1 + 1 = j.1
    · have : i.1 ≠ j.1 + 1 := by omega
      simp [h1, h2, this]
    · by_cases h3 : j.1 + 1 = i.1
      · have h3' : i.1 = j.1 + 1 := h3.symm
        have h4 : i.1 + 1 ≠ j.1 := by omega
        have h5 : i.1 + 1 ≠ j.1 + 1 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_left_iff.mpr fun h ↦ absurd h3' h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          ite_eq_right_iff.mpr fun h ↦ absurd h h5,
          add_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr h3) h]
      · have h3' : i.1 ≠ j.1 + 1 := fun h ↦ h3 h.symm
        simp [h1, h2, h3, h3']

/-- Action of `gkAqMatrix J` on `ℚ ∈ ℝ^J` equals the forward difference `(q_{j+1} - q_j)` when
`q_0 = q_{J+1} = 0`. -/
theorem gkAqMatrix_mulVec_apply {J : ℕ} (q : Fin (J + 2) → ℝ)
    (hq0 : q 0 = 0) (hqL : q (Fin.last (J + 1)) = 0) (i : Fin (J + 1)) :
    (gkAqMatrix J *ᵥ (fun j : Fin J ↦ q j.succ.castSucc)) i = q i.succ - q i.castSucc := by
  rw [Matrix.mulVec, dotProduct]
  let f : Fin J → ℝ := fun j ↦ gkAqMatrix J i j * q j.succ.castSucc
  rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hipos
  · have hi_eq : i = 0 := Fin.ext hi0.symm
    subst hi_eq
    cases J with
    | zero =>
      have h0L : (0 : Fin 1).succ = Fin.last 1 := rfl
      have h0c : (0 : Fin 1).castSucc = 0 := rfl
      rw [h0L, hqL, h0c, hq0, sub_self]
      simp
    | succ J' =>
      have hf : ∀ j : Fin (J' + 1), j ≠ 0 → f j = 0 := fun j hj ↦ by
        have hjv : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [f, gkAqMatrix_apply, hjv.symm]
      have h0c : Fin.castSucc (0 : Fin (J' + 2)) = 0 := rfl
      rw [Finset.sum_eq_single 0 (fun j _ hj ↦ hf j hj) (by simp), h0c, hq0, sub_zero]
      simp [f, gkAqMatrix_apply]
  · have hiprev : i.1 - 1 < J := by omega
    let iPrev : Fin J := ⟨i.1 - 1, hiprev⟩
    by_cases hiJ : i.1 < J
    · let iCurr : Fin J := ⟨i.1, hiJ⟩
      have hne : iCurr ≠ iPrev := by
        intro h
        have hv := congrArg Fin.val h
        simp [iCurr, iPrev] at hv
        omega
      have hf : ∀ j : Fin J, j ≠ iCurr → j ≠ iPrev → f j = 0 := fun j hj1 hj2 ↦ by
        have hv1 : i.1 ≠ j.1 := fun h ↦ hj1 (Fin.ext h.symm)
        have hv2 : i.1 ≠ j.1 + 1 := fun h ↦ hj2 (Fin.ext (by
          change j.1 = i.1 - 1
          omega))
        simp [f, gkAqMatrix_apply, hv1, hv2]
      calc ∑ j : Fin J, f j
          = f iCurr + f iPrev := by
            rw [← Finset.add_sum_erase _ f (Finset.mem_univ iCurr),
              ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ iPrev⟩),
              Finset.sum_eq_zero (fun j hj ↦ by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
                exact hf j hj.2 hj.1),
              add_zero]
        _ = q i.succ - q i.castSucc := by
            have h1 : f iCurr = q i.succ := by
              have hidx : iCurr.succ.castSucc = i.succ := Fin.ext (by simp [iCurr])
              simp [f, gkAqMatrix_apply, iCurr]
            have h2 : f iPrev = -q i.castSucc := by
              have hidx : iPrev.succ.castSucc = i.castSucc := Fin.ext (by simp [iPrev]; omega)
              have hneq : i.1 ≠ iPrev.1 := by simp [iPrev]; omega
              have heq1 : i.1 = iPrev.1 + 1 := by simp [iPrev]; omega
              dsimp only [f]
              rw [gkAqMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hneq,
                ite_eq_left_iff.mpr fun h ↦ absurd heq1 h, hidx]
              ring
            rw [h1, h2]
            ring
    · have hi_eq : i.1 = J := by omega
      have hL_eq : i.succ = Fin.last (J + 1) := Fin.ext (by simp [hi_eq])
      have hf : ∀ j : Fin J, j ≠ iPrev → f j = 0 := fun j hj ↦ by
        have hv1 : i.1 ≠ j.1 := by omega
        have hv2 : i.1 ≠ j.1 + 1 := fun h ↦ hj (Fin.ext (by
          change j.1 = i.1 - 1
          omega))
        simp [f, gkAqMatrix_apply, hv1, hv2]
      rw [Finset.sum_eq_single iPrev (fun j _ hj ↦ hf j hj) (by simp), hL_eq, hqL, zero_sub]
      have hidx : iPrev.succ.castSucc = i.castSucc := Fin.ext (by simp [iPrev]; omega)
      have hneq : i.1 ≠ iPrev.1 := by simp [iPrev]; omega
      have heq1 : i.1 = iPrev.1 + 1 := by simp [iPrev]; omega
      dsimp only [f]
      rw [gkAqMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hneq,
        ite_eq_left_iff.mpr fun h ↦ absurd heq1 h, hidx]
      ring

/-- Action of `gkATMatrix J` on `T ∈ ℝ^{J+1}` equals `(T_{j+1} - T_j)`. -/
theorem gkATMatrix_mulVec_apply {J : ℕ} (T : Fin (J + 1) → ℝ) (i : Fin J) :
    (gkATMatrix J *ᵥ T) i = T i.succ - T i.castSucc := by
  rw [Matrix.mulVec, dotProduct]
  let f : Fin (J + 1) → ℝ := fun j ↦ gkATMatrix J i j * T j
  have hne : i.succ ≠ i.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have hf : ∀ j : Fin (J + 1), j ≠ i.succ → j ≠ i.castSucc → f j = 0 := fun j hj1 hj2 ↦ by
    have hv1 : j.1 ≠ i.1 := fun h ↦ hj2 (Fin.ext h)
    have hv2 : j.1 ≠ i.1 + 1 := fun h ↦ hj1 (Fin.ext h)
    simp [f, gkATMatrix_apply, hv1, hv2]
  calc ∑ j : Fin (J + 1), f j
      = f i.succ + f i.castSucc := by
        rw [← Finset.add_sum_erase _ f (Finset.mem_univ i.succ),
          ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i.castSucc⟩),
          Finset.sum_eq_zero (fun j hj ↦ by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
            exact hf j hj.2 hj.1),
          add_zero]
    _ = T i.succ - T i.castSucc := by
        have h1 : f i.succ = T i.succ := by
          simp [f, gkATMatrix_apply]
        have h2 : f i.castSucc = -T i.castSucc := by
          simp [f, gkATMatrix_apply]
        rw [h1, h2]
        ring

/-- Action of `gkLaplacianMatrix J` on interior flux vector equals the discrete second difference
`q_{j+2} - 2 q_{j+1} + q_j` when `q_0 = q_{J+1} = 0`. -/
theorem gkLaplacianMatrix_mulVec_apply {J : ℕ} (q : Fin (J + 2) → ℝ)
    (hq0 : q 0 = 0) (hqL : q (Fin.last (J + 1)) = 0) (i : Fin J) :
    (gkLaplacianMatrix J *ᵥ (fun j : Fin J ↦ q j.succ.castSucc)) i =
      q i.succ.succ - 2 * q i.succ.castSucc + q i.castSucc.castSucc := by
  rw [← gkATMatrix_mul_gkAqMatrix, ← Matrix.mulVec_mulVec, gkATMatrix_mulVec_apply,
    gkAqMatrix_mulVec_apply q hq0 hqL, gkAqMatrix_mulVec_apply q hq0 hqL]
  have h1 : (i.succ : Fin (J + 1)).succ = i.succ.succ := rfl
  have h2 : (i.succ : Fin (J + 1)).castSucc = i.succ.castSucc := rfl
  have h3 : (i.castSucc : Fin (J + 1)).succ = i.succ.castSucc := rfl
  have h4 : (i.castSucc : Fin (J + 1)).castSucc = i.castSucc.castSucc := rfl
  rw [h1, h2, h3, h4]
  ring

/-- The Section 6 mass matrix `\mathbf{B} := \mathbf{I}_J - \frac{\mu^2}{\tau_q + \Delta t}
\frac{\Delta t}{\Delta x^2} \mathbf{L}` (line 617). -/
def gkMassB (p : DiscreteGKParams) (dx dt : ℝ) (J : ℕ) : Matrix (Fin J) (Fin J) ℝ :=
  1 - (p.muSq / (p.tauQ + dt) * (dt / dx ^ 2)) • gkLaplacianMatrix J

theorem gkMassB_def (p : DiscreteGKParams) (dx dt : ℝ) (J : ℕ) :
    gkMassB p dx dt J =
      1 - (p.muSq / (p.tauQ + dt) * (dt / dx ^ 2)) • gkLaplacianMatrix J := rfl

/-- The implicit Schur-complement mass matrix `\widetilde{\mathbf{B}}` solving
– simultaneously:
`\widetilde{\mathbf{B}} := \mathbf{I}_J - \frac{\mu^2 + k \Delta t / (\rho c)}{\tau_q + \Delta t}
\frac{\Delta t}{\Delta x^2} \mathbf{L}`. -/
def gkImplicitB (p : DiscreteGKParams) (dx dt : ℝ) (J : ℕ) : Matrix (Fin J) (Fin J) ℝ :=
  1 - ((p.muSq + p.k * dt / (p.ρ * p.c)) / (p.tauQ + dt) * (dt / dx ^ 2)) • gkLaplacianMatrix J

theorem gkImplicitB_def (p : DiscreteGKParams) (dx dt : ℝ) (J : ℕ) :
    gkImplicitB p dx dt J =
      1 - ((p.muSq + p.k * dt / (p.ρ * p.c)) / (p.tauQ + dt) * (dt / dx ^ 2)) •
        gkLaplacianMatrix J := rfl

/-- The corrected implicit temperature update matrix `\widetilde{\mathbf{C}}` using
`\widetilde{\mathbf{B}}^{-1}` and the dimensionally consistent `\Delta t^2 / \Delta x^2` factor. -/
def gkImplicitC (p : DiscreteGKParams) (dx dt : ℝ) (J : ℕ) :
    Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
  1 + (p.k / (p.ρ * p.c * (p.tauQ + dt)) * (dt ^ 2 / dx ^ 2)) •
    (gkAqMatrix J * (gkImplicitB p dx dt J)⁻¹ * gkATMatrix J)

theorem gkImplicitC_def (p : DiscreteGKParams) (dx dt : ℝ) (J : ℕ) :
    gkImplicitC p dx dt J =
      1 + (p.k / (p.ρ * p.c * (p.tauQ + dt)) * (dt ^ 2 / dx ^ 2)) •
        (gkAqMatrix J * (gkImplicitB p dx dt J)⁻¹ * gkATMatrix J) := rfl

/-- The corrected flux-to-temperature coupling matrix
`\widetilde{\mathbf{D}} := \mathbf{A}_q \widetilde{\mathbf{B}}^{-1}`. -/
def gkImplicitD (p : DiscreteGKParams) (dx dt : ℝ) (J : ℕ) : Matrix (Fin (J + 1)) (Fin J) ℝ :=
  gkAqMatrix J * (gkImplicitB p dx dt J)⁻¹

theorem gkImplicitD_def (p : DiscreteGKParams) (dx dt : ℝ) (J : ℕ) :
    gkImplicitD p dx dt J = gkAqMatrix J * (gkImplicitB p dx dt J)⁻¹ := rfl

/-- The literal printed matrix `\mathbf{C}` from line 617 (missing a `Δt` factor and using
`\mathbf{B}^{-1}`). -/
def gkPrintedC (p : DiscreteGKParams) (dx dt : ℝ) (J : ℕ) :
    Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
  1 + (p.k / (p.ρ * p.c * (p.tauQ + dt)) * (dt / dx ^ 2)) •
    (gkAqMatrix J * (gkMassB p dx dt J)⁻¹ * gkATMatrix J)

theorem gkPrintedC_def (p : DiscreteGKParams) (dx dt : ℝ) (J : ℕ) :
    gkPrintedC p dx dt J =
      1 + (p.k / (p.ρ * p.c * (p.tauQ + dt)) * (dt / dx ^ 2)) •
        (gkAqMatrix J * (gkMassB p dx dt J)⁻¹ * gkATMatrix J) := rfl

/-- The literal printed matrix `\mathbf{D} := \mathbf{A}_q \mathbf{B}^{-1}` from line 617. -/
def gkPrintedD (p : DiscreteGKParams) (dx dt : ℝ) (J : ℕ) : Matrix (Fin (J + 1)) (Fin J) ℝ :=
  gkAqMatrix J * (gkMassB p dx dt J)⁻¹

theorem gkPrintedD_def (p : DiscreteGKParams) (dx dt : ℝ) (J : ℕ) :
    gkPrintedD p dx dt J = gkAqMatrix J * (gkMassB p dx dt J)⁻¹ := rfl

private lemma posDef_one_add_smul_poissonTridiag {J : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    (1 + a • Matrix.poissonTridiag J).PosDef := by
  have h1 : (1 : Matrix (Fin J) (Fin J) ℝ).PosDef := Matrix.PosDef.one
  have h2 : (a • Matrix.poissonTridiag J).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isSymm_poissonTridiag J).smul a, fun x ↦ ?_⟩
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
    exact mul_nonneg ha ((Matrix.posDef_poissonTridiag J).posSemidef.dotProduct_mulVec_nonneg x)
  exact h1.add_posSemidef h2

/-- The mass matrix `\mathbf{B}` is symmetric positive definite (hence invertible) for all
`Δx : ℝ`, `Δt > 0`, and `J : ℕ` (including the Fourier limit `(τ_q, μ²) = (0, 0)`). -/
theorem posDef_gkMassB (p : DiscreteGKParams) (dx : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (J : ℕ) : (gkMassB p dx dt J).PosDef := by
  have heq : gkMassB p dx dt J =
      1 + (p.muSq / (p.tauQ + dt) * (dt / dx ^ 2)) • Matrix.poissonTridiag J := by
    simp only [gkMassB, gkLaplacianMatrix_def, smul_neg, sub_neg_eq_add]
  rw [heq]
  have ha : 0 ≤ p.muSq / (p.tauQ + dt) * (dt / dx ^ 2) :=
    mul_nonneg (div_nonneg p.muSq_nonneg (add_nonneg p.tauQ_nonneg hdt.le))
      (div_nonneg hdt.le (sq_nonneg dx))
  exact posDef_one_add_smul_poissonTridiag ha

theorem isUnit_gkMassB (p : DiscreteGKParams) (dx : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (J : ℕ) : IsUnit (gkMassB p dx dt J) :=
  (posDef_gkMassB p dx hdt J).isUnit

/-- The implicit Schur-complement matrix `\widetilde{\mathbf{B}}` is symmetric positive definite
(hence invertible) for all `Δx : ℝ`, `Δt > 0`, and `J : ℕ`. -/
theorem posDef_gkImplicitB (p : DiscreteGKParams) (dx : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (J : ℕ) : (gkImplicitB p dx dt J).PosDef := by
  have heq : gkImplicitB p dx dt J =
      1 + ((p.muSq + p.k * dt / (p.ρ * p.c)) / (p.tauQ + dt) * (dt / dx ^ 2)) •
        Matrix.poissonTridiag J := by
    simp only [gkImplicitB, gkLaplacianMatrix_def, smul_neg, sub_neg_eq_add]
  rw [heq]
  have h1 : 0 ≤ p.muSq + p.k * dt / (p.ρ * p.c) :=
    add_nonneg p.muSq_nonneg (div_nonneg (mul_nonneg p.k_pos.le hdt.le) p.rho_mul_c_pos.le)
  have h2 : 0 ≤ p.tauQ + dt := add_nonneg p.tauQ_nonneg hdt.le
  exact posDef_one_add_smul_poissonTridiag
    (mul_nonneg (div_nonneg h1 h2) (div_nonneg hdt.le (sq_nonneg dx)))

theorem isUnit_gkImplicitB (p : DiscreteGKParams) (dx : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (J : ℕ) : IsUnit (gkImplicitB p dx dt J) :=
  (posDef_gkImplicitB p dx hdt J).isUnit

/-- **Exact equivalence between the componentwise implicit scheme and its vectorial matrix form**:
`(T, q)` satisfies `IsDiscreteSolution p dx dt T q` if and only if the boundary conditions hold
and each time step `(T^n, q^n)` satisfies the coupled vectorial system driven by `gkImplicitB`,
`gkImplicitC`, and `gkImplicitD`. -/
theorem isDiscreteSolution_iff_vectorial (p : DiscreteGKParams) {J N : ℕ} {dx dt : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (T : Fin (N + 2) → Fin (J + 1) → ℝ)
    (q : Fin (N + 2) → Fin (J + 2) → ℝ) :
    IsDiscreteSolution p dx dt T q ↔
      IsDiscreteBoundary q ∧
        ∀ n : Fin (N + 1),
          (fun j : Fin J ↦ q n.succ j.succ.castSucc) =
            (p.tauQ / (p.tauQ + dt)) •
                ((gkImplicitB p dx dt J)⁻¹ *ᵥ (fun j : Fin J ↦ q n.castSucc j.succ.castSucc)) -
              (p.k / (p.tauQ + dt) * (dt / dx)) •
                ((gkImplicitB p dx dt J)⁻¹ *ᵥ (gkATMatrix J *ᵥ T n.castSucc)) ∧
          T n.succ =
            gkImplicitC p dx dt J *ᵥ T n.castSucc -
              (p.tauQ / (p.ρ * p.c * (p.tauQ + dt)) * (dt / dx)) •
                (gkImplicitD p dx dt J *ᵥ (fun j : Fin J ↦ q n.castSucc j.succ.castSucc)) := by
  have hBdet : IsUnit (gkImplicitB p dx dt J).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gkImplicitB p dx hdt J)
  have hBinv : gkImplicitB p dx dt J * (gkImplicitB p dx dt J)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hBdet
  have hinvB : (gkImplicitB p dx dt J)⁻¹ * gkImplicitB p dx dt J = 1 :=
    Matrix.nonsing_inv_mul _ hBdet
  have htau_dt : p.tauQ + dt ≠ 0 := (add_pos_of_nonneg_of_pos p.tauQ_nonneg hdt).ne'
  have hrc : p.ρ * p.c ≠ 0 := p.rho_mul_c_pos.ne'
  have hdx_ne : dx ≠ 0 := hdx.ne'
  have hdt_ne : dt ≠ 0 := hdt.ne'
  constructor
  · rintro ⟨hbc, hstep⟩
    refine ⟨hbc, fun n ↦ ?_⟩
    obtain ⟨hTstep, hqstep⟩ := hstep n
    let Qprev : Fin J → ℝ := fun j ↦ q n.castSucc j.succ.castSucc
    let Qnext : Fin J → ℝ := fun j ↦ q n.succ j.succ.castSucc
    have hTvec : T n.succ = T n.castSucc - (dt / (p.ρ * p.c * dx)) • (gkAqMatrix J *ᵥ Qnext) := by
      ext j
      have hj := hTstep j
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        gkAqMatrix_mulVec_apply (q n.succ) (hbc n.succ).1 (hbc n.succ).2 j]
      have hmul : dt * dx *
          (p.ρ * p.c * ((T n.succ j - T n.castSucc j) / dt) +
            (q n.succ j.succ - q n.succ j.castSucc) / dx) = 0 := by rw [hj, mul_zero]
      have hlin : p.ρ * p.c * dx * (T n.succ j - T n.castSucc j) +
          dt * (q n.succ j.succ - q n.succ j.castSucc) = 0 := by
        have h1 : dt * dx * (p.ρ * p.c * ((T n.succ j - T n.castSucc j) / dt) +
            (q n.succ j.succ - q n.succ j.castSucc) / dx) =
            p.ρ * p.c * dx * (T n.succ j - T n.castSucc j) +
              dt * (q n.succ j.succ - q n.succ j.castSucc) := by
          field_simp [hdx_ne, hdt_ne]
        linarith
      apply mul_left_cancel₀ (mul_ne_zero hrc hdx_ne)
      have h2 : (p.ρ * p.c * dx) *
          (T n.castSucc j - dt / (p.ρ * p.c * dx) * (q n.succ j.succ - q n.succ j.castSucc)) =
          (p.ρ * p.c * dx) * T n.castSucc j - dt * (q n.succ j.succ - q n.succ j.castSucc) := by
        have hp : p.ρ ≠ 0 := p.rho_pos.ne'
        have hc : p.c ≠ 0 := p.c_pos.ne'
        field_simp [hp, hc, hdx_ne]
      linarith
    have hBvec : gkImplicitB p dx dt J *ᵥ Qnext =
        (p.tauQ / (p.tauQ + dt)) • Qprev -
          (p.k / (p.tauQ + dt) * (dt / dx)) • (gkATMatrix J *ᵥ T n.castSucc) := by
      ext i
      have hi := hqstep i
      have hATnext : (gkATMatrix J *ᵥ T n.succ) i =
          (gkATMatrix J *ᵥ T n.castSucc) i -
            (dt / (p.ρ * p.c * dx)) * (gkLaplacianMatrix J *ᵥ Qnext) i := by
        rw [hTvec, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec_mulVec, gkATMatrix_mul_gkAqMatrix]
      have hBapply : (gkImplicitB p dx dt J *ᵥ Qnext) i =
          Qnext i - ((p.muSq + p.k * dt / (p.ρ * p.c)) / (p.tauQ + dt) * (dt / dx ^ 2)) *
            (gkLaplacianMatrix J *ᵥ Qnext) i := by
        simp [gkImplicitB, Matrix.sub_mulVec, Matrix.smul_mulVec]
      rw [gkLaplacianMatrix_mulVec_apply (q n.succ) (hbc n.succ).1 (hbc n.succ).2 i] at hBapply
      have hATprev : (gkATMatrix J *ᵥ T n.castSucc) i = T n.succ i.succ - T n.succ i.castSucc +
          (dt / (p.ρ * p.c * dx)) * (q n.succ i.succ.succ - 2 * q n.succ i.succ.castSucc +
            q n.succ i.castSucc.castSucc) := by
        rw [gkATMatrix_mulVec_apply (T n.succ) i,
          gkLaplacianMatrix_mulVec_apply (q n.succ) (hbc n.succ).1 (hbc n.succ).2 i] at hATnext
        linarith
      rw [hBapply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hATprev]
      change Qnext i - _ = _
      dsimp only [Qnext, Qprev]
      have hmul : dt * dx ^ 2 *
          (p.tauQ * ((q n.succ i.succ.castSucc - q n.castSucc i.succ.castSucc) / dt) +
              q n.succ i.succ.castSucc -
            p.muSq * ((q n.succ i.succ.succ - 2 * q n.succ i.succ.castSucc +
              q n.succ i.castSucc.castSucc) / dx ^ 2) +
            p.k * ((T n.succ i.succ - T n.succ i.castSucc) / dx)) = 0 := by rw [hi, mul_zero]
      have hlin : p.tauQ * dx ^ 2 * (q n.succ i.succ.castSucc - q n.castSucc i.succ.castSucc) +
          dt * dx ^ 2 * q n.succ i.succ.castSucc -
          p.muSq * dt * (q n.succ i.succ.succ - 2 * q n.succ i.succ.castSucc +
            q n.succ i.castSucc.castSucc) +
          p.k * dt * dx * (T n.succ i.succ - T n.succ i.castSucc) = 0 := by
        have h1 : dt * dx ^ 2 *
            (p.tauQ * ((q n.succ i.succ.castSucc - q n.castSucc i.succ.castSucc) / dt) +
                q n.succ i.succ.castSucc -
              p.muSq * ((q n.succ i.succ.succ - 2 * q n.succ i.succ.castSucc +
                q n.succ i.castSucc.castSucc) / dx ^ 2) +
              p.k * ((T n.succ i.succ - T n.succ i.castSucc) / dx)) =
            p.tauQ * dx ^ 2 * (q n.succ i.succ.castSucc - q n.castSucc i.succ.castSucc) +
              dt * dx ^ 2 * q n.succ i.succ.castSucc -
              p.muSq * dt * (q n.succ i.succ.succ - 2 * q n.succ i.succ.castSucc +
                q n.succ i.castSucc.castSucc) +
              p.k * dt * dx * (T n.succ i.succ - T n.succ i.castSucc) := by
          field_simp [hdx_ne, hdt_ne]
        linarith
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero htau_dt hrc) (pow_ne_zero 2 hdx_ne))
      have hdiff : ((p.tauQ + dt) * (p.ρ * p.c) * dx ^ 2) *
          (q n.succ i.succ.castSucc -
            (p.muSq + p.k * dt / (p.ρ * p.c)) / (p.tauQ + dt) * (dt / dx ^ 2) *
              (q n.succ i.succ.succ - 2 * q n.succ i.succ.castSucc +
                q n.succ i.castSucc.castSucc)) -
          ((p.tauQ + dt) * (p.ρ * p.c) * dx ^ 2) *
          (p.tauQ / (p.tauQ + dt) * q n.castSucc i.succ.castSucc -
            p.k / (p.tauQ + dt) * (dt / dx) *
              (T n.succ i.succ - T n.succ i.castSucc +
                dt / (p.ρ * p.c * dx) *
                  (q n.succ i.succ.succ - 2 * q n.succ i.succ.castSucc +
                    q n.succ i.castSucc.castSucc))) =
          (p.ρ * p.c) *
            (p.tauQ * dx ^ 2 * (q n.succ i.succ.castSucc - q n.castSucc i.succ.castSucc) +
              dt * dx ^ 2 * q n.succ i.succ.castSucc -
              p.muSq * dt * (q n.succ i.succ.succ - 2 * q n.succ i.succ.castSucc +
                q n.succ i.castSucc.castSucc) +
              p.k * dt * dx * (T n.succ i.succ - T n.succ i.castSucc)) := by
        field_simp [htau_dt, hrc, hdx_ne]
        ring
      rw [hlin, mul_zero] at hdiff
      linarith
    have hQeq : Qnext =
        (p.tauQ / (p.tauQ + dt)) • ((gkImplicitB p dx dt J)⁻¹ *ᵥ Qprev) -
          (p.k / (p.tauQ + dt) * (dt / dx)) •
            ((gkImplicitB p dx dt J)⁻¹ *ᵥ (gkATMatrix J *ᵥ T n.castSucc)) := by
      calc Qnext = (1 : Matrix (Fin J) (Fin J) ℝ) *ᵥ Qnext := (Matrix.one_mulVec Qnext).symm
        _ = ((gkImplicitB p dx dt J)⁻¹ * gkImplicitB p dx dt J) *ᵥ Qnext := by rw [hinvB]
        _ = (gkImplicitB p dx dt J)⁻¹ *ᵥ (gkImplicitB p dx dt J *ᵥ Qnext) := by
            rw [Matrix.mulVec_mulVec]
        _ = _ := by rw [hBvec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    refine ⟨hQeq, ?_⟩
    rw [hTvec, hQeq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_sub,
      smul_smul, smul_smul, gkImplicitC, gkImplicitD, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hcoef1 : (dt / (p.ρ * p.c * dx)) * (p.k / (p.tauQ + dt) * (dt / dx)) =
        p.k / (p.ρ * p.c * (p.tauQ + dt)) * (dt ^ 2 / dx ^ 2) := by
      field_simp [hrc, htau_dt, hdx_ne]
    have hcoef2 : (dt / (p.ρ * p.c * dx)) * (p.tauQ / (p.tauQ + dt)) =
        p.tauQ / (p.ρ * p.c * (p.tauQ + dt)) * (dt / dx) := by
      field_simp [hrc, htau_dt, hdx_ne]
    rw [hcoef1, hcoef2]
    ring
  · rintro ⟨hbc, hvec⟩
    refine ⟨hbc, fun n ↦ ?_⟩
    obtain ⟨hQeq, hTeq⟩ := hvec n
    let Qprev : Fin J → ℝ := fun j ↦ q n.castSucc j.succ.castSucc
    let Qnext : Fin J → ℝ := fun j ↦ q n.succ j.succ.castSucc
    have hTvec : T n.succ = T n.castSucc - (dt / (p.ρ * p.c * dx)) • (gkAqMatrix J *ᵥ Qnext) := by
      change T n.succ = T n.castSucc -
        (dt / (p.ρ * p.c * dx)) • (gkAqMatrix J *ᵥ (fun j : Fin J ↦ q n.succ j.succ.castSucc))
      rw [hTeq, hQeq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_sub,
        smul_smul, smul_smul, gkImplicitC, gkImplicitD, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hcoef1 : (dt / (p.ρ * p.c * dx)) * (p.k / (p.tauQ + dt) * (dt / dx)) =
          p.k / (p.ρ * p.c * (p.tauQ + dt)) * (dt ^ 2 / dx ^ 2) := by
        field_simp [hrc, htau_dt, hdx_ne]
      have hcoef2 : (dt / (p.ρ * p.c * dx)) * (p.tauQ / (p.tauQ + dt)) =
          p.tauQ / (p.ρ * p.c * (p.tauQ + dt)) * (dt / dx) := by
        field_simp [hrc, htau_dt, hdx_ne]
      rw [hcoef1, hcoef2]
      ring
    have hBvec : gkImplicitB p dx dt J *ᵥ Qnext =
        (p.tauQ / (p.tauQ + dt)) • Qprev -
          (p.k / (p.tauQ + dt) * (dt / dx)) • (gkATMatrix J *ᵥ T n.castSucc) := by
      calc gkImplicitB p dx dt J *ᵥ Qnext
          = gkImplicitB p dx dt J *ᵥ ((gkImplicitB p dx dt J)⁻¹ *ᵥ
              ((p.tauQ / (p.tauQ + dt)) • Qprev -
                (p.k / (p.tauQ + dt) * (dt / dx)) • (gkATMatrix J *ᵥ T n.castSucc))) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, ← hQeq]
        _ = (gkImplicitB p dx dt J * (gkImplicitB p dx dt J)⁻¹) *ᵥ
              ((p.tauQ / (p.tauQ + dt)) • Qprev -
                (p.k / (p.tauQ + dt) * (dt / dx)) • (gkATMatrix J *ᵥ T n.castSucc)) := by
            rw [Matrix.mulVec_mulVec]
        _ = _ := by rw [hBinv, Matrix.one_mulVec]
    constructor
    · intro j
      have hj := congrFun hTvec j
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        gkAqMatrix_mulVec_apply (q n.succ) (hbc n.succ).1 (hbc n.succ).2 j] at hj
      have hmul : (p.ρ * p.c * dx) * (T n.succ j - T n.castSucc j) =
          -dt * (q n.succ j.succ - q n.succ j.castSucc) := by
        have h1 := congrArg (fun z ↦ (p.ρ * p.c * dx) * z) hj
        have h2 : (p.ρ * p.c * dx) *
            (T n.castSucc j - dt / (p.ρ * p.c * dx) * (q n.succ j.succ - q n.succ j.castSucc)) =
            (p.ρ * p.c * dx) * T n.castSucc j - dt * (q n.succ j.succ - q n.succ j.castSucc) := by
          have hp : p.ρ ≠ 0 := p.rho_pos.ne'
          have hc : p.c ≠ 0 := p.c_pos.ne'
          field_simp [hp, hc, hdx_ne]
        linarith
      apply mul_left_cancel₀ (mul_ne_zero hdt_ne hdx_ne)
      rw [mul_zero]
      have h3 : (dt * dx) *
          (p.ρ * p.c * ((T n.succ j - T n.castSucc j) / dt) +
            (q n.succ j.succ - q n.succ j.castSucc) / dx) =
          (p.ρ * p.c * dx) * (T n.succ j - T n.castSucc j) +
            dt * (q n.succ j.succ - q n.succ j.castSucc) := by
        field_simp [hdt_ne, hdx_ne]
      linarith
    · intro i
      have hi := congrFun hBvec i
      have hATnext : (gkATMatrix J *ᵥ T n.succ) i =
          (gkATMatrix J *ᵥ T n.castSucc) i -
            (dt / (p.ρ * p.c * dx)) * (gkLaplacianMatrix J *ᵥ Qnext) i := by
        rw [hTvec, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec_mulVec, gkATMatrix_mul_gkAqMatrix]
      have hBapply : (gkImplicitB p dx dt J *ᵥ Qnext) i =
          Qnext i - ((p.muSq + p.k * dt / (p.ρ * p.c)) / (p.tauQ + dt) * (dt / dx ^ 2)) *
            (gkLaplacianMatrix J *ᵥ Qnext) i := by
        simp [gkImplicitB, Matrix.sub_mulVec, Matrix.smul_mulVec]
      rw [hBapply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hi
      rw [gkATMatrix_mulVec_apply (T n.succ) i,
        gkLaplacianMatrix_mulVec_apply (q n.succ) (hbc n.succ).1 (hbc n.succ).2 i] at hATnext
      rw [gkLaplacianMatrix_mulVec_apply (q n.succ) (hbc n.succ).1 (hbc n.succ).2 i] at hi
      have hATprev : (gkATMatrix J *ᵥ T n.castSucc) i = T n.succ i.succ - T n.succ i.castSucc +
          (dt / (p.ρ * p.c * dx)) * (q n.succ i.succ.succ - 2 * q n.succ i.succ.castSucc +
            q n.succ i.castSucc.castSucc) := by linarith
      rw [hATprev] at hi
      dsimp only [Qnext, Qprev] at hi
      have hdiff : ((p.tauQ + dt) * (p.ρ * p.c) * dx ^ 2) *
          (q n.succ i.succ.castSucc -
            (p.muSq + p.k * dt / (p.ρ * p.c)) / (p.tauQ + dt) * (dt / dx ^ 2) *
              (q n.succ i.succ.succ - 2 * q n.succ i.succ.castSucc +
                q n.succ i.castSucc.castSucc)) -
          ((p.tauQ + dt) * (p.ρ * p.c) * dx ^ 2) *
          (p.tauQ / (p.tauQ + dt) * q n.castSucc i.succ.castSucc -
            p.k / (p.tauQ + dt) * (dt / dx) *
              (T n.succ i.succ - T n.succ i.castSucc +
                dt / (p.ρ * p.c * dx) *
                  (q n.succ i.succ.succ - 2 * q n.succ i.succ.castSucc +
                    q n.succ i.castSucc.castSucc))) =
          (p.ρ * p.c) * (dt * dx ^ 2) *
            (p.tauQ * ((q n.succ i.succ.castSucc - q n.castSucc i.succ.castSucc) / dt) +
                q n.succ i.succ.castSucc -
              p.muSq * ((q n.succ i.succ.succ - 2 * q n.succ i.succ.castSucc +
                q n.succ i.castSucc.castSucc) / dx ^ 2) +
              p.k * ((T n.succ i.succ - T n.succ i.castSucc) / dx)) := by
        field_simp [htau_dt, hrc, hdx_ne, hdt_ne]
        ring
      have hzero : ((p.tauQ + dt) * (p.ρ * p.c) * dx ^ 2) *
          (q n.succ i.succ.castSucc -
            (p.muSq + p.k * dt / (p.ρ * p.c)) / (p.tauQ + dt) * (dt / dx ^ 2) *
              (q n.succ i.succ.succ - 2 * q n.succ i.succ.castSucc +
                q n.succ i.castSucc.castSucc)) -
          ((p.tauQ + dt) * (p.ρ * p.c) * dx ^ 2) *
          (p.tauQ / (p.tauQ + dt) * q n.castSucc i.succ.castSucc -
            p.k / (p.tauQ + dt) * (dt / dx) *
              (T n.succ i.succ - T n.succ i.castSucc +
                dt / (p.ρ * p.c * dx) *
                  (q n.succ i.succ.succ - 2 * q n.succ i.succ.castSucc +
                    q n.succ i.castSucc.castSucc))) = 0 := by
        rw [hi, sub_self]
      have hprod : (p.ρ * p.c) * (dt * dx ^ 2) *
          (p.tauQ * ((q n.succ i.succ.castSucc - q n.castSucc i.succ.castSucc) / dt) +
              q n.succ i.succ.castSucc -
            p.muSq * ((q n.succ i.succ.succ - 2 * q n.succ i.succ.castSucc +
              q n.succ i.castSucc.castSucc) / dx ^ 2) +
            p.k * ((T n.succ i.succ - T n.succ i.castSucc) / dx)) = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left
        (mul_ne_zero hrc (mul_ne_zero hdt_ne (pow_ne_zero 2 hdx_ne)))

private def discreteStepBuild (p : DiscreteGKParams) (dx dt : ℝ) {J : ℕ}
    (T₀ : Fin (J + 1) → ℝ) (q₀ : Fin (J + 2) → ℝ) :
    ℕ → (Fin (J + 1) → ℝ) × (Fin (J + 2) → ℝ)
  | 0 => (T₀, q₀)
  | m + 1 =>
    let prev := discreteStepBuild p dx dt T₀ q₀ m
    let Qprev : Fin J → ℝ := fun j ↦ prev.2 j.succ.castSucc
    let nextQ : Fin J → ℝ :=
      (p.tauQ / (p.tauQ + dt)) • ((gkImplicitB p dx dt J)⁻¹ *ᵥ Qprev) -
        (p.k / (p.tauQ + dt) * (dt / dx)) •
          ((gkImplicitB p dx dt J)⁻¹ *ᵥ (gkATMatrix J *ᵥ prev.1))
    let nextT : Fin (J + 1) → ℝ :=
      gkImplicitC p dx dt J *ᵥ prev.1 -
        (p.tauQ / (p.ρ * p.c * (p.tauQ + dt)) * (dt / dx)) • (gkImplicitD p dx dt J *ᵥ Qprev)
    let padNextQ : Fin (J + 2) → ℝ := fun j ↦
      if h0 : j.1 = 0 then 0
      else if hL : j.1 = J + 1 then 0
      else nextQ ⟨j.1 - 1, by omega⟩
    (nextT, padNextQ)

/-- **Existence and uniqueness of the discrete implicit solution** for every mesh `J, N`,
positive steps `Δx, Δt > 0`, and initial data `(T₀, q₀)` satisfying boundary conditions
`q₀ 0 = q₀ (J + 1) = 0`. -/
theorem existsUnique_discreteSolution (p : DiscreteGKParams) {J N : ℕ} {dx dt : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (T₀ : Fin (J + 1) → ℝ) (q₀ : Fin (J + 2) → ℝ)
    (hq₀_bc : q₀ 0 = 0 ∧ q₀ (Fin.last (J + 1)) = 0) :
    ∃! sol : (Fin (N + 2) → Fin (J + 1) → ℝ) × (Fin (N + 2) → Fin (J + 2) → ℝ),
      IsDiscreteSolution p dx dt sol.1 sol.2 ∧ IsDiscreteInitial T₀ q₀ sol.1 sol.2 := by
  let Tsol : Fin (N + 2) → Fin (J + 1) → ℝ := fun n ↦ (discreteStepBuild p dx dt T₀ q₀ n.1).1
  let qsol : Fin (N + 2) → Fin (J + 2) → ℝ := fun n ↦ (discreteStepBuild p dx dt T₀ q₀ n.1).2
  have hbc' : IsDiscreteBoundary qsol := by
    intro n
    rcases n with ⟨k, hk⟩
    cases k with
    | zero => exact hq₀_bc
    | succ m =>
      constructor
      · simp [qsol, discreteStepBuild]
      · simp [qsol, discreteStepBuild]
  have hsol : IsDiscreteSolution p dx dt Tsol qsol := by
    rw [isDiscreteSolution_iff_vectorial p hdx hdt]
    refine ⟨hbc', fun n ↦ ?_⟩
    constructor
    · ext j
      have hjL : j.1 ≠ J := j.isLt.ne
      simp [qsol, Tsol, discreteStepBuild, hjL]
    · rfl
  refine ⟨(Tsol, qsol), ⟨hsol, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩, ?_⟩
  rintro ⟨T', q'⟩ ⟨hsol', hinit'⟩
  have hvec := (isDiscreteSolution_iff_vectorial p hdx hdt T' q').mp hsol'
  have hrec : ∀ k : ℕ, (hk : k < N + 2) →
      T' ⟨k, hk⟩ = Tsol ⟨k, hk⟩ ∧ q' ⟨k, hk⟩ = qsol ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨funext fun j ↦ hinit'.1 j, funext fun j ↦ hinit'.2 j⟩
    | succ m ih =>
      intro hk
      obtain ⟨ihT, ihq⟩ := ih (by omega)
      have hn := hvec.2 ⟨m, by omega⟩
      have hcast : (⟨m, by omega⟩ : Fin (N + 1)).castSucc = (⟨m, by omega⟩ : Fin (N + 2)) := rfl
      have hsucc : (⟨m, by omega⟩ : Fin (N + 1)).succ = ⟨m + 1, hk⟩ := rfl
      rw [hcast, hsucc] at hn
      have hT_eq : T' ⟨m + 1, hk⟩ = Tsol ⟨m + 1, hk⟩ := by
        rw [hn.2, ihT, ihq]
        rfl
      have hq_eq : q' ⟨m + 1, hk⟩ = qsol ⟨m + 1, hk⟩ := by
        ext j
        rcases eq_or_lt_of_le (Nat.zero_le j.1) with hj0 | hjpos
        · have hj_eq : j = 0 := Fin.ext hj0.symm
          rw [hj_eq, (hvec.1 ⟨m + 1, hk⟩).1, (hbc' ⟨m + 1, hk⟩).1]
        · by_cases hjL : j.1 = J + 1
          · have hj_eq : j = Fin.last (J + 1) := Fin.ext hjL
            rw [hj_eq, (hvec.1 ⟨m + 1, hk⟩).2, (hbc' ⟨m + 1, hk⟩).2]
          · have hj_lt : j.1 - 1 < J := by omega
            let kIdx : Fin J := ⟨j.1 - 1, hj_lt⟩
            have hj_eq : j = kIdx.succ.castSucc := Fin.ext (by simp [kIdx]; omega)
            have hQk := congrFun hn.1 kIdx
            rw [ihT, ihq] at hQk
            rw [hj_eq, hQk]
            have hkL : kIdx.1 ≠ J := kIdx.isLt.ne
            simp [qsol, Tsol, discreteStepBuild, hkL]
      exact ⟨hT_eq, hq_eq⟩
  ext n j
  · exact congrFun (hrec n.1 n.isLt).1 j
  · exact congrFun (hrec n.1 n.isLt).2 j

/-! ### 4. Section 6 Case I Benchmark Instantiation (, lines 631–643) -/

/-- Section 6 Case I grid count `J = 499` corresponding to `l = 0.1`, `Δx = 2e-4 = 0.1 / 500`. -/
def section6J : ℕ := 499

theorem section6J_def : section6J = 499 := rfl

/-- Section 6 Case I mesh size `Δx = 0.1 / 500 = 2e-4`. -/
theorem meshDx_section6 : meshDx BaseThermalParams.section6.l section6J = 2 / 10000 := by
  rw [meshDx_def, BaseThermalParams.section6_l, section6J_def]
  norm_num

/-- Section 6 Case I time step `Δt = 1.2e-2`. -/
def section6Dt : ℝ := 12 / 1000

theorem section6Dt_def : section6Dt = 12 / 1000 := rfl

/-- General Section 6 Case I initial temperature profile (, line 633 &
642) for any grid count `J : ℕ`: `T_j^0 = 15 + 15 cos(π j Δx / l)` for `j = 0, …, J`. -/
def section6TempProfile (J : ℕ) (j : Fin (J + 1)) : ℝ :=
  15 + 15 * Real.cos (Real.pi * ((j : ℝ) * meshDx BaseThermalParams.section6.l J) /
    BaseThermalParams.section6.l)

theorem section6TempProfile_def (J : ℕ) (j : Fin (J + 1)) :
    section6TempProfile J j =
      15 + 15 * Real.cos (Real.pi * ((j : ℝ) * meshDx BaseThermalParams.section6.l J) /
        BaseThermalParams.section6.l) := rfl

theorem section6TempProfile_nonneg (J : ℕ) (j : Fin (J + 1)) : 0 ≤ section6TempProfile J j := by
  dsimp only [section6TempProfile]
  linarith [Real.neg_one_le_cos (Real.pi * ((j : ℝ) *
    meshDx BaseThermalParams.section6.l J) / BaseThermalParams.section6.l)]

theorem section6TempProfile_zero (J : ℕ) : section6TempProfile J 0 = 30 := by
  dsimp only [section6TempProfile]
  norm_num

/-- Section 6 Case I initial discrete temperature profile at `J = section6J = 499`
(, line 633 & 642). -/
def section6TempInit (j : Fin (section6J + 1)) : ℝ :=
  section6TempProfile section6J j

theorem section6TempInit_def (j : Fin (section6J + 1)) :
    section6TempInit j =
      15 + 15 * Real.cos (Real.pi * ((j : ℝ) * meshDx BaseThermalParams.section6.l section6J) /
        BaseThermalParams.section6.l) := rfl

/-- The Section 6 Case I discrete initial temperature distribution is pointwise nonnegative and
equals `30 °C` at `j = 0` (confirming non-trivial initial thermal profile). -/
theorem section6TempInit_nonneg (j : Fin (section6J + 1)) : 0 ≤ section6TempInit j :=
  section6TempProfile_nonneg section6J j

theorem section6TempInit_zero : section6TempInit 0 = 30 :=
  section6TempProfile_zero section6J

/-- The discrete spatial sum of the Section 6 Case I initial temperature profile is strictly
positive for every grid count `J : ℕ` (in particular for `J = section6J`), confirming that the
discrete initial profile does not have zero mean (`T_j^0 ∉ L_*²(0, l)`). -/
theorem section6TempInit_sum_pos (J : ℕ) :
    0 < ∑ j : Fin (J + 1), section6TempProfile J j := by
  rw [Fin.sum_univ_succ, section6TempProfile_zero]
  have hrest : 0 ≤ ∑ j : Fin J, section6TempProfile J j.succ :=
    Finset.sum_nonneg fun j _ ↦ section6TempProfile_nonneg J j.succ
  linarith

/-- Unique solvability and monotone energy decay for the Section 6 Case I Guyer–Krumhansl
simulation (`τ_q = 8e-3`, `μ² = 2.8e-3`). -/
theorem section6_gk_discrete_wellPosed (N : ℕ) :
    ∃! sol : (Fin (N + 2) → Fin (section6J + 1) → ℝ) × (Fin (N + 2) → Fin (section6J + 2) → ℝ),
      IsDiscreteSolution GKParams.section6.toDiscrete
        (meshDx BaseThermalParams.section6.l section6J) section6Dt sol.1 sol.2 ∧
      IsDiscreteInitial section6TempInit 0 sol.1 sol.2 ∧
      ∀ n : Fin (N + 2),
        discreteEnergy GKParams.section6.toDiscrete
            (meshDx BaseThermalParams.section6.l section6J) (sol.1 n) (sol.2 n) ≤
          discreteEnergy GKParams.section6.toDiscrete
            (meshDx BaseThermalParams.section6.l section6J) (sol.1 0) (sol.2 0) := by
  have hdx := meshDx_pos BaseThermalParams.section6.l_pos section6J
  have hdt : 0 < section6Dt := by norm_num [section6Dt]
  obtain ⟨sol, ⟨hsol, hinit⟩, huniq⟩ := existsUnique_discreteSolution
    GKParams.section6.toDiscrete hdx hdt section6TempInit 0 ⟨rfl, rfl⟩
  refine ⟨sol, ⟨hsol, hinit, fun n ↦
    discreteEnergy_le_initial GKParams.section6.toDiscrete hdx hdt hsol n⟩, ?_⟩
  rintro sol' ⟨hsol', hinit', _⟩
  exact huniq sol' ⟨hsol', hinit'⟩

/-- Unique solvability and monotone energy decay for the Section 6 Case II Fourier simulation
(`τ_q = 0`, `μ² = 0`). -/
theorem section6_fourier_discrete_wellPosed (N : ℕ) :
    ∃! sol : (Fin (N + 2) → Fin (section6J + 1) → ℝ) × (Fin (N + 2) → Fin (section6J + 2) → ℝ),
      IsDiscreteSolution DiscreteGKParams.section6Fourier
        (meshDx BaseThermalParams.section6.l section6J) section6Dt sol.1 sol.2 ∧
      IsDiscreteInitial section6TempInit 0 sol.1 sol.2 ∧
      ∀ n : Fin (N + 2),
        discreteEnergy DiscreteGKParams.section6Fourier
            (meshDx BaseThermalParams.section6.l section6J) (sol.1 n) (sol.2 n) ≤
          discreteEnergy DiscreteGKParams.section6Fourier
            (meshDx BaseThermalParams.section6.l section6J) (sol.1 0) (sol.2 0) := by
  have hdx := meshDx_pos BaseThermalParams.section6.l_pos section6J
  have hdt : 0 < section6Dt := by norm_num [section6Dt]
  obtain ⟨sol, ⟨hsol, hinit⟩, huniq⟩ := existsUnique_discreteSolution
    DiscreteGKParams.section6Fourier hdx hdt section6TempInit 0 ⟨rfl, rfl⟩
  refine ⟨sol, ⟨hsol, hinit, fun n ↦
    discreteEnergy_le_initial DiscreteGKParams.section6Fourier hdx hdt hsol n⟩, ?_⟩
  rintro sol' ⟨hsol', hinit', _⟩
  exact huniq sol' ⟨hsol', hinit'⟩

end Papers.arxiv_2207_05716
