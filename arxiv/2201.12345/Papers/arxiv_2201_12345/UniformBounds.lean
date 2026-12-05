/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemal Rogava, Mikheil Tsiklauri, Zurab
   Vashakidze, "On stability and convergence of a three-layer semi-discrete scheme for an
   abstract analogue of the Ball integro-differential equation", arXiv:2201.12345 (v1),
   https://arxiv.org/abs/2201.12345, DOI: https://doi.org/10.1016/j.jmaa.2022.126664. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12345.Defs

import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Uniform Boundedness of Discrete Solutions and First-Order Difference Quotients

Discrete Lyapunov energy identities, quadratic-to-linear Bihari and discrete Grönwall estimates,
uniform boundedness of three-layer discrete approximations and their first-order difference
quotients, fractional-power corollary bounds, and the infinite-dimensional $\ell^2(\mathbb{N},
\mathbb{R})$ counterexample when the temporal damping step guard fails, for Rogava, Tsiklauri,
and Vashakidze (`arXiv:2201.12345v1`,
`Rogava_Tsiklauri_Vashakidze_-_Article_Ball_Eq._2022-Updt.tex`).
All declarations are verified under standard Lean axioms.

## Main declarations

* `discreteLyapunov`, `discreteLyapunov_def`, `discreteLyapunov_nonneg`,
  `norm_forwardDiff_le_sqrt_discreteLyapunov`, `norm_posRpow_half_le_sqrt_discreteLyapunov`,
  `norm_posRpow_half_pred_le_sqrt_discreteLyapunov`, `discrete_energy_identity`,
  `discreteLyapunov_succ_le`.
* `ball_discrete_gronwall_bound`, `ball_discrete_uniform_bound`,
  `ball_discrete_uniform_bound_of_continuousOn`.
* `uniform_bound_apply_A_and_posRpow_half`, `norm_centralDiff_le_of_forwardDiff_le`,
  `sub_norm_sq_posRpow_half_eq_inner`, `abs_sub_norm_sq_posRpow_half_div_le`,
  `abs_centralDiff_norm_sq_posRpow_half_le`.
* `exists_unbounded_ballDiscreteSolution_of_step_damping_violated`.

## Source correspondence

* Section 2 (`E2.1`–`E2.2`): `discreteLyapunov`, `discrete_energy_identity`,
  `discreteLyapunov_succ_le`.
* Section 2 (`theorem2.1`, `E2.3`–`E2.6`, `eq2`): `ball_discrete_gronwall_bound`,
  `ball_discrete_uniform_bound`, `ball_discrete_uniform_bound_of_continuousOn`.
* Section 2 (`remark2.2`–`remark2.4`, `eq:sqrt_A`): `uniform_bound_apply_A_and_posRpow_half`,
  `norm_centralDiff_le_of_forwardDiff_le`, `sub_norm_sq_posRpow_half_eq_inner`,
  `abs_sub_norm_sq_posRpow_half_div_le`, `abs_centralDiff_norm_sq_posRpow_half_le`.

## Formalization Notes

* Proof-internal weight in `E2.1`–`E2.2`: pairing `a₂ • B((u_{k+1} + u_{k-1})/2)` with
  `u_{k+1} - u_{k-1}` yields `(a₂ / 2) (β_{k+1} - β_{k-1})` rather than `(1 / 2) (β_{k+1} -
  β_{k-1})`; `discreteLyapunov` carries `(a₂ / 2) (β_k + β_{k-1})` for `a₂ > 0`, giving
  `β_k ≤ (2 / a₂) λ_k`.
* Erratum 3a (`README.md#formalization-notes`): `theorem2.1` omits `1 - τ ‖N‖ > 0` assumed
  at line 277 of its proof. When `1 - τ ‖N‖ ≤ 0`,
  `exists_unbounded_ballDiscreteSolution_of_step_damping_violated` constructs on
  `lp (fun _ : ℕ ↦ ℝ) 2` an unbounded family of solutions with zero initial data and zero
  forcing. Conversely, since `n : ℕ` and `τ = t_bar / n`, `0 < 1 - (t_bar / n) * ‖N‖` implies a
  uniform positive margin via `n ≥ max 2 (⌊t_bar * ‖N‖⌋₊ + 1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_12345

open Filter LinearPMap MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace LinearPMap NNReal ENNReal

/-! ### 1. Discrete Lyapunov Energy and Step Identity -/

section EnergyIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Discrete Lyapunov energy functional at step $k \ge 1$ along a sequence in
$D(B^{1/2}) \cap D(A^{1/2})$, combining discrete kinetic energy $\|\Delta u_{k-1}/\tau\|^2$,
$a_2$-weighted $B^{1/2}$ potential energy, and primitive nonlinear energies of $\psi_1$ and
$\psi_3$. -/
def discreteLyapunov (A B : H →ₗ.[ℝ] H) (ψ₁ ψ₃ : ℝ → ℝ) (a₂ τ : ℝ) (u : ℕ → H) (k : ℕ)
    (hkB : u k ∈ (B.posRpow (1 / 2)).domain) (hkmB : u (k - 1) ∈ (B.posRpow (1 / 2)).domain)
    (hkA : u k ∈ (A.posRpow (1 / 2)).domain) (hkmA : u (k - 1) ∈ (A.posRpow (1 / 2)).domain) :
    ℝ :=
  ‖forwardDiff τ u (k - 1)‖ ^ 2 +
    (a₂ / 2) * (‖B.posRpow (1 / 2) ⟨u k, hkB⟩‖ ^ 2 + ‖B.posRpow (1 / 2) ⟨u (k - 1), hkmB⟩‖ ^ 2) +
    (1 / 2) * ((∫ s in (0 : ℝ)..‖A.posRpow (1 / 2) ⟨u k, hkA⟩‖ ^ 2, ψ₁ s) +
      (∫ s in (0 : ℝ)..‖A.posRpow (1 / 2) ⟨u (k - 1), hkmA⟩‖ ^ 2, ψ₁ s) +
      (∫ s in (0 : ℝ)..‖u k‖ ^ 2, ψ₃ s) + (∫ s in (0 : ℝ)..‖u (k - 1)‖ ^ 2, ψ₃ s))

/-- Explicit unfolding of `discreteLyapunov`. -/
theorem discreteLyapunov_def (A B : H →ₗ.[ℝ] H) (ψ₁ ψ₃ : ℝ → ℝ) (a₂ τ : ℝ) (u : ℕ → H) (k : ℕ)
    (hkB : u k ∈ (B.posRpow (1 / 2)).domain) (hkmB : u (k - 1) ∈ (B.posRpow (1 / 2)).domain)
    (hkA : u k ∈ (A.posRpow (1 / 2)).domain) (hkmA : u (k - 1) ∈ (A.posRpow (1 / 2)).domain) :
    discreteLyapunov A B ψ₁ ψ₃ a₂ τ u k hkB hkmB hkA hkmA =
      ‖forwardDiff τ u (k - 1)‖ ^ 2 + (a₂ / 2) * (‖B.posRpow (1 / 2) ⟨u k, hkB⟩‖ ^ 2 +
        ‖B.posRpow (1 / 2) ⟨u (k - 1), hkmB⟩‖ ^ 2) +
      (1 / 2) * ((∫ s in (0 : ℝ)..‖A.posRpow (1 / 2) ⟨u k, hkA⟩‖ ^ 2, ψ₁ s) +
        (∫ s in (0 : ℝ)..‖A.posRpow (1 / 2) ⟨u (k - 1), hkmA⟩‖ ^ 2, ψ₁ s) +
        (∫ s in (0 : ℝ)..‖u k‖ ^ 2, ψ₃ s) + (∫ s in (0 : ℝ)..‖u (k - 1)‖ ^ 2, ψ₃ s)) := by rfl

private lemma primitive_sum_nonneg {A : H →ₗ.[ℝ] H} {ψ₁ ψ₃ : ℝ → ℝ}
    (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s) (u : ℕ → H) (k : ℕ)
    (hkA : u k ∈ (A.posRpow (1 / 2)).domain) (hkmA : u (k - 1) ∈ (A.posRpow (1 / 2)).domain) :
    0 ≤ (1 / 2 : ℝ) * ((∫ s in (0 : ℝ)..‖A.posRpow (1 / 2) ⟨u k, hkA⟩‖ ^ 2, ψ₁ s) +
      (∫ s in (0 : ℝ)..‖A.posRpow (1 / 2) ⟨u (k - 1), hkmA⟩‖ ^ 2, ψ₁ s) +
      (∫ s in (0 : ℝ)..‖u k‖ ^ 2, ψ₃ s) + (∫ s in (0 : ℝ)..‖u (k - 1)‖ ^ 2, ψ₃ s)) := by
  have h1 := intervalIntegral.integral_nonneg (μ := volume)
    (sq_nonneg ‖A.posRpow (1 / 2) ⟨u k, hkA⟩‖) fun s hs ↦ hψ₁_nn s hs.1
  have h2 := intervalIntegral.integral_nonneg (μ := volume)
    (sq_nonneg ‖A.posRpow (1 / 2) ⟨u (k - 1), hkmA⟩‖) fun s hs ↦ hψ₁_nn s hs.1
  have h3 := intervalIntegral.integral_nonneg (μ := volume) (sq_nonneg ‖u k‖)
    fun s hs ↦ hψ₃_nn s hs.1
  have h4 := intervalIntegral.integral_nonneg (μ := volume) (sq_nonneg ‖u (k - 1)‖)
    fun s hs ↦ hψ₃_nn s hs.1
  linarith

/-- Nonnegativity of `discreteLyapunov` when $a_2 \ge 0$ and $\psi_1, \psi_3 \ge 0$ on
$[0, \infty)$. -/
theorem discreteLyapunov_nonneg {A B : H →ₗ.[ℝ] H} {ψ₁ ψ₃ : ℝ → ℝ} {a₂ τ : ℝ} (ha₂ : 0 ≤ a₂)
    (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s) (u : ℕ → H) (k : ℕ)
    (hkB : u k ∈ (B.posRpow (1 / 2)).domain) (hkmB : u (k - 1) ∈ (B.posRpow (1 / 2)).domain)
    (hkA : u k ∈ (A.posRpow (1 / 2)).domain) (hkmA : u (k - 1) ∈ (A.posRpow (1 / 2)).domain) :
    0 ≤ discreteLyapunov A B ψ₁ ψ₃ a₂ τ u k hkB hkmB hkA hkmA := by
  rw [discreteLyapunov_def]; have hp := primitive_sum_nonneg hψ₁_nn hψ₃_nn u k hkA hkmA; positivity

/-- Kinetic bound $\|\Delta u_{k-1}/\tau\| \le \sqrt{\lambda_k}$ from `discreteLyapunov`. -/
theorem norm_forwardDiff_le_sqrt_discreteLyapunov {A B : H →ₗ.[ℝ] H} {ψ₁ ψ₃ : ℝ → ℝ} {a₂ τ : ℝ}
    (ha₂ : 0 ≤ a₂) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s) (u : ℕ → H)
    (k : ℕ) (hkB : u k ∈ (B.posRpow (1 / 2)).domain)
    (hkmB : u (k - 1) ∈ (B.posRpow (1 / 2)).domain) (hkA : u k ∈ (A.posRpow (1 / 2)).domain)
    (hkmA : u (k - 1) ∈ (A.posRpow (1 / 2)).domain) :
    ‖forwardDiff τ u (k - 1)‖ ≤
      Real.sqrt (discreteLyapunov A B ψ₁ ψ₃ a₂ τ u k hkB hkmB hkA hkmA) := by
  refine Real.le_sqrt_of_sq_le ?_; rw [discreteLyapunov_def]
  have hp := primitive_sum_nonneg hψ₁_nn hψ₃_nn u k hkA hkmA
  have hb : 0 ≤ (a₂ / 2) * (‖B.posRpow (1 / 2) ⟨u k, hkB⟩‖ ^ 2 +
      ‖B.posRpow (1 / 2) ⟨u (k - 1), hkmB⟩‖ ^ 2) := by positivity
  linarith

private lemma le_sqrt_mul_of_half_mul_sq_le {a₂ x L : ℝ} (ha₂ : 0 < a₂)
    (h : (a₂ / 2) * x ^ 2 ≤ L) : x ≤ Real.sqrt (2 / a₂) * Real.sqrt L := by
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 / a₂)]
  exact Real.le_sqrt_of_sq_le ((le_of_eq (by field_simp [ha₂.ne'])).trans
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / a₂)))

/-- Potential bound $\|B^{1/2} u_k\| \le \sqrt{2 / a_2}\,\sqrt{\lambda_k}$ for $a_2 > 0$. -/
theorem norm_posRpow_half_le_sqrt_discreteLyapunov {A B : H →ₗ.[ℝ] H} {ψ₁ ψ₃ : ℝ → ℝ} {a₂ τ : ℝ}
    (ha₂ : 0 < a₂) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s) (u : ℕ → H)
    (k : ℕ) (hkB : u k ∈ (B.posRpow (1 / 2)).domain)
    (hkmB : u (k - 1) ∈ (B.posRpow (1 / 2)).domain) (hkA : u k ∈ (A.posRpow (1 / 2)).domain)
    (hkmA : u (k - 1) ∈ (A.posRpow (1 / 2)).domain) :
    ‖B.posRpow (1 / 2) ⟨u k, hkB⟩‖ ≤
      Real.sqrt (2 / a₂) * Real.sqrt (discreteLyapunov A B ψ₁ ψ₃ a₂ τ u k hkB hkmB hkA hkmA) := by
  refine le_sqrt_mul_of_half_mul_sq_le ha₂ ?_; rw [discreteLyapunov_def]
  have hp := primitive_sum_nonneg hψ₁_nn hψ₃_nn u k hkA hkmA
  have hb2 : 0 ≤ (a₂ / 2) * ‖B.posRpow (1 / 2) ⟨u (k - 1), hkmB⟩‖ ^ 2 := by positivity
  linarith [sq_nonneg ‖forwardDiff τ u (k - 1)‖]

/-- Lagged potential bound $\|B^{1/2} u_{k-1}\| \le \sqrt{2 / a_2}\,\sqrt{\lambda_k}$ for
$a_2 > 0$. -/
theorem norm_posRpow_half_pred_le_sqrt_discreteLyapunov {A B : H →ₗ.[ℝ] H} {ψ₁ ψ₃ : ℝ → ℝ}
    {a₂ τ : ℝ} (ha₂ : 0 < a₂) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s)
    (u : ℕ → H) (k : ℕ) (hkB : u k ∈ (B.posRpow (1 / 2)).domain)
    (hkmB : u (k - 1) ∈ (B.posRpow (1 / 2)).domain) (hkA : u k ∈ (A.posRpow (1 / 2)).domain)
    (hkmA : u (k - 1) ∈ (A.posRpow (1 / 2)).domain) :
    ‖B.posRpow (1 / 2) ⟨u (k - 1), hkmB⟩‖ ≤
      Real.sqrt (2 / a₂) * Real.sqrt (discreteLyapunov A B ψ₁ ψ₃ a₂ τ u k hkB hkmB hkA hkmA) := by
  refine le_sqrt_mul_of_half_mul_sq_le ha₂ ?_; rw [discreteLyapunov_def]
  have hp := primitive_sum_nonneg hψ₁_nn hψ₃_nn u k hkA hkmA
  have hb1 : 0 ≤ (a₂ / 2) * ‖B.posRpow (1 / 2) ⟨u k, hkB⟩‖ ^ 2 := by positivity
  linarith [sq_nonneg ‖forwardDiff τ u (k - 1)‖]

omit [CompleteSpace H] in
private lemma inner_symAvg_sub (u : ℕ → H) (k : ℕ) :
    ⟪symAvg u k, u (k + 1) - u (k - 1)⟫_ℝ =
      (1 / 2 : ℝ) * (‖u (k + 1)‖ ^ 2 - ‖u (k - 1)‖ ^ 2) := by
  rw [symAvg_def, real_inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (u (k - 1)) (u (k + 1))]
  ring

private lemma inner_apply_symAvg_eq {T : H →ₗ.[ℝ] H} (hT : IsSelfAdjoint T)
    {mT : ℝ} (hmT_pos : 0 < mT) (hmT : T.HasLowerBound mT) {u : ℕ → H} {k : ℕ}
    (hp : u (k + 1) ∈ T.domain) (hm : u (k - 1) ∈ T.domain)
    (hp_h : u (k + 1) ∈ (T.posRpow (1 / 2)).domain)
    (hm_h : u (k - 1) ∈ (T.posRpow (1 / 2)).domain) :
    ⟪T ⟨symAvg u k, symAvg_mem hp hm⟩, u (k + 1) - u (k - 1)⟫_ℝ =
      (1 / 2 : ℝ) * (‖T.posRpow (1 / 2) ⟨u (k + 1), hp_h⟩‖ ^ 2 -
        ‖T.posRpow (1 / 2) ⟨u (k - 1), hm_h⟩‖ ^ 2) := by
  have hsub : (⟨symAvg u k, symAvg_mem hp hm⟩ : T.domain) = ⟨(2 : ℝ)⁻¹ • (u (k + 1) + u (k - 1)),
      T.domain.smul_mem (2 : ℝ)⁻¹ (T.domain.add_mem hp hm)⟩ := Subtype.ext (symAvg_def u k)
  rw [hsub, inner_apply_half_add_sub hT.isFormalAdjoint ⟨u (k + 1), hp⟩ ⟨u (k - 1), hm⟩,
    ← T.norm_sq_posRpow_half hT hmT_pos hmT ⟨u (k + 1), hp⟩,
    ← T.norm_sq_posRpow_half hT hmT_pos hmT ⟨u (k - 1), hm⟩]; ring

/-- Exact step-wise discrete energy identity obtained by pairing the three-layer scheme at step
$1 \le k \le n - 1$ with $u_{k+1} - u_{k-1}$. -/
theorem discrete_energy_identity {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ τ : ℝ} {n : ℕ} {u f : ℕ → H}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hτ : τ ≠ 0) (hu : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u f)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1) :
    let γ : ∀ j ≤ n, ℝ := fun j hj ↦ ‖A.posRpow (1 / 2) ⟨u j, hu.mem_posRpow_half_A hj⟩‖ ^ 2
    let β : ∀ j ≤ n, ℝ := fun j hj ↦
      ‖B.posRpow (1 / 2) ⟨u j, hu.mem_posRpow_half_B hB hmB_pos hmB hj⟩‖ ^ 2
    let ϑ : ℕ → ℝ := fun j ↦ ‖u j‖ ^ 2
    let a₁k : ℝ := integralMean ψ₁ (γ (k - 1) (by omega)) (γ (k + 1) (by omega))
    let dk : ℝ := (ψ₂ (γ (k + 1) (by omega)) - ψ₂ (γ (k - 1) (by omega))) / (2 * τ)
    let a₃k : ℝ := integralMean ψ₃ (ϑ (k - 1)) (ϑ (k + 1))
    let gk : H := f k - C ⟨u k, hu.mem_domain_C (by omega)⟩ - N (centralDiff τ u k) - M (u k)
    ‖forwardDiff τ u k‖ ^ 2 - ‖forwardDiff τ u (k - 1)‖ ^ 2 +
      2 * a₁ * τ * ‖B.posRpow (1 / 2) ⟨centralDiff τ u k, B.domain_le_posRpow_half hB hmB_pos hmB
        (centralDiff_mem (hu.mem_domain_B (by omega)) (hu.mem_domain_B (by omega)))⟩‖ ^ 2 +
      (a₂ / 2) * (β (k + 1) (by omega) - β (k - 1) (by omega)) +
      (1 / 2) * a₁k * (γ (k + 1) (by omega) - γ (k - 1) (by omega)) +
      (1 / 2) * dk * (γ (k + 1) (by omega) - γ (k - 1) (by omega)) +
      (1 / 2) * a₃k * (ϑ (k + 1) - ϑ (k - 1)) = ⟪gk, u (k + 1) - u (k - 1)⟫_ℝ := by
  intro γ β ϑ a₁k dk a₃k gk
  have hstep := hu.step_eq (fun j hj ↦ hu.mem_domain_B hj) (fun j hj ↦ hu.mem_domain_A hj)
    (fun j hj ↦ hu.mem_posRpow_half_A hj) (fun j hj ↦ hu.mem_domain_C hj) hk₁ hk₂
  dsimp only at hstep
  have hgk : secondDiff τ u k +
      a₁ • B ⟨centralDiff τ u k,
        centralDiff_mem (hu.mem_domain_B (by omega)) (hu.mem_domain_B (by omega))⟩ +
      a₂ • B ⟨symAvg u k, symAvg_mem (hu.mem_domain_B (by omega)) (hu.mem_domain_B (by omega))⟩ +
      a₁k • A ⟨symAvg u k, symAvg_mem (hu.mem_domain_A (by omega)) (hu.mem_domain_A (by omega))⟩ +
      dk • A ⟨symAvg u k, symAvg_mem (hu.mem_domain_A (by omega)) (hu.mem_domain_A (by omega))⟩ +
      a₃k • symAvg u k = gk := by dsimp only [gk, a₁k, dk, a₃k, γ, ϑ]; rw [← hstep]; abel
  have hpair := congrArg (fun v : H ↦ ⟪v, u (k + 1) - u (k - 1)⟫_ℝ) hgk
  simp only [inner_add_left, real_inner_smul_left] at hpair
  rw [inner_secondDiff_sub hτ u hk₁,
    inner_apply_centralDiff_sub hB hmB_pos hmB hτ (hu.mem_domain_B (by omega))
      (hu.mem_domain_B (by omega)),
    inner_apply_symAvg_eq hB hmB_pos hmB (hu.mem_domain_B (by omega)) (hu.mem_domain_B (by omega))
      (hu.mem_posRpow_half_B hB hmB_pos hmB (by omega))
      (hu.mem_posRpow_half_B hB hmB_pos hmB (by omega)),
    inner_apply_symAvg_eq hA hmA_pos hmA (hu.mem_domain_A (by omega)) (hu.mem_domain_A (by omega))
      (hu.mem_posRpow_half_A (by omega)) (hu.mem_posRpow_half_A (by omega)),
    inner_symAvg_sub u k] at hpair
  dsimp only [β, γ, ϑ]; linarith

private lemma mul_sub_div_nonneg_of_monotoneOn {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ (Ici 0))
    {τ a b : ℝ} (hτ : 0 < τ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ ((ψ b - ψ a) / (2 * τ)) * (b - a) := by
  rw [div_mul_eq_mul_div]; refine div_nonneg ?_ (by positivity)
  rcases le_total a b with hab | hba
  · exact mul_nonneg (sub_nonneg.mpr (hψ ha hb hab)) (sub_nonneg.mpr hab)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hψ hb ha hba)) (sub_nonpos.mpr hba)

/-- One-step discrete Lyapunov bound $\lambda_{k+1} \le \lambda_k +
|\langle g_k, u_{k+1} - u_{k-1}\rangle|$ for $1 \le k \le n - 1$. -/
theorem discreteLyapunov_succ_le {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ τ : ℝ} {n : ℕ} {u f : ℕ → H}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (ha₁ : 0 ≤ a₁) (hτ : 0 < τ) (hψ₁_cont : ContinuousOn ψ₁ (Ici 0))
    (hψ₂_mono : MonotoneOn ψ₂ (Ici 0)) (hψ₃_cont : ContinuousOn ψ₃ (Ici 0))
    (hu : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u f)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1) :
    let gk : H := f k - C ⟨u k, hu.mem_domain_C (by omega)⟩ - N (centralDiff τ u k) - M (u k)
    discreteLyapunov A B ψ₁ ψ₃ a₂ τ u (k + 1)
        (hu.mem_posRpow_half_B hB hmB_pos hmB (by omega))
        (hu.mem_posRpow_half_B hB hmB_pos hmB (by omega))
        (hu.mem_posRpow_half_A (by omega)) (hu.mem_posRpow_half_A (by omega)) ≤
      discreteLyapunov A B ψ₁ ψ₃ a₂ τ u k
        (hu.mem_posRpow_half_B hB hmB_pos hmB (by omega))
        (hu.mem_posRpow_half_B hB hmB_pos hmB (by omega))
        (hu.mem_posRpow_half_A (by omega)) (hu.mem_posRpow_half_A (by omega)) +
      |⟪gk, u (k + 1) - u (k - 1)⟫_ℝ| := by
  intro gk
  have heid := discrete_energy_identity hA hmA_pos hmA hB hmB_pos hmB hτ.ne' hu hk₁ hk₂
  dsimp only at heid
  let γm := ‖A.posRpow (1 / 2) ⟨u (k - 1), hu.mem_posRpow_half_A (by omega)⟩‖ ^ 2
  let γp := ‖A.posRpow (1 / 2) ⟨u (k + 1), hu.mem_posRpow_half_A (by omega)⟩‖ ^ 2
  have hμ := integralMean_mul_sub_eq hψ₁_cont (a := γm) (b := γp) (sq_nonneg _) (sq_nonneg _)
  have hν := integralMean_mul_sub_eq hψ₃_cont (sq_nonneg ‖u (k - 1)‖) (sq_nonneg ‖u (k + 1)‖)
  have hdk_nn := mul_sub_div_nonneg_of_monotoneOn hψ₂_mono hτ (a := γm) (b := γp)
    (sq_nonneg _) (sq_nonneg _)
  have hdamp_nn : 0 ≤ 2 * a₁ * τ * ‖B.posRpow (1 / 2) ⟨centralDiff τ u k,
      B.domain_le_posRpow_half hB hmB_pos hmB
        (centralDiff_mem (hu.mem_domain_B (by omega)) (hu.mem_domain_B (by omega)))⟩‖ ^ 2 := by
    positivity
  have habs := le_abs_self ⟪gk, u (k + 1) - u (k - 1)⟫_ℝ
  rw [discreteLyapunov_def, discreteLyapunov_def]; simp only [Nat.add_sub_cancel]
  dsimp only [γm, γp] at hμ hdk_nn; dsimp only [gk] at habs ⊢; linarith

end EnergyIdentity

/-! ### 2. Bihari Quadratic-to-Linear Step, Discrete Grönwall, and Uniform Bounds -/

section UniformBoundsProof

private lemma bihari_quadratic_step {δ σ : ℕ → ℝ} {τ : ℝ} {m : ℕ} (hτ : 0 ≤ τ)
    (hδ : ∀ j, 1 ≤ j → j ≤ m + 1 → 0 ≤ δ j) (hσ : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ σ i)
    (hquad : ∀ k, 1 ≤ k → k ≤ m →
      δ (k + 1) ^ 2 ≤ δ 1 ^ 2 + τ * ∑ i ∈ Finset.Icc 1 k, (δ i + δ (i + 1)) * σ i)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ m) :
    δ (k + 1) ≤ δ 1 + 2 * τ * ∑ i ∈ Finset.Icc 1 k, σ i := by
  let S := Finset.Icc 1 (k + 1)
  have h1S : 1 ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  let M : ℝ := S.sup' ⟨1, h1S⟩ δ
  have hle_M : ∀ j ∈ S, δ j ≤ M := fun j hj ↦ Finset.le_sup' δ hj
  have hδ_k1 : δ (k + 1) ≤ M := hle_M (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hδ1_M : δ 1 ≤ M := hle_M 1 h1S
  have hδ1_nn : 0 ≤ δ 1 := hδ 1 le_rfl (by omega)
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 k, σ i :=
    Finset.sum_nonneg fun i hi ↦ hσ i (Finset.mem_Icc.mp hi).1 ((Finset.mem_Icc.mp hi).2.trans hk₂)
  obtain ⟨j₀, hj₀S, hj₀_eq⟩ := S.exists_mem_eq_sup' ⟨1, h1S⟩ δ
  rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj₀S).1 with rfl | hj₀_gt
  · have hM1 : M = δ 1 := hj₀_eq; nlinarith
  · have hj₀_hi := (Finset.mem_Icc.mp hj₀S).2
    obtain ⟨r, rfl⟩ : ∃ r, j₀ = r + 1 := ⟨j₀ - 1, by omega⟩
    have hr₁ : 1 ≤ r := by omega
    have hr₂ : r ≤ k := by omega
    rcases (hδ1_nn.trans hδ1_M).eq_or_lt with hM0 | hM_pos
    · have : M = 0 := hM0.symm; nlinarith [mul_nonneg hτ hsum_nn]
    · have hq : M ^ 2 ≤ δ 1 ^ 2 + τ * ∑ i ∈ Finset.Icc 1 r, (δ i + δ (i + 1)) * σ i := by
        have hMr : M = δ (r + 1) := hj₀_eq; rw [hMr]; exact hquad r hr₁ (hr₂.trans hk₂)
      have hterm : ∑ i ∈ Finset.Icc 1 r, (δ i + δ (i + 1)) * σ i ≤
          (2 * M) * ∑ i ∈ Finset.Icc 1 k, σ i := by
        calc
          ∑ i ∈ Finset.Icc 1 r, (δ i + δ (i + 1)) * σ i
              ≤ ∑ i ∈ Finset.Icc 1 r, (2 * M) * σ i := Finset.sum_le_sum fun i hi ↦ by
                have hi_b := Finset.mem_Icc.mp hi
                exact mul_le_mul_of_nonneg_right
                  (by linarith [hle_M i (Finset.mem_Icc.mpr ⟨hi_b.1, by omega⟩),
                    hle_M (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)])
                  (hσ i hi_b.1 (hi_b.2.trans (hr₂.trans hk₂)))
          _ = (2 * M) * ∑ i ∈ Finset.Icc 1 r, σ i := (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * M) * ∑ i ∈ Finset.Icc 1 k, σ i := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hr₂)
                fun i hi _ ↦ hσ i (Finset.mem_Icc.mp hi).1 ((Finset.mem_Icc.mp hi).2.trans hk₂))
              (by positivity)
      have h1_sq : δ 1 ^ 2 ≤ M * δ 1 := by rw [sq]; exact mul_le_mul_of_nonneg_right hδ1_M hδ1_nn
      have hM_sq : M * M ≤ M * (δ 1 + 2 * τ * ∑ i ∈ Finset.Icc 1 k, σ i) := by
        nlinarith [mul_le_mul_of_nonneg_left hterm hτ]
      exact hδ_k1.trans (le_of_mul_le_mul_left hM_sq hM_pos)

private lemma linear_sigma_sum_bound {δf σ fn : ℕ → ℝ} {KM cAB cN M0 τ t_bar : ℝ} {k : ℕ}
    (hk₁ : 1 ≤ k) (hτ : 0 ≤ τ) (hKM : 0 ≤ KM) (hcN : 0 ≤ cN) (hM0 : 0 ≤ M0)
    (hδf_nn : ∀ j, 0 ≤ δf j) (hkτ : (k : ℝ) * τ ≤ t_bar)
    (hlin : δf (k + 1) ≤ δf 1 + 2 * τ * ∑ i ∈ Finset.Icc 1 k, σ i)
    (hσ_each : ∀ i ∈ Finset.Icc 1 k, σ i ≤
      KM * τ * (∑ j ∈ Finset.Icc 1 k, δf j) + cAB * δf i +
        (cN / 2) * (δf (i + 1) + δf i) + fn i + M0) :
    δf (k + 1) ≤ (2 * KM * t_bar + 2 * cAB + 2 * cN) * τ * (∑ i ∈ Finset.Icc 1 k, δf i) +
      (τ * cN) * δf (k + 1) + (δf 1 + 2 * t_bar * M0 + 2 * τ * ∑ i ∈ Finset.Icc 1 k, fn i) := by
  have hsum_shift : ∀ m ≥ 1,
      ∑ i ∈ Finset.Icc 1 m, δf (i + 1) ≤ (∑ i ∈ Finset.Icc 1 m, δf i) + δf (m + 1) := by
    refine Nat.le_induction (by simp [hδf_nn 1]) fun m _ ih ↦ ?_
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; linarith
  have hsum_σ := Finset.sum_le_sum hσ_each
  have hcard_k : (Finset.Icc 1 k).card = k := by rw [Nat.card_Icc]; omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, hcard_k, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum_σ
  have h2τ_σ := mul_le_mul_of_nonneg_left hsum_σ (by positivity : 0 ≤ 2 * τ)
  have hsum_δ_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 k, δf j := Finset.sum_nonneg fun j _ ↦ hδf_nn j
  have hKM_term : 2 * τ * ((k : ℝ) * (KM * τ * ∑ j ∈ Finset.Icc 1 k, δf j)) ≤
      (2 * KM * t_bar) * τ * ∑ j ∈ Finset.Icc 1 k, δf j := by
    linarith [mul_le_mul_of_nonneg_left hkτ
      (by positivity : 0 ≤ 2 * KM * τ * ∑ j ∈ Finset.Icc 1 k, δf j)]
  have hM0_term : 2 * τ * ((k : ℝ) * M0) ≤ 2 * t_bar * M0 := by
    linarith [mul_le_mul_of_nonneg_left hkτ (by positivity : 0 ≤ 2 * M0)]
  have hN_term : 2 * τ * ((cN / 2) *
      ((∑ x ∈ Finset.Icc 1 k, δf (x + 1)) + ∑ x ∈ Finset.Icc 1 k, δf x)) ≤
      (2 * cN) * τ * (∑ x ∈ Finset.Icc 1 k, δf x) + (τ * cN) * δf (k + 1) := by
    linarith [mul_le_mul_of_nonneg_left
      (add_le_add_left (hsum_shift k hk₁) (∑ x ∈ Finset.Icc 1 k, δf x))
      (by positivity : 0 ≤ τ * cN)]
  linarith

private lemma discrete_gronwall_sum_Icc {δ : ℕ → ℝ} {K D : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hδ1 : 0 ≤ δ 1)
    (hstep : ∀ k, 1 ≤ k → k ≤ m → δ (k + 1) ≤ K * (∑ i ∈ Finset.Icc 1 k, δ i) + D) :
    δ (m + 1) ≤ (D + K * δ 1) * Real.exp (((m - 1 : ℕ) : ℝ) * K) := by
  let W : ℕ → ℝ := fun j ↦ K * (∑ i ∈ Finset.Icc 2 j, δ i) + (D + K * δ 1)
  let W' : ℕ → ℝ := fun j ↦ if j ≤ m then W j else W m
  let c : ℕ → ℝ := fun j ↦ if j < m then K else 0
  have hδ_le_W : ∀ j, 1 ≤ j → j ≤ m → δ (j + 1) ≤ W j := fun j hj₁ hj₂ ↦ by
    have hsplit : Finset.Icc 1 j = insert 1 (Finset.Icc 2 j) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    refine (hstep j hj₁ hj₂).trans_eq ?_; rw [hsplit, Finset.sum_insert (by simp)]; dsimp [W]; ring
  have hW'_step : ∀ j ≥ 1, W' (j + 1) ≤ (1 + c j) * W' j + 0 := fun j hj ↦ by
    rw [add_zero]
    by_cases hjm : j < m
    · have hj1m : j + 1 ≤ m := by omega
      simp only [W', hj1m, hjm.le, ↓reduceIte, c, hjm]
      have hIcc : Finset.Icc 2 (j + 1) = insert (j + 1) (Finset.Icc 2 j) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hW_succ : W (j + 1) = W j + K * δ (j + 1) := by
        dsimp only [W]; rw [hIcc, Finset.sum_insert (by simp)]; ring
      rw [hW_succ]; nlinarith [hδ_le_W j hj hjm.le]
    · have h1 : ¬ (j + 1 ≤ m) := by omega
      simp only [W', h1, ↓reduceIte, c, hjm, add_zero, one_mul]
      by_cases hjeq : j ≤ m
      · obtain rfl : j = m := by omega
        simp
      · simp [hjeq]
  have hW'1 : W' 1 = D + K * δ 1 := by simp [W', hm, W]
  have hgr := discrete_gronwall (u := W') (c := c) (b := fun _ ↦ 0) (n₀ := 1)
    (by rw [hW'1]; positivity) hW'_step (fun j _ ↦ by dsimp [c]; split_ifs <;> positivity)
    (fun _ _ ↦ le_rfl) hm
  have hcsum : ∑ i ∈ Finset.Ico 1 m, c i = ((m - 1 : ℕ) : ℝ) * K := by
    rw [Finset.sum_congr rfl fun i hi ↦ show c i = K by simp [c, (Finset.mem_Ico.mp hi).2],
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hW'1, show W' m = W m by simp [W'], Finset.sum_const_zero, add_zero, hcsum] at hgr
  exact (hδ_le_W m hm le_rfl).trans hgr

section CoreGronwall

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_sub_zero_le_sum_forwardDiff {τ : ℝ} (hτ : 0 < τ) (u : ℕ → H) (k : ℕ) :
    ‖u k - u 0‖ ≤ τ * ∑ i ∈ Finset.Icc 1 k, ‖forwardDiff τ u (i - 1)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : u (k + 1) - u 0 = (u k - u 0) + τ • forwardDiff τ u k := by
      rw [← sub_eq_smul_forwardDiff hτ.ne' u k]; abel
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel, mul_add]
    have htri : ‖u (k + 1) - u 0‖ ≤ ‖u k - u 0‖ + τ * ‖forwardDiff τ u k‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ])
    linarith

omit [CompleteSpace H] in
private lemma norm_lipschitz_le_sum_forwardDiff {M : H → H} {K_M : ℝ≥0}
    (hM : LipschitzWith K_M M) {τ : ℝ} (hτ : 0 < τ) (u : ℕ → H) (k : ℕ) :
    ‖M (u k)‖ ≤ (K_M : ℝ) * τ * (∑ i ∈ Finset.Icc 1 k, ‖forwardDiff τ u (i - 1)‖) + ‖M (u 0)‖ := by
  have hdist : ‖M (u k) - M (u 0)‖ ≤ (K_M : ℝ) * ‖u k - u 0‖ := by
    simpa [dist_eq_norm] using hM.dist_le_mul (u k) (u 0)
  have htri : ‖M (u k)‖ ≤ ‖M (u k) - M (u 0)‖ + ‖M (u 0)‖ := by
    simpa using norm_add_le (M (u k) - M (u 0)) (M (u 0))
  linarith [mul_le_mul_of_nonneg_left (norm_sub_zero_le_sum_forwardDiff hτ u k)
    (NNReal.coe_nonneg K_M)]

private lemma abs_inner_step_forcing_le {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {K_M : ℝ≥0} (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hM : LipschitzWith K_M M) {τ : ℝ} (hτ : 0 < τ) {u f : ℕ → H} {k : ℕ} (hk₁ : 1 ≤ k)
    (huB : u k ∈ B.domain) (huC : u k ∈ C.domain) :
    let gk : H := f k - C ⟨u k, huC⟩ - N (centralDiff τ u k) - M (u k)
    let σk : ℝ := (K_M : ℝ) * τ * (∑ i ∈ Finset.Icc 1 k, ‖forwardDiff τ u (i - 1)‖) +
      a₀ * b₀ * ‖B.posRpow (1 / 2) ⟨u k, B.domain_le_posRpow_half hB hmB_pos hmB huB⟩‖ +
      (‖N‖ / 2) * (‖forwardDiff τ u k‖ + ‖forwardDiff τ u (k - 1)‖) + ‖f k‖ + ‖M (u 0)‖
    |⟪gk, u (k + 1) - u (k - 1)⟫_ℝ| ≤
      τ * (‖forwardDiff τ u k‖ + ‖forwardDiff τ u (k - 1)‖) * σk := by
  intro gk σk
  have hw_le : ‖u (k + 1) - u (k - 1)‖ ≤ τ * (‖forwardDiff τ u k‖ + ‖forwardDiff τ u (k - 1)‖) := by
    rw [sub_two_eq_smul_centralDiff hτ.ne' u k, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos two_pos hτ)]
    exact (mul_le_mul_of_nonneg_left (norm_centralDiff_le hτ u hk₁) (by positivity)).trans_eq
      (by ring)
  have hCu : ‖C ⟨u k, huC⟩‖ ≤
      a₀ * b₀ * ‖B.posRpow (1 / 2) ⟨u k, B.domain_le_posRpow_half hB hmB_pos hmB huB⟩‖ :=
    (hCA ⟨u k, hdom_BA huB⟩).trans ((mul_le_mul_of_nonneg_left
      (norm_apply_le_mul_norm_posRpow_half_of_mem_domain hB hmB_pos hmB hdom_BA hb₀ hAB ⟨u k, huB⟩)
      ha₀).trans_eq (by ring))
  have hNu : ‖N (centralDiff τ u k)‖ ≤
      (‖N‖ / 2) * (‖forwardDiff τ u k‖ + ‖forwardDiff τ u (k - 1)‖) :=
    (N.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (norm_centralDiff_le hτ u hk₁)
      (norm_nonneg N)).trans_eq (by ring))
  have hMu := norm_lipschitz_le_sum_forwardDiff hM hτ u k
  have hgk_le : ‖gk‖ ≤ σk := by
    have h1 := norm_sub_le (f k - C ⟨u k, huC⟩ - N (centralDiff τ u k)) (M (u k))
    have h2 := norm_sub_le (f k - C ⟨u k, huC⟩) (N (centralDiff τ u k))
    have h3 := norm_sub_le (f k) (C ⟨u k, huC⟩)
    dsimp only [gk, σk]; linarith
  exact (abs_real_inner_le_norm _ _).trans ((mul_comm ‖gk‖ _).le.trans
    (mul_le_mul hw_le hgk_le (norm_nonneg _) (by positivity)))

/-- Quantitative discrete Grönwall bound for any solution of the three-layer scheme when
$1 - \tau \|N\| > 0$, bounding $\sqrt{\lambda_k}$ at every step $1 \le k \le n$ in terms of the
initial Lyapunov root $\sqrt{\lambda_1}$, $\|M(u_0)\|$, and the discrete $L^1$ norm of $f$. -/
theorem ball_discrete_gronwall_bound {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {K_M : ℝ≥0} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ} {n : ℕ} {u f : ℕ → H}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hM : LipschitzWith K_M M) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht_bar : 0 < t_bar)
    (hψ₁_cont : ContinuousOn ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂_mono : MonotoneOn ψ₂ (Ici 0))
    (hψ₃_cont : ContinuousOn ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s)
    (hn : 1 < n) (hτN : 0 < 1 - (t_bar / (n : ℝ)) * ‖N‖)
    (hu : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ (t_bar / (n : ℝ)) n u f) :
    let τ : ℝ := t_bar / (n : ℝ)
    let C_step : ℝ := 2 * (K_M : ℝ) * t_bar + 2 * a₀ * b₀ * Real.sqrt (2 / a₂) + 2 * ‖N‖
    let K_gr : ℝ := (1 - τ * ‖N‖)⁻¹ * C_step
    let δ : ∀ j, j ≤ n → ℝ := fun j hj ↦ Real.sqrt (discreteLyapunov A B ψ₁ ψ₃ a₂ τ u j
      (hu.mem_posRpow_half_B hB hmB_pos hmB hj)
      (hu.mem_posRpow_half_B hB hmB_pos hmB (by omega))
      (hu.mem_posRpow_half_A hj) (hu.mem_posRpow_half_A (by omega)))
    ∀ (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n),
      let η : ℝ := δ 1 (by omega) + 2 * t_bar * ‖M (u 0)‖ +
        2 * τ * ∑ i ∈ Finset.Icc 1 (k - 1), ‖f i‖
      δ k hk₂ ≤ ((1 - τ * ‖N‖)⁻¹ * η + K_gr * τ * δ 1 (by omega)) *
        Real.exp (K_gr * gridPoint τ (k - 2)) := by
  intro τ C_step K_gr δ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans hn)
  have hτ : 0 < τ := div_pos ht_bar hn_pos
  let δf : ℕ → ℝ := fun j ↦ if hj : j ≤ n then δ j hj else 0
  have hδf_eq : ∀ j (hj : j ≤ n), δf j = δ j hj := fun j hj ↦ by simp [δf, hj]
  have hδf_nn : ∀ j, 0 ≤ δf j := fun j ↦ by
    dsimp only [δf]; split_ifs with hj; exacts [Real.sqrt_nonneg _, le_rfl]
  let σ : ℕ → ℝ := fun i ↦ if hi : i ≤ n then
      (K_M : ℝ) * τ * (∑ j ∈ Finset.Icc 1 i, ‖forwardDiff τ u (j - 1)‖) +
        a₀ * b₀ * ‖B.posRpow (1 / 2) ⟨u i, hu.mem_posRpow_half_B hB hmB_pos hmB hi⟩‖ +
        (‖N‖ / 2) * (‖forwardDiff τ u i‖ + ‖forwardDiff τ u (i - 1)‖) + ‖f i‖ + ‖M (u 0)‖
    else 0
  have hσ_nn : ∀ i, 1 ≤ i → i ≤ n - 1 → 0 ≤ σ i := fun i _ hi₂ ↦ by
    have hin : i ≤ n := by omega
    simp only [σ, hin, ↓reduceDIte]
    have : 0 ≤ ∑ j ∈ Finset.Icc 1 i, ‖forwardDiff τ u (j - 1)‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  have hfd_le : ∀ j, 1 ≤ j → j ≤ n → ‖forwardDiff τ u (j - 1)‖ ≤ δf j := fun j _ hjn ↦ by
    rw [hδf_eq j hjn]; exact norm_forwardDiff_le_sqrt_discreteLyapunov ha₂.le hψ₁_nn hψ₃_nn u j _ _
      _ _
  have hstep_lam : ∀ i, 1 ≤ i → i ≤ n - 1 →
      δf (i + 1) ^ 2 - δf i ^ 2 ≤ τ * (δf i + δf (i + 1)) * σ i := fun i hi₁ hi₂ ↦ by
    have hin : i ≤ n := by omega
    have hi1n : i + 1 ≤ n := by omega
    rw [hδf_eq i hin, hδf_eq (i + 1) hi1n]; dsimp only [δ]
    rw [Real.sq_sqrt (discreteLyapunov_nonneg ha₂.le hψ₁_nn hψ₃_nn u (i + 1) _ _ _ _),
      Real.sq_sqrt (discreteLyapunov_nonneg ha₂.le hψ₁_nn hψ₃_nn u i _ _ _ _)]
    have hlyap := discreteLyapunov_succ_le hA hmA_pos hmA hB hmB_pos hmB ha₁.le hτ hψ₁_cont
      hψ₂_mono hψ₃_cont hu hi₁ hi₂
    have hforc := abs_inner_step_forcing_le (N := N) (f := f) hB hmB_pos hmB hdom_BA hb₀.le hAB
      hdom_AC ha₀.le hCA hM hτ hi₁ (hu.mem_domain_B hin) (hu.mem_domain_C hin)
    have hfd_i := hfd_le i hi₁ hin
    have hfd_i1 : ‖forwardDiff τ u i‖ ≤ δf (i + 1) := by
      simpa [Nat.add_sub_cancel] using hfd_le (i + 1) (by omega) hi1n
    have hσ_def : σ i = (K_M : ℝ) * τ * (∑ j ∈ Finset.Icc 1 i, ‖forwardDiff τ u (j - 1)‖) +
        a₀ * b₀ * ‖B.posRpow (1 / 2) ⟨u i, hu.mem_posRpow_half_B hB hmB_pos hmB hin⟩‖ +
        (‖N‖ / 2) * (‖forwardDiff τ u i‖ + ‖forwardDiff τ u (i - 1)‖) + ‖f i‖ + ‖M (u 0)‖ := by
      simp [σ, hin]
    have hprod : τ * (‖forwardDiff τ u i‖ + ‖forwardDiff τ u (i - 1)‖) * σ i ≤
        τ * (δf i + δf (i + 1)) * σ i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hτ.le) (hσ_nn i hi₁ hi₂)
    rw [← hσ_def] at hforc; rw [hδf_eq i hin, hδf_eq (i + 1) hi1n] at hprod
    dsimp only [δ] at hprod; dsimp only at hlyap hforc; linarith
  have hquad : ∀ k, 1 ≤ k → k ≤ n - 1 →
      δf (k + 1) ^ 2 ≤ δf 1 ^ 2 + τ * ∑ i ∈ Finset.Icc 1 k, (δf i + δf (i + 1)) * σ i := by
    intro k hk₁ hk₂
    have htel : ∀ m ≥ 1,
        δf (m + 1) ^ 2 - δf 1 ^ 2 = ∑ i ∈ Finset.Icc 1 m, (δf (i + 1) ^ 2 - δf i ^ 2) := by
      refine Nat.le_induction (by simp) fun m _ ih ↦ ?_
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← ih]; ring
    have hsum_le : ∑ i ∈ Finset.Icc 1 k, (δf (i + 1) ^ 2 - δf i ^ 2) ≤
        τ * ∑ i ∈ Finset.Icc 1 k, (δf i + δf (i + 1)) * σ i := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      simpa [mul_assoc] using hstep_lam i (Finset.mem_Icc.mp hi).1
        ((Finset.mem_Icc.mp hi).2.trans hk₂)
    linarith [htel k hk₁]
  have hlin_σ : ∀ k, 1 ≤ k → k ≤ n - 1 →
      δf (k + 1) ≤ δf 1 + 2 * τ * ∑ i ∈ Finset.Icc 1 k, σ i := fun k hk₁ hk₂ ↦
    bihari_quadratic_step (m := n - 1) hτ.le (fun j _ _ ↦ hδf_nn j) hσ_nn hquad hk₁ hk₂
  have he26 : ∀ k, 1 ≤ k → k ≤ n - 1 →
      δf (k + 1) ≤ C_step * τ * (∑ i ∈ Finset.Icc 1 k, δf i) + (τ * ‖N‖) * δf (k + 1) +
        (δf 1 + 2 * t_bar * ‖M (u 0)‖ + 2 * τ * ∑ i ∈ Finset.Icc 1 k, ‖f i‖) := by
    intro k hk₁ hk₂
    have hkτ : (k : ℝ) * τ ≤ t_bar := by
      have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      dsimp only [τ]; rw [← mul_div_assoc, div_le_iff₀ hn_pos]
      exact (mul_le_mul_of_nonneg_right hkn ht_bar.le).trans_eq (mul_comm _ _)
    have hσ_each : ∀ i ∈ Finset.Icc 1 k, σ i ≤
        (K_M : ℝ) * τ * (∑ j ∈ Finset.Icc 1 k, δf j) +
          a₀ * b₀ * Real.sqrt (2 / a₂) * δf i +
          (‖N‖ / 2) * (δf (i + 1) + δf i) + ‖f i‖ + ‖M (u 0)‖ := by
      intro i hi
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
      have hin : i ≤ n := by omega
      have hi1n : i + 1 ≤ n := by omega
      simp only [σ, hin, ↓reduceDIte]
      have h1 : ∑ j ∈ Finset.Icc 1 i, ‖forwardDiff τ u (j - 1)‖ ≤ ∑ j ∈ Finset.Icc 1 k, δf j :=
        (Finset.sum_le_sum fun j hj ↦ hfd_le j (Finset.mem_Icc.mp hj).1
          (by have := (Finset.mem_Icc.mp hj).2; omega)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hi₂)
            fun j _ _ ↦ hδf_nn j)
      have hB_i : ‖B.posRpow (1 / 2) ⟨u i, hu.mem_posRpow_half_B hB hmB_pos hmB hin⟩‖ ≤
          Real.sqrt (2 / a₂) * δf i := by
        rw [hδf_eq i hin]
        exact norm_posRpow_half_le_sqrt_discreteLyapunov ha₂ hψ₁_nn hψ₃_nn u i _ _ _ _
      have h3 : ‖forwardDiff τ u i‖ ≤ δf (i + 1) := by
        simpa [Nat.add_sub_cancel] using hfd_le (i + 1) (by omega) hi1n
      linarith [mul_le_mul_of_nonneg_left hB_i (by positivity : 0 ≤ a₀ * b₀),
        mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (K_M : ℝ) * τ),
        mul_le_mul_of_nonneg_left (add_le_add h3 (hfd_le i hi₁ hin)) (by positivity : 0 ≤ ‖N‖ / 2)]
    exact (linear_sigma_sum_bound hk₁ hτ.le (NNReal.coe_nonneg K_M) (norm_nonneg N)
      (norm_nonneg (M (u 0))) hδf_nn hkτ (hlin_σ k hk₁ hk₂) hσ_each).trans_eq
      (by dsimp only [C_step]; ring)
  have hK_gr_nn : 0 ≤ K_gr := by dsimp only [K_gr, C_step]; positivity
  intro k hk₁ hk₂
  rcases eq_or_lt_of_le hk₁ with rfl | hk_gt
  · intro η
    rw [show Real.exp (K_gr * gridPoint τ (1 - 2)) = 1 by simp, mul_one]
    have hinv_ge_one : 1 ≤ (1 - τ * ‖N‖)⁻¹ :=
      (one_le_inv₀ hτN).mpr (by nlinarith [hτ.le, norm_nonneg N])
    have hδ1_nn : 0 ≤ δ 1 (by omega) := Real.sqrt_nonneg _
    have hη_ge : δ 1 (by omega) ≤ η := by
      dsimp only [η]; rw [show ∑ i ∈ Finset.Icc 1 (1 - 1), ‖f i‖ = 0 by simp, mul_zero, add_zero]
      linarith [mul_nonneg ht_bar.le (norm_nonneg (M (u 0)))]
    have h1 := mul_le_mul hinv_ge_one hη_ge hδ1_nn (by positivity)
    have h2 : 0 ≤ K_gr * τ * δ 1 (by omega) := by positivity
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    intro η
    have hm₁ : 1 ≤ m := by omega
    have hm₂ : m ≤ n - 1 := by omega
    have hη_eq : η = δ 1 (by omega) + 2 * t_bar * ‖M (u 0)‖ +
        2 * τ * ∑ i ∈ Finset.Icc 1 m, ‖f i‖ := by dsimp only [η]; rw [Nat.add_sub_cancel]
    have hstep_m : ∀ j, 1 ≤ j → j ≤ m →
        δf (j + 1) ≤ (K_gr * τ) * (∑ i ∈ Finset.Icc 1 j, δf i) + (1 - τ * ‖N‖)⁻¹ * η := by
      intro j hj₁ hj₂
      have hj_e26 := he26 j hj₁ (hj₂.trans hm₂)
      have hsub : ∑ i ∈ Finset.Icc 1 j, ‖f i‖ ≤ ∑ i ∈ Finset.Icc 1 m, ‖f i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hj₂)
          fun _ _ _ ↦ norm_nonneg _
      have hη_mono : δf 1 + 2 * t_bar * ‖M (u 0)‖ + 2 * τ * ∑ i ∈ Finset.Icc 1 j, ‖f i‖ ≤ η := by
        rw [hη_eq, ← hδf_eq 1 (by omega)]
        linarith [mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 2 * τ)]
      have hmul := mul_le_mul_of_nonneg_left
        (show (1 - τ * ‖N‖) * δf (j + 1) ≤ C_step * τ * (∑ i ∈ Finset.Icc 1 j, δf i) + η by
          linarith) (inv_nonneg.mpr hτN.le)
      rw [inv_mul_cancel_left₀ hτN.ne'] at hmul; exact hmul.trans_eq (by dsimp only [K_gr]; ring)
    have hη_nn : 0 ≤ η := by
      rw [hη_eq]
      have : 0 ≤ ∑ i ∈ Finset.Icc 1 m, ‖f i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have : 0 ≤ δ 1 (by omega) := Real.sqrt_nonneg _
      positivity
    have hgr := discrete_gronwall_sum_Icc hm₁ (mul_nonneg hK_gr_nn hτ.le)
      (mul_nonneg (inv_nonneg.mpr hτN.le) hη_nn) (hδf_nn 1) hstep_m
    rw [hδf_eq (m + 1) hk₂, hδf_eq 1 (by omega)] at hgr
    rwa [show ((m - 1 : ℕ) : ℝ) * (K_gr * τ) = K_gr * gridPoint τ (m + 1 - 2) by
      rw [show m + 1 - 2 = m - 1 by omega, gridPoint_def]; ring] at hgr

omit [CompleteSpace H] in
private lemma uniform_step_damping_margin {t_bar : ℝ} (ht_bar : 0 < t_bar) (N : H →L[ℝ] H) :
    ∃ θ > 0, ∀ n : ℕ, 1 < n → 0 < 1 - (t_bar / (n : ℝ)) * ‖N‖ →
      θ ≤ 1 - (t_bar / (n : ℝ)) * ‖N‖ := by
  let x : ℝ := t_bar * ‖N‖
  have hx_nn : 0 ≤ x := mul_nonneg ht_bar.le (norm_nonneg N)
  let n₀ : ℕ := max 2 (Nat.floor x + 1)
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast (by omega : 0 < n₀)
  have hx_lt_n₀ : x < (n₀ : ℝ) := (Nat.lt_floor_add_one x).trans_le
    (by simpa [Nat.cast_add, Nat.cast_one] using
      (by exact_mod_cast le_max_right 2 (Nat.floor x + 1) :
        ((Nat.floor x + 1 : ℕ) : ℝ) ≤ (n₀ : ℝ)))
  have hθ_pos : 0 < 1 - (t_bar / (n₀ : ℝ)) * ‖N‖ := by
    rwa [div_mul_eq_mul_div, sub_pos, div_lt_one hn₀_pos]
  refine ⟨1 - (t_bar / (n₀ : ℝ)) * ‖N‖, hθ_pos, fun n hn hpos ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans hn)
  have hx_lt_n : x < (n : ℝ) := by rwa [div_mul_eq_mul_div, sub_pos, div_lt_one hn_pos] at hpos
  have hfloor_lt : Nat.floor x < n := (Nat.floor_lt hx_nn).mpr hx_lt_n
  have hn₀_le_n : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast max_le (by omega) (by omega)
  have hdiv := div_le_div_of_nonneg_left hx_nn hn₀_pos hn₀_le_n
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]; linarith

private lemma exists_initial_lyapunov_root_bound {A B : H →ₗ.[ℝ] H} {M : H → H} {K_M : ℝ≥0}
    {ψ₁ ψ₃ : ℝ → ℝ} {a₂ b₀ mA mB : ℝ}
    (hA : IsSelfAdjoint A) (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hM : LipschitzWith K_M M) (ha₂ : 0 < a₂)
    (hψ₁_cont : ContinuousOn ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₃_cont : ContinuousOn ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s)
    (R_d0 R_B0 R_B1 : ℝ) :
    ∃ Δ₁_max ≥ 0, ∃ M0_max ≥ 0,
      ∀ (τ : ℝ) (u : ℕ → H)
        (hB0_mem : u 0 ∈ (B.posRpow (1 / 2)).domain) (hB1_mem : u 1 ∈ (B.posRpow (1 / 2)).domain)
        (hA0_mem : u 0 ∈ (A.posRpow (1 / 2)).domain) (hA1_mem : u 1 ∈ (A.posRpow (1 / 2)).domain),
        ‖forwardDiff τ u 0‖ ≤ R_d0 →
        ‖B.posRpow (1 / 2) ⟨u 0, hB0_mem⟩‖ ≤ R_B0 →
        ‖B.posRpow (1 / 2) ⟨u 1, hB1_mem⟩‖ ≤ R_B1 →
        Real.sqrt (discreteLyapunov A B ψ₁ ψ₃ a₂ τ u 1 hB1_mem hB0_mem hA1_mem hA0_mem) ≤
          Δ₁_max ∧ ‖M (u 0)‖ ≤ M0_max := by
  let Rd := max R_d0 0; let RB0 := max R_B0 0; let RB1 := max R_B1 0
  let R_γ : ℝ := max (((b₀ / Real.sqrt mA) * RB0) ^ 2) (((b₀ / Real.sqrt mA) * RB1) ^ 2)
  let R_ϑ : ℝ := max ((mB ^ (-(1 / 2 : ℝ)) * RB0) ^ 2) ((mB ^ (-(1 / 2 : ℝ)) * RB1) ^ 2)
  obtain ⟨s₁, hs₁_mem, hs₁_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_max_of_le_left (sq_nonneg _))) (hψ₁_cont.mono Icc_subset_Ici_self)
  obtain ⟨s₃, hs₃_mem, hs₃_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_max_of_le_left (sq_nonneg _))) (hψ₃_cont.mono Icc_subset_Ici_self)
  have hψ₁_s₁_nn : 0 ≤ ψ₁ s₁ := hψ₁_nn s₁ hs₁_mem.1
  have hψ₃_s₃_nn : 0 ≤ ψ₃ s₃ := hψ₃_nn s₃ hs₃_mem.1
  let Λ₁_max : ℝ := Rd ^ 2 + (a₂ / 2) * (RB1 ^ 2 + RB0 ^ 2) +
    (1 / 2) * (2 * (ψ₁ s₁ * R_γ) + 2 * (ψ₃ s₃ * R_ϑ))
  let M0_max : ℝ := ‖M 0‖ + (K_M : ℝ) * (mB ^ (-(1 / 2 : ℝ)) * RB0)
  refine ⟨Real.sqrt Λ₁_max, Real.sqrt_nonneg _, M0_max, by dsimp [M0_max, RB0]; positivity, ?_⟩
  intro τ u hB0_mem hB1_mem hA0_mem hA1_mem hd0 hB0 hB1
  have hu0_B := hB0.trans (le_max_left R_B0 0)
  have hu1_B := hB1.trans (le_max_left R_B1 0)
  have hu0_norm : ‖u 0‖ ≤ mB ^ (-(1 / 2 : ℝ)) * RB0 :=
    (B.norm_le_inv_rpow_mul_norm_posRpow hB hmB_pos hmB (by positivity : (0 : ℝ) ≤ 1 / 2)
      ⟨u 0, hB0_mem⟩).trans (mul_le_mul_of_nonneg_left hu0_B (by positivity))
  have hu1_norm : ‖u 1‖ ≤ mB ^ (-(1 / 2 : ℝ)) * RB1 :=
    (B.norm_le_inv_rpow_mul_norm_posRpow hB hmB_pos hmB (by positivity : (0 : ℝ) ≤ 1 / 2)
      ⟨u 1, hB1_mem⟩).trans (mul_le_mul_of_nonneg_left hu1_B (by positivity))
  have hγ0_le : ‖A.posRpow (1 / 2) ⟨u 0, hA0_mem⟩‖ ^ 2 ≤ R_γ :=
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_posRpow_half_le_div_sqrt_mul_posRpow_half hA hmA_pos
      hmA hB hmB_pos hmB hdom_BA hb₀.le hAB ⟨u 0, hB0_mem⟩).trans
      (mul_le_mul_of_nonneg_left hu0_B (by positivity))) 2).trans (le_max_left _ _)
  have hγ1_le : ‖A.posRpow (1 / 2) ⟨u 1, hA1_mem⟩‖ ^ 2 ≤ R_γ :=
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_posRpow_half_le_div_sqrt_mul_posRpow_half hA hmA_pos
      hmA hB hmB_pos hmB hdom_BA hb₀.le hAB ⟨u 1, hB1_mem⟩).trans
      (mul_le_mul_of_nonneg_left hu1_B (by positivity))) 2).trans (le_max_right _ _)
  have hint_bd : ∀ {ψ : ℝ → ℝ} {R s₀ x : ℝ}, ContinuousOn ψ (Ici 0) → 0 ≤ ψ s₀ →
      IsMaxOn ψ (Icc 0 R) s₀ → 0 ≤ x → x ≤ R → (∫ s in (0 : ℝ)..x, ψ s) ≤ ψ s₀ * R :=
    fun {ψ R s₀ x} hψ hs₀ hmax hx0 hxR ↦
      ((intervalIntegral.integral_mono_on hx0
        ((hψ.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx0) intervalIntegrable_const
        fun s hs ↦ hmax ⟨hs.1, hs.2.trans hxR⟩).trans_eq (by simp [mul_comm])).trans
        (mul_le_mul_of_nonneg_left hxR hs₀)
  refine ⟨Real.sqrt_le_sqrt ?_, ?_⟩
  · rw [discreteLyapunov_def]; simp only [Nat.sub_self]
    have hfd0 := pow_le_pow_left₀ (norm_nonneg _) (hd0.trans (le_max_left R_d0 0)) 2
    have hB1_sq := pow_le_pow_left₀ (norm_nonneg _) hu1_B 2
    have hB0_sq := pow_le_pow_left₀ (norm_nonneg _) hu0_B 2
    have hμ1 := hint_bd hψ₁_cont hψ₁_s₁_nn hs₁_max (sq_nonneg _) hγ1_le
    have hμ0 := hint_bd hψ₁_cont hψ₁_s₁_nn hs₁_max (sq_nonneg _) hγ0_le
    have hν1 := hint_bd hψ₃_cont hψ₃_s₃_nn hs₃_max (sq_nonneg _)
      ((pow_le_pow_left₀ (norm_nonneg _) hu1_norm 2).trans (le_max_right _ _))
    have hν0 := hint_bd hψ₃_cont hψ₃_s₃_nn hs₃_max (sq_nonneg _)
      ((pow_le_pow_left₀ (norm_nonneg _) hu0_norm 2).trans (le_max_left _ _))
    dsimp only [Λ₁_max]; nlinarith [ha₂.le]
  · have hdist : ‖M (u 0) - M 0‖ ≤ (K_M : ℝ) * ‖u 0‖ := by
      simpa [dist_eq_norm] using hM.dist_le_mul (u 0) 0
    have htri := norm_add_le (M (u 0) - M 0) (M 0)
    simp only [sub_add_cancel] at htri; dsimp only [M0_max]
    linarith [mul_le_mul_of_nonneg_left hu0_norm (NNReal.coe_nonneg K_M)]

/-- **Uniform boundedness of discrete solutions and first-order difference quotients:** under the
coercive self-adjoint operator hierarchy $D(B) \subseteq D(A) \subseteq D(C)$, Lipschitz
nonlinearity $M$, nonnegative continuous $\psi_1, \psi_3$, monotone $\psi_2$, and uniform bounds on
the initial data $(\|\Delta u_0/\tau\|, \|B^{1/2} u_0\|, \|B^{1/2} u_1\|)$ and discrete forcing
$\|f_k\|$, there exist constants $c_1 > 0$ and $c_2 > 0$ independent of $n$, $u$, and $f$ such
that $\|\Delta u_{k-1}/\tau\| \le c_1$ for $1 \le k \le n$ and $\|B^{1/2} u_k\| \le c_2$ for
$0 \le k \le n$ whenever $1 - (\bar{t}/n)\|N\| > 0$. -/
theorem ball_discrete_uniform_bound {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {K_M : ℝ≥0} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hM : LipschitzWith K_M M) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht_bar : 0 < t_bar)
    (hψ₁_cont : ContinuousOn ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂_mono : MonotoneOn ψ₂ (Ici 0))
    (hψ₃_cont : ContinuousOn ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s)
    (R_d0 R_B0 R_B1 R_f : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ (n : ℕ) (hn : 1 < n),
        let τ : ℝ := t_bar / (n : ℝ)
        0 < 1 - τ * ‖N‖ →
        ∀ (u f : ℕ → H) (hu : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u f),
          ‖forwardDiff τ u 0‖ ≤ R_d0 →
          ‖B.posRpow (1 / 2) ⟨u 0, hu.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le n)⟩‖ ≤ R_B0 →
          ‖B.posRpow (1 / 2) ⟨u 1, hu.mem_posRpow_half_B hB hmB_pos hmB hn.le⟩‖ ≤ R_B1 →
          (∀ k, 1 ≤ k → k ≤ n - 1 → ‖f k‖ ≤ R_f) →
          (∀ k, 1 ≤ k → k ≤ n → ‖forwardDiff τ u (k - 1)‖ ≤ c₁) ∧
            (∀ k (hk : k ≤ n),
              ‖B.posRpow (1 / 2) ⟨u k, hu.mem_posRpow_half_B hB hmB_pos hmB hk⟩‖ ≤ c₂) := by
  obtain ⟨θ, hθ_pos, hθ_margin⟩ := uniform_step_damping_margin ht_bar N
  obtain ⟨Δ₁_max, hΔ₁_nn, M0_max, hM0_nn, hinit⟩ := exists_initial_lyapunov_root_bound hA hmA_pos
    hmA hB hmB_pos hmB hdom_BA hb₀ hAB hM ha₂ hψ₁_cont hψ₁_nn hψ₃_cont hψ₃_nn R_d0 R_B0 R_B1
  obtain ⟨Rf, hRf_def, hRf_nn⟩ : ∃ Rf, Rf = max R_f 0 ∧ 0 ≤ Rf := ⟨max R_f 0, rfl, le_max_right _ _⟩
  obtain ⟨C_step, hC_def, hC_nn⟩ :
      ∃ c, c = 2 * (K_M : ℝ) * t_bar + 2 * a₀ * b₀ * Real.sqrt (2 / a₂) + 2 * ‖N‖ ∧ 0 ≤ c :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨H_max, hH_def, hH_nn⟩ :
      ∃ h, h = Δ₁_max + 2 * t_bar * M0_max + 2 * t_bar * Rf ∧ 0 ≤ h := ⟨_, rfl, by positivity⟩
  obtain ⟨K_max, hK_def, hK_nn⟩ : ∃ k, k = θ⁻¹ * C_step ∧ 0 ≤ k := ⟨_, rfl, by positivity⟩
  obtain ⟨D_unif, hD_def, hD_nn⟩ :
      ∃ d, d = (θ⁻¹ * H_max + K_max * t_bar * Δ₁_max) * Real.exp (K_max * t_bar) ∧ 0 ≤ d :=
    ⟨_, rfl, by positivity⟩
  refine ⟨D_unif + 1, by positivity, Real.sqrt (2 / a₂) * D_unif + 1, by positivity, ?_⟩
  intro n hn τ hτN u f hu hd0 hB0 hB1 hf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans hn)
  have hτ : 0 < τ := div_pos ht_bar hn_pos
  have hτ_le_tbar : τ ≤ t_bar := div_le_self ht_bar.le (by exact_mod_cast (by omega : 1 ≤ n))
  have hinv_le : (1 - τ * ‖N‖)⁻¹ ≤ θ⁻¹ := inv_anti₀ hθ_pos (hθ_margin n hn hτN)
  obtain ⟨hδ1_le, hM0_le⟩ := hinit (t_bar / (n : ℝ)) u
    (hu.mem_posRpow_half_B hB hmB_pos hmB (by omega))
    (hu.mem_posRpow_half_B hB hmB_pos hmB (by omega))
    (hu.mem_posRpow_half_A (by omega)) (hu.mem_posRpow_half_A (by omega)) hd0 hB0 hB1
  have hquant := ball_discrete_gronwall_bound hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀ hAB
    hdom_AC ha₀ hCA hM ha₁ ha₂ ht_bar hψ₁_cont hψ₁_nn hψ₂_mono hψ₃_cont hψ₃_nn hn hτN hu
  have hδk_le : ∀ (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n),
      Real.sqrt (discreteLyapunov A B ψ₁ ψ₃ a₂ (t_bar / (n : ℝ)) u k
        (hu.mem_posRpow_half_B hB hmB_pos hmB hk₂)
        (hu.mem_posRpow_half_B hB hmB_pos hmB (by omega))
        (hu.mem_posRpow_half_A hk₂) (hu.mem_posRpow_half_A (by omega))) ≤ D_unif := by
    intro k hk₁ hk₂
    have hqk := hquant k hk₁ hk₂
    dsimp only at hqk
    rw [← hC_def] at hqk
    obtain ⟨δ1, hδ1_def⟩ : ∃ d, d = Real.sqrt (discreteLyapunov A B ψ₁ ψ₃ a₂ (t_bar / (n : ℝ)) u 1
        (hu.mem_posRpow_half_B hB hmB_pos hmB (by omega))
        (hu.mem_posRpow_half_B hB hmB_pos hmB (by omega))
        (hu.mem_posRpow_half_A (by omega)) (hu.mem_posRpow_half_A (by omega))) := ⟨_, rfl⟩
    rw [← hδ1_def] at hδ1_le hqk
    have hδ1_nn : 0 ≤ δ1 := hδ1_def ▸ Real.sqrt_nonneg _
    have h1 : ∑ i ∈ Finset.Icc 1 (k - 1), ‖f i‖ ≤ ((k - 1 : ℕ) : ℝ) * Rf := by
      refine (Finset.sum_le_sum fun i hi ↦ (hf i (Finset.mem_Icc.mp hi).1
        (by have := (Finset.mem_Icc.mp hi).2; omega)).trans
        (hRf_def ▸ le_max_left R_f 0)).trans_eq ?_
      rw [Finset.sum_const, show (Finset.Icc 1 (k - 1)).card = k - 1 by rw [Nat.card_Icc]; omega,
        nsmul_eq_mul]
    have hk_grid : ∀ m ≤ n, (m : ℝ) * τ ≤ t_bar := fun m hm ↦ by
      have hmn : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hm
      dsimp only [τ]; rw [← mul_div_assoc, div_le_iff₀ hn_pos]
      exact (mul_le_mul_of_nonneg_right hmn ht_bar.le).trans_eq (mul_comm _ _)
    have hf_sum : 2 * τ * (∑ i ∈ Finset.Icc 1 (k - 1), ‖f i‖) ≤ 2 * t_bar * Rf := by
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * τ),
        mul_le_mul_of_nonneg_left (hk_grid (k - 1) (by omega)) (by positivity : 0 ≤ 2 * Rf)]
    have hη_nn : 0 ≤ δ1 + 2 * t_bar * ‖M (u 0)‖ + 2 * τ * ∑ i ∈ Finset.Icc 1 (k - 1), ‖f i‖ := by
      have : 0 ≤ ∑ i ∈ Finset.Icc 1 (k - 1), ‖f i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      positivity
    have hη_le : δ1 + 2 * t_bar * ‖M (u 0)‖ + 2 * τ * (∑ i ∈ Finset.Icc 1 (k - 1), ‖f i‖) ≤
        H_max := by
      rw [hH_def]
      linarith [mul_le_mul_of_nonneg_left hM0_le (by positivity : 0 ≤ 2 * t_bar)]
    have hK_le : (1 - τ * ‖N‖)⁻¹ * C_step ≤ K_max :=
      hK_def ▸ mul_le_mul_of_nonneg_right hinv_le hC_nn
    have hgrid_le : gridPoint τ (k - 2) ≤ t_bar := by
      rw [gridPoint_def]; exact hk_grid (k - 2) (by omega)
    have ha := mul_le_mul hinv_le hη_le hη_nn (inv_nonneg.mpr hθ_pos.le)
    have hb := mul_le_mul (mul_le_mul hK_le hτ_le_tbar hτ.le hK_nn) hδ1_le hδ1_nn
      (mul_nonneg hK_nn ht_bar.le)
    have hexp_le : Real.exp (((1 - τ * ‖N‖)⁻¹ * C_step) * gridPoint τ (k - 2)) ≤
        Real.exp (K_max * t_bar) :=
      Real.exp_le_exp.mpr (mul_le_mul hK_le hgrid_le (by rw [gridPoint_def]; positivity) hK_nn)
    refine hqk.trans ?_; rw [hD_def]
    exact mul_le_mul (by linarith) hexp_le (Real.exp_nonneg _) (by positivity)
  refine ⟨fun k hk₁ hk₂ ↦ ?_, fun k hk ↦ ?_⟩
  · linarith [(norm_forwardDiff_le_sqrt_discreteLyapunov ha₂.le hψ₁_nn hψ₃_nn u k
      (hu.mem_posRpow_half_B hB hmB_pos hmB hk₂) (hu.mem_posRpow_half_B hB hmB_pos hmB (by omega))
      (hu.mem_posRpow_half_A hk₂) (hu.mem_posRpow_half_A (by omega))).trans (hδk_le k hk₁ hk₂)]
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · linarith [(norm_posRpow_half_pred_le_sqrt_discreteLyapunov ha₂ hψ₁_nn hψ₃_nn u 1
        (hu.mem_posRpow_half_B hB hmB_pos hmB (by omega))
        (hu.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le n))
        (hu.mem_posRpow_half_A (by omega)) (hu.mem_posRpow_half_A (Nat.zero_le n))).trans
        (mul_le_mul_of_nonneg_left (hδk_le 1 le_rfl (by omega)) (Real.sqrt_nonneg _))]
    · linarith [(norm_posRpow_half_le_sqrt_discreteLyapunov ha₂ hψ₁_nn hψ₃_nn u k
        (hu.mem_posRpow_half_B hB hmB_pos hmB hk) (hu.mem_posRpow_half_B hB hmB_pos hmB (by omega))
        (hu.mem_posRpow_half_A hk) (hu.mem_posRpow_half_A (by omega))).trans
        (mul_le_mul_of_nonneg_left (hδk_le k hk_pos hk) (Real.sqrt_nonneg _))]

/-- Specialization of `ball_discrete_uniform_bound` to grid evaluations $f_k = f(t_k)$ of a
continuous forcing function $f \in C([0, \bar{t}], H)$. -/
theorem ball_discrete_uniform_bound_of_continuousOn {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H}
    {M : H → H} {K_M : ℝ≥0} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ} {f : ℝ → H}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hM : LipschitzWith K_M M) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht_bar : 0 < t_bar)
    (hψ₁_cont : ContinuousOn ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂_mono : MonotoneOn ψ₂ (Ici 0))
    (hψ₃_cont : ContinuousOn ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s)
    (hf_cont : ContinuousOn f (Icc 0 t_bar)) (R_d0 R_B0 R_B1 : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ (n : ℕ) (hn : 1 < n),
        let τ : ℝ := t_bar / (n : ℝ)
        0 < 1 - τ * ‖N‖ →
        ∀ (u : ℕ → H) (hu : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u
            (fun k ↦ f (gridPoint τ k))),
          ‖forwardDiff τ u 0‖ ≤ R_d0 →
          ‖B.posRpow (1 / 2) ⟨u 0, hu.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le n)⟩‖ ≤ R_B0 →
          ‖B.posRpow (1 / 2) ⟨u 1, hu.mem_posRpow_half_B hB hmB_pos hmB hn.le⟩‖ ≤ R_B1 →
          (∀ k, 1 ≤ k → k ≤ n → ‖forwardDiff τ u (k - 1)‖ ≤ c₁) ∧
            (∀ k (hk : k ≤ n),
              ‖B.posRpow (1 / 2) ⟨u k, hu.mem_posRpow_half_B hB hmB_pos hmB hk⟩‖ ≤ c₂) := by
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht_bar.le) hf_cont.norm
  obtain ⟨c₁, hc₁, c₂, hc₂, hunif⟩ := ball_discrete_uniform_bound hA hmA_pos hmA hB hmB_pos hmB
    hdom_BA hb₀ hAB hdom_AC ha₀ hCA hM ha₁ ha₂ ht_bar hψ₁_cont hψ₁_nn hψ₂_mono hψ₃_cont hψ₃_nn
    R_d0 R_B0 R_B1 ‖f t₀‖
  refine ⟨c₁, hc₁, c₂, hc₂, fun n hn hτN u hu hd0 hB0 hB1 ↦
    hunif n hn hτN u (fun k ↦ f (gridPoint (t_bar / (n : ℝ)) k)) hu hd0 hB0 hB1 fun k _ hk₂ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans hn)
  have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
  refine ht₀_max ?_; rw [gridPoint_def]; refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hn_pos]
  exact (mul_le_mul_of_nonneg_right hkn ht_bar.le).trans_eq (mul_comm _ _)

end CoreGronwall

end UniformBoundsProof

/-! ### 3. Corollary Estimates for Operator Images, Central Differences, and Energy Increments -/

section CorollaryRemarks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniform boundedness of $\|B^{1/2} u_k\| \le c_2$ implies uniform boundedness of
$\|A u_k\| \le b_0 c_2$, $\|A^{1/2} u_k\| \le (b_0 / \sqrt{m_A}) c_2$, and
$\|u_k\| \le (1 / \sqrt{m_B}) c_2$ for all $k \le n$. -/
theorem uniform_bound_apply_A_and_posRpow_half {A B : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    {n : ℕ} {u : ℕ → H} (huBh : ∀ k ≤ n, u k ∈ (B.posRpow (1 / 2)).domain)
    {c₂ : ℝ} (hc₂ : ∀ k (hk : k ≤ n), ‖B.posRpow (1 / 2) ⟨u k, huBh k hk⟩‖ ≤ c₂)
    {k : ℕ} (hk : k ≤ n) :
    ‖A ⟨u k, posRpow_half_domain_le_of_isSelfAdjoint hA hB hmB_pos hmB hdom_BA hAB
        (huBh k hk)⟩‖ ≤ b₀ * c₂ ∧
      ‖A.posRpow (1 / 2) ⟨u k, A.domain_le_posRpow_half hA hmA_pos hmA
        (posRpow_half_domain_le_of_isSelfAdjoint hA hB hmB_pos hmB hdom_BA hAB
          (huBh k hk))⟩‖ ≤ (b₀ / Real.sqrt mA) * c₂ ∧
      ‖u k‖ ≤ (1 / Real.sqrt mB) * c₂ := by
  refine ⟨(norm_apply_le_posRpow_half_of_isSelfAdjoint hA hB hmB_pos hmB hdom_BA hb₀ hAB
      ⟨u k, huBh k hk⟩).trans (mul_le_mul_of_nonneg_left (hc₂ k hk) hb₀),
    (norm_posRpow_half_le_div_sqrt_mul_posRpow_half hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀ hAB
      ⟨u k, huBh k hk⟩).trans (mul_le_mul_of_nonneg_left (hc₂ k hk) (by positivity)), ?_⟩
  have hu_le := B.norm_le_inv_rpow_mul_norm_posRpow hB hmB_pos hmB
    (by positivity : (0 : ℝ) ≤ 1 / 2) ⟨u k, huBh k hk⟩
  rw [Real.rpow_neg hmB_pos.le, ← Real.sqrt_eq_rpow, ← one_div] at hu_le
  exact hu_le.trans (mul_le_mul_of_nonneg_left (hc₂ k hk) (by positivity))

/-- Uniform boundedness of adjacent forward differences $\|\Delta u_{k-1}/\tau\| \le c_1$
($1 \le k \le n$) implies uniform boundedness of symmetric central differences
$\|\delta u_k\| \le c_1$ ($1 \le k \le n - 1$). -/
theorem norm_centralDiff_le_of_forwardDiff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ c₁ : ℝ} (hτ : 0 < τ) {n : ℕ} {u : ℕ → E}
    (hfd : ∀ k, 1 ≤ k → k ≤ n → ‖forwardDiff τ u (k - 1)‖ ≤ c₁)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1) :
    ‖centralDiff τ u k‖ ≤ c₁ := by
  have hk_succ := hfd (k + 1) (by omega) (by omega); simp only [Nat.add_sub_cancel] at hk_succ
  exact (norm_centralDiff_le hτ u hk₁).trans (by linarith [hfd k hk₁ (by omega)])

/-- Polarization identity $\|A^{1/2} u\|^2 - \|A^{1/2} v\|^2 = \langle u - v,\, A u + A v\rangle$
for a coercive self-adjoint operator $A$ on $D(A)$. -/
theorem sub_norm_sq_posRpow_half_eq_inner {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA) (u v : A.domain) :
    ‖A.posRpow (1 / 2) ⟨(u : H), A.domain_le_posRpow_half hA hmA_pos hmA u.2⟩‖ ^ 2 -
        ‖A.posRpow (1 / 2) ⟨(v : H), A.domain_le_posRpow_half hA hmA_pos hmA v.2⟩‖ ^ 2 =
      ⟪(u : H) - (v : H), A u + A v⟫_ℝ := by
  rw [A.norm_sq_posRpow_half hA hmA_pos hmA u, A.norm_sq_posRpow_half hA hmA_pos hmA v,
    inner_sub_left, inner_add_right, inner_add_right]
  have hsym : ⟪(v : H), A u⟫_ℝ = ⟪(u : H), A v⟫_ℝ := by
    rw [real_inner_comm (A u) (v : H), hA.isFormalAdjoint u v]
  linarith

/-- Uniform boundedness of $\|A u_k\| \le C_A$ ($0 \le k \le n$) and
$\|\Delta u_{k-1}/\tau\| \le c_1$ ($1 \le k \le n$) implies
$|(\gamma_k - \gamma_{k-1})/\tau| \le 2 c_1 C_A$ for $1 \le k \le n$. -/
theorem abs_sub_norm_sq_posRpow_half_div_le {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA) {τ c₁ C_A : ℝ} (hτ : 0 < τ)
    {n : ℕ} {u : ℕ → H} (huA : ∀ k ≤ n, u k ∈ A.domain)
    (hAu : ∀ k (hk : k ≤ n), ‖A ⟨u k, huA k hk⟩‖ ≤ C_A)
    (hfd : ∀ k, 1 ≤ k → k ≤ n → ‖forwardDiff τ u (k - 1)‖ ≤ c₁)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n) :
    |(‖A.posRpow (1 / 2) ⟨u k, A.domain_le_posRpow_half hA hmA_pos hmA (huA k hk₂)⟩‖ ^ 2 -
        ‖A.posRpow (1 / 2) ⟨u (k - 1),
          A.domain_le_posRpow_half hA hmA_pos hmA (huA (k - 1) (by omega))⟩‖ ^ 2) / τ| ≤
      2 * c₁ * C_A := by
  have hdiff : u k - u (k - 1) = τ • forwardDiff τ u (k - 1) := by
    simpa [Nat.sub_add_cancel hk₁] using sub_eq_smul_forwardDiff hτ.ne' u (k - 1)
  rw [sub_norm_sq_posRpow_half_eq_inner hA hmA_pos hmA ⟨u k, huA k hk₂⟩
    ⟨u (k - 1), huA (k - 1) (by omega)⟩, hdiff, real_inner_smul_left,
    mul_div_cancel_left₀ _ hτ.ne']
  have hc1_nn : 0 ≤ c₁ := (norm_nonneg _).trans (hfd k hk₁ hk₂)
  have hsum_A : ‖A ⟨u k, huA k hk₂⟩ + A ⟨u (k - 1), huA (k - 1) (by omega)⟩‖ ≤ 2 * C_A :=
    (norm_add_le _ _).trans (by linarith [hAu k hk₂, hAu (k - 1) (by omega)])
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (hfd k hk₁ hk₂) hsum_A (norm_nonneg _) hc1_nn).trans_eq (by ring))

/-- Uniform boundedness of $\|A u_k\| \le C_A$ ($0 \le k \le n$) and
$\|\Delta u_{k-1}/\tau\| \le c_1$ ($1 \le k \le n$) implies
$|(\gamma_{k+1} - \gamma_{k-1})/(2\tau)| \le 2 c_1 C_A$ for $1 \le k \le n - 1$. -/
theorem abs_centralDiff_norm_sq_posRpow_half_le {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA) {τ c₁ C_A : ℝ} (hτ : 0 < τ)
    {n : ℕ} {u : ℕ → H} (huA : ∀ k ≤ n, u k ∈ A.domain)
    (hAu : ∀ k (hk : k ≤ n), ‖A ⟨u k, huA k hk⟩‖ ≤ C_A)
    (hfd : ∀ k, 1 ≤ k → k ≤ n → ‖forwardDiff τ u (k - 1)‖ ≤ c₁)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1) :
    |(‖A.posRpow (1 / 2) ⟨u (k + 1),
          A.domain_le_posRpow_half hA hmA_pos hmA (huA (k + 1) (by omega))⟩‖ ^ 2 -
        ‖A.posRpow (1 / 2) ⟨u (k - 1),
          A.domain_le_posRpow_half hA hmA_pos hmA (huA (k - 1) (by omega))⟩‖ ^ 2) / (2 * τ)| ≤
      2 * c₁ * C_A := by
  let γ : ∀ j (hj : j ≤ n), ℝ := fun j hj ↦
    ‖A.posRpow (1 / 2) ⟨u j, A.domain_le_posRpow_half hA hmA_pos hmA (huA j hj)⟩‖ ^ 2
  have hsplit : (γ (k + 1) (by omega) - γ (k - 1) (by omega)) / (2 * τ) =
      ((γ (k + 1) (by omega) - γ k (by omega)) / τ +
        (γ k (by omega) - γ (k - 1) (by omega)) / τ) / 2 := by field_simp [hτ.ne']; ring
  have h1 := abs_sub_norm_sq_posRpow_half_div_le hA hmA_pos hmA hτ huA hAu hfd
    (k := k + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at h1
  have h2 := abs_sub_norm_sq_posRpow_half_div_le hA hmA_pos hmA hτ huA hAu hfd hk₁ (by omega)
  change |(γ (k + 1) (by omega) - γ (k - 1) (by omega)) / (2 * τ)| ≤ 2 * c₁ * C_A
  rw [hsplit, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have htri := abs_add_le ((γ (k + 1) (by omega) - γ k (by omega)) / τ)
    ((γ k (by omega) - γ (k - 1) (by omega)) / τ)
  dsimp only [γ] at htri; linarith

end CorollaryRemarks

/-! ### 4. Infinite-Dimensional Counterexample When `1 - τ ‖N‖ ≤ 0` -/

section StepGuardCounterexample

/-- On the infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ equipped with the
unbounded coercive self-adjoint operators $A = \mathrm{natLinShiftDiag}$ and
$B = \mathrm{natSqShiftDiag}$, dropping the temporal damping step guard $1 - \tau \|N\| > 0$
allows an unbounded one-parameter family of discrete solutions sharing identical zero initial values
$u_0 = u_1 = 0$ and zero forcing $f = 0$, while satisfying all standing operator, regularity, and
monotonicity hypotheses. -/
theorem exists_unbounded_ballDiscreteSolution_of_step_damping_violated :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let A : H →ₗ.[ℝ] H := natLinShiftDiag
    let B : H →ₗ.[ℝ] H := natSqShiftDiag
    let C : H →ₗ.[ℝ] H := natLinShiftDiag
    let N : H →L[ℝ] H := (-4 : ℝ) • ContinuousLinearMap.id ℝ H
    let M : H → H := fun _ ↦ 0
    let ψ : ℝ → ℝ := fun _ ↦ 0
    let t_bar : ℝ := 2
    let n : ℕ := 2
    let τ : ℝ := t_bar / (n : ℝ)
    ¬ FiniteDimensional ℝ H ∧
      IsSelfAdjoint A ∧ A.HasLowerBound 1 ∧
      IsSelfAdjoint B ∧ B.HasLowerBound 1 ∧
      B.domain < A.domain ∧ A.domain ≠ ⊤ ∧
      (∀ v : B.domain,
        ‖A ⟨(v : H), natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le v.2⟩‖ ^ 2 ≤
          (1 : ℝ) ^ 2 * ⟪(v : H), B v⟫_ℝ) ∧
      A.domain ≤ C.domain ∧ (∀ v : A.domain, ‖C v‖ ≤ 1 * ‖A v‖) ∧
      LipschitzWith 0 M ∧ ContDiffOn ℝ 2 ψ (Ici 0) ∧
      (∀ s ≥ 0, 0 ≤ ψ s) ∧ MonotoneOn ψ (Ici 0) ∧
      1 - τ * ‖N‖ ≤ 0 ∧
      ∀ K : ℝ, ∃ u : ℕ → H,
        ∃ hu : IsBallDiscreteSolution A B C N M ψ ψ ψ 1 1 τ n u (fun _ ↦ 0),
          u 0 = 0 ∧ u 1 = 0 ∧
          K < ‖forwardDiff τ u (n - 1)‖ ∧
          K < ‖B.posRpow (1 / 2) ⟨u n,
            hu.mem_posRpow_half_B isSelfAdjoint_natSqShiftDiag zero_lt_one
              hasLowerBound_natSqShiftDiag le_rfl⟩‖ := by
  intro H A B C N M ψ t_bar n τ
  have hτ_eq : τ = 1 := by dsimp [τ, t_bar, n]; norm_num
  let e₀ : H := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]; rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have hN_ge : 4 ≤ ‖N‖ := by
    have hNe : ‖N e₀‖ = 4 := by change ‖(-4 : ℝ) • e₀‖ = 4; rw [norm_smul, he₀_norm]; norm_num
    have hle := N.le_opNorm e₀; rw [hNe, he₀_norm, mul_one] at hle; exact hle
  refine ⟨not_finiteDimensional_lp_two_real, isSelfAdjoint_natLinShiftDiag,
    hasLowerBound_natLinShiftDiag, isSelfAdjoint_natSqShiftDiag, hasLowerBound_natSqShiftDiag,
    natSqShiftDiag_domain_lt_natLinShiftDiag_domain, natLinShiftDiag_domain_ne_top,
    fun v ↦ by rw [one_pow, one_mul, norm_sq_natLinShiftDiag_eq_inner_natSqShiftDiag v],
    le_rfl, fun v ↦ by rw [one_mul], LipschitzWith.const 0, contDiffOn_const,
    fun _ _ ↦ le_rfl, monotoneOn_const, by rw [hτ_eq, one_mul]; linarith, fun K ↦ ?_⟩
  let R : ℝ := |K| + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let u : ℕ → H := fun k ↦ if k = 2 then R • e₀ else 0
  have hu2 : u 2 = R • e₀ := by simp [u]
  have hu1 : u 1 = 0 := by simp [u]
  have hu0 : u 0 = 0 := by simp [u]
  have huB : ∀ k ≤ n, u k ∈ B.domain := fun k _ ↦ by
    dsimp [u, B]; split_ifs
    · exact natSqShiftDiag.domain.smul_mem R (single_mem_natSqShiftDiag_domain 0)
    · exact natSqShiftDiag.domain.zero_mem
  have hu_sol : IsBallDiscreteSolution A B C N M ψ ψ ψ 1 1 τ n u (fun _ ↦ 0) := by
    refine IsBallDiscreteSolution.of_mem_domain_B
      natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le le_rfl
      isSelfAdjoint_natLinShiftDiag zero_lt_one hasLowerBound_natLinShiftDiag huB ?_
    intro k hk₁ hk₂
    obtain rfl : k = 1 := by dsimp [n] at hk₂; omega
    dsimp only [ψ, M]; simp only [integralMean_const, sub_self, zero_div, zero_smul, one_smul,
      add_zero]
    have hsec : secondDiff τ u 1 = R • e₀ := by rw [secondDiff_def, hτ_eq, hu2, hu1, hu0]; simp
    have hcd : centralDiff τ u 1 = (R / 2) • e₀ := by
      rw [centralDiff_def, hτ_eq, hu2, hu0, sub_zero, smul_smul]; congr 1; ring
    have hsym : symAvg u 1 = (R / 2) • e₀ := by
      rw [symAvg_def, hu2, hu0, add_zero, smul_smul]; congr 1; ring
    have hB_smul : ∀ (v : H) (hv : v ∈ B.domain), v = (R / 2) • e₀ → B ⟨v, hv⟩ = (R / 2) • e₀ :=
      fun v hv hv_eq ↦ by
        rw [show (⟨v, hv⟩ : B.domain) = (R / 2) • ⟨e₀, single_mem_natSqShiftDiag_domain 0⟩ from
          Subtype.ext hv_eq, B.map_smul, show B ⟨e₀, single_mem_natSqShiftDiag_domain 0⟩ = e₀ by
            simpa [B, e₀] using natSqShiftDiag_single 0]
    have hC1 : ∀ (hm : u 1 ∈ C.domain), C ⟨u 1, hm⟩ = 0 := fun hm ↦ by
      rw [show (⟨u 1, hm⟩ : C.domain) = 0 from Subtype.ext hu1, C.map_zero]
    have hN1 : N (centralDiff τ u 1) = (-2 * R) • e₀ := by
      rw [hcd]; change (-4 : ℝ) • ((R / 2) • e₀) = (-2 * R) • e₀; rw [smul_smul]; congr 1; ring
    rw [hsec, hB_smul _ _ hcd, hB_smul _ _ hsym, hC1, hN1, add_zero]; module
  refine ⟨u, hu_sol, hu0, hu1, ?_, ?_⟩
  · have hfd : forwardDiff τ u (n - 1) = R • e₀ := by
      dsimp [n]; rw [forwardDiff_def, hτ_eq, hu2, hu1, inv_one, one_smul, sub_zero]
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, he₀_norm, mul_one]
    dsimp [R]; linarith [le_abs_self K]
  · rw [show (⟨u n, hu_sol.mem_posRpow_half_B isSelfAdjoint_natSqShiftDiag zero_lt_one
        hasLowerBound_natSqShiftDiag le_rfl⟩ : (B.posRpow (1 / 2)).domain) =
        R • ⟨e₀, single_mem_natSqShiftDiag_posRpow_half_domain 0⟩ from Subtype.ext hu2,
      (B.posRpow (1 / 2)).map_smul,
      show B.posRpow (1 / 2) ⟨e₀, single_mem_natSqShiftDiag_posRpow_half_domain 0⟩ = e₀ by
        simpa [B, e₀] using posRpow_half_natSqShiftDiag_single 0,
      norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, he₀_norm, mul_one]
    dsimp [R]; linarith [le_abs_self K]

end StepGuardCounterexample

end Papers.arxiv_2201_12345

end
