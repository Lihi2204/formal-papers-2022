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

public import Papers.arxiv_2201_12345.Stability
public import Papers.arxiv_2201_12345.TruncationError

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Error Estimates and Second-Order Convergence of the Semi-Discrete Scheme

Initial acceleration formula from the continuous Cauchy equation at $t = 0$, starting-step
domain regularity, nonlinear discrete error perturbation bounds, and uniform $O(\tau^2)$
convergence of the three-layer symmetric semi-discrete scheme for Rogava, Tsiklauri, and
Vashakidze (`arXiv:2201.12345v1`,
`Rogava_Tsiklauri_Vashakidze_-_Article_Ball_Eq._2022-Updt.tex`).
All declarations are verified under standard Lean axioms.

## Main declarations

* **Initial acceleration & starting step:** `derivWithin_comp_ballEnergyTrajectory`,
  `init_second_deriv_eq_of_cauchy`, `init_data_and_taylorStepOne_mem_domain_B`.
* **Discrete error perturbation:** `grid_sub_mem_posRpow_half_B`,
  `ball_discrete_error_perturbation_bound`.
* **Second-order convergence:** `ball_discrete_convergence_order_two`,
  `ball_discrete_convergence_order_two_of_contDiffOn_three`,
  `natSqShiftDiag_ball_convergence_order_two`.

## Source correspondence

* Section 6 (`eq1_1` line 775, `theorem6.1_a` line 787): `derivWithin_comp_ballEnergyTrajectory`,
  `init_second_deriv_eq_of_cauchy`, `init_data_and_taylorStepOne_mem_domain_B`.
* Section 6 (`eq14`, `Azk` lines 825–828): `grid_sub_mem_posRpow_half_B`,
  `ball_discrete_error_perturbation_bound`.
* Section 6 (`theorem6.1`, `theorem6.1_a`–`theorem6.1_c`, `eq1_1`, `eq_R`, `eq26`, `Th`
  lines 782–838): `ball_discrete_convergence_order_two`,
  `ball_discrete_convergence_order_two_of_contDiffOn_three`,
  `natSqShiftDiag_ball_convergence_order_two`.

## Formalization Notes

* **Erratum 3b (`theorem5.1` & `theorem6.1`):** Because the error estimate invokes the nonlinear
  perturbation stability bound, uniform $O(\tau^2)$ convergence holds for step sizes
  $\tau = \bar{t}/n \le \tau_0$ ($\tau_0 > 0$ independent of $n$ and $u_{\mathrm{disc}}$); the
  companion counterexample `not_perturbation_bound_without_small_step` in
  `Papers.arxiv_2201_12345.Stability` shows that omitting step-size smallness invalidates
  stability and uniqueness on $\ell^2(\mathbb{N}, \mathbb{R})$.
* **Erratum 4 (`theorem6.1`, `eq_R`, `Th`):** Section 1 assumes only
  $\psi_1, \psi_2, \psi_3 \in C^2([0, \infty))$ with $\psi_2$ monotone, under which
  `not_convergence_order_two_of_contDiffOn_two` in
  `Papers.arxiv_2201_12345.TruncationCounterexample` disproves $O(\tau^2)$ convergence on
  $\ell^2(\mathbb{N}, \mathbb{R})$. `ball_discrete_convergence_order_two` establishes the sharp
  $O(\tau^2)$ rate when $\psi_2''$ is locally Lipschitz on compact subintervals $[0, R]$ of
  $[0, \infty)$, and `ball_discrete_convergence_order_two_of_contDiffOn_three` specializes to
  $\psi_2 \in C^3([0, \infty))$.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_12345

open Filter LinearPMap MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace LinearPMap NNReal ENNReal

/-! ### 1. Initial Acceleration Formula and Starting-Step Domain Regularity -/

section InitialAcceleration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma continuousOn_apply_A_derivWithin_of_cauchy {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H}
    {M : H → H} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ} {φ₀ φ₁ : H} {f u : ℝ → H}
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ}
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (ht_bar : 0 < t_bar)
    (hsol : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u) :
    ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 t_bar then
      A ⟨derivWithin u (Icc 0 t_bar) t, hdom_BA (hsol.derivWithin_mem_domain_B ht)⟩ else 0)
      (Icc 0 t_bar) := by
  let Bu' : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 t_bar then
    B ⟨derivWithin u (Icc 0 t_bar) t, hsol.derivWithin_mem_domain_B ht⟩ else 0
  let Au' : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 t_bar then
    A ⟨derivWithin u (Icc 0 t_bar) t, hdom_BA (hsol.derivWithin_mem_domain_B ht)⟩ else 0
  have hu'_cont : ContinuousOn (derivWithin u (Icc 0 t_bar)) (Icc 0 t_bar) :=
    hsol.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc ht_bar) one_le_two
  have hBu'_cont : ContinuousOn Bu' (Icc 0 t_bar) :=
    hsol.continuousOn_apply_B_derivWithin (fun _ ht ↦ hsol.derivWithin_mem_domain_B ht)
  intro t ht
  rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have h1 : Tendsto (fun s ↦ ‖derivWithin u (Icc 0 t_bar) s - derivWithin u (Icc 0 t_bar) t‖)
      (𝓝[Icc 0 t_bar] t) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr (hu'_cont t ht))
  have h2 : Tendsto (fun s ↦ ‖Bu' s - Bu' t‖) (𝓝[Icc 0 t_bar] t) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr (hBu'_cont t ht))
  have h_upper : Tendsto (fun s ↦ Real.sqrt (b₀ ^ 2 *
      (‖derivWithin u (Icc 0 t_bar) s - derivWithin u (Icc 0 t_bar) t‖ * ‖Bu' s - Bu' t‖)))
      (𝓝[Icc 0 t_bar] t) (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto (b₀ ^ 2 * (0 * 0))).comp
      ((h1.mul h2).const_mul (b₀ ^ 2))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_upper
  filter_upwards [self_mem_nhdsWithin] with s hs
  let w : B.domain := ⟨derivWithin u (Icc 0 t_bar) s, hsol.derivWithin_mem_domain_B hs⟩ -
    ⟨derivWithin u (Icc 0 t_bar) t, hsol.derivWithin_mem_domain_B ht⟩
  have hAw : Au' s - Au' t = A ⟨(w : H), hdom_BA w.2⟩ := by
    simp only [Au', hs, ht, ↓reduceDIte, ← A.map_sub]; rfl
  have hBw : B w = Bu' s - Bu' t := by
    simp only [w, B.map_sub, Bu', hs, ht, ↓reduceDIte]
  refine Real.le_sqrt_of_sq_le ?_
  rw [hAw]
  exact (hAB w).trans (by
    rw [hBw]; exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sq_nonneg b₀))

/-- Pointwise chain-rule formula for the time derivative of $\psi_2(\|A^{1/2} u(t)\|^2)$ along a
classical Cauchy solution on $[0, \bar{t}]$:
$(\psi_2 \circ \zeta)'(t) = 2 \psi_2'(\|A^{1/2} u(t)\|^2) \langle A u(t), u'(t)\rangle$. -/
theorem derivWithin_comp_ballEnergyTrajectory {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H}
    {M : H → H} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ} {φ₀ φ₁ : H} {f u : ℝ → H}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ}
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hψ₂ : ContDiffOn ℝ 1 ψ₂ (Ici 0)) (ht_bar : 0 < t_bar)
    (hsol : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u)
    {t : ℝ} (ht : t ∈ Icc 0 t_bar) :
    derivWithin (ψ₂ ∘ ballEnergyTrajectory A t_bar u) (Icc 0 t_bar) t =
      2 * derivWithin ψ₂ (Ici 0) (‖A.posRpow (1 / 2) ⟨u t, hsol.mem_posRpow_half_A ht⟩‖ ^ 2) *
        ⟪A ⟨u t, hsol.mem_domain_A ht⟩, derivWithin u (Icc 0 t_bar) t⟫_ℝ := by
  let huA : ∀ s ∈ Icc 0 t_bar, u s ∈ A.domain := fun _ hs ↦ hdom_BA (hsol.mem_domain_B hs)
  let hu'A : ∀ s ∈ Icc 0 t_bar, derivWithin u (Icc 0 t_bar) s ∈ A.domain :=
    fun _ hs ↦ hdom_BA (hsol.derivWithin_mem_domain_B hs)
  obtain ⟨_, hd_Au, _⟩ := hasDerivWithinAt_apply_of_isSelfAdjoint hA ht_bar
    (hsol.contDiffOn.of_le one_le_two) huA hu'A
    (continuousOn_apply_A_derivWithin_of_cauchy hdom_BA hAB ht_bar hsol)
  let Au : ℝ → H := fun s ↦ if hs : s ∈ Icc 0 t_bar then A ⟨u s, huA s hs⟩ else 0
  let Au' : ℝ → H := fun s ↦
    if hs : s ∈ Icc 0 t_bar then A ⟨derivWithin u (Icc 0 t_bar) s, hu'A s hs⟩ else 0
  let ζ : ℝ → ℝ := ballEnergyTrajectory A t_bar u
  have hζ_inner : EqOn ζ (fun s ↦ ⟪u s, Au s⟫_ℝ) (Icc 0 t_bar) := fun s hs ↦ by
    dsimp only [ζ, Au]; simp only [hs, ↓reduceDIte]
    rw [ballEnergyTrajectory_apply_of_mem hs (A.domain_le_posRpow_half hA hmA_pos hmA (huA s hs))]
    exact A.norm_sq_posRpow_half hA hmA_pos hmA ⟨u s, huA s hs⟩
  have hd_prod := (((hsol.contDiffOn.of_le one_le_two).differentiableOn one_ne_zero t
    ht).hasDerivWithinAt).inner ℝ (hd_Au t ht)
  have hsym : ⟪u t, Au' t⟫_ℝ + ⟪derivWithin u (Icc 0 t_bar) t, Au t⟫_ℝ =
      2 * ⟪A ⟨u t, hsol.mem_domain_A ht⟩, derivWithin u (Icc 0 t_bar) t⟫_ℝ := by
    dsimp only [Au, Au']; simp only [ht, ↓reduceDIte]
    rw [(hA.isFormalAdjoint ⟨u t, huA t ht⟩ ⟨derivWithin u (Icc 0 t_bar) t, hu'A t ht⟩).symm,
      real_inner_comm (derivWithin u (Icc 0 t_bar) t),
      (congrArg A (Subtype.ext rfl) : A ⟨u t, huA t ht⟩ = A ⟨u t, hsol.mem_domain_A ht⟩)]; ring
  rw [hsym] at hd_prod
  have hmaps : MapsTo ζ (Icc 0 t_bar) (Ici 0) := fun s hs ↦ by
    dsimp only [ζ]; rw [ballEnergyTrajectory_apply_of_mem hs (hsol.mem_posRpow_half_A hs)]
    exact sq_nonneg _
  have hd_comp := ((hψ₂.differentiableOn one_ne_zero (ζ t) (hmaps ht)).hasDerivWithinAt).comp t
    (hd_prod.congr hζ_inner (hζ_inner ht)) hmaps
  rw [hd_comp.derivWithin (uniqueDiffOn_Icc ht_bar t ht)]; dsimp only [ζ]
  rw [ballEnergyTrajectory_apply_of_mem ht (hsol.mem_posRpow_half_A ht)]; ring

/-- Explicit formula for the initial acceleration $\varphi_2 = u''(0)$ of any classical Cauchy
solution on $[0, \bar{t}]$ in terms of the initial data $(\varphi_0, \varphi_1)$ and the initial
forcing $f(0)$. -/
theorem init_second_deriv_eq_of_cauchy {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ} {φ₀ φ₁ : H} {f u : ℝ → H}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ}
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hψ₂ : ContDiffOn ℝ 1 ψ₂ (Ici 0)) (ht_bar : 0 < t_bar)
    (hsol : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u) :
    let hφ₀B : φ₀ ∈ B.domain := hsol.init_zero ▸ hsol.mem_domain_B ⟨le_rfl, ht_bar.le⟩
    let hφ₁B : φ₁ ∈ B.domain := hsol.init_deriv ▸ hsol.derivWithin_mem_domain_B ⟨le_rfl, ht_bar.le⟩
    let hφ₀A : φ₀ ∈ A.domain := hsol.init_zero ▸ hsol.mem_domain_A ⟨le_rfl, ht_bar.le⟩
    let hφ₀Ah : φ₀ ∈ (A.posRpow (1 / 2)).domain :=
      hsol.init_zero ▸ hsol.mem_posRpow_half_A ⟨le_rfl, ht_bar.le⟩
    let hφ₀C : φ₀ ∈ C.domain := hsol.init_zero ▸ hsol.mem_domain_C ⟨le_rfl, ht_bar.le⟩
    iteratedDerivWithin 2 u (Icc 0 t_bar) 0 =
      f 0 - (a₁ • B ⟨φ₁, hφ₁B⟩ + a₂ • B ⟨φ₀, hφ₀B⟩ +
        ψ₁ (‖A.posRpow (1 / 2) ⟨φ₀, hφ₀Ah⟩‖ ^ 2) • A ⟨φ₀, hφ₀A⟩ +
        (2 * derivWithin ψ₂ (Ici 0) (‖A.posRpow (1 / 2) ⟨φ₀, hφ₀Ah⟩‖ ^ 2) *
          ⟪A ⟨φ₀, hφ₀A⟩, φ₁⟫_ℝ) • A ⟨φ₀, hφ₀A⟩ +
        ψ₃ (‖φ₀‖ ^ 2) • φ₀ + C ⟨φ₀, hφ₀C⟩ + N φ₁ + M φ₀) := by
  intro hφ₀B hφ₁B hφ₀A hφ₀Ah hφ₀C
  have h0 : (0 : ℝ) ∈ Icc 0 t_bar := ⟨le_rfl, ht_bar.le⟩
  let ζ_raw : ℝ → ℝ := fun s ↦
    if hs : s ∈ Icc 0 t_bar then ‖A.posRpow (1 / 2) ⟨u s, hsol.mem_posRpow_half_A hs⟩‖ ^ 2 else 0
  have hpde := hsol.pde_eq (fun _ hs ↦ hsol.mem_domain_B hs)
    (fun _ hs ↦ hsol.derivWithin_mem_domain_B hs) (fun _ hs ↦ hsol.mem_domain_A hs)
    (fun _ hs ↦ hsol.mem_posRpow_half_A hs) (fun _ hs ↦ hsol.mem_domain_C hs) h0
  dsimp only at hpde
  have hζ_eq : ζ_raw = ballEnergyTrajectory A t_bar u := by
    ext s; by_cases hs : s ∈ Icc 0 t_bar
    · simp only [ζ_raw, hs, ↓reduceDIte]
      exact (ballEnergyTrajectory_apply_of_mem hs (hsol.mem_posRpow_half_A hs)).symm
    · simp only [ζ_raw, hs, ↓reduceDIte, ballEnergyTrajectory_def]
  have hζ0 : ζ_raw 0 = ‖A.posRpow (1 / 2) ⟨φ₀, hφ₀Ah⟩‖ ^ 2 := by
    simp only [ζ_raw, h0, ↓reduceDIte]
    exact congrArg (fun x ↦ ‖A.posRpow (1 / 2) x‖ ^ 2) (Subtype.ext hsol.init_zero)
  change iteratedDerivWithin 2 u (Icc 0 t_bar) 0 + _ + _ + ψ₁ (ζ_raw 0) • _ +
    derivWithin (ψ₂ ∘ ζ_raw) (Icc 0 t_bar) 0 • _ + _ + _ + _ + _ = f 0 at hpde
  rw [hζ_eq, derivWithin_comp_ballEnergyTrajectory hA hmA_pos hmA hdom_BA hAB hψ₂ ht_bar hsol h0,
    ← hζ_eq, hζ0,
    (congrArg (fun x ↦ ‖A.posRpow (1 / 2) x‖) (Subtype.ext hsol.init_zero) :
      ‖A.posRpow (1 / 2) ⟨u 0, hsol.mem_posRpow_half_A h0⟩‖ = ‖A.posRpow (1 / 2) ⟨φ₀, hφ₀Ah⟩‖),
    (congrArg B (Subtype.ext hsol.init_deriv) :
      B ⟨derivWithin u (Icc 0 t_bar) 0, hsol.derivWithin_mem_domain_B h0⟩ = B ⟨φ₁, hφ₁B⟩),
    (congrArg B (Subtype.ext hsol.init_zero) : B ⟨u 0, hsol.mem_domain_B h0⟩ = B ⟨φ₀, hφ₀B⟩),
    (congrArg A (Subtype.ext hsol.init_zero) : A ⟨u 0, hsol.mem_domain_A h0⟩ = A ⟨φ₀, hφ₀A⟩),
    (congrArg C (Subtype.ext hsol.init_zero) : C ⟨u 0, hsol.mem_domain_C h0⟩ = C ⟨φ₀, hφ₀C⟩),
    hsol.init_zero, hsol.init_deriv] at hpde
  rw [← hpde]; abel

/-- Domain membership of the initial data $\varphi_0, \varphi_1, \varphi_2 = u''(0) \in D(B)$ and
of the second-order Taylor starting vector $\varphi_0 + \tau \varphi_1 + \frac{\tau^2}{2}\varphi_2
\in D(B)$ for any smooth Cauchy solution with $u''(t) \in D(B)$ on $[0, \bar{t}]$. -/
theorem init_data_and_taylorStepOne_mem_domain_B {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H}
    {M : H → H} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ} {φ₀ φ₁ : H} {f u : ℝ → H}
    (ht_bar : 0 < t_bar)
    (hsol : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u)
    (hu''B : ∀ t ∈ Icc 0 t_bar, iteratedDerivWithin 2 u (Icc 0 t_bar) t ∈ B.domain) :
    let φ₂ : H := iteratedDerivWithin 2 u (Icc 0 t_bar) 0
    φ₀ ∈ B.domain ∧ φ₁ ∈ B.domain ∧ φ₂ ∈ B.domain ∧
      ∀ τ : ℝ, taylorStepOne τ φ₀ φ₁ φ₂ ∈ B.domain := by
  have h0 : (0 : ℝ) ∈ Icc 0 t_bar := ⟨le_rfl, ht_bar.le⟩
  exact ⟨hsol.init_zero ▸ hsol.mem_domain_B h0,
    hsol.init_deriv ▸ hsol.derivWithin_mem_domain_B h0, hu''B 0 h0, fun τ ↦
    taylorStepOne_mem (hsol.init_zero ▸ hsol.mem_domain_B h0)
      (hsol.init_deriv ▸ hsol.derivWithin_mem_domain_B h0) (hu''B 0 h0)⟩

end InitialAcceleration

/-! ### 2. Nonlinear Discrete Error Perturbation Bound -/

section ErrorPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_cauchy_grid_trajectory_bounds {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H}
    {M : H → H} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ} {φ₀ φ₁ : H} {f u : ℝ → H}
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (ht_bar : 0 < t_bar)
    (hsol : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u) :
    ∃ c₁_u ≥ 0, ∃ c₂_u ≥ 0, ∀ {n : ℕ} (hn : 1 < n),
      let τ : ℝ := t_bar / (n : ℝ)
      (∀ j, 1 ≤ j → j ≤ n → ‖forwardDiff τ (fun m ↦ u (gridPoint τ m)) (j - 1)‖ ≤ c₁_u) ∧
      (∀ j (hj : j ≤ n), ‖B.posRpow (1 / 2) ⟨u (gridPoint τ j),
        B.domain_le_posRpow_half hB hmB_pos hmB
          (hsol.mem_domain_B (gridPoint_mem_Icc ht_bar.le (zero_lt_one.trans hn) hj))⟩‖ ≤
          c₂_u) := by
  have hne := nonempty_Icc.mpr ht_bar.le
  obtain ⟨s₁, _, hmax_u'⟩ := isCompact_Icc.exists_isMaxOn hne
    (hsol.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc ht_bar) one_le_two).norm
  obtain ⟨s₂, _, hmax_Bu⟩ := isCompact_Icc.exists_isMaxOn hne
    (hsol.continuousOn_apply_B (fun _ ht ↦ hsol.mem_domain_B ht)).norm
  let Mu' : ℝ := ‖derivWithin u (Icc 0 t_bar) s₁‖
  let MBu : ℝ := ‖(fun t ↦ if ht : t ∈ Icc 0 t_bar then B ⟨u t, hsol.mem_domain_B ht⟩ else 0) s₂‖
  refine ⟨Mu', norm_nonneg _, (1 / Real.sqrt mB) * MBu,
    mul_nonneg (by positivity) (norm_nonneg _), fun {n} hn ↦ ?_⟩
  intro τ
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have hτ_pos : 0 < τ := div_pos ht_bar (Nat.cast_pos.mpr hn_pos)
  refine ⟨fun j hj₁ hj₂ ↦ ?_, fun j hj ↦ ?_⟩
  · have hjm1 : gridPoint τ (j - 1) ∈ Icc 0 t_bar := gridPoint_mem_Icc ht_bar.le hn_pos (by omega)
    have hj_mem : gridPoint τ j ∈ Icc 0 t_bar := gridPoint_mem_Icc ht_bar.le hn_pos hj₂
    have hmvt := (convex_Icc (0 : ℝ) t_bar).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ ((hsol.contDiffOn.of_le one_le_two).differentiableOn one_ne_zero s
        hs).hasDerivWithinAt) (fun s hs ↦ hmax_u' hs) hjm1 hj_mem
    rw [forwardDiff_def, Nat.sub_add_cancel hj₁, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hτ_pos]
    rw [show gridPoint τ j - gridPoint τ (j - 1) = τ by rw [gridPoint_pred τ hj₁]; ring,
      Real.norm_eq_abs, abs_of_pos hτ_pos] at hmvt
    exact (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hτ_pos.le)).trans_eq
      (by dsimp only [Mu']; field_simp [hτ_pos.ne'])
  · have htj : gridPoint τ j ∈ Icc 0 t_bar := gridPoint_mem_Icc ht_bar.le hn_pos hj
    have hBu_le : ‖B ⟨u (gridPoint τ j), hsol.mem_domain_B htj⟩‖ ≤ MBu := by
      have h1 : ‖(fun t ↦ if ht : t ∈ Icc 0 t_bar then B ⟨u t, hsol.mem_domain_B ht⟩ else 0)
          (gridPoint τ j)‖ ≤ MBu := hmax_Bu htj
      simpa only [htj, ↓reduceDIte] using h1
    exact (norm_posRpow_half_le_one_div_sqrt_mul_norm hB hmB_pos hmB
      ⟨u (gridPoint τ j), hsol.mem_domain_B htj⟩).trans
      (mul_le_mul_of_nonneg_left hBu_le (by positivity))

/-- Domain membership $\tilde{z}_j = u(t_j) - u_{\mathrm{disc},j} \in D(B^{1/2})$ along grid nodes
$j \le n$ for any classical Cauchy solution $u$ and discrete solution $u_{\mathrm{disc}}$ when $B$
is coercive self-adjoint. -/
theorem grid_sub_mem_posRpow_half_B {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ} {φ₀ φ₁ : H} {f u : ℝ → H} {n : ℕ}
    {u_disc f_disc : ℕ → H} (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB)
    (hmB : B.HasLowerBound mB) (ht_bar : 0 < t_bar) (hn : 1 < n)
    (hsol : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u)
    (hu_disc : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ (t_bar / (n : ℝ)) n u_disc f_disc)
    {j : ℕ} (hj : j ≤ n) :
    u (gridPoint (t_bar / (n : ℝ)) j) - u_disc j ∈ (B.posRpow (1 / 2)).domain :=
  (B.posRpow (1 / 2)).domain.sub_mem
    (B.domain_le_posRpow_half hB hmB_pos hmB
      (hsol.mem_domain_B (gridPoint_mem_Icc ht_bar.le (zero_lt_one.trans hn) hj)))
    (hu_disc.mem_posRpow_half_B hB hmB_pos hmB hj)

/-- **Nonlinear discrete error perturbation bound:** for any classical Cauchy solution $u$ on
$[0, \bar{t}]$ with continuous forcing $f$ and any discrete solution $u_{\mathrm{disc}}$ with
uniformly bounded starting quantities, there exist $\tau_0 > 0$ and $c > 0$ independent of $n$ and
$u_{\mathrm{disc}}$ such that for $n > 1$, $\tau = \bar{t}/n \le \tau_0$, and $1 \le k \le n - 1$,
the approximation error $\tilde{z}_j = u(t_j) - u_{\mathrm{disc},j}$ satisfies
$\|B^{1/2} \tilde{z}_{k+1}\| + \|\Delta \tilde{z}_k / \tau\| \le
c (\|B^{1/2} \tilde{z}_0\| + \|\Delta \tilde{z}_0 / \tau\| +
\tau \|B^{1/2}(\Delta \tilde{z}_0 / \tau)\| + \tau \sum_{i=1}^k \|r_\tau(t_i)\|)$. -/
theorem ball_discrete_error_perturbation_bound {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H}
    {M : H → H} {K_M : ℝ≥0} (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA)
    (hmA : A.HasLowerBound mA) (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB)
    (hmB : B.HasLowerBound mB) (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖) (hM : LipschitzWith K_M M)
    {a₁ a₂ t_bar : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht_bar : 0 < t_bar) {ψ₁ ψ₂ ψ₃ : ℝ → ℝ}
    (hψ₁ : ContDiffOn ℝ 2 ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂ : ContDiffOn ℝ 2 ψ₂ (Ici 0)) (hψ₂_mono : MonotoneOn ψ₂ (Ici 0))
    (hψ₃ : ContDiffOn ℝ 2 ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s) {φ₀ φ₁ : H} {f u : ℝ → H}
    (hf : ContinuousOn f (Icc 0 t_bar))
    (hsol : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u) (R_d0 R_B0 R_B1 : ℝ) :
    ∃ τ₀ > 0, ∃ c > 0, ∀ (n : ℕ) (hn : 1 < n),
      let τ : ℝ := t_bar / (n : ℝ)
      τ ≤ τ₀ → ∀ (u_disc : ℕ → H)
        (hu_disc : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u_disc
          (fun k ↦ f (gridPoint τ k))),
        ‖forwardDiff τ u_disc 0‖ ≤ R_d0 →
        ‖B.posRpow (1 / 2) ⟨u_disc 0,
          hu_disc.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le n)⟩‖ ≤ R_B0 →
        ‖B.posRpow (1 / 2) ⟨u_disc 1,
          hu_disc.mem_posRpow_half_B hB hmB_pos hmB hn.le⟩‖ ≤ R_B1 →
        let z_tilde : ℕ → H := fun j ↦ u (gridPoint τ j) - u_disc j
        ∀ (k : ℕ), 1 ≤ k → ∀ (hk₂ : k ≤ n - 1),
          ‖B.posRpow (1 / 2) ⟨z_tilde (k + 1), grid_sub_mem_posRpow_half_B hB hmB_pos hmB
              ht_bar hn hsol hu_disc (by omega)⟩‖ + ‖forwardDiff τ z_tilde k‖ ≤
            c * (‖B.posRpow (1 / 2) ⟨z_tilde 0, grid_sub_mem_posRpow_half_B hB hmB_pos hmB
                ht_bar hn hsol hu_disc (Nat.zero_le n)⟩‖ + ‖forwardDiff τ z_tilde 0‖ +
              τ * ‖B.posRpow (1 / 2) ⟨forwardDiff τ z_tilde 0, forwardDiff_mem
                (grid_sub_mem_posRpow_half_B hB hmB_pos hmB ht_bar hn hsol hu_disc hn.le)
                (grid_sub_mem_posRpow_half_B hB hmB_pos hmB ht_bar hn hsol hu_disc
                  (Nat.zero_le n))⟩‖ +
              τ * ∑ i ∈ Finset.Icc 1 k, ‖truncationResidual A B N ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar u n i‖) := by
  obtain ⟨c₁_u, _, c₂_u, _, hcont_bd⟩ :=
    exists_cauchy_grid_trajectory_bounds hB hmB_pos hmB ht_bar hsol
  obtain ⟨t_f, _, hmax_f⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht_bar.le) hf.norm
  obtain ⟨c₁_d, _, c₂_d, _, hunif_d⟩ := ball_discrete_uniform_bound hA hmA_pos hmA hB hmB_pos hmB
    hdom_BA hb₀ hAB hdom_AC ha₀ hCA hM ha₁ ha₂ ht_bar hψ₁.continuousOn hψ₁_nn hψ₂_mono
    hψ₃.continuousOn hψ₃_nn R_d0 R_B0 R_B1 ‖f t_f‖
  obtain ⟨τ₁, hτ₁_pos, c, hc_pos, hpert⟩ := ball_discrete_perturbation_bound_of_trajectory_bounds
    hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀ hAB hdom_AC ha₀.le hCA hM ha₁ ha₂ ht_bar
    (hψ₁.of_le one_le_two) hψ₂ (hψ₃.of_le one_le_two) (max c₁_u c₁_d) (max c₂_u c₂_d)
  refine ⟨min τ₁ (1 / (2 * (‖N‖ + 1))), by positivity, c, hc_pos, ?_⟩
  intro n hn τ hτ_le u_disc hu_disc hdv0 hBv0 hBv1 z_tilde k hk₁ hk₂
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have hτN : 0 < 1 - τ * ‖N‖ := by
    have hN1_pos : 0 < ‖N‖ + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hτ_le.trans (min_le_right _ _)) hN1_pos.le
    rw [show (‖N‖ + 1) * (1 / (2 * (‖N‖ + 1))) = 1 / 2 by field_simp [hN1_pos.ne']] at hmul
    nlinarith [norm_nonneg N]
  obtain ⟨hfdv, hBv⟩ := hunif_d n hn hτN u_disc (fun j ↦ f (gridPoint τ j)) hu_disc hdv0 hBv0 hBv1
    fun i _ hi₂ ↦ hmax_f (gridPoint_mem_Icc ht_bar.le hn_pos (by omega))
  obtain ⟨hfdu, hBu⟩ := hcont_bd hn
  have hraw := hpert n hn (hτ_le.trans (min_le_left _ _)) (fun j ↦ u (gridPoint τ j)) u_disc
    (fun j ↦ f (gridPoint τ j) + truncationResidual A B N ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar u n j)
    (fun j ↦ f (gridPoint τ j)) (isBallDiscreteSolution_grid_of_cauchy ht_bar.le hn hsol) hu_disc
    (fun j hj ↦ (hBu j hj).trans (le_max_left _ _))
    (fun j hj ↦ (hBv j hj).trans (le_max_right _ _))
    (fun j hj₁ hj₂ ↦ (hfdu j hj₁ hj₂).trans (le_max_left _ _))
    (fun j hj₁ hj₂ ↦ (hfdv j hj₁ hj₂).trans (le_max_right _ _)) k hk₁ hk₂
  simp only [add_sub_cancel_left] at hraw; exact hraw

end ErrorPerturbation

/-! ### 3. Second-Order Convergence of the Three-Layer Semi-Discrete Scheme -/

section SecondOrderConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Second-order convergence of the three-layer semi-discrete scheme:** under the coercive
self-adjoint operator hierarchy $D(B) \subseteq D(A) \subseteq D(C)$, Lipschitz nonlinearity $M$,
$C^2$ nonnegative $\psi_1, \psi_3$, $C^2$ monotone $\psi_2$ with locally Lipschitz second
derivative $\psi_2''$ on compact subintervals $[0, R]$ of $[0, \infty)$, continuous forcing $f$,
and a classical Cauchy solution $u \in C^3([0, \bar{t}], H)$ with Lipschitz $u'''$ and Lipschitz
$B u''$ on $[0, \bar{t}]$, there exist $\tau_0 > 0$ and $c > 0$ independent of $n$ and
$u_{\mathrm{disc}}$ such that for all $n > 1$ with $\tau = \bar{t}/n \le \tau_0$, every discrete
solution $u_{\mathrm{disc}}$ initialized by $u_{\mathrm{disc},0} = \varphi_0$ and
$u_{\mathrm{disc},1} = \varphi_0 + \tau \varphi_1 + \frac{\tau^2}{2} u''(0)$, and every
$1 \le k \le n - 1$,
$\|B^{1/2}(u(t_{k+1}) - u_{\mathrm{disc},k+1})\| + \|\Delta(u(t_k) - u_{\mathrm{disc},k})/\tau\|
\le c \tau^2$. -/
theorem ball_discrete_convergence_order_two {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H}
    {M : H → H} {K_M : ℝ≥0} (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA)
    (hmA : A.HasLowerBound mA) (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB)
    (hmB : B.HasLowerBound mB) (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖) (hM : LipschitzWith K_M M)
    {a₁ a₂ t_bar : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht_bar : 0 < t_bar) {ψ₁ ψ₂ ψ₃ : ℝ → ℝ}
    (hψ₁ : ContDiffOn ℝ 2 ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂ : ContDiffOn ℝ 2 ψ₂ (Ici 0)) (hψ₂_mono : MonotoneOn ψ₂ (Ici 0))
    (hψ₂_lip : ∀ R ≥ 0, ∃ K : ℝ≥0, LipschitzOnWith K (iteratedDerivWithin 2 ψ₂ (Ici 0)) (Icc 0 R))
    (hψ₃ : ContDiffOn ℝ 2 ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s) {φ₀ φ₁ : H} {f u : ℝ → H}
    (hf : ContinuousOn f (Icc 0 t_bar))
    (hsol : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u)
    (hu_cd3 : ContDiffOn ℝ 3 u (Icc 0 t_bar)) {L_u3 : ℝ≥0}
    (hL_u3 : LipschitzOnWith L_u3 (iteratedDerivWithin 3 u (Icc 0 t_bar)) (Icc 0 t_bar))
    (hu''B : ∀ t ∈ Icc 0 t_bar, iteratedDerivWithin 2 u (Icc 0 t_bar) t ∈ B.domain) {L_Bu2 : ℝ≥0}
    (hL_Bu2 : LipschitzOnWith L_Bu2 (fun t ↦ if ht : t ∈ Icc 0 t_bar then
      B ⟨iteratedDerivWithin 2 u (Icc 0 t_bar) t, hu''B t ht⟩ else 0) (Icc 0 t_bar)) :
    let φ₂ : H := iteratedDerivWithin 2 u (Icc 0 t_bar) 0
    ∃ τ₀ > 0, ∃ c > 0, ∀ (n : ℕ) (hn : 1 < n),
      let τ : ℝ := t_bar / (n : ℝ)
      τ ≤ τ₀ → ∀ (u_disc : ℕ → H)
        (hu_disc : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u_disc
          (fun k ↦ f (gridPoint τ k))),
        u_disc 0 = φ₀ → u_disc 1 = taylorStepOne τ φ₀ φ₁ φ₂ →
        ∀ (k : ℕ), 1 ≤ k → ∀ (hk₂ : k ≤ n - 1),
          ‖B.posRpow (1 / 2) ⟨u (gridPoint τ (k + 1)) - u_disc (k + 1),
              grid_sub_mem_posRpow_half_B hB hmB_pos hmB ht_bar hn hsol hu_disc (by omega)⟩‖ +
            ‖forwardDiff τ (fun j ↦ u (gridPoint τ j) - u_disc j) k‖ ≤ c * τ ^ 2 := by
  intro φ₂
  obtain ⟨hφ₀B, hφ₁B, hφ₂B, _⟩ := init_data_and_taylorStepOne_mem_domain_B ht_bar hsol hu''B
  let hφ₀Bh : φ₀ ∈ (B.posRpow (1 / 2)).domain := B.domain_le_posRpow_half hB hmB_pos hmB hφ₀B
  let hφ₁Bh : φ₁ ∈ (B.posRpow (1 / 2)).domain := B.domain_le_posRpow_half hB hmB_pos hmB hφ₁B
  let hφ₂Bh : φ₂ ∈ (B.posRpow (1 / 2)).domain := B.domain_le_posRpow_half hB hmB_pos hmB hφ₂B
  let R_d0 : ℝ := ‖φ₁‖ + (t_bar / 2) * ‖φ₂‖
  let R_B0 : ℝ := ‖B.posRpow (1 / 2) ⟨φ₀, hφ₀Bh⟩‖
  let R_B1 : ℝ := R_B0 + t_bar * ‖B.posRpow (1 / 2) ⟨φ₁, hφ₁Bh⟩‖ +
    (t_bar ^ 2 / 2) * ‖B.posRpow (1 / 2) ⟨φ₂, hφ₂Bh⟩‖
  obtain ⟨τ₀, hτ₀_pos, c_pert, hc_pert_pos, herr⟩ :=
    ball_discrete_error_perturbation_bound hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀ hAB hdom_AC
      ha₀ hCA hM ha₁ ha₂ ht_bar hψ₁ hψ₁_nn hψ₂ hψ₂_mono hψ₃ hψ₃_nn hf hsol R_d0 R_B0 R_B1
  obtain ⟨C_R, hC_R_pos, hres⟩ := exists_norm_truncationResidual_le N a₁ a₂ ht_bar hA hmA_pos hmA
    hB hdom_BA hAB hψ₁ hψ₂ hψ₂_lip hψ₃ hu_cd3 hL_u3 (fun _ ht ↦ hsol.mem_domain_B ht)
    (fun _ ht ↦ hsol.derivWithin_mem_domain_B ht) hu''B hL_Bu2
  obtain ⟨C_init, hC_init_pos, hinit⟩ := exists_taylorStepOne_error_le hB hmB_pos hmB ht_bar hu_cd3
    (fun _ ht ↦ hsol.mem_domain_B ht) (fun _ ht ↦ hsol.derivWithin_mem_domain_B ht) hu''B hL_Bu2
  let c : ℝ := c_pert * (C_init + t_bar * C_R)
  refine ⟨τ₀, hτ₀_pos, c, by positivity, ?_⟩
  intro n hn τ hτ_le u_disc hu_disc hu0 hu1 k hk₁ hk₂
  let z_tilde : ℕ → H := fun j ↦ u (gridPoint τ j) - u_disc j
  let hzB : ∀ j ≤ n, z_tilde j ∈ (B.posRpow (1 / 2)).domain := fun _ hj ↦
    grid_sub_mem_posRpow_half_B hB hmB_pos hmB ht_bar hn hsol hu_disc hj
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have hτ_pos : 0 < τ := div_pos ht_bar (Nat.cast_pos.mpr hn_pos)
  have hτ_le_tbar : τ ≤ t_bar := div_le_self ht_bar.le (by exact_mod_cast hn_pos)
  have hdv0 : ‖forwardDiff τ u_disc 0‖ ≤ R_d0 := by
    have hfd_eq : forwardDiff τ u_disc 0 = φ₁ + (τ / 2) • φ₂ := by
      rw [forwardDiff_def, hu1, hu0, taylorStepOne_def]
      have hsub : (φ₀ + τ • φ₁ + (τ ^ 2 / 2) • φ₂) - φ₀ = τ • φ₁ + (τ ^ 2 / 2) • φ₂ := by abel
      rw [hsub, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]
      congr 1; field_simp [hτ_pos.ne']
    rw [hfd_eq]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hτ_pos)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hτ_le_tbar zero_le_two)
      (norm_nonneg φ₂)
  have hBv0 : ‖B.posRpow (1 / 2) ⟨u_disc 0,
      hu_disc.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le n)⟩‖ ≤ R_B0 := by
    rw [show (⟨u_disc 0, hu_disc.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le n)⟩ :
      (B.posRpow (1 / 2)).domain) = ⟨φ₀, hφ₀Bh⟩ from Subtype.ext hu0]
  have hBv1 : ‖B.posRpow (1 / 2) ⟨u_disc 1,
      hu_disc.mem_posRpow_half_B hB hmB_pos hmB hn.le⟩‖ ≤ R_B1 := by
    have h1_sub : (⟨u_disc 1, hu_disc.mem_posRpow_half_B hB hmB_pos hmB hn.le⟩ :
        (B.posRpow (1 / 2)).domain) =
        ⟨φ₀, hφ₀Bh⟩ + τ • ⟨φ₁, hφ₁Bh⟩ + (τ ^ 2 / 2) • ⟨φ₂, hφ₂Bh⟩ :=
      Subtype.ext (hu1.trans (taylorStepOne_def τ φ₀ φ₁ φ₂))
    rw [h1_sub, (B.posRpow (1 / 2)).map_add, (B.posRpow (1 / 2)).map_add,
      (B.posRpow (1 / 2)).map_smul, (B.posRpow (1 / 2)).map_smul]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hτ_pos,
      abs_of_pos (by positivity : 0 < τ ^ 2 / 2)]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hτ_le_tbar (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hτ_pos.le hτ_le_tbar 2) zero_le_two)
        (norm_nonneg _))
  have hbase := herr n hn hτ_le u_disc hu_disc hdv0 hBv0 hBv1 k hk₁ hk₂
  dsimp only at hbase
  have hz0_eq : z_tilde 0 = 0 := by
    dsimp only [z_tilde]; rw [gridPoint_zero, hsol.init_zero, hu0, sub_self]
  have hBz0 : ‖B.posRpow (1 / 2) ⟨z_tilde 0, hzB 0 (Nat.zero_le n)⟩‖ = 0 := by
    rw [show (⟨z_tilde 0, hzB 0 (Nat.zero_le n)⟩ : (B.posRpow (1 / 2)).domain) = 0 from
      Subtype.ext hz0_eq, (B.posRpow (1 / 2)).map_zero, norm_zero]
  let dz₀ : H := u τ - taylorStepOne τ (u 0) (derivWithin u (Icc 0 t_bar) 0) φ₂
  have hdzB : dz₀ ∈ B.domain := B.domain.sub_mem (hsol.mem_domain_B ⟨hτ_pos.le, hτ_le_tbar⟩)
    (taylorStepOne_mem (hsol.mem_domain_B ⟨le_rfl, ht_bar.le⟩)
      (hsol.derivWithin_mem_domain_B ⟨le_rfl, ht_bar.le⟩) hφ₂B)
  have hfd_z0 : forwardDiff τ z_tilde 0 = τ⁻¹ • dz₀ := by
    rw [forwardDiff_def, hz0_eq, sub_zero]
    dsimp only [z_tilde, dz₀]
    rw [gridPoint_def, Nat.cast_one, one_mul, hu1, hsol.init_zero, hsol.init_deriv]
  have hB_fdz0 : τ * ‖B.posRpow (1 / 2) ⟨forwardDiff τ z_tilde 0,
      forwardDiff_mem (hzB 1 hn.le) (hzB 0 (Nat.zero_le n))⟩‖ =
      ‖B.posRpow (1 / 2) ⟨dz₀, B.domain_le_posRpow_half hB hmB_pos hmB hdzB⟩‖ := by
    rw [show (⟨forwardDiff τ z_tilde 0,
        forwardDiff_mem (hzB 1 hn.le) (hzB 0 (Nat.zero_le n))⟩ : (B.posRpow (1 / 2)).domain) =
        τ⁻¹ • ⟨dz₀, B.domain_le_posRpow_half hB hmB_pos hmB hdzB⟩ from Subtype.ext hfd_z0,
      (B.posRpow (1 / 2)).map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hτ_pos,
      ← mul_assoc, mul_inv_cancel₀ hτ_pos.ne', one_mul]
  have hinit_bd : ‖forwardDiff τ z_tilde 0‖ + τ * ‖B.posRpow (1 / 2) ⟨forwardDiff τ z_tilde 0,
      forwardDiff_mem (hzB 1 hn.le) (hzB 0 (Nat.zero_le n))⟩‖ ≤ C_init * τ ^ 2 := by
    rw [hB_fdz0, hfd_z0, add_comm]; exact (hinit hτ_pos hτ_le_tbar).2.2.2.2
  have hsum_bd : τ * ∑ i ∈ Finset.Icc 1 k,
      ‖truncationResidual A B N ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar u n i‖ ≤ (t_bar * C_R) * τ ^ 2 := by
    have hsum_le : ∑ i ∈ Finset.Icc 1 k,
        ‖truncationResidual A B N ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar u n i‖ ≤ (k : ℝ) * (C_R * τ ^ 2) := by
      refine (Finset.sum_le_sum fun i hi ↦
        hres hn (Finset.mem_Icc.mp hi).1 ((Finset.mem_Icc.mp hi).2.trans hk₂)).trans_eq ?_
      rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
    have hkτ_le : (k : ℝ) * τ ≤ t_bar := by
      rw [← gridPoint_def]; exact (gridPoint_mem_Icc ht_bar.le hn_pos (by omega)).2
    refine (mul_le_mul_of_nonneg_left hsum_le hτ_pos.le).trans ?_
    rw [show τ * ((k : ℝ) * (C_R * τ ^ 2)) = ((k : ℝ) * τ) * (C_R * τ ^ 2) by ring,
      show (t_bar * C_R) * τ ^ 2 = t_bar * (C_R * τ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right hkτ_le (mul_nonneg hC_R_pos.le (sq_nonneg τ))
  refine hbase.trans ?_
  change _ * (‖B.posRpow (1 / 2) ⟨z_tilde 0, hzB 0 (Nat.zero_le n)⟩‖ + _ + _ + _) ≤ _
  rw [hBz0, zero_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add hinit_bd hsum_bd) hc_pert_pos.le).trans_eq
    (by dsimp only [c]; ring)

/-- Specialization of `ball_discrete_convergence_order_two` to scalar nonlinearities satisfying
$\psi_2 \in C^3([0, \infty))$. -/
theorem ball_discrete_convergence_order_two_of_contDiffOn_three {A B C : H →ₗ.[ℝ] H}
    {N : H →L[ℝ] H} {M : H → H} {K_M : ℝ≥0} (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA)
    (hmA : A.HasLowerBound mA) (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB)
    (hmB : B.HasLowerBound mB) (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖) (hM : LipschitzWith K_M M)
    {a₁ a₂ t_bar : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht_bar : 0 < t_bar) {ψ₁ ψ₂ ψ₃ : ℝ → ℝ}
    (hψ₁ : ContDiffOn ℝ 2 ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂ : ContDiffOn ℝ 3 ψ₂ (Ici 0)) (hψ₂_mono : MonotoneOn ψ₂ (Ici 0))
    (hψ₃ : ContDiffOn ℝ 2 ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s) {φ₀ φ₁ : H} {f u : ℝ → H}
    (hf : ContinuousOn f (Icc 0 t_bar))
    (hsol : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u)
    (hu_cd3 : ContDiffOn ℝ 3 u (Icc 0 t_bar)) {L_u3 : ℝ≥0}
    (hL_u3 : LipschitzOnWith L_u3 (iteratedDerivWithin 3 u (Icc 0 t_bar)) (Icc 0 t_bar))
    (hu''B : ∀ t ∈ Icc 0 t_bar, iteratedDerivWithin 2 u (Icc 0 t_bar) t ∈ B.domain) {L_Bu2 : ℝ≥0}
    (hL_Bu2 : LipschitzOnWith L_Bu2 (fun t ↦ if ht : t ∈ Icc 0 t_bar then
      B ⟨iteratedDerivWithin 2 u (Icc 0 t_bar) t, hu''B t ht⟩ else 0) (Icc 0 t_bar)) :
    let φ₂ : H := iteratedDerivWithin 2 u (Icc 0 t_bar) 0
    ∃ τ₀ > 0, ∃ c > 0, ∀ (n : ℕ) (hn : 1 < n),
      let τ : ℝ := t_bar / (n : ℝ)
      τ ≤ τ₀ → ∀ (u_disc : ℕ → H)
        (hu_disc : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u_disc
          (fun k ↦ f (gridPoint τ k))),
        u_disc 0 = φ₀ → u_disc 1 = taylorStepOne τ φ₀ φ₁ φ₂ →
        ∀ (k : ℕ), 1 ≤ k → ∀ (hk₂ : k ≤ n - 1),
          ‖B.posRpow (1 / 2) ⟨u (gridPoint τ (k + 1)) - u_disc (k + 1),
              grid_sub_mem_posRpow_half_B hB hmB_pos hmB ht_bar hn hsol hu_disc (by omega)⟩‖ +
            ‖forwardDiff τ (fun j ↦ u (gridPoint τ j) - u_disc j) k‖ ≤ c * τ ^ 2 :=
  ball_discrete_convergence_order_two hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀ hAB hdom_AC ha₀
    hCA hM ha₁ ha₂ ht_bar hψ₁ hψ₁_nn (hψ₂.of_le (by norm_num)) hψ₂_mono
    (fun _ hR ↦ lipschitzOnWith_iteratedDerivWithin_two_of_contDiffOn_three hψ₂ hR) hψ₃ hψ₃_nn
    hf hsol hu_cd3 hL_u3 hu''B hL_Bu2

end SecondOrderConvergence

/-! ### 4. Infinite-Dimensional Unbounded-Operator Instantiation on `ℓ²(ℕ, ℝ)` -/

section InfiniteDimInstantiation

/-- Concrete instantiation of `ball_discrete_convergence_order_two_of_contDiffOn_three` and
`init_second_deriv_eq_of_cauchy` on the infinite-dimensional Hilbert space
$\ell^2(\mathbb{N}, \mathbb{R})$ equipped with genuinely unbounded coercive self-adjoint operators
$A = \mathrm{diag}(m + 1)$ and $B = \mathrm{diag}((m + 1)^2)$ ($D(B) \subsetneq D(A) \subsetneq H$),
unbounded lower-order operator $C = \frac{1}{2} A$, nonzero damping $N = I$, Lipschitz nonlinearity
$M = \mathrm{id}$, strictly monotone $\psi_2(s) = s$, and time-dependent ground-mode evolution
$u(t) = (1 + t) e_0$, together with existence of discrete solutions for every $n > 1$. -/
theorem natSqShiftDiag_ball_convergence_order_two :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let e₀ : H := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
    let A : H →ₗ.[ℝ] H := natLinShiftDiag
    let B : H →ₗ.[ℝ] H := natSqShiftDiag
    let C : H →ₗ.[ℝ] H := (1 / 2 : ℝ) • natLinShiftDiag
    let N : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
    let u : ℝ → H := fun t ↦ (1 + t) • e₀
    let f : ℝ → H := fun t ↦ (2 + (5 / 2 : ℝ) * (1 + t) + 2 * (1 + t) ^ 2) • e₀
    ¬ FiniteDimensional ℝ H ∧ B.domain < A.domain ∧ A.domain ≠ ⊤ ∧ StrictMono (id : ℝ → ℝ) ∧
      u 0 ≠ 0 ∧ derivWithin u (Icc 0 1) 0 ≠ 0 ∧
      ∃ (hsol : IsBallCauchySolution A B C N id (fun _ ↦ 0) id (fun _ ↦ 0) 1 1 1 e₀ e₀ f u),
        let φ₂ : H := iteratedDerivWithin 2 u (Icc 0 1) 0
        (∀ (n : ℕ), 1 < n → ∃ u_disc : ℕ → H,
          u_disc 0 = e₀ ∧ u_disc 1 = taylorStepOne (1 / (n : ℝ)) e₀ e₀ φ₂ ∧
            IsBallDiscreteSolution A B C N id (fun _ ↦ 0) id (fun _ ↦ 0) 1 1 (1 / (n : ℝ)) n
              u_disc (fun k ↦ f (gridPoint (1 / (n : ℝ)) k))) ∧
        ∃ τ₀ > 0, ∃ c > 0, ∀ (n : ℕ) (hn : 1 < n),
          let τ : ℝ := (1 : ℝ) / (n : ℝ)
          τ ≤ τ₀ → ∀ (u_disc : ℕ → H)
            (hu_disc : IsBallDiscreteSolution A B C N id (fun _ ↦ 0) id (fun _ ↦ 0) 1 1 τ n
              u_disc (fun k ↦ f (gridPoint τ k))),
            u_disc 0 = e₀ → u_disc 1 = taylorStepOne τ e₀ e₀ φ₂ →
            ∀ (k : ℕ), 1 ≤ k → ∀ (hk₂ : k ≤ n - 1),
              ‖B.posRpow (1 / 2) ⟨u (gridPoint τ (k + 1)) - u_disc (k + 1),
                  grid_sub_mem_posRpow_half_B isSelfAdjoint_natSqShiftDiag zero_lt_one
                    hasLowerBound_natSqShiftDiag zero_lt_one hn hsol hu_disc (by omega)⟩‖ +
                ‖forwardDiff τ (fun j ↦ u (gridPoint τ j) - u_disc j) k‖ ≤ c * τ ^ 2 := by
  intro H e₀ A B C N u f
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]; rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  have he₀B : e₀ ∈ B.domain := single_mem_natSqShiftDiag_domain 0
  have hdom_BA : B.domain ≤ A.domain := natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le
  have hdom_AC : A.domain ≤ C.domain := by rw [LinearPMap.smul_domain]
  have he₀A : e₀ ∈ A.domain := hdom_BA he₀B
  have hB_e₀ : B ⟨e₀, he₀B⟩ = e₀ := by simpa [B, e₀] using natSqShiftDiag_single 0
  have hA_e₀ : A ⟨e₀, he₀A⟩ = e₀ := by
    ext m; rw [natLinShiftDiag_apply]; by_cases hm : m = 0 <;> simp [e₀, lp.single_apply, hm]
  have hB_smul : ∀ (c : ℝ) (h : c • e₀ ∈ B.domain), B ⟨c • e₀, h⟩ = c • e₀ := fun c h ↦ by
    rw [show (⟨c • e₀, h⟩ : B.domain) = c • ⟨e₀, he₀B⟩ from Subtype.ext rfl, B.map_smul, hB_e₀]
  have hA_smul : ∀ (c : ℝ) (h : c • e₀ ∈ A.domain), A ⟨c • e₀, h⟩ = c • e₀ := fun c h ↦ by
    rw [show (⟨c • e₀, h⟩ : A.domain) = c • ⟨e₀, he₀A⟩ from Subtype.ext rfl, A.map_smul, hA_e₀]
  have hC_smul : ∀ (c : ℝ) (h : c • e₀ ∈ C.domain), C ⟨c • e₀, h⟩ = ((1 / 2 : ℝ) * c) • e₀ :=
    fun c h ↦ by dsimp [C]; rw [hA_smul c h, smul_smul]
  have hAh_sq : ∀ (c : ℝ) (h : c • e₀ ∈ (A.posRpow (1 / 2)).domain),
      ‖A.posRpow (1 / 2) ⟨c • e₀, h⟩‖ ^ 2 = c ^ 2 := fun c h ↦ by
    have heq : (⟨c • e₀, h⟩ : (A.posRpow (1 / 2)).domain) =
        ⟨c • e₀, A.domain_le_posRpow_half isSelfAdjoint_natLinShiftDiag zero_lt_one
          hasLowerBound_natLinShiftDiag (A.domain.smul_mem c he₀A)⟩ := Subtype.ext rfl
    rw [heq, A.norm_sq_posRpow_half isSelfAdjoint_natLinShiftDiag zero_lt_one
      hasLowerBound_natLinShiftDiag ⟨c • e₀, A.domain.smul_mem c he₀A⟩, hA_smul,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]; ring
  let L : ℝ →L[ℝ] H := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
  have hu_cd3 : ContDiffOn ℝ 3 u (Icc 0 1) :=
    L.contDiff.comp_contDiffOn (contDiffOn_const.add contDiffOn_id)
  have hud := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have hd1 : EqOn (derivWithin u (Icc 0 1)) (fun _ ↦ e₀) (Icc 0 1) := fun t ht ↦
    (((L.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).const_add 1)).congr_deriv
      (by simp [L])).hasDerivWithinAt).derivWithin (hud t ht)
  have hd2 : EqOn (iteratedDerivWithin 2 u (Icc 0 1)) (fun _ ↦ 0) (Icc 0 1) := fun t ht ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hd1 (hd1 ht)]
    exact (hasDerivWithinAt_const t (Icc 0 1) e₀).derivWithin (hud t ht)
  have hd3 : EqOn (iteratedDerivWithin 3 u (Icc 0 1)) (fun _ ↦ 0) (Icc 0 1) := fun t ht ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ, derivWithin_congr hd2 (hd2 ht)]
    exact (hasDerivWithinAt_const t (Icc 0 1) (0 : H)).derivWithin (hud t ht)
  have huB : ∀ t ∈ Icc 0 1, u t ∈ B.domain := fun t _ ↦ B.domain.smul_mem (1 + t) he₀B
  have hu'B : ∀ t ∈ Icc 0 1, derivWithin u (Icc 0 1) t ∈ B.domain := fun t ht ↦ by
    rw [hd1 ht]; exact he₀B
  have hu''B : ∀ t ∈ Icc 0 1, iteratedDerivWithin 2 u (Icc 0 1) t ∈ B.domain := fun t ht ↦ by
    rw [hd2 ht]; exact B.domain.zero_mem
  have hsol : IsBallCauchySolution A B C N id (fun _ ↦ 0) id (fun _ ↦ 0) 1 1 1 e₀ e₀ f u := by
    refine IsBallCauchySolution.of_mem_domain_B hdom_BA hdom_AC isSelfAdjoint_natLinShiftDiag
      zero_lt_one hasLowerBound_natLinShiftDiag (hu_cd3.of_le (by norm_num)) huB hu'B ?_ ?_
      (by simp [u]) (hd1 ⟨le_rfl, zero_le_one⟩) ?_
    · exact hu_cd3.continuousOn.congr fun t ht ↦ by simp only [ht, ↓reduceDIte, u, hB_smul]
    · refine (continuousOn_const (c := e₀)).congr fun t ht ↦ ?_
      simp only [ht, ↓reduceDIte]
      rw [show (⟨derivWithin u (Icc 0 1) t, hu'B t ht⟩ : B.domain) = ⟨e₀, he₀B⟩ from
        Subtype.ext (hd1 ht), hB_e₀]
    · intro ζ t ht
      have hζ_eq : EqOn (id ∘ ζ) (fun s ↦ (1 + s) ^ 2) (Icc 0 1) := fun s hs ↦ by
        simp only [Function.comp_apply, ζ, id_eq, hs, ↓reduceDIte, u, hAh_sq]
      have hd_ζ : derivWithin (fun s : ℝ ↦ (1 + s) ^ 2) (Icc 0 1) t = 2 * (1 + t) :=
        (((HasDerivAt.comp t (hasDerivAt_pow 2 (1 + t))
          ((hasDerivAt_id t).const_add 1)).congr_deriv (by ring)).hasDerivWithinAt).derivWithin
          (hud t ht)
      rw [derivWithin_congr hζ_eq (hζ_eq ht), hd_ζ, hd2 ht]
      have hB1 : B ⟨derivWithin u (Icc 0 1) t, hu'B t ht⟩ = e₀ := by
        rw [show (⟨derivWithin u (Icc 0 1) t, hu'B t ht⟩ : B.domain) = ⟨e₀, he₀B⟩ from
          Subtype.ext (hd1 ht), hB_e₀]
      rw [hB1, hd1 ht]; dsimp only [N, u, f]; rw [hB_smul, hA_smul, hC_smul]
      simp only [one_smul, ContinuousLinearMap.id_apply, id_eq, smul_smul]; module
  refine ⟨not_finiteDimensional_lp_two_real, natSqShiftDiag_domain_lt_natLinShiftDiag_domain,
    natLinShiftDiag_domain_ne_top, strictMono_id, by simpa [u] using he₀_ne,
    by rw [hd1 ⟨le_rfl, zero_le_one⟩]; exact he₀_ne, hsol, ?_, ?_⟩
  · intro n hn
    let τ : ℝ := 1 / (n : ℝ)
    have hτ_ne : τ ≠ 0 := div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    let u_disc : ℕ → H := fun j ↦ (1 + gridPoint τ j) • e₀
    refine ⟨u_disc, by simp [u_disc], ?_, IsBallDiscreteSolution.of_mem_domain_B hdom_BA hdom_AC
      isSelfAdjoint_natLinShiftDiag zero_lt_one hasLowerBound_natLinShiftDiag
      (fun j _ ↦ B.domain.smul_mem _ he₀B) fun k hk₁ _ ↦ ?_⟩
    · rw [taylorStepOne_def, hd2 ⟨le_rfl, zero_le_one⟩, smul_zero, add_zero]
      dsimp only [u_disc]; rw [gridPoint_def, Nat.cast_one, one_mul, add_smul, one_smul]
    · have htp := gridPoint_succ τ k
      have htm := gridPoint_pred τ hk₁
      have hsec : secondDiff τ u_disc k = 0 := by
        rw [secondDiff_def]; dsimp only [u_disc]; rw [htp, htm, two_nsmul]
        rw [show (1 + (gridPoint τ k + τ)) • e₀ - ((1 + gridPoint τ k) • e₀ +
          (1 + gridPoint τ k) • e₀) + (1 + (gridPoint τ k - τ)) • e₀ = 0 by module, smul_zero]
      have hcd : centralDiff τ u_disc k = e₀ := by
        rw [centralDiff_def]; dsimp only [u_disc]; rw [htp, htm,
          show (1 + (gridPoint τ k + τ)) • e₀ - (1 + (gridPoint τ k - τ)) • e₀ =
            (2 * τ) • e₀ by module, inv_smul_smul₀ (mul_ne_zero two_ne_zero hτ_ne)]
      have hsa : symAvg u_disc k = (1 + gridPoint τ k) • e₀ := by
        rw [symAvg_def]; dsimp only [u_disc]; rw [htp, htm,
          show (1 + (gridPoint τ k + τ)) • e₀ + (1 + (gridPoint τ k - τ)) • e₀ =
            (2 : ℝ) • ((1 + gridPoint τ k) • e₀) by module, inv_smul_smul₀ two_ne_zero]
      have hB_cd : ∀ hm, B ⟨centralDiff τ u_disc k, hm⟩ = e₀ := fun hm ↦ by
        rw [show (⟨centralDiff τ u_disc k, hm⟩ : B.domain) = ⟨e₀, he₀B⟩ from Subtype.ext hcd, hB_e₀]
      have hB_sa : ∀ hm, B ⟨symAvg u_disc k, hm⟩ = (1 + gridPoint τ k) • e₀ := fun hm ↦ by
        rw [show (⟨symAvg u_disc k, hm⟩ : B.domain) =
          ⟨(1 + gridPoint τ k) • e₀, B.domain.smul_mem _ he₀B⟩ from Subtype.ext hsa, hB_smul]
      have hA_sa : ∀ hm, A ⟨symAvg u_disc k, hm⟩ = (1 + gridPoint τ k) • e₀ := fun hm ↦ by
        rw [show (⟨symAvg u_disc k, hm⟩ : A.domain) =
          ⟨(1 + gridPoint τ k) • e₀, A.domain.smul_mem _ he₀A⟩ from Subtype.ext hsa, hA_smul]
      dsimp only [N, f]
      simp only [integralMean_const, zero_smul, one_smul, id_eq, ContinuousLinearMap.id_apply]
      rw [hsec, hB_cd, hB_sa, hA_sa, hcd]; dsimp only [u_disc]
      rw [hAh_sq, hAh_sq, hC_smul, htp, htm,
        show ((1 + (gridPoint τ k + τ)) ^ 2 - (1 + (gridPoint τ k - τ)) ^ 2) / (2 * τ) =
          2 * (1 + gridPoint τ k) by field_simp [hτ_ne]; ring, smul_smul]; module
  · have hzero : ∀ s, (if hs : s ∈ Icc 0 1 then
        B ⟨iteratedDerivWithin 2 u (Icc 0 1) s, hu''B s hs⟩ else 0) = 0 := fun s ↦ by
      by_cases hs : s ∈ Icc 0 1
      · simp only [hs, ↓reduceDIte]
        rw [show (⟨iteratedDerivWithin 2 u (Icc 0 1) s, hu''B s hs⟩ : B.domain) = 0 from
          Subtype.ext (hd2 hs), B.map_zero]
      · simp [hs]
    have hf_cont : ContinuousOn f (Icc 0 1) :=
      (L.continuous.comp (continuous_const.add (continuous_const.mul
        (continuous_const.add continuous_id)) |>.add (continuous_const.mul
        ((continuous_const.add continuous_id).pow 2)))).continuousOn
    exact ball_discrete_convergence_order_two_of_contDiffOn_three
      isSelfAdjoint_natLinShiftDiag zero_lt_one hasLowerBound_natLinShiftDiag
      isSelfAdjoint_natSqShiftDiag zero_lt_one hasLowerBound_natSqShiftDiag hdom_BA zero_lt_one
      (fun v ↦ by rw [one_pow, one_mul, norm_sq_natLinShiftDiag_eq_inner_natSqShiftDiag v])
      hdom_AC (by norm_num : (0 : ℝ) < 1 / 2)
      (fun v ↦ by dsimp [C, A]; rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
      LipschitzWith.id zero_lt_one zero_lt_one zero_lt_one
      contDiffOn_const (fun _ _ ↦ le_rfl) contDiffOn_id (strictMono_id.monotone.monotoneOn (Ici 0))
      contDiffOn_const (fun _ _ ↦ le_rfl) hf_cont hsol hu_cd3
      ((lipschitzOnWith_iff_dist_le_mul (K := 0)).mpr fun x hx y hy ↦ by simp [hd3 hx, hd3 hy])
      hu''B
      ((lipschitzOnWith_iff_dist_le_mul (K := 0)).mpr fun x _ y _ ↦ by rw [hzero x, hzero y]; simp)

end InfiniteDimInstantiation

end Papers.arxiv_2201_12345

end
