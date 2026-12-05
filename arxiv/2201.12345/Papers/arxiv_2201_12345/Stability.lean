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

public import Papers.arxiv_2201_12345.LinearScheme
public import Papers.arxiv_2201_12345.UniformBounds

import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Perturbation Stability of the Nonlinear Three-Layer Semi-Discrete Scheme

Lipschitz perturbation bounds for integral means, central-difference estimates for
$\psi_2(\|A^{1/2} u_k\|^2)$, exact perturbation linearization of the nonlinear three-layer
scheme, *a priori* stability bounds under a step-size smallness guard, and an
infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ counterexample showing that the
perturbation estimate fails without step-size smallness for Rogava, Tsiklauri, and Vashakidze
(`arXiv:2201.12345v1`,
`Rogava_Tsiklauri_Vashakidze_-_Article_Ball_Eq._2022-Updt.tex`).
All declarations are verified under standard Lean axioms.

## Main declarations

* **Integral-mean Lipschitz and central-difference perturbation estimates:**
  `abs_integralMean_sub_integralMean_le`, `abs_norm_sq_posRpow_half_sub_le`,
  `abs_norm_sq_posRpow_half_sub_le_norm_apply`, `centralDiff_norm_sq_posRpow_half_sub_eq`,
  `exists_abs_centralDiff_comp_posRpow_half_le`.
* **Perturbation linear three-layer scheme and forcing bounds:**
  `perturbationForcing`, `perturbationForcing_eq_of_mem`,
  `isLinearThreeLayerSolution_sub`, `exists_norm_perturbationForcing_le_apply_A`,
  `exists_norm_perturbationForcing_le`.
* **Nonlinear discrete perturbation stability bounds:**
  `ball_discrete_perturbation_bound_of_trajectory_bounds`,
  `ball_discrete_perturbation_bound`.
* **Infinite-dimensional counterexample without step-size smallness:**
  `not_perturbation_bound_without_small_step`.

## Source correspondence

* Section 5 (`lemma5.2`, `dk1`, `dk1.1`–`dk5`, `gamak`):
  `abs_integralMean_sub_integralMean_le`, `abs_norm_sq_posRpow_half_sub_le`,
  `abs_norm_sq_posRpow_half_sub_le_norm_apply`, `centralDiff_norm_sq_posRpow_half_sub_eq`,
  `exists_abs_centralDiff_comp_posRpow_half_le`.
* Section 5 (`zk1`, `g1_k`–`g5_k`, `eq:gf_k`, `g_k`):
  `perturbationForcing`, `isLinearThreeLayerSolution_sub`,
  `exists_norm_perturbationForcing_le_apply_A`, `exists_norm_perturbationForcing_le`.
* Section 5 (`theorem5.1`, `T2_2`, `zk2`–`eq1_G`):
  `ball_discrete_perturbation_bound_of_trajectory_bounds`,
  `ball_discrete_perturbation_bound`.

## Formalization Notes

* **Erratum 3b (`theorem5.1` line 557 vs. line 745):** The theorem statement omits any step-size
  smallness requirement on $\tau$, whereas its proof requires $1 - \tau \|N\| > 0$,
  $1 - \tau (a_2 / a_1) > 0$, and $\tau \le q / c$ ($0 < q < 1$).
  `not_perturbation_bound_without_small_step` constructs on $H = \ell^2(\mathbb{N}, \mathbb{R})$
  with $A = \mathrm{diag}(n+1)$, $B = \mathrm{diag}((n+1)^2)$, $C = \frac{1}{2} A$,
  $N = -4 I$, $t_{\mathrm{bar}} = 2$, $n = 2$ ($\tau = 1$), and $f = \overline{f} = 0$ two
  solutions $u = 0$ and $\overline{u} = (0, 0, e_0)$ sharing identical initial vectors
  $u_0 = \overline{u}_0 = 0$ and $u_1 = \overline{u}_1 = 0$ for which the right-hand side of the
  perturbation estimate vanishes identically for every $c \in \mathbb{R}$, while
  $\|B^{1/2}(u_2 - \overline{u}_2)\| + \|\Delta(u_1 - \overline{u}_1)/\tau\| = 2 > 0$.
* **Erratum 5 (`zk1` lines 641 & 648):** Line 641 displays $a_1 B((z_{k+1} + z_{k-1})/2)$
  instead of the centered damping difference
  $a_1 B((z_{k+1} - z_{k-1})/(2\tau)) = a_1 B(\delta z_k)$, and line 648 writes
  $g_{3,k} = a_{3,k} A(u_{k+1} + u_{k-1}) - \overline{a}_{3,k} A(\overline{u}_{k+1} +
  \overline{u}_{k-1})$ with operator $A$ instead of the identity operator (as noted in the
  paper's own text at line 703). `perturbationForcing` and `isLinearThreeLayerSolution_sub`
  incorporate both exact terms.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_12345

open Filter LinearPMap MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace LinearPMap NNReal ENNReal

/-! ### 1. Integral-Mean Lipschitz Helper and Central-Difference Energy Estimates -/

section AuxiliaryEstimates

private lemma affine_mem_Ici_zero {a b ξ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) : a + (b - a) * ξ ∈ Ici (0 : ℝ) := by
  rw [mem_Ici]; nlinarith [hξ.1, hξ.2]

private lemma affine_mem_Icc_zero {R a b ξ : ℝ} (ha : a ∈ Icc 0 R) (hb : b ∈ Icc 0 R)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) : a + (b - a) * ξ ∈ Icc 0 R :=
  ⟨by nlinarith [ha.1, hb.1, hξ.1, hξ.2], by nlinarith [ha.2, hb.2, hξ.1, hξ.2]⟩

private lemma intervalIntegrable_affine_Ici_zero {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun ξ ↦ φ (a + (b - a) * ξ)) volume 0 1 :=
  (hφ.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    (fun _ hξ ↦ affine_mem_Ici_zero ha hb hξ)).intervalIntegrable_of_Icc zero_le_one

/-- Quantitative Lipschitz estimate for the parametric integral mean on $[0, R]$: if
$\varphi \in C^1([0, \infty))$ satisfies $|\varphi'(s)| \le K$ on $[0, R]$, then
$|\widetilde{\varphi}(a_1, b_1) - \widetilde{\varphi}(a_2, b_2)| \le
\frac{1}{2} K (|a_1 - a_2| + |b_1 - b_2|)$. -/
theorem abs_integralMean_sub_integralMean_le {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Ici 0))
    {R K : ℝ} (hK : ∀ s ∈ Icc 0 R, |derivWithin φ (Ici 0) s| ≤ K)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ∈ Icc 0 R) (hb₁ : b₁ ∈ Icc 0 R)
    (ha₂ : a₂ ∈ Icc 0 R) (hb₂ : b₂ ∈ Icc 0 R) :
    |integralMean φ a₁ b₁ - integralMean φ a₂ b₂| ≤ (1 / 2 : ℝ) * K * (|a₁ - a₂| + |b₁ - b₂|) := by
  have hK_nn : 0 ≤ K := (abs_nonneg _).trans (hK a₁ ha₁)
  have hφ'_cont : ContinuousOn (derivWithin φ (Ici 0)) (Icc 0 R) :=
    (hφ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono Icc_subset_Ici_self
  have h₁ := intervalIntegrable_affine_Ici_zero hφ.continuousOn ha₁.1 hb₁.1
  have h₂ := intervalIntegrable_affine_Ici_zero hφ.continuousOn ha₂.1 hb₂.1
  let w : ℝ → ℝ := fun ξ ↦ (1 - ξ) * |a₁ - a₂| + ξ * |b₁ - b₂|
  have hw_int : IntervalIntegrable (fun ξ ↦ K * w ξ) volume 0 1 :=
    (continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
      (continuousOn_id.mul continuousOn_const))).intervalIntegrable_of_Icc zero_le_one
  have hint_w : ∫ ξ in (0 : ℝ)..1, w ξ = (1 / 2 : ℝ) * (|a₁ - a₂| + |b₁ - b₂|) := by
    have h_id : ∫ ξ in (0 : ℝ)..1, ξ = 1 / 2 := by
      have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (⇑((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ∘ fun t : ℝ ↦ t ^ 2) x x :=
        fun x _ ↦ (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.comp_hasDerivAt x
          (hasDerivAt_pow 2 x)).congr_deriv (by simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (continuousOn_id.intervalIntegrable_of_Icc zero_le_one)]; simp
    have h_sub : ∫ ξ in (0 : ℝ)..1, (1 - ξ) = 1 / 2 := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ)))
        (show IntervalIntegrable (fun ξ : ℝ ↦ ξ) volume 0 1 from
          continuousOn_id.intervalIntegrable_of_Icc zero_le_one),
        intervalIntegral.integral_const, h_id]; simp; norm_num
    have hi1 : IntervalIntegrable (fun ξ : ℝ ↦ (1 - ξ) * |a₁ - a₂|) volume 0 1 :=
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable_of_Icc
        zero_le_one
    have hi2 : IntervalIntegrable (fun ξ : ℝ ↦ ξ * |b₁ - b₂|) volume 0 1 :=
      (continuousOn_id.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    dsimp only [w]
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, h_sub, h_id]; ring
  rw [integralMean_def, integralMean_def, ← intervalIntegral.integral_sub h₁ h₂]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one (h₁.sub h₂).abs hw_int fun ξ hξ ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const_mul, hint_w]; ring))
  have hx₁ : a₁ + (b₁ - a₁) * ξ ∈ Icc 0 R := affine_mem_Icc_zero ha₁ hb₁ hξ
  have hx₂ : a₂ + (b₂ - a₂) * ξ ∈ Icc 0 R := affine_mem_Icc_zero ha₂ hb₂ hξ
  change |φ (a₁ + (b₁ - a₁) * ξ) - φ (a₂ + (b₂ - a₂) * ξ)| ≤ K * w ξ
  rw [sub_eq_integralMean_derivWithin_mul_sub hφ hx₂.1 hx₁.1, abs_mul]
  have hlin : |(a₁ + (b₁ - a₁) * ξ) - (a₂ + (b₂ - a₂) * ξ)| ≤ w ξ := by
    rw [show (a₁ + (b₁ - a₁) * ξ) - (a₂ + (b₂ - a₂) * ξ) =
      (1 - ξ) * (a₁ - a₂) + ξ * (b₁ - b₂) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hξ.2), abs_of_nonneg hξ.1]
  exact mul_le_mul (abs_integralMean_le_of_bdd hφ'_cont hK hx₂ hx₁) hlin (abs_nonneg _) hK_nn

section HilbertEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Difference-of-squares norm bound
$|\|A^{1/2} u\|^2 - \|A^{1/2} \overline{u}\|^2| \le 2 R_{A^{1/2}} \|A^{1/2}(u - \overline{u})\|$
on $D(A^{1/2})$. -/
theorem abs_norm_sq_posRpow_half_sub_le (A : H →ₗ.[ℝ] H) {R_Ah : ℝ}
    (u v : (A.posRpow (1 / 2)).domain)
    (hu : ‖A.posRpow (1 / 2) u‖ ≤ R_Ah) (hv : ‖A.posRpow (1 / 2) v‖ ≤ R_Ah) :
    |‖A.posRpow (1 / 2) u‖ ^ 2 - ‖A.posRpow (1 / 2) v‖ ^ 2| ≤
      2 * R_Ah * ‖A.posRpow (1 / 2) (u - v)‖ := by
  have hR_nn : 0 ≤ R_Ah := (norm_nonneg _).trans hu
  rw [show ‖A.posRpow (1 / 2) u‖ ^ 2 - ‖A.posRpow (1 / 2) v‖ ^ 2 =
      (‖A.posRpow (1 / 2) u‖ + ‖A.posRpow (1 / 2) v‖) *
        (‖A.posRpow (1 / 2) u‖ - ‖A.posRpow (1 / 2) v‖) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖A.posRpow (1 / 2) u‖ + ‖A.posRpow (1 / 2) v‖)]
  have hrev : |‖A.posRpow (1 / 2) u‖ - ‖A.posRpow (1 / 2) v‖| ≤
      ‖A.posRpow (1 / 2) (u - v)‖ := by
    rw [(A.posRpow (1 / 2)).map_sub]; exact abs_norm_sub_norm_le _ _
  exact mul_le_mul (by linarith) hrev (abs_nonneg _) (by positivity)

/-- Operator-norm form of the difference-of-squares energy estimate for coercive self-adjoint
$A$: $|\|A^{1/2} u\|^2 - \|A^{1/2} \overline{u}\|^2| \le (2 R_{A^{1/2}} / \sqrt{m_A})
\|A(u - \overline{u})\|$ on $D(A)$. -/
theorem abs_norm_sq_posRpow_half_sub_le_norm_apply {A : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) {mA R_Ah : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (u v : A.domain)
    (hu : ‖A.posRpow (1 / 2) ⟨(u : H), A.domain_le_posRpow_half hA hmA_pos hmA u.2⟩‖ ≤ R_Ah)
    (hv : ‖A.posRpow (1 / 2) ⟨(v : H), A.domain_le_posRpow_half hA hmA_pos hmA v.2⟩‖ ≤ R_Ah) :
    |‖A.posRpow (1 / 2) ⟨(u : H), A.domain_le_posRpow_half hA hmA_pos hmA u.2⟩‖ ^ 2 -
        ‖A.posRpow (1 / 2) ⟨(v : H), A.domain_le_posRpow_half hA hmA_pos hmA v.2⟩‖ ^ 2| ≤
      (2 * R_Ah / Real.sqrt mA) * ‖A (u - v)‖ := by
  let uh : (A.posRpow (1 / 2)).domain := ⟨(u : H), A.domain_le_posRpow_half hA hmA_pos hmA u.2⟩
  let vh : (A.posRpow (1 / 2)).domain := ⟨(v : H), A.domain_le_posRpow_half hA hmA_pos hmA v.2⟩
  have hR_nn : 0 ≤ R_Ah := (norm_nonneg _).trans hu
  have h1 := abs_norm_sq_posRpow_half_sub_le A uh vh hu hv
  rw [show uh - vh = ⟨((u - v : A.domain) : H),
    A.domain_le_posRpow_half hA hmA_pos hmA (u - v).2⟩ from Subtype.ext rfl] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left
    (norm_posRpow_half_le_one_div_sqrt_mul_norm hA hmA_pos hmA (u - v)) (by positivity)).trans_eq
    (by ring))

/-- Exact symmetric inner-product identity for the central difference of
$\gamma_j = \|A^{1/2} u_j\|^2$ along two sequences in $D(A)$:
$\delta \gamma_k - \delta \overline{\gamma}_k = \langle A(u_{k+1} - \overline{u}_{k+1}),\,
\delta u_k + \delta \overline{u}_k\rangle + \langle \delta(u - \overline{u})_k,\,
A u_{k-1} + A \overline{u}_{k-1}\rangle$. -/
theorem centralDiff_norm_sq_posRpow_half_sub_eq {A : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) {mA τ : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (_hτ : τ ≠ 0) {n : ℕ} {u v : ℕ → H}
    (huA : ∀ j ≤ n, u j ∈ A.domain) (hvA : ∀ j ≤ n, v j ∈ A.domain)
    {k : ℕ} (hk : k + 1 ≤ n) :
    let γ : ℕ → ℝ := fun j ↦ if hj : j ≤ n then
      ‖A.posRpow (1 / 2) ⟨u j, A.domain_le_posRpow_half hA hmA_pos hmA (huA j hj)⟩‖ ^ 2 else 0
    let γ_bar : ℕ → ℝ := fun j ↦ if hj : j ≤ n then
      ‖A.posRpow (1 / 2) ⟨v j, A.domain_le_posRpow_half hA hmA_pos hmA (hvA j hj)⟩‖ ^ 2 else 0
    let z : ℕ → H := u - v
    centralDiff τ γ k - centralDiff τ γ_bar k =
      ⟪A ⟨z (k + 1), A.domain.sub_mem (huA (k + 1) hk) (hvA (k + 1) hk)⟩,
        centralDiff τ u k + centralDiff τ v k⟫_ℝ +
      ⟪centralDiff τ z k,
        A ⟨u (k - 1), huA (k - 1) (by omega)⟩ + A ⟨v (k - 1), hvA (k - 1) (by omega)⟩⟫_ℝ := by
  intro γ γ_bar z
  have hkm1n : k - 1 ≤ n := by omega
  let up : A.domain := ⟨u (k + 1), huA (k + 1) hk⟩
  let um : A.domain := ⟨u (k - 1), huA (k - 1) hkm1n⟩
  let vp : A.domain := ⟨v (k + 1), hvA (k + 1) hk⟩
  let vm : A.domain := ⟨v (k - 1), hvA (k - 1) hkm1n⟩
  have hγ_diff : γ (k + 1) - γ (k - 1) = ⟪(up : H) - (um : H), A up + A um⟫_ℝ := by
    simp only [γ, hk, hkm1n, ↓reduceDIte]
    exact sub_norm_sq_posRpow_half_eq_inner hA hmA_pos hmA up um
  have hγb_diff : γ_bar (k + 1) - γ_bar (k - 1) = ⟪(vp : H) - (vm : H), A vp + A vm⟫_ℝ := by
    simp only [γ_bar, hk, hkm1n, ↓reduceDIte]
    exact sub_norm_sq_posRpow_half_eq_inner hA hmA_pos hmA vp vm
  have hcd_γ : centralDiff τ γ k - centralDiff τ γ_bar k =
      (2 * τ)⁻¹ * ((γ (k + 1) - γ (k - 1)) - (γ_bar (k + 1) - γ_bar (k - 1))) := by
    rw [centralDiff_def, centralDiff_def, smul_eq_mul, smul_eq_mul]; ring
  have hAzp : A ⟨z (k + 1), A.domain.sub_mem (huA (k + 1) hk) (hvA (k + 1) hk)⟩ = A up - A vp := by
    rw [show (⟨z (k + 1), A.domain.sub_mem (huA (k + 1) hk) (hvA (k + 1) hk)⟩ : A.domain) =
      up - vp from Subtype.ext rfl, A.map_sub]
  have hcd_z : centralDiff τ z k = (2 * τ)⁻¹ • (((up : H) - (um : H)) - ((vp : H) - (vm : H))) := by
    rw [centralDiff_def]; dsimp only [z, up, um, vp, vm, Pi.sub_apply]; module
  have hcd_uv : centralDiff τ u k + centralDiff τ v k =
      (2 * τ)⁻¹ • (((up : H) - (um : H)) + ((vp : H) - (vm : H))) := by
    rw [centralDiff_def, centralDiff_def]; dsimp only [up, um, vp, vm]; module
  have hexp1 : ⟪((up : H) - (um : H)) - ((vp : H) - (vm : H)), A um + A vm⟫_ℝ =
      ⟪(up : H), A um⟫_ℝ + ⟪(up : H), A vm⟫_ℝ - ⟪(um : H), A um⟫_ℝ - ⟪(um : H), A vm⟫_ℝ -
      ⟪(vp : H), A um⟫_ℝ - ⟪(vp : H), A vm⟫_ℝ + ⟪(vm : H), A um⟫_ℝ + ⟪(vm : H), A vm⟫_ℝ := by
    simp only [inner_sub_left, inner_add_right]; ring
  have hexp2 : ⟪A up - A vp, ((up : H) - (um : H)) + ((vp : H) - (vm : H))⟫_ℝ =
      ⟪A up, (up : H)⟫_ℝ - ⟪A up, (um : H)⟫_ℝ + ⟪A up, (vp : H)⟫_ℝ - ⟪A up, (vm : H)⟫_ℝ -
      ⟪A vp, (up : H)⟫_ℝ + ⟪A vp, (um : H)⟫_ℝ - ⟪A vp, (vp : H)⟫_ℝ + ⟪A vp, (vm : H)⟫_ℝ := by
    simp only [inner_sub_left, inner_add_right, inner_sub_right]; ring
  have hexp3 : ⟪(up : H) - (um : H), A up + A um⟫_ℝ - ⟪(vp : H) - (vm : H), A vp + A vm⟫_ℝ =
      (⟪(up : H), A up⟫_ℝ + ⟪(up : H), A um⟫_ℝ - ⟪(um : H), A up⟫_ℝ - ⟪(um : H), A um⟫_ℝ) -
      (⟪(vp : H), A vp⟫_ℝ + ⟪(vp : H), A vm⟫_ℝ - ⟪(vm : H), A vp⟫_ℝ - ⟪(vm : H), A vm⟫_ℝ) := by
    simp only [inner_sub_left, inner_add_right]; ring
  rw [hcd_γ, hγ_diff, hγb_diff, hAzp, hcd_z, hcd_uv, real_inner_smul_right, real_inner_smul_left,
    ← mul_add, hexp1, hexp2, hexp3]
  congr 1
  have c1 : ⟪(up : H), A up⟫_ℝ = ⟪A up, (up : H)⟫_ℝ := real_inner_comm _ _
  have c2 : ⟪(um : H), A up⟫_ℝ = ⟪A up, (um : H)⟫_ℝ := real_inner_comm _ _
  have c3 : ⟪(vp : H), A vp⟫_ℝ = ⟪A vp, (vp : H)⟫_ℝ := real_inner_comm _ _
  have c4 : ⟪(vm : H), A vp⟫_ℝ = ⟪A vp, (vm : H)⟫_ℝ := real_inner_comm _ _
  have c5 : ⟪A vp, (up : H)⟫_ℝ = ⟪A up, (vp : H)⟫_ℝ :=
    (hA.isFormalAdjoint vp up).trans (real_inner_comm _ _)
  have c6 : ⟪(up : H), A vm⟫_ℝ = ⟪A up, (vm : H)⟫_ℝ :=
    (hA.isFormalAdjoint up vm).symm
  have c7 : ⟪(vp : H), A um⟫_ℝ = ⟪A vp, (um : H)⟫_ℝ :=
    (hA.isFormalAdjoint vp um).symm
  have c8 : ⟪(vm : H), A um⟫_ℝ = ⟪(um : H), A vm⟫_ℝ :=
    (real_inner_comm _ _).trans (hA.isFormalAdjoint um vm)
  rw [c1, c2, c3, c4, c5, c6, c7, c8]; ring

/-- Central-difference perturbation estimate for $\psi_2(\|A^{1/2} u_k\|^2)$ along uniformly
bounded trajectories in $D(A)$: there exists $c_d > 0$ independent of $\tau$, $n$, $k$, $u$, and
$\overline{u}$ such that
$|\delta \psi_2(\gamma_k) - \delta \psi_2(\overline{\gamma}_k)| \le
c_d (\|A(u_{k+1} - \overline{u}_{k+1})\| + \|A(u_{k-1} - \overline{u}_{k-1})\| +
\|\delta(u - \overline{u})_k\|)$ for $1 \le k \le n - 1$. -/
theorem exists_abs_centralDiff_comp_posRpow_half_le {A : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    {ψ₂ : ℝ → ℝ} (hψ₂ : ContDiffOn ℝ 2 ψ₂ (Ici 0)) (C_A c₁ : ℝ) :
    ∃ c_d > 0, ∀ {τ : ℝ} {n : ℕ} {u v : ℕ → H}, 0 < τ →
      ∀ (huA : ∀ j ≤ n, u j ∈ A.domain) (hvA : ∀ j ≤ n, v j ∈ A.domain),
      (∀ j (hj : j ≤ n), ‖A ⟨u j, huA j hj⟩‖ ≤ C_A) →
      (∀ j (hj : j ≤ n), ‖A ⟨v j, hvA j hj⟩‖ ≤ C_A) →
      (∀ j, 1 ≤ j → j ≤ n → ‖forwardDiff τ u (j - 1)‖ ≤ c₁) →
      (∀ j, 1 ≤ j → j ≤ n → ‖forwardDiff τ v (j - 1)‖ ≤ c₁) →
      ∀ {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1),
      let γ : ℕ → ℝ := fun j ↦ if hj : j ≤ n then
        ‖A.posRpow (1 / 2) ⟨u j, A.domain_le_posRpow_half hA hmA_pos hmA (huA j hj)⟩‖ ^ 2 else 0
      let γ_bar : ℕ → ℝ := fun j ↦ if hj : j ≤ n then
        ‖A.posRpow (1 / 2) ⟨v j, A.domain_le_posRpow_half hA hmA_pos hmA (hvA j hj)⟩‖ ^ 2 else 0
      let z : ℕ → H := u - v
      |centralDiff τ (fun j ↦ ψ₂ (γ j)) k - centralDiff τ (fun j ↦ ψ₂ (γ_bar j)) k| ≤
        c_d * (‖A ⟨z (k + 1), A.domain.sub_mem (huA (k + 1) (by omega)) (hvA (k + 1) (by omega))⟩‖ +
          ‖A ⟨z (k - 1), A.domain.sub_mem (huA (k - 1) (by omega)) (hvA (k - 1) (by omega))⟩‖ +
          ‖centralDiff τ z k‖) := by
  let CA : ℝ := max C_A 0
  let C1 : ℝ := max c₁ 0
  let R_Ah : ℝ := (1 / Real.sqrt mA) * CA
  obtain ⟨C_ψ₂, hC_ψ₂_nn, hψ₂_div⟩ := abs_div_two_mul_sub_sub_le hψ₂ (sq_nonneg R_Ah)
  let L_γ : ℝ := 2 * R_Ah / Real.sqrt mA
  let c_d : ℝ := max (C_ψ₂ * (2 * C1 + (2 * C1 * CA) * L_γ)) (C_ψ₂ * (2 * CA)) + 1
  refine ⟨c_d, by positivity, fun {τ n u v} hτ huA hvA hAu hAv hfdu hfdv {k} hk₁ hk₂ ↦ ?_⟩
  intro γ γ_bar z
  have hk1n : k + 1 ≤ n := by omega
  have hkm1n : k - 1 ≤ n := by omega
  have hγ_mem : ∀ w : ℕ → H, ∀ (hwA : ∀ j ≤ n, w j ∈ A.domain),
      (∀ j (hj : j ≤ n), ‖A ⟨w j, hwA j hj⟩‖ ≤ C_A) → ∀ j (hj : j ≤ n),
      ‖A.posRpow (1 / 2) ⟨w j, A.domain_le_posRpow_half hA hmA_pos hmA (hwA j hj)⟩‖ ≤ R_Ah ∧
        ‖A.posRpow (1 / 2) ⟨w j, A.domain_le_posRpow_half hA hmA_pos hmA (hwA j hj)⟩‖ ^ 2 ∈
          Icc 0 (R_Ah ^ 2) := fun w hwA hAw j hj ↦ by
    have hAh := (norm_posRpow_half_le_one_div_sqrt_mul_norm hA hmA_pos hmA ⟨w j, hwA j hj⟩).trans
      (mul_le_mul_of_nonneg_left ((hAw j hj).trans (le_max_left C_A 0)) (by positivity))
    exact ⟨hAh, ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) hAh 2⟩⟩
  have hγp_Icc : γ (k + 1) ∈ Icc 0 (R_Ah ^ 2) := by
    simp only [γ, hk1n, ↓reduceDIte]; exact (hγ_mem u huA hAu (k + 1) hk1n).2
  have hγm_Icc : γ (k - 1) ∈ Icc 0 (R_Ah ^ 2) := by
    simp only [γ, hkm1n, ↓reduceDIte]; exact (hγ_mem u huA hAu (k - 1) hkm1n).2
  have hγbp_Icc : γ_bar (k + 1) ∈ Icc 0 (R_Ah ^ 2) := by
    simp only [γ_bar, hk1n, ↓reduceDIte]; exact (hγ_mem v hvA hAv (k + 1) hk1n).2
  have hγbm_Icc : γ_bar (k - 1) ∈ Icc 0 (R_Ah ^ 2) := by
    simp only [γ_bar, hkm1n, ↓reduceDIte]; exact (hγ_mem v hvA hAv (k - 1) hkm1n).2
  have hdiv_eq : centralDiff τ (fun j ↦ ψ₂ (γ j)) k - centralDiff τ (fun j ↦ ψ₂ (γ_bar j)) k =
      (ψ₂ (γ (k + 1)) - ψ₂ (γ (k - 1))) / (2 * τ) -
        (ψ₂ (γ_bar (k + 1)) - ψ₂ (γ_bar (k - 1))) / (2 * τ) := by
    rw [centralDiff_def, centralDiff_def, smul_eq_mul, smul_eq_mul]; ring
  have hγ_cd_eq : |(γ (k + 1) - γ (k - 1)) / (2 * τ) -
      (γ_bar (k + 1) - γ_bar (k - 1)) / (2 * τ)| =
      |centralDiff τ γ k - centralDiff τ γ_bar k| := by
    congr 1; rw [centralDiff_def, centralDiff_def, smul_eq_mul, smul_eq_mul]; ring
  have hdk15 : |centralDiff τ γ k - centralDiff τ γ_bar k| ≤
      2 * C1 * ‖A ⟨z (k + 1), A.domain.sub_mem (huA (k + 1) hk1n) (hvA (k + 1) hk1n)⟩‖ +
        2 * CA * ‖centralDiff τ z k‖ := by
    rw [centralDiff_norm_sq_posRpow_half_sub_eq hA hmA_pos hmA hτ.ne' huA hvA hk1n]
    have hcdu : ‖centralDiff τ u k‖ ≤ C1 :=
      (norm_centralDiff_le_of_forwardDiff_le hτ hfdu hk₁ hk₂).trans (le_max_left c₁ 0)
    have hcdv : ‖centralDiff τ v k‖ ≤ C1 :=
      (norm_centralDiff_le_of_forwardDiff_le hτ hfdv hk₁ hk₂).trans (le_max_left c₁ 0)
    have hcd_sum : ‖centralDiff τ u k + centralDiff τ v k‖ ≤ 2 * C1 :=
      (norm_add_le _ _).trans (by linarith)
    have hAu_sum' : ‖A ⟨u (k - 1), huA (k - 1) hkm1n⟩ + A ⟨v (k - 1), hvA (k - 1) hkm1n⟩‖ ≤
        2 * CA :=
      (norm_add_le _ _).trans <| by
        linarith [(hAu (k - 1) hkm1n).trans (le_max_left C_A 0),
          (hAv (k - 1) hkm1n).trans (le_max_left C_A 0)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hcd_sum (norm_nonneg _)).trans_eq (by dsimp only [z]; ring))
    · exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hAu_sum' (norm_nonneg _)).trans_eq (by dsimp only [z]; ring))
  have hγb_cd : |(γ_bar (k + 1) - γ_bar (k - 1)) / (2 * τ)| ≤ 2 * C1 * CA := by
    simp only [γ_bar, hk1n, hkm1n, ↓reduceDIte]
    exact abs_centralDiff_norm_sq_posRpow_half_le hA hmA_pos hmA hτ hvA
      (fun j hj ↦ (hAv j hj).trans (le_max_left C_A 0))
      (fun j hj₁ hj₂ ↦ (hfdv j hj₁ hj₂).trans (le_max_left c₁ 0)) hk₁ hk₂
  have hγ_sub_le : ∀ j (hj : j ≤ n), |γ j - γ_bar j| ≤
      L_γ * ‖A ⟨z j, A.domain.sub_mem (huA j hj) (hvA j hj)⟩‖ := fun j hj ↦ by
    simp only [γ, γ_bar, hj, ↓reduceDIte]
    rw [show (⟨z j, A.domain.sub_mem (huA j hj) (hvA j hj)⟩ : A.domain) =
      ⟨u j, huA j hj⟩ - ⟨v j, hvA j hj⟩ from Subtype.ext rfl]
    exact abs_norm_sq_posRpow_half_sub_le_norm_apply hA hmA_pos hmA ⟨u j, huA j hj⟩ ⟨v j, hvA j hj⟩
      (hγ_mem u huA hAu j hj).1 (hγ_mem v hvA hAv j hj).1
  rw [hdiv_eq]
  have hCA_nn : 0 ≤ CA := le_max_right C_A 0
  have hC1_nn : 0 ≤ C1 := le_max_right c₁ 0
  have hstep_div := hψ₂_div hτ hγm_Icc hγp_Icc hγbm_Icc hγbp_Icc
  rw [hγ_cd_eq] at hstep_div
  have hbase := hstep_div.trans (mul_le_mul_of_nonneg_left
    (add_le_add hdk15
      (mul_le_mul hγb_cd (add_le_add (hγ_sub_le (k - 1) hkm1n) (hγ_sub_le (k + 1) hk1n))
        (by positivity) (by positivity))) hC_ψ₂_nn)
  set Azp := ‖A ⟨z (k + 1), A.domain.sub_mem (huA (k + 1) hk1n) (hvA (k + 1) hk1n)⟩‖
  set Azm := ‖A ⟨z (k - 1), A.domain.sub_mem (huA (k - 1) hkm1n) (hvA (k - 1) hkm1n)⟩‖
  set cdz := ‖centralDiff τ z k‖
  have hLγ_nn : 0 ≤ L_γ := by dsimp [L_γ, R_Ah, CA]; positivity
  have h1 : C_ψ₂ * (2 * C1 + 2 * C1 * CA * L_γ) ≤ c_d :=
    (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have h2 : C_ψ₂ * (2 * CA) ≤ c_d :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hAzm_coeff : C_ψ₂ * (2 * C1 * CA * L_γ) ≤ c_d :=
    (mul_le_mul_of_nonneg_left (by linarith) hC_ψ₂_nn).trans h1
  have hcomb : C_ψ₂ * ((2 * C1 * Azp + 2 * CA * cdz) +
      2 * C1 * CA * (L_γ * Azm + L_γ * Azp)) ≤ c_d * (Azp + Azm + cdz) := by
    nlinarith [norm_nonneg (A ⟨z (k + 1), A.domain.sub_mem (huA (k + 1) hk1n) (hvA (k + 1) hk1n)⟩),
      norm_nonneg (A ⟨z (k - 1), A.domain.sub_mem (huA (k - 1) hkm1n) (hvA (k - 1) hkm1n)⟩),
      norm_nonneg (centralDiff τ z k)]
  exact hbase.trans hcomb

end HilbertEstimates

end AuxiliaryEstimates

/-! ### 2. Perturbation Linear Three-Layer Scheme and Forcing Estimates -/

section PerturbationScheme

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Combined nonlinear, lower-order, and external forcing residual
$g_k = g_{1,k} + g_{2,k} + g_{3,k} + g_{4,k} + g_{5,k}$ governing the difference
$z_k = u_k - \overline{u}_k$ of two solutions of the nonlinear three-layer scheme for
$1 \le k \le n - 1$ (and $0$ outside $[1, n - 1]$). -/
def perturbationForcing (A C : H →ₗ.[ℝ] H) (N : H →L[ℝ] H) (M : H → H)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℝ) (τ : ℝ) (n : ℕ) (u v f f_bar : ℕ → H)
    (huA : ∀ j ≤ n, u j ∈ A.domain) (huAh : ∀ j ≤ n, u j ∈ (A.posRpow (1 / 2)).domain)
    (huC : ∀ j ≤ n, u j ∈ C.domain)
    (hvA : ∀ j ≤ n, v j ∈ A.domain) (hvAh : ∀ j ≤ n, v j ∈ (A.posRpow (1 / 2)).domain)
    (hvC : ∀ j ≤ n, v j ∈ C.domain) (k : ℕ) : H :=
  if hk : 1 ≤ k ∧ k ≤ n - 1 then
    let γ : ∀ j ≤ n, ℝ := fun j hj ↦ ‖A.posRpow (1 / 2) ⟨u j, huAh j hj⟩‖ ^ 2
    let γ_bar : ∀ j ≤ n, ℝ := fun j hj ↦ ‖A.posRpow (1 / 2) ⟨v j, hvAh j hj⟩‖ ^ 2
    let a₁k : ℝ := integralMean ψ₁ (γ (k - 1) (by omega)) (γ (k + 1) (by omega))
    let a₁k_bar : ℝ := integralMean ψ₁ (γ_bar (k - 1) (by omega)) (γ_bar (k + 1) (by omega))
    let dk : ℝ := (ψ₂ (γ (k + 1) (by omega)) - ψ₂ (γ (k - 1) (by omega))) / (2 * τ)
    let dk_bar : ℝ := (ψ₂ (γ_bar (k + 1) (by omega)) - ψ₂ (γ_bar (k - 1) (by omega))) / (2 * τ)
    let a₃k : ℝ := integralMean ψ₃ (‖u (k - 1)‖ ^ 2) (‖u (k + 1)‖ ^ 2)
    let a₃k_bar : ℝ := integralMean ψ₃ (‖v (k - 1)‖ ^ 2) (‖v (k + 1)‖ ^ 2)
    let z : ℕ → H := u - v
    let g₁k : H := a₁k • A ⟨u (k + 1) + u (k - 1), A.domain.add_mem (huA (k + 1) (by omega))
        (huA (k - 1) (by omega))⟩ - a₁k_bar • A ⟨v (k + 1) + v (k - 1),
        A.domain.add_mem (hvA (k + 1) (by omega)) (hvA (k - 1) (by omega))⟩
    let g₂k : H := dk • A ⟨u (k + 1) + u (k - 1), A.domain.add_mem (huA (k + 1) (by omega))
        (huA (k - 1) (by omega))⟩ - dk_bar • A ⟨v (k + 1) + v (k - 1),
        A.domain.add_mem (hvA (k + 1) (by omega)) (hvA (k - 1) (by omega))⟩
    let g₃k : H := a₃k • (u (k + 1) + u (k - 1)) - a₃k_bar • (v (k + 1) + v (k - 1))
    let g₄k : H := (2 : ℝ) • (C ⟨z k, C.domain.sub_mem (huC k (by omega)) (hvC k (by omega))⟩ +
      N (centralDiff τ z k))
    let g₅k : H := (2 : ℝ) • ((M (u k) - M (v k)) - (f k - f_bar k))
    g₁k + g₂k + g₃k + g₄k + g₅k
  else 0

/-- Evaluation of `perturbationForcing` at an interior step $1 \le k \le n - 1$. -/
theorem perturbationForcing_eq_of_mem {A C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {τ : ℝ} {n : ℕ} {u v f f_bar : ℕ → H}
    {huA : ∀ j ≤ n, u j ∈ A.domain} {huAh : ∀ j ≤ n, u j ∈ (A.posRpow (1 / 2)).domain}
    {huC : ∀ j ≤ n, u j ∈ C.domain}
    {hvA : ∀ j ≤ n, v j ∈ A.domain} {hvAh : ∀ j ≤ n, v j ∈ (A.posRpow (1 / 2)).domain}
    {hvC : ∀ j ≤ n, v j ∈ C.domain} {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1) :
    perturbationForcing A C N M ψ₁ ψ₂ ψ₃ τ n u v f f_bar huA huAh huC hvA hvAh hvC k =
      let γ : ∀ j ≤ n, ℝ := fun j hj ↦ ‖A.posRpow (1 / 2) ⟨u j, huAh j hj⟩‖ ^ 2
      let γ_bar : ∀ j ≤ n, ℝ := fun j hj ↦ ‖A.posRpow (1 / 2) ⟨v j, hvAh j hj⟩‖ ^ 2
      let a₁k : ℝ := integralMean ψ₁ (γ (k - 1) (by omega)) (γ (k + 1) (by omega))
      let a₁k_bar : ℝ := integralMean ψ₁ (γ_bar (k - 1) (by omega)) (γ_bar (k + 1) (by omega))
      let dk : ℝ := (ψ₂ (γ (k + 1) (by omega)) - ψ₂ (γ (k - 1) (by omega))) / (2 * τ)
      let dk_bar : ℝ := (ψ₂ (γ_bar (k + 1) (by omega)) - ψ₂ (γ_bar (k - 1) (by omega))) / (2 * τ)
      let a₃k : ℝ := integralMean ψ₃ (‖u (k - 1)‖ ^ 2) (‖u (k + 1)‖ ^ 2)
      let a₃k_bar : ℝ := integralMean ψ₃ (‖v (k - 1)‖ ^ 2) (‖v (k + 1)‖ ^ 2)
      let z : ℕ → H := u - v
      (a₁k • A ⟨u (k + 1) + u (k - 1), A.domain.add_mem (huA (k + 1) (by omega))
          (huA (k - 1) (by omega))⟩ - a₁k_bar • A ⟨v (k + 1) + v (k - 1),
          A.domain.add_mem (hvA (k + 1) (by omega)) (hvA (k - 1) (by omega))⟩) +
      (dk • A ⟨u (k + 1) + u (k - 1), A.domain.add_mem (huA (k + 1) (by omega))
          (huA (k - 1) (by omega))⟩ - dk_bar • A ⟨v (k + 1) + v (k - 1),
          A.domain.add_mem (hvA (k + 1) (by omega)) (hvA (k - 1) (by omega))⟩) +
      (a₃k • (u (k + 1) + u (k - 1)) - a₃k_bar • (v (k + 1) + v (k - 1))) +
      (2 : ℝ) • (C ⟨z k, C.domain.sub_mem (huC k (by omega)) (hvC k (by omega))⟩ +
        N (centralDiff τ z k)) +
      (2 : ℝ) • ((M (u k) - M (v k)) - (f k - f_bar k)) := by
  dsimp only [perturbationForcing]; simp only [hk₁, hk₂, and_self, ↓reduceDIte]

/-- Exact perturbation equation: the difference $z_k = u_k - \overline{u}_k$ of two discrete
solutions of the nonlinear three-layer scheme solves the linear three-layer scheme with forcing
$-\frac{1}{2} g_k$. -/
theorem isLinearThreeLayerSolution_sub {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ τ : ℝ} {n : ℕ} {u v f f_bar : ℕ → H}
    (hu : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u f)
    (hv : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n v f_bar) :
    IsLinearThreeLayerSolution B a₁ a₂ τ n (u - v)
      (fun k ↦ -(1 / 2 : ℝ) •
        perturbationForcing A C N M ψ₁ ψ₂ ψ₃ τ n u v f f_bar
          (fun _ hj ↦ hu.mem_domain_A hj) (fun _ hj ↦ hu.mem_posRpow_half_A hj)
          (fun _ hj ↦ hu.mem_domain_C hj) (fun _ hj ↦ hv.mem_domain_A hj)
          (fun _ hj ↦ hv.mem_posRpow_half_A hj) (fun _ hj ↦ hv.mem_domain_C hj) k) := by
  let z : ℕ → H := u - v
  refine IsLinearThreeLayerSolution.mk_of_mem_domain_B
    (fun k hk ↦ B.domain.sub_mem (hu.mem_domain_B hk) (hv.mem_domain_B hk)) fun k hk₁ hk₂ ↦ ?_
  have hstep_u := hu.step_eq (fun _ hj ↦ hu.mem_domain_B hj) (fun _ hj ↦ hu.mem_domain_A hj)
    (fun _ hj ↦ hu.mem_posRpow_half_A hj) (fun _ hj ↦ hu.mem_domain_C hj) hk₁ hk₂
  have hstep_v := hv.step_eq (fun _ hj ↦ hv.mem_domain_B hj) (fun _ hj ↦ hv.mem_domain_A hj)
    (fun _ hj ↦ hv.mem_posRpow_half_A hj) (fun _ hj ↦ hv.mem_domain_C hj) hk₁ hk₂
  dsimp only at hstep_u hstep_v
  have hB_cd : B ⟨centralDiff τ z k,
      centralDiff_mem (B.domain.sub_mem (hu.mem_domain_B (by omega)) (hv.mem_domain_B (by omega)))
        (B.domain.sub_mem (hu.mem_domain_B (by omega)) (hv.mem_domain_B (by omega)))⟩ =
      B ⟨centralDiff τ u k,
        centralDiff_mem (hu.mem_domain_B (by omega)) (hu.mem_domain_B (by omega))⟩ -
      B ⟨centralDiff τ v k,
        centralDiff_mem (hv.mem_domain_B (by omega)) (hv.mem_domain_B (by omega))⟩ := by
    rw [← B.map_sub]; congr 1; ext; exact centralDiff_sub τ u v k
  have hB_sa : B ⟨symAvg z k,
      symAvg_mem (B.domain.sub_mem (hu.mem_domain_B (by omega)) (hv.mem_domain_B (by omega)))
        (B.domain.sub_mem (hu.mem_domain_B (by omega)) (hv.mem_domain_B (by omega)))⟩ =
      B ⟨symAvg u k, symAvg_mem (hu.mem_domain_B (by omega)) (hu.mem_domain_B (by omega))⟩ -
      B ⟨symAvg v k, symAvg_mem (hv.mem_domain_B (by omega)) (hv.mem_domain_B (by omega))⟩ := by
    rw [← B.map_sub]; congr 1; ext; exact symAvg_sub u v k
  have hsa_u : u (k + 1) + u (k - 1) = (2 : ℝ) • symAvg u k := by rw [symAvg_def]; module
  have hsa_v : v (k + 1) + v (k - 1) = (2 : ℝ) • symAvg v k := by rw [symAvg_def]; module
  have hA_u : A ⟨u (k + 1) + u (k - 1),
      A.domain.add_mem (hu.mem_domain_A (by omega)) (hu.mem_domain_A (by omega))⟩ =
      (2 : ℝ) • A ⟨symAvg u k,
        symAvg_mem (hu.mem_domain_A (by omega)) (hu.mem_domain_A (by omega))⟩ := by
    rw [← A.map_smul]; congr 1; exact Subtype.ext hsa_u
  have hA_v : A ⟨v (k + 1) + v (k - 1),
      A.domain.add_mem (hv.mem_domain_A (by omega)) (hv.mem_domain_A (by omega))⟩ =
      (2 : ℝ) • A ⟨symAvg v k,
        symAvg_mem (hv.mem_domain_A (by omega)) (hv.mem_domain_A (by omega))⟩ := by
    rw [← A.map_smul]; congr 1; exact Subtype.ext hsa_v
  have hC_z : C ⟨z k, C.domain.sub_mem (hu.mem_domain_C (by omega)) (hv.mem_domain_C (by omega))⟩ =
      C ⟨u k, hu.mem_domain_C (by omega)⟩ - C ⟨v k, hv.mem_domain_C (by omega)⟩ := by
    rw [← C.map_sub]; congr 1
  have hN_z : N (centralDiff τ z k) = N (centralDiff τ u k) - N (centralDiff τ v k) := by
    rw [centralDiff_sub, _root_.map_sub]
  have hdiff := congrArg₂ (· - ·) hstep_u hstep_v
  rw [perturbationForcing_eq_of_mem hk₁ hk₂]
  dsimp only [z] at hB_cd hB_sa hC_z hN_z ⊢
  rw [secondDiff_sub, hB_cd, hB_sa, hA_u, hA_v, hC_z, hN_z, hsa_u, hsa_v, ← hdiff]
  module

private lemma exists_bdd_and_lip_Icc {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Ici 0))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ M ≥ 0, ∃ L ≥ 0, (∀ s ∈ Icc 0 R, |φ s| ≤ M) ∧
      ∀ a₁ ∈ Icc 0 R, ∀ b₁ ∈ Icc 0 R, ∀ a₂ ∈ Icc 0 R, ∀ b₂ ∈ Icc 0 R,
        |integralMean φ a₁ b₁ - integralMean φ a₂ b₂| ≤
          (1 / 2 : ℝ) * L * (|a₁ - a₂| + |b₁ - b₂|) := by
  have hne := nonempty_Icc.mpr hR
  obtain ⟨s₀, _, hmax₀⟩ := isCompact_Icc.exists_isMaxOn hne
    ((continuous_abs.comp_continuousOn hφ.continuousOn).mono Icc_subset_Ici_self)
  obtain ⟨s₁, _, hmax₁⟩ := isCompact_Icc.exists_isMaxOn hne
    ((continuous_abs.comp_continuousOn
      (hφ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl)).mono Icc_subset_Ici_self)
  refine ⟨|φ s₀|, abs_nonneg _, |derivWithin φ (Ici 0) s₁|, abs_nonneg _,
    fun s hs ↦ hmax₀ hs, fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ ↦
      abs_integralMean_sub_integralMean_le hφ (fun s hs ↦ hmax₁ hs) ha₁ hb₁ ha₂ hb₂⟩

omit [CompleteSpace H] in
private lemma norm_le_one_div_mul_norm_apply {A : H →ₗ.[ℝ] H} {mA : ℝ} (hmA_pos : 0 < mA)
    (hmA : A.HasLowerBound mA) (u : A.domain) : ‖(u : H)‖ ≤ (1 / mA) * ‖A u‖ := by
  have h1 := (A.hasLowerBound_real_iff mA).mp hmA u
  have h2 := real_inner_le_norm (u : H) (A u)
  have h3 : mA * ‖(u : H)‖ ≤ ‖A u‖ := by
    by_cases hu0 : ‖(u : H)‖ = 0
    · rw [hu0, mul_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖(u : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      nlinarith
  rw [one_div]; exact (le_inv_mul_iff₀ hmA_pos).mpr h3

/-- Pointwise norm bound on `perturbationForcing` in terms of $A(z_{k+1}), A z_k, A z_{k-1}$ and
the adjacent forward differences $\Delta z_k / \tau, \Delta z_{k-1} / \tau$. -/
theorem exists_norm_perturbationForcing_le_apply_A {A C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H}
    {M : H → H} {K_M : ℝ≥0} (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA)
    (hmA : A.HasLowerBound mA) (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hM : LipschitzWith K_M M) {ψ₁ ψ₂ ψ₃ : ℝ → ℝ}
    (hψ₁ : ContDiffOn ℝ 1 ψ₁ (Ici 0)) (hψ₂ : ContDiffOn ℝ 2 ψ₂ (Ici 0))
    (hψ₃ : ContDiffOn ℝ 1 ψ₃ (Ici 0)) (C_A c₁ : ℝ) :
    ∃ C_gf > 0, ∀ {τ : ℝ} {n : ℕ} {u v f f_bar : ℕ → H}, 0 < τ →
      ∀ (huA : ∀ j ≤ n, u j ∈ A.domain) (huAh : ∀ j ≤ n, u j ∈ (A.posRpow (1 / 2)).domain)
        (huC : ∀ j ≤ n, u j ∈ C.domain)
        (hvA : ∀ j ≤ n, v j ∈ A.domain) (hvAh : ∀ j ≤ n, v j ∈ (A.posRpow (1 / 2)).domain)
        (hvC : ∀ j ≤ n, v j ∈ C.domain),
      (∀ j (hj : j ≤ n), ‖A ⟨u j, huA j hj⟩‖ ≤ C_A) →
      (∀ j (hj : j ≤ n), ‖A ⟨v j, hvA j hj⟩‖ ≤ C_A) →
      (∀ j, 1 ≤ j → j ≤ n → ‖forwardDiff τ u (j - 1)‖ ≤ c₁) →
      (∀ j, 1 ≤ j → j ≤ n → ‖forwardDiff τ v (j - 1)‖ ≤ c₁) →
      ∀ {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1),
      let z : ℕ → H := u - v
      ‖perturbationForcing A C N M ψ₁ ψ₂ ψ₃ τ n u v f f_bar huA huAh huC hvA hvAh hvC k‖ ≤
        2 * ‖f k - f_bar k‖ +
          C_gf * (‖A ⟨z (k + 1), A.domain.sub_mem (huA (k + 1) (by omega))
              (hvA (k + 1) (by omega))⟩‖ +
            ‖A ⟨z k, A.domain.sub_mem (huA k (by omega)) (hvA k (by omega))⟩‖ +
            ‖A ⟨z (k - 1), A.domain.sub_mem (huA (k - 1) (by omega))
              (hvA (k - 1) (by omega))⟩‖ +
            ‖forwardDiff τ z k‖ + ‖forwardDiff τ z (k - 1)‖) := by
  let CA : ℝ := max C_A 0
  let C1 : ℝ := max c₁ 0
  let R_Ah : ℝ := (1 / Real.sqrt mA) * CA
  let R_u : ℝ := (1 / mA) * CA
  let R_γ : ℝ := R_Ah ^ 2
  let R_ϑ : ℝ := R_u ^ 2
  obtain ⟨M₁, hM₁_nn, L₁, hL₁_nn, hψ₁_bd, hψ₁_lip⟩ := exists_bdd_and_lip_Icc hψ₁ (sq_nonneg R_Ah)
  obtain ⟨C_dψ₂, hC_dψ₂_nn, hdψ₂_bd⟩ := abs_div_two_mul_sub_le hψ₂ (sq_nonneg R_Ah)
  obtain ⟨c_d, hc_d_pos, hcd_ψ₂⟩ :=
    exists_abs_centralDiff_comp_posRpow_half_le hA hmA_pos hmA hψ₂ CA C1
  obtain ⟨M₃, hM₃_nn, L₃, hL₃_nn, hψ₃_bd, hψ₃_lip⟩ := exists_bdd_and_lip_Icc hψ₃ (sq_nonneg R_u)
  let L_γ : ℝ := 2 * R_Ah / Real.sqrt mA
  let C_g1 : ℝ := L₁ * L_γ * CA + M₁
  let C_g2 : ℝ := max (2 * CA * c_d + C_dψ₂ * (2 * C1 * CA)) (2 * CA * c_d)
  let C_g3 : ℝ := (L₃ * (2 * R_u) * R_u + M₃) * (1 / mA)
  let C_g4 : ℝ := max (2 * a₀) (2 * ‖N‖)
  let C_g5 : ℝ := 2 * (K_M : ℝ) * (1 / mA)
  let C_gf : ℝ := C_g1 + C_g2 + C_g3 + C_g4 + C_g5 + 1
  refine ⟨C_gf, by positivity, fun {τ n u v f f_bar} hτ huA huAh huC hvA hvAh hvC hAu hAv hfdu hfdv
      {k} hk₁ hk₂ ↦ ?_⟩
  intro z
  have hk1n : k + 1 ≤ n := by omega
  have hkn : k ≤ n := by omega
  have hkm1n : k - 1 ≤ n := by omega
  have hAu' : ∀ j (hj : j ≤ n), ‖A ⟨u j, huA j hj⟩‖ ≤ CA := fun j hj ↦
    (hAu j hj).trans (le_max_left C_A 0)
  have hAv' : ∀ j (hj : j ≤ n), ‖A ⟨v j, hvA j hj⟩‖ ≤ CA := fun j hj ↦
    (hAv j hj).trans (le_max_left C_A 0)
  have hfdu' : ∀ j, 1 ≤ j → j ≤ n → ‖forwardDiff τ u (j - 1)‖ ≤ C1 := fun j hj₁ hj₂ ↦
    (hfdu j hj₁ hj₂).trans (le_max_left c₁ 0)
  have hfdv' : ∀ j, 1 ≤ j → j ≤ n → ‖forwardDiff τ v (j - 1)‖ ≤ C1 := fun j hj₁ hj₂ ↦
    (hfdv j hj₁ hj₂).trans (le_max_left c₁ 0)
  have hw_bounds : ∀ w : ℕ → H, ∀ (hwA : ∀ j ≤ n, w j ∈ A.domain)
      (hwAh : ∀ j ≤ n, w j ∈ (A.posRpow (1 / 2)).domain),
      (∀ j (hj : j ≤ n), ‖A ⟨w j, hwA j hj⟩‖ ≤ CA) → ∀ j (hj : j ≤ n),
      ‖A.posRpow (1 / 2) ⟨w j, hwAh j hj⟩‖ ≤ R_Ah ∧
        ‖A.posRpow (1 / 2) ⟨w j, hwAh j hj⟩‖ ^ 2 ∈ Icc 0 R_γ ∧
        ‖w j‖ ≤ R_u ∧ ‖w j‖ ^ 2 ∈ Icc 0 R_ϑ := by
    intro w hwA hwAh hAw j hj
    have hAh : ‖A.posRpow (1 / 2) ⟨w j, hwAh j hj⟩‖ ≤ R_Ah := by
      have heq : (⟨w j, hwAh j hj⟩ : (A.posRpow (1 / 2)).domain) =
          ⟨w j, A.domain_le_posRpow_half hA hmA_pos hmA (hwA j hj)⟩ := Subtype.ext rfl
      rw [heq]
      exact (norm_posRpow_half_le_one_div_sqrt_mul_norm hA hmA_pos hmA ⟨w j, hwA j hj⟩).trans
        (mul_le_mul_of_nonneg_left (hAw j hj) (by positivity))
    have hwu : ‖w j‖ ≤ R_u := (norm_le_one_div_mul_norm_apply hmA_pos hmA ⟨w j, hwA j hj⟩).trans
      (mul_le_mul_of_nonneg_left (hAw j hj) (by positivity))
    exact ⟨hAh, ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) hAh 2⟩,
      hwu, ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) hwu 2⟩⟩
  have hAz_norm : ∀ j (hj : j ≤ n),
      ‖z j‖ ≤ (1 / mA) * ‖A ⟨z j, A.domain.sub_mem (huA j hj) (hvA j hj)⟩‖ := fun j hj ↦
    norm_le_one_div_mul_norm_apply hmA_pos hmA ⟨z j, A.domain.sub_mem (huA j hj) (hvA j hj)⟩
  let Azp := ‖A ⟨z (k + 1), A.domain.sub_mem (huA (k + 1) hk1n) (hvA (k + 1) hk1n)⟩‖
  let Az0 := ‖A ⟨z k, A.domain.sub_mem (huA k hkn) (hvA k hkn)⟩‖
  let Azm := ‖A ⟨z (k - 1), A.domain.sub_mem (huA (k - 1) hkm1n) (hvA (k - 1) hkm1n)⟩‖
  let fdp := ‖forwardDiff τ z k‖
  let fdm := ‖forwardDiff τ z (k - 1)‖
  let γ : ∀ j ≤ n, ℝ := fun j hj ↦ ‖A.posRpow (1 / 2) ⟨u j, huAh j hj⟩‖ ^ 2
  let γ_bar : ∀ j ≤ n, ℝ := fun j hj ↦ ‖A.posRpow (1 / 2) ⟨v j, hvAh j hj⟩‖ ^ 2
  have hAh_eq : ∀ {x : H} (hxA : x ∈ A.domain) (hxAh : x ∈ (A.posRpow (1 / 2)).domain),
      A.posRpow (1 / 2) ⟨x, hxAh⟩ =
        A.posRpow (1 / 2) ⟨x, A.domain_le_posRpow_half hA hmA_pos hmA hxA⟩ :=
    fun _ _ ↦ congrArg (A.posRpow (1 / 2)) (Subtype.ext rfl)
  have hγ_sub : ∀ j (hj : j ≤ n), |γ j hj - γ_bar j hj| ≤
      L_γ * ‖A ⟨z j, A.domain.sub_mem (huA j hj) (hvA j hj)⟩‖ := fun j hj ↦ by
    dsimp only [γ, γ_bar]
    rw [hAh_eq (huA j hj), hAh_eq (hvA j hj),
      show (⟨z j, A.domain.sub_mem (huA j hj) (hvA j hj)⟩ : A.domain) =
        ⟨u j, huA j hj⟩ - ⟨v j, hvA j hj⟩ from Subtype.ext rfl]
    exact abs_norm_sq_posRpow_half_sub_le_norm_apply hA hmA_pos hmA ⟨u j, huA j hj⟩ ⟨v j, hvA j hj⟩
      (hw_bounds u huA huAh hAu' j hj).1 (hw_bounds v hvA hvAh hAv' j hj).1
  have hAu_sum : ‖A ⟨u (k + 1) + u (k - 1),
      A.domain.add_mem (huA (k + 1) hk1n) (huA (k - 1) hkm1n)⟩‖ ≤ 2 * CA := by
    rw [show (⟨u (k + 1) + u (k - 1),
        A.domain.add_mem (huA (k + 1) hk1n) (huA (k - 1) hkm1n)⟩ : A.domain) =
        ⟨u (k + 1), huA (k + 1) hk1n⟩ + ⟨u (k - 1), huA (k - 1) hkm1n⟩ from Subtype.ext rfl,
      A.map_add]
    exact (norm_add_le _ _).trans (by linarith [hAu' (k + 1) hk1n, hAu' (k - 1) hkm1n])
  have hAz_sum :
      ‖A ⟨u (k + 1) + u (k - 1), A.domain.add_mem (huA (k + 1) hk1n) (huA (k - 1) hkm1n)⟩ -
        A ⟨v (k + 1) + v (k - 1), A.domain.add_mem (hvA (k + 1) hk1n) (hvA (k - 1) hkm1n)⟩‖ ≤
      Azp + Azm := by
    have hsub : (⟨u (k + 1) + u (k - 1),
        A.domain.add_mem (huA (k + 1) hk1n) (huA (k - 1) hkm1n)⟩ : A.domain) -
        ⟨v (k + 1) + v (k - 1), A.domain.add_mem (hvA (k + 1) hk1n) (hvA (k - 1) hkm1n)⟩ =
        ⟨z (k + 1), A.domain.sub_mem (huA (k + 1) hk1n) (hvA (k + 1) hk1n)⟩ +
        ⟨z (k - 1), A.domain.sub_mem (huA (k - 1) hkm1n) (hvA (k - 1) hkm1n)⟩ := by
      ext; dsimp [z, Pi.sub_apply]; abel
    rw [← A.map_sub, hsub, A.map_add]; exact norm_add_le _ _
  let hu_sum_mem : u (k + 1) + u (k - 1) ∈ A.domain :=
    A.domain.add_mem (huA (k + 1) hk1n) (huA (k - 1) hkm1n)
  let hv_sum_mem : v (k + 1) + v (k - 1) ∈ A.domain :=
    A.domain.add_mem (hvA (k + 1) hk1n) (hvA (k - 1) hkm1n)
  let a₁k : ℝ := integralMean ψ₁ (γ (k - 1) hkm1n) (γ (k + 1) hk1n)
  let a₁k_bar : ℝ := integralMean ψ₁ (γ_bar (k - 1) hkm1n) (γ_bar (k + 1) hk1n)
  have hg₁ : ‖a₁k • A ⟨u (k + 1) + u (k - 1), hu_sum_mem⟩ -
      a₁k_bar • A ⟨v (k + 1) + v (k - 1), hv_sum_mem⟩‖ ≤ C_g1 * (Azp + Azm) := by
    have hsplit : a₁k • A ⟨u (k + 1) + u (k - 1), hu_sum_mem⟩ -
        a₁k_bar • A ⟨v (k + 1) + v (k - 1), hv_sum_mem⟩ =
        (a₁k - a₁k_bar) • A ⟨u (k + 1) + u (k - 1), hu_sum_mem⟩ +
          a₁k_bar • (A ⟨u (k + 1) + u (k - 1), hu_sum_mem⟩ -
            A ⟨v (k + 1) + v (k - 1), hv_sum_mem⟩) := by module
    rw [hsplit]; refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have ha1_diff : |a₁k - a₁k_bar| ≤ (1 / 2 : ℝ) * L₁ * (L_γ * (Azp + Azm)) :=
      (hψ₁_lip _ (hw_bounds u huA huAh hAu' (k - 1) hkm1n).2.1
        _ (hw_bounds u huA huAh hAu' (k + 1) hk1n).2.1
        _ (hw_bounds v hvA hvAh hAv' (k - 1) hkm1n).2.1
        _ (hw_bounds v hvA hvAh hAv' (k + 1) hk1n).2.1).trans
        (mul_le_mul_of_nonneg_left
          (by linarith [hγ_sub (k - 1) hkm1n, hγ_sub (k + 1) hk1n]) (by positivity))
    have ha1_bd : |a₁k_bar| ≤ M₁ := abs_integralMean_le_of_bdd
      (hψ₁.continuousOn.mono Icc_subset_Ici_self) hψ₁_bd
      (hw_bounds v hvA hvAh hAv' (k - 1) hkm1n).2.1 (hw_bounds v hvA hvAh hAv' (k + 1) hk1n).2.1
    exact (add_le_add
      (mul_le_mul ha1_diff hAu_sum (norm_nonneg _) (by positivity))
      (mul_le_mul ha1_bd hAz_sum (norm_nonneg _) hM₁_nn)).trans_eq (by dsimp [C_g1]; ring)
  let dk : ℝ := (ψ₂ (γ (k + 1) hk1n) - ψ₂ (γ (k - 1) hkm1n)) / (2 * τ)
  let dk_bar : ℝ := (ψ₂ (γ_bar (k + 1) hk1n) - ψ₂ (γ_bar (k - 1) hkm1n)) / (2 * τ)
  have hg₂ : ‖dk • A ⟨u (k + 1) + u (k - 1), hu_sum_mem⟩ -
      dk_bar • A ⟨v (k + 1) + v (k - 1), hv_sum_mem⟩‖ ≤
      C_g2 * (Azp + Azm + ‖centralDiff τ z k‖) := by
    have hsplit : dk • A ⟨u (k + 1) + u (k - 1), hu_sum_mem⟩ -
        dk_bar • A ⟨v (k + 1) + v (k - 1), hv_sum_mem⟩ =
        (dk - dk_bar) • A ⟨u (k + 1) + u (k - 1), hu_sum_mem⟩ +
          dk_bar • (A ⟨u (k + 1) + u (k - 1), hu_sum_mem⟩ -
            A ⟨v (k + 1) + v (k - 1), hv_sum_mem⟩) := by module
    rw [hsplit]; refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hdk_diff : |dk - dk_bar| ≤ c_d * (Azp + Azm + ‖centralDiff τ z k‖) := by
      have hcd := hcd_ψ₂ hτ huA hvA hAu' hAv' hfdu' hfdv' hk₁ hk₂
      dsimp only at hcd
      have hdk_eq : dk - dk_bar =
          centralDiff τ (fun j ↦ ψ₂ (if hj : j ≤ n then
            ‖A.posRpow (1 / 2) ⟨u j, A.domain_le_posRpow_half hA hmA_pos hmA (huA j hj)⟩‖ ^ 2
            else 0)) k -
          centralDiff τ (fun j ↦ ψ₂ (if hj : j ≤ n then
            ‖A.posRpow (1 / 2) ⟨v j, A.domain_le_posRpow_half hA hmA_pos hmA (hvA j hj)⟩‖ ^ 2
            else 0)) k := by
        rw [centralDiff_def, centralDiff_def, smul_eq_mul, smul_eq_mul]
        simp only [hk1n, hkm1n, ↓reduceDIte]
        dsimp only [dk, dk_bar, γ, γ_bar]
        rw [hAh_eq (huA (k + 1) hk1n), hAh_eq (huA (k - 1) hkm1n),
          hAh_eq (hvA (k + 1) hk1n), hAh_eq (hvA (k - 1) hkm1n)]; ring
      rw [hdk_eq]; exact hcd
    have hdk_bd : |dk_bar| ≤ C_dψ₂ * (2 * C1 * CA) := by
      refine (hdψ₂_bd hτ (hw_bounds v hvA hvAh hAv' (k - 1) hkm1n).2.1
        (hw_bounds v hvA hvAh hAv' (k + 1) hk1n).2.1).trans
        (mul_le_mul_of_nonneg_left ?_ hC_dψ₂_nn)
      rw [hAh_eq (hvA (k + 1) hk1n), hAh_eq (hvA (k - 1) hkm1n)]
      exact abs_centralDiff_norm_sq_posRpow_half_le hA hmA_pos hmA hτ hvA hAv' hfdv' hk₁ hk₂
    have h1 := mul_le_mul hdk_diff hAu_sum (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul hdk_bd hAz_sum (norm_nonneg _) (by positivity)
    have hc_le1 := mul_le_mul_of_nonneg_right (le_max_left (2 * CA * c_d + C_dψ₂ * (2 * C1 * CA))
      (2 * CA * c_d)) (add_nonneg (norm_nonneg (A ⟨z (k + 1),
        A.domain.sub_mem (huA (k + 1) hk1n) (hvA (k + 1) hk1n)⟩))
      (norm_nonneg (A ⟨z (k - 1), A.domain.sub_mem (huA (k - 1) hkm1n) (hvA (k - 1) hkm1n)⟩)))
    have hc_le2 := mul_le_mul_of_nonneg_right (le_max_right (2 * CA * c_d + C_dψ₂ * (2 * C1 * CA))
      (2 * CA * c_d)) (norm_nonneg (centralDiff τ z k))
    refine (add_le_add h1 h2).trans ?_
    change (c_d * (Azp + Azm + ‖centralDiff τ z k‖)) * (2 * CA) +
      (C_dψ₂ * (2 * C1 * CA)) * (Azp + Azm) ≤ C_g2 * (Azp + Azm + ‖centralDiff τ z k‖)
    change (2 * CA * c_d + C_dψ₂ * (2 * C1 * CA)) * (Azp + Azm) ≤ C_g2 * (Azp + Azm) at hc_le1
    linarith only [hc_le1, hc_le2]
  let a₃k : ℝ := integralMean ψ₃ (‖u (k - 1)‖ ^ 2) (‖u (k + 1)‖ ^ 2)
  let a₃k_bar : ℝ := integralMean ψ₃ (‖v (k - 1)‖ ^ 2) (‖v (k + 1)‖ ^ 2)
  have hg₃ : ‖a₃k • (u (k + 1) + u (k - 1)) - a₃k_bar • (v (k + 1) + v (k - 1))‖ ≤
      C_g3 * (Azp + Azm) := by
    have hsplit : a₃k • (u (k + 1) + u (k - 1)) - a₃k_bar • (v (k + 1) + v (k - 1)) =
        (a₃k - a₃k_bar) • (u (k + 1) + u (k - 1)) +
          a₃k_bar • (z (k + 1) + z (k - 1)) := by
      dsimp only [z, Pi.sub_apply]; module
    rw [hsplit]; refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hϑ_sub : ∀ j (hj : j ≤ n), |‖u j‖ ^ 2 - ‖v j‖ ^ 2| ≤ 2 * R_u * ‖z j‖ := fun j hj ↦ by
      have hsq : ‖u j‖ ^ 2 - ‖v j‖ ^ 2 = (‖u j‖ + ‖v j‖) * (‖u j‖ - ‖v j‖) := by ring
      rw [hsq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u j‖ + ‖v j‖)]
      have hRu_nn : 0 ≤ R_u := by dsimp [R_u, CA]; positivity
      exact mul_le_mul (by linarith [(hw_bounds u huA huAh hAu' j hj).2.2.1,
        (hw_bounds v hvA hvAh hAv' j hj).2.2.1]) (abs_norm_sub_norm_le _ _) (abs_nonneg _)
        (by positivity)
    have ha3_diff : |a₃k - a₃k_bar| ≤ (1 / 2 : ℝ) * L₃ * (2 * R_u * (‖z (k - 1)‖ + ‖z (k + 1)‖)) :=
      (hψ₃_lip _ (hw_bounds u huA huAh hAu' (k - 1) hkm1n).2.2.2
        _ (hw_bounds u huA huAh hAu' (k + 1) hk1n).2.2.2
        _ (hw_bounds v hvA hvAh hAv' (k - 1) hkm1n).2.2.2
        _ (hw_bounds v hvA hvAh hAv' (k + 1) hk1n).2.2.2).trans
        (mul_le_mul_of_nonneg_left
          (by linarith [hϑ_sub (k - 1) hkm1n, hϑ_sub (k + 1) hk1n]) (by positivity))
    have ha3_bd : |a₃k_bar| ≤ M₃ := abs_integralMean_le_of_bdd
      (hψ₃.continuousOn.mono Icc_subset_Ici_self) hψ₃_bd
      (hw_bounds v hvA hvAh hAv' (k - 1) hkm1n).2.2.2 (hw_bounds v hvA hvAh hAv' (k + 1) hk1n).2.2.2
    have hu_sum : ‖u (k + 1) + u (k - 1)‖ ≤ 2 * R_u :=
      (norm_add_le _ _).trans (by linarith [(hw_bounds u huA huAh hAu' (k + 1) hk1n).2.2.1,
        (hw_bounds u huA huAh hAu' (k - 1) hkm1n).2.2.1])
    have hz_sum : ‖z (k + 1) + z (k - 1)‖ ≤ ‖z (k + 1)‖ + ‖z (k - 1)‖ := norm_add_le _ _
    have hRu_nn : 0 ≤ R_u := by dsimp [R_u, CA]; positivity
    have hbase3 : |a₃k - a₃k_bar| * ‖u (k + 1) + u (k - 1)‖ + |a₃k_bar| * ‖z (k + 1) + z (k - 1)‖ ≤
        (L₃ * (2 * R_u) * R_u + M₃) * (‖z (k + 1)‖ + ‖z (k - 1)‖) := by
      have h1 := mul_le_mul ha3_diff hu_sum (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul ha3_bd hz_sum (norm_nonneg _) hM₃_nn
      have hring : (1 / 2 : ℝ) * L₃ * (2 * R_u * (‖z (k - 1)‖ + ‖z (k + 1)‖)) * (2 * R_u) +
          M₃ * (‖z (k + 1)‖ + ‖z (k - 1)‖) =
          (L₃ * (2 * R_u) * R_u + M₃) * (‖z (k + 1)‖ + ‖z (k - 1)‖) := by ring
      linarith only [h1, h2, hring]
    have hz_A_sum : ‖z (k + 1)‖ + ‖z (k - 1)‖ ≤ (1 / mA) * Azp + (1 / mA) * Azm :=
      add_le_add (hAz_norm (k + 1) hk1n) (hAz_norm (k - 1) hkm1n)
    exact hbase3.trans ((mul_le_mul_of_nonneg_left hz_A_sum (by positivity)).trans_eq
      (by dsimp [C_g3]; ring))
  have hg₄ : ‖(2 : ℝ) • (C ⟨z k, C.domain.sub_mem (huC k hkn) (hvC k hkn)⟩ +
      N (centralDiff τ z k))‖ ≤ C_g4 * (Az0 + ‖centralDiff τ z k‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
    have hCz : ‖C ⟨z k, C.domain.sub_mem (huC k hkn) (hvC k hkn)⟩‖ ≤ a₀ * Az0 :=
      hCA ⟨z k, A.domain.sub_mem (huA k hkn) (hvA k hkn)⟩
    have hNz : ‖N (centralDiff τ z k)‖ ≤ ‖N‖ * ‖centralDiff τ z k‖ := N.le_opNorm _
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (2 * a₀) (2 * ‖N‖))
      (norm_nonneg (A ⟨z k, A.domain.sub_mem (huA k hkn) (hvA k hkn)⟩))
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (2 * a₀) (2 * ‖N‖))
      (norm_nonneg (centralDiff τ z k))
    have htri := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hCz hNz))
      zero_le_two
    change 2 * a₀ * Az0 ≤ C_g4 * Az0 at h1
    linarith only [htri, h1, h2]
  have hg₅ : ‖(2 : ℝ) • ((M (u k) - M (v k)) - (f k - f_bar k))‖ ≤
      2 * ‖f k - f_bar k‖ + C_g5 * Az0 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
    have hMz : ‖M (u k) - M (v k)‖ ≤ (K_M : ℝ) * ‖z k‖ := by
      simpa [dist_eq_norm, z] using hM.dist_le_mul (u k) (v k)
    have htri := mul_le_mul_of_nonneg_left ((norm_sub_le (M (u k) - M (v k))
      (f k - f_bar k)).trans (add_le_add hMz le_rfl)) zero_le_two
    have hm := mul_le_mul_of_nonneg_left (hAz_norm k hkn) (NNReal.coe_nonneg K_M)
    have hr : 2 * ((K_M : ℝ) * ((1 / mA) * Az0)) = C_g5 * Az0 := by dsimp [C_g5]; ring
    linarith only [htri, hm, hr]
  have hcdz_le : ‖centralDiff τ z k‖ ≤ (1 / 2 : ℝ) * (fdp + fdm) := by
    simpa only [one_div] using norm_centralDiff_le hτ z hk₁
  rw [perturbationForcing_eq_of_mem hk₁ hk₂]
  dsimp only
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hg₁ hg₂)) hg₃))
    hg₄)) hg₅)).trans ?_
  have hCg1_nn : 0 ≤ C_g1 := by dsimp [C_g1, L_γ, R_Ah, CA]; positivity
  have hCg2_nn : 0 ≤ C_g2 := le_max_of_le_right (by dsimp [CA]; positivity)
  have hCg3_nn : 0 ≤ C_g3 := by dsimp [C_g3, R_u, CA]; positivity
  have hCg4_nn : 0 ≤ C_g4 := le_max_of_le_right (by positivity)
  have hCg5_nn : 0 ≤ C_g5 := by dsimp [C_g5]; positivity
  have hcd2 := mul_le_mul_of_nonneg_left hcdz_le hCg2_nn
  have hcd4 := mul_le_mul_of_nonneg_left hcdz_le hCg4_nn
  have hp := mul_le_mul_of_nonneg_right
    (show C_g1 + C_g2 + C_g3 ≤ C_gf by dsimp only [C_gf]; linarith only [hCg4_nn, hCg5_nn])
    (add_nonneg (norm_nonneg (A ⟨z (k + 1), A.domain.sub_mem (huA (k + 1) hk1n)
      (hvA (k + 1) hk1n)⟩)) (norm_nonneg (A ⟨z (k - 1), A.domain.sub_mem (huA (k - 1) hkm1n)
      (hvA (k - 1) hkm1n)⟩)))
  have h0 := mul_le_mul_of_nonneg_right
    (show C_g4 + C_g5 ≤ C_gf by dsimp only [C_gf]; linarith only [hCg1_nn, hCg2_nn, hCg3_nn])
    (norm_nonneg (A ⟨z k, A.domain.sub_mem (huA k hkn) (hvA k hkn)⟩))
  have hfd := mul_le_mul_of_nonneg_right
    (show (1 / 2 : ℝ) * (C_g2 + C_g4) ≤ C_gf by
      dsimp only [C_gf]; linarith only [hCg1_nn, hCg2_nn, hCg3_nn, hCg4_nn, hCg5_nn])
    (add_nonneg (norm_nonneg (forwardDiff τ z k)) (norm_nonneg (forwardDiff τ z (k - 1))))
  change _ ≤ 2 * ‖f k - f_bar k‖ + C_gf * (Azp + Az0 + Azm + fdp + fdm)
  linarith only [hcd2, hcd4, hp, h0, hfd]

/-- Pointwise norm bound on `perturbationForcing` in terms of $B^{1/2}(z_{k+1}), B^{1/2} z_k,
B^{1/2} z_{k-1}$ and the adjacent forward differences $\Delta z_k / \tau, \Delta z_{k-1} / \tau$. -/
theorem exists_norm_perturbationForcing_le {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H}
    {M : H → H} {K_M : ℝ≥0} (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA)
    (hmA : A.HasLowerBound mA) (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB)
    (hmB : B.HasLowerBound mB) (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hM : LipschitzWith K_M M) {ψ₁ ψ₂ ψ₃ : ℝ → ℝ}
    (hψ₁ : ContDiffOn ℝ 1 ψ₁ (Ici 0)) (hψ₂ : ContDiffOn ℝ 2 ψ₂ (Ici 0))
    (hψ₃ : ContDiffOn ℝ 1 ψ₃ (Ici 0)) (c₁ c₂ : ℝ) :
    ∃ C_g > 0, ∀ {τ : ℝ} {n : ℕ} {u v f f_bar : ℕ → H}, 0 < τ →
      ∀ (huB : ∀ j ≤ n, u j ∈ B.domain) (huA : ∀ j ≤ n, u j ∈ A.domain)
        (huAh : ∀ j ≤ n, u j ∈ (A.posRpow (1 / 2)).domain) (huC : ∀ j ≤ n, u j ∈ C.domain)
        (hvB : ∀ j ≤ n, v j ∈ B.domain) (hvA : ∀ j ≤ n, v j ∈ A.domain)
        (hvAh : ∀ j ≤ n, v j ∈ (A.posRpow (1 / 2)).domain) (hvC : ∀ j ≤ n, v j ∈ C.domain),
      (∀ j (hj : j ≤ n),
        ‖B.posRpow (1 / 2) ⟨u j, B.domain_le_posRpow_half hB hmB_pos hmB (huB j hj)⟩‖ ≤ c₂) →
      (∀ j (hj : j ≤ n),
        ‖B.posRpow (1 / 2) ⟨v j, B.domain_le_posRpow_half hB hmB_pos hmB (hvB j hj)⟩‖ ≤ c₂) →
      (∀ j, 1 ≤ j → j ≤ n → ‖forwardDiff τ u (j - 1)‖ ≤ c₁) →
      (∀ j, 1 ≤ j → j ≤ n → ‖forwardDiff τ v (j - 1)‖ ≤ c₁) →
      ∀ {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1),
      let z : ℕ → H := u - v
      ‖perturbationForcing A C N M ψ₁ ψ₂ ψ₃ τ n u v f f_bar huA huAh huC hvA hvAh hvC k‖ ≤
        2 * ‖f k - f_bar k‖ +
          C_g * (‖B.posRpow (1 / 2) ⟨z (k + 1), B.domain_le_posRpow_half hB hmB_pos hmB
              (B.domain.sub_mem (huB (k + 1) (by omega)) (hvB (k + 1) (by omega)))⟩‖ +
            ‖B.posRpow (1 / 2) ⟨z k, B.domain_le_posRpow_half hB hmB_pos hmB
              (B.domain.sub_mem (huB k (by omega)) (hvB k (by omega)))⟩‖ +
            ‖B.posRpow (1 / 2) ⟨z (k - 1), B.domain_le_posRpow_half hB hmB_pos hmB
              (B.domain.sub_mem (huB (k - 1) (by omega)) (hvB (k - 1) (by omega)))⟩‖ +
            ‖forwardDiff τ z k‖ + ‖forwardDiff τ z (k - 1)‖) := by
  let C_A : ℝ := b₀ * max c₂ 0
  obtain ⟨C_gf, hC_gf_pos, hgf⟩ := exists_norm_perturbationForcing_le_apply_A (N := N) hA hmA_pos
    hmA hdom_AC ha₀ hCA hM hψ₁ hψ₂ hψ₃ C_A c₁
  refine ⟨C_gf * max b₀ 1, by positivity,
    fun {τ n u v f f_bar} hτ huB huA huAh huC hvB hvA hvAh hvC hBu hBv hfdu hfdv {k} hk₁ hk₂ ↦ ?_⟩
  intro z
  have hAu : ∀ j (hj : j ≤ n), ‖A ⟨u j, huA j hj⟩‖ ≤ C_A := fun j hj ↦ by
    rw [show (⟨u j, huA j hj⟩ : A.domain) = ⟨u j, hdom_BA (huB j hj)⟩ from Subtype.ext rfl]
    exact (norm_apply_le_mul_norm_posRpow_half_of_mem_domain hB hmB_pos hmB hdom_BA hb₀ hAB
      ⟨u j, huB j hj⟩).trans (mul_le_mul_of_nonneg_left ((hBu j hj).trans (le_max_left c₂ 0)) hb₀)
  have hAv : ∀ j (hj : j ≤ n), ‖A ⟨v j, hvA j hj⟩‖ ≤ C_A := fun j hj ↦ by
    rw [show (⟨v j, hvA j hj⟩ : A.domain) = ⟨v j, hdom_BA (hvB j hj)⟩ from Subtype.ext rfl]
    exact (norm_apply_le_mul_norm_posRpow_half_of_mem_domain hB hmB_pos hmB hdom_BA hb₀ hAB
      ⟨v j, hvB j hj⟩).trans (mul_le_mul_of_nonneg_left ((hBv j hj).trans (le_max_left c₂ 0)) hb₀)
  have hAz_le : ∀ j (hj : j ≤ n),
      ‖A ⟨z j, A.domain.sub_mem (huA j hj) (hvA j hj)⟩‖ ≤
        b₀ * ‖B.posRpow (1 / 2) ⟨z j, B.domain_le_posRpow_half hB hmB_pos hmB
          (B.domain.sub_mem (huB j hj) (hvB j hj))⟩‖ := fun j hj ↦ by
    rw [show (⟨z j, A.domain.sub_mem (huA j hj) (hvA j hj)⟩ : A.domain) =
        ⟨z j, hdom_BA (B.domain.sub_mem (huB j hj) (hvB j hj))⟩ from Subtype.ext rfl]
    exact norm_apply_le_mul_norm_posRpow_half_of_mem_domain hB hmB_pos hmB hdom_BA hb₀ hAB
      ⟨z j, B.domain.sub_mem (huB j hj) (hvB j hj)⟩
  have hbase := hgf (f := f) (f_bar := f_bar) hτ huA huAh huC hvA hvAh hvC hAu hAv hfdu hfdv
    hk₁ hk₂
  dsimp only at hbase
  have hb₀_le : b₀ ≤ max b₀ 1 := le_max_left b₀ 1
  have h1_le : (1 : ℝ) ≤ max b₀ 1 := le_max_right b₀ 1
  have hAzp := (hAz_le (k + 1) (by omega)).trans (mul_le_mul_of_nonneg_right hb₀_le (norm_nonneg _))
  have hAz0 := (hAz_le k (by omega)).trans (mul_le_mul_of_nonneg_right hb₀_le (norm_nonneg _))
  have hAzm := (hAz_le (k - 1) (by omega)).trans (mul_le_mul_of_nonneg_right hb₀_le (norm_nonneg _))
  have hfdp : ‖forwardDiff τ z k‖ ≤ max b₀ 1 * ‖forwardDiff τ z k‖ :=
    le_mul_of_one_le_left (norm_nonneg _) h1_le
  have hfdm : ‖forwardDiff τ z (k - 1)‖ ≤ max b₀ 1 * ‖forwardDiff τ z (k - 1)‖ :=
    le_mul_of_one_le_left (norm_nonneg _) h1_le
  set sumB := ‖B.posRpow (1 / 2) ⟨z (k + 1), B.domain_le_posRpow_half hB hmB_pos hmB
        (B.domain.sub_mem (huB (k + 1) (by omega)) (hvB (k + 1) (by omega)))⟩‖ +
      ‖B.posRpow (1 / 2) ⟨z k, B.domain_le_posRpow_half hB hmB_pos hmB
        (B.domain.sub_mem (huB k (by omega)) (hvB k (by omega)))⟩‖ +
      ‖B.posRpow (1 / 2) ⟨z (k - 1), B.domain_le_posRpow_half hB hmB_pos hmB
        (B.domain.sub_mem (huB (k - 1) (by omega)) (hvB (k - 1) (by omega)))⟩‖ +
      ‖forwardDiff τ z k‖ + ‖forwardDiff τ z (k - 1)‖
  have hsum_le :
      ‖A ⟨z (k + 1), A.domain.sub_mem (huA (k + 1) (by omega)) (hvA (k + 1) (by omega))⟩‖ +
        ‖A ⟨z k, A.domain.sub_mem (huA k (by omega)) (hvA k (by omega))⟩‖ +
        ‖A ⟨z (k - 1), A.domain.sub_mem (huA (k - 1) (by omega)) (hvA (k - 1) (by omega))⟩‖ +
        ‖forwardDiff τ z k‖ + ‖forwardDiff τ z (k - 1)‖ ≤ max b₀ 1 * sumB := by
    dsimp only [sumB]; linarith
  linarith [mul_le_mul_of_nonneg_left hsum_le hC_gf_pos.le,
    show C_gf * (max b₀ 1 * sumB) = (C_gf * max b₀ 1) * sumB by ring]

end PerturbationScheme

/-! ### 3. Perturbation Stability Bounds for the Nonlinear Discrete Scheme -/

section PerturbationStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma discrete_gronwall_sum_Icc_pert {ε : ℕ → ℝ} {K D : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hε1 : 0 ≤ ε 1)
    (hstep : ∀ j, 1 ≤ j → j ≤ m → ε (j + 1) ≤ K * (∑ i ∈ Finset.Icc 1 j, ε i) + D) :
    ε (m + 1) ≤ (D + K * ε 1) * Real.exp (((m - 1 : ℕ) : ℝ) * K) := by
  let W : ℕ → ℝ := fun j ↦ K * (∑ i ∈ Finset.Icc 2 j, ε i) + (D + K * ε 1)
  let W' : ℕ → ℝ := fun j ↦ if j ≤ m then W j else W m
  let c : ℕ → ℝ := fun j ↦ if j < m then K else 0
  have hε_le_W : ∀ j, 1 ≤ j → j ≤ m → ε (j + 1) ≤ W j := fun j hj₁ hj₂ ↦ by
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
      have hW_succ : W (j + 1) = W j + K * ε (j + 1) := by
        dsimp only [W]; rw [hIcc, Finset.sum_insert (by simp)]; ring
      rw [hW_succ]; nlinarith [hε_le_W j hj hjm.le]
    · have h1 : ¬ (j + 1 ≤ m) := by omega
      simp only [W', h1, ↓reduceIte, c, hjm, add_zero, one_mul]
      by_cases hjeq : j ≤ m
      · obtain rfl : j = m := by omega
        simp
      · simp [hjeq]
  have hW'1 : W' 1 = D + K * ε 1 := by simp [W', hm, W]
  have hgr := discrete_gronwall (u := W') (c := c) (b := fun _ ↦ 0) (n₀ := 1)
    (by rw [hW'1]; positivity) hW'_step (fun j _ ↦ by dsimp [c]; split_ifs <;> positivity)
    (fun _ _ ↦ le_rfl) hm
  have hcsum : ∑ i ∈ Finset.Ico 1 m, c i = ((m - 1 : ℕ) : ℝ) * K := by
    rw [Finset.sum_congr rfl fun i hi ↦ show c i = K by simp [c, (Finset.mem_Ico.mp hi).2],
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hW'1, show W' m = W m by simp [W'], Finset.sum_const_zero, add_zero, hcsum] at hgr
  exact (hε_le_W m hm le_rfl).trans hgr

private lemma absorb_half_step {e1 esum d cinit csum cg tau tbar : ℝ}
    (hcsum : 0 ≤ csum) (hcg : 0 ≤ cg) (htau : 0 ≤ tau) (htau_le : tau ≤ tbar)
    (he1_nn : 0 ≤ e1) (hesum_nn : 0 ≤ esum) (hd_nn : 0 ≤ d)
    (habs : csum * (cg / 2) * tau ≤ 1 / 2)
    (hraw : e1 ≤ cinit * d + csum * d + csum * tau * ((cg / 2) * (e1 + 3 * esum + d))) :
    e1 ≤ 2 * (3 * (csum * (cg / 2))) * tau * esum +
      2 * (cinit + csum + csum * (cg / 2) * tbar) * d := by
  have h1 : (csum * (cg / 2) * tau) * e1 ≤ (1 / 2) * e1 :=
    mul_le_mul_of_nonneg_right habs he1_nn
  have h3 : csum * (cg / 2) * tau * d ≤ csum * (cg / 2) * tbar * d :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htau_le (mul_nonneg hcsum (by positivity))) hd_nn
  have h4 : 0 ≤ csum * (cg / 2) * tau * esum :=
    mul_nonneg (mul_nonneg (mul_nonneg hcsum (by positivity)) htau) hesum_nn
  linarith [show csum * tau * ((cg / 2) * (e1 + 3 * esum + d)) =
    (csum * (cg / 2) * tau) * e1 + 3 * (csum * (cg / 2) * tau * esum) +
      csum * (cg / 2) * tau * d by ring]

/-- **Perturbation stability under uniform trajectory bounds:** given uniform bounds on
$\|B^{1/2} u_j\|, \|B^{1/2} \overline{u}_j\| \le c_2$ and
$\|\Delta u_{j-1}/\tau\|, \|\Delta \overline{u}_{j-1}/\tau\| \le c_1$, there exist $\tau_0 > 0$
and $c > 0$ independent of $n$, $u$, $\overline{u}$, $f$, and $\overline{f}$ such that whenever
$1 < n$ and $\tau = \bar{t} / n \le \tau_0$, the difference $z_k = u_k - \overline{u}_k$
satisfies
$\|B^{1/2} z_{k+1}\| + \|\Delta z_k / \tau\| \le
c (\|B^{1/2} z_0\| + \|\Delta z_0 / \tau\| + \tau \|B^{1/2}(\Delta z_0 / \tau)\| +
\tau \sum_{i=1}^k \|f_i - \overline{f}_i\|)$ for all $1 \le k \le n - 1$. -/
theorem ball_discrete_perturbation_bound_of_trajectory_bounds {A B C : H →ₗ.[ℝ] H}
    {N : H →L[ℝ] H} {M : H → H} {K_M : ℝ≥0}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hM : LipschitzWith K_M M) {a₁ a₂ t_bar : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ht_bar : 0 < t_bar) {ψ₁ ψ₂ ψ₃ : ℝ → ℝ}
    (hψ₁ : ContDiffOn ℝ 1 ψ₁ (Ici 0)) (hψ₂ : ContDiffOn ℝ 2 ψ₂ (Ici 0))
    (hψ₃ : ContDiffOn ℝ 1 ψ₃ (Ici 0)) (c₁ c₂ : ℝ) :
    ∃ τ₀ > 0, ∃ c > 0,
      ∀ (n : ℕ) (hn : 1 < n),
        let τ : ℝ := t_bar / (n : ℝ)
        τ ≤ τ₀ →
        ∀ (u v f f_bar : ℕ → H)
          (hu : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u f)
          (hv : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n v f_bar),
          (∀ j (hj : j ≤ n),
            ‖B.posRpow (1 / 2) ⟨u j, hu.mem_posRpow_half_B hB hmB_pos hmB hj⟩‖ ≤ c₂) →
          (∀ j (hj : j ≤ n),
            ‖B.posRpow (1 / 2) ⟨v j, hv.mem_posRpow_half_B hB hmB_pos hmB hj⟩‖ ≤ c₂) →
          (∀ j, 1 ≤ j → j ≤ n → ‖forwardDiff τ u (j - 1)‖ ≤ c₁) →
          (∀ j, 1 ≤ j → j ≤ n → ‖forwardDiff τ v (j - 1)‖ ≤ c₁) →
          let z : ℕ → H := u - v
          let hzB : ∀ j ≤ n, z j ∈ (B.posRpow (1 / 2)).domain := fun j hj ↦
            (B.posRpow (1 / 2)).domain.sub_mem
              (hu.mem_posRpow_half_B hB hmB_pos hmB hj)
              (hv.mem_posRpow_half_B hB hmB_pos hmB hj)
          ∀ (k : ℕ), 1 ≤ k → ∀ (hk₂ : k ≤ n - 1),
            ‖B.posRpow (1 / 2) ⟨z (k + 1), hzB (k + 1) (by omega)⟩‖ + ‖forwardDiff τ z k‖ ≤
              c * (‖B.posRpow (1 / 2) ⟨z 0, hzB 0 (Nat.zero_le n)⟩‖ + ‖forwardDiff τ z 0‖ +
                τ * ‖B.posRpow (1 / 2) ⟨forwardDiff τ z 0,
                  forwardDiff_mem (hzB 1 hn.le) (hzB 0 (Nat.zero_le n))⟩‖ +
                τ * ∑ i ∈ Finset.Icc 1 k, ‖f i - f_bar i‖) := by
  obtain ⟨C_g, hC_g_pos, hpert_bd⟩ := exists_norm_perturbationForcing_le (N := N) hA hmA_pos
    hmA hB hmB_pos hmB hdom_BA hb₀.le hAB hdom_AC ha₀ hCA hM hψ₁ hψ₂ hψ₃ c₁ c₂
  let C_init : ℝ := Real.sqrt 2 + 2 * (a₂ / a₁) * (1 / Real.sqrt mB) + 2 / (a₁ * Real.sqrt mB) + 1
  let C_sum : ℝ := 2 / (a₁ * Real.sqrt mB) + Real.sqrt 2
  let C_abs : ℝ := C_sum * (C_g / 2)
  let K_gr : ℝ := 2 * (3 * C_abs)
  let D_scale : ℝ := 2 * (C_init + C_sum + C_sum * (C_g / 2) * t_bar)
  let τ₀ : ℝ := min (1 / (2 * (a₂ / a₁))) (1 / (2 * C_abs))
  let c : ℝ := (D_scale + K_gr * t_bar) * Real.exp (K_gr * t_bar) + 1
  have hC_sum_pos : 0 < C_sum := by dsimp [C_sum]; positivity
  have hC_abs_pos : 0 < C_abs := mul_pos hC_sum_pos (half_pos hC_g_pos)
  refine ⟨τ₀, by positivity, c, by positivity, ?_⟩
  intro n hn τ hτ_le u v f f_bar hu hv hBu hBv hfdu hfdv z hzB k hk₁ hk₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans hn)
  have hτ : 0 < τ := div_pos ht_bar hn_pos
  have hτ_le_tbar : τ ≤ t_bar := div_le_self ht_bar.le (by exact_mod_cast (by omega : 1 ≤ n))
  have hstab : 0 < 1 - τ * (a₂ / a₁) := by
    have ha_pos : 0 < a₂ / a₁ := div_pos ha₂ ha₁
    have hmul := mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_left _ _)) ha_pos.le
    rw [show 1 / (2 * (a₂ / a₁)) * (a₂ / a₁) = 1 / 2 by field_simp [ha_pos.ne']] at hmul; linarith
  have habs_le : C_abs * τ ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hτ_le.trans (min_le_right _ _)) hC_abs_pos.le
    rw [show C_abs * (1 / (2 * C_abs)) = 1 / 2 by field_simp [hC_abs_pos.ne']] at hmul; exact hmul
  let g_for : ℕ → H := perturbationForcing A C N M ψ₁ ψ₂ ψ₃ τ n u v f f_bar
    (fun _ hj ↦ hu.mem_domain_A hj) (fun _ hj ↦ hu.mem_posRpow_half_A hj)
    (fun _ hj ↦ hu.mem_domain_C hj) (fun _ hj ↦ hv.mem_domain_A hj)
    (fun _ hj ↦ hv.mem_posRpow_half_A hj) (fun _ hj ↦ hv.mem_domain_C hj)
  have hz_lin : IsLinearThreeLayerSolution B a₁ a₂ τ n z (fun j ↦ -(1 / 2 : ℝ) • g_for j) :=
    isLinearThreeLayerSolution_sub hu hv
  let βz : ℕ → ℝ := fun j ↦ if hj : j ≤ n then ‖B.posRpow (1 / 2) ⟨z j, hzB j hj⟩‖ else 0
  let ε : ℕ → ℝ := fun j ↦ βz j + ‖forwardDiff τ z (j - 1)‖
  let δ : ℕ → ℝ := fun j ↦ βz 0 + ‖forwardDiff τ z 0‖ +
    τ * ‖B.posRpow (1 / 2) ⟨forwardDiff τ z 0,
      forwardDiff_mem (hzB 1 hn.le) (hzB 0 (Nat.zero_le n))⟩‖ +
    τ * ∑ i ∈ Finset.Icc 1 j, ‖f i - f_bar i‖
  have hε_nn : ∀ j, 0 ≤ ε j := fun j ↦ by dsimp only [ε, βz]; split_ifs <;> positivity
  have hδ_nn : ∀ j, 0 ≤ δ j := fun j ↦ by
    dsimp only [δ, βz]; simp only [Nat.zero_le n, ↓reduceDIte]
    have : 0 ≤ ∑ i ∈ Finset.Icc 1 j, ‖f i - f_bar i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  have hε1_le_δ : ε 1 ≤ δ k := by
    have h1n : 1 ≤ n := by omega
    have h0n : 0 ≤ n := Nat.zero_le n
    have hsub1 : (⟨z 1, hzB 1 h1n⟩ : (B.posRpow (1 / 2)).domain) =
        ⟨z 0, hzB 0 h0n⟩ + τ • ⟨forwardDiff τ z 0, forwardDiff_mem (hzB 1 h1n) (hzB 0 h0n)⟩ := by
      refine Subtype.ext ?_; change z 1 = z 0 + τ • forwardDiff τ z 0
      rw [← sub_eq_smul_forwardDiff hτ.ne' z 0]; abel
    have hB1 : βz 1 ≤ βz 0 + τ * ‖B.posRpow (1 / 2) ⟨forwardDiff τ z 0,
        forwardDiff_mem (hzB 1 h1n) (hzB 0 h0n)⟩‖ := by
      simp only [βz, h1n, h0n, ↓reduceDIte]
      rw [hsub1, (B.posRpow (1 / 2)).map_add, (B.posRpow (1 / 2)).map_smul]
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ])
    dsimp only [ε, δ]; simp only [Nat.sub_self]
    have hsf : 0 ≤ τ * ∑ i ∈ Finset.Icc 1 k, ‖f i - f_bar i‖ :=
      mul_nonneg hτ.le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    linarith
  have hz0_norm : ‖z 0‖ ≤ (1 / Real.sqrt mB) * βz 0 := by
    simp only [βz, Nat.zero_le n, ↓reduceDIte]
    have hu_le := B.norm_le_inv_rpow_mul_norm_posRpow hB hmB_pos hmB
      (by positivity : (0 : ℝ) ≤ 1 / 2) ⟨z 0, hzB 0 (Nat.zero_le n)⟩
    rwa [Real.rpow_neg hmB_pos.le, ← Real.sqrt_eq_rpow, ← one_div] at hu_le
  have hβz_sum_le : ∀ j, 1 ≤ j →
      ∑ i ∈ Finset.Icc 1 j, βz (i - 1) ≤ βz 0 + ∑ m ∈ Finset.Icc 1 (j - 1), ε m := by
    refine Nat.le_induction (by simp) fun j hj ih ↦ ?_
    have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    conv_lhs => rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      Nat.add_sub_cancel]
    conv_rhs => rw [Nat.add_sub_cancel, hIcc2,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    linarith [show βz j ≤ ε j from le_add_of_nonneg_right (norm_nonneg _)]
  have hforcing_sum : ∀ j, 1 ≤ j → j ≤ k →
      ∑ i ∈ Finset.Icc 1 j, ‖-(1 / 2 : ℝ) • g_for i‖ ≤ (∑ i ∈ Finset.Icc 1 k, ‖f i - f_bar i‖) +
        (C_g / 2) * (ε (j + 1) + 3 * (∑ m ∈ Finset.Icc 1 j, ε m) + βz 0) := by
    intro j hj₁ hj₂
    have hterm : ∀ i ∈ Finset.Icc 1 j, ‖-(1 / 2 : ℝ) • g_for i‖ ≤
        ‖f i - f_bar i‖ + (C_g / 2) * (ε (i + 1) + ε i + βz (i - 1)) := by
      intro i hi
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hgf := hpert_bd (f := f) (f_bar := f_bar) hτ
        (fun _ hm ↦ hu.mem_domain_B hm) (fun _ hm ↦ hu.mem_domain_A hm)
        (fun _ hm ↦ hu.mem_posRpow_half_A hm) (fun _ hm ↦ hu.mem_domain_C hm)
        (fun _ hm ↦ hv.mem_domain_B hm) (fun _ hm ↦ hv.mem_domain_A hm)
        (fun _ hm ↦ hv.mem_posRpow_half_A hm) (fun _ hm ↦ hv.mem_domain_C hm)
        hBu hBv hfdu hfdv hi₁ (hi₂.trans (hj₂.trans hk₂))
      dsimp only [ε, βz] at hgf ⊢
      simp only [(by omega : i + 1 ≤ n), (by omega : i ≤ n), (by omega : i - 1 ≤ n), ↓reduceDIte,
        Nat.add_sub_cancel]
      nlinarith [hC_g_pos.le]
    have hsum1 := Finset.sum_le_sum hterm
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    have hf_sub : ∑ i ∈ Finset.Icc 1 j, ‖f i - f_bar i‖ ≤ ∑ i ∈ Finset.Icc 1 k, ‖f i - f_bar i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hj₂)
        fun _ _ _ ↦ norm_nonneg _
    have hshift_ε : ∑ i ∈ Finset.Icc 1 j, ε (i + 1) ≤ (∑ m ∈ Finset.Icc 1 j, ε m) + ε (j + 1) := by
      refine Nat.le_induction (by simp [hε_nn 1]) (fun m _ ihm ↦ ?_) j hj₁
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; linarith
    have hβ_s : ∑ i ∈ Finset.Icc 1 j, βz (i - 1) ≤ βz 0 + ∑ m ∈ Finset.Icc 1 j, ε m :=
      (hβz_sum_le j hj₁).trans (add_le_add_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le j 1))
          fun _ _ _ ↦ hε_nn _) (βz 0))
    nlinarith [(half_pos hC_g_pos).le]
  have hstep_ε : ∀ j, 1 ≤ j → j ≤ k →
      ε (j + 1) ≤ (K_gr * τ) * (∑ m ∈ Finset.Icc 1 j, ε m) + D_scale * δ k := by
    intro j hj₁ hj₂
    have hj_n : j + 1 ≤ n := by omega
    have hlin_B := linear_scheme_apriori_posRpow_half hB hmB_pos hmB ha₁ ha₂ hτ hstab hz_lin hj_n
    dsimp only at hlin_B
    have hlin_fd := linear_scheme_apriori_forwardDiff_le hB hmB_pos hmB ha₁ ha₂ hτ hstab hz_lin hj_n
    have h1a : 1 ≤ 1 + τ * (a₂ / a₁) := by linarith [mul_pos hτ (div_pos ha₂ ha₁)]
    have hc_den : 2 / (a₁ * (1 + τ * (a₂ / a₁)) * Real.sqrt mB) ≤ 2 / (a₁ * Real.sqrt mB) := by
      have hden_pos : 0 < a₁ * Real.sqrt mB := mul_pos ha₁ (Real.sqrt_pos.mpr hmB_pos)
      exact div_le_div_of_nonneg_left zero_le_two hden_pos (by nlinarith)
    have hc_sum : 2 * τ / (a₁ * (1 + τ * (a₂ / a₁)) * Real.sqrt mB) ≤
        (2 / (a₁ * Real.sqrt mB)) * τ := by
      rw [show 2 * τ / (a₁ * (1 + τ * (a₂ / a₁)) * Real.sqrt mB) =
        (2 / (a₁ * (1 + τ * (a₂ / a₁)) * Real.sqrt mB)) * τ by ring]
      exact mul_le_mul_of_nonneg_right hc_den hτ.le
    have hε_raw : ε (j + 1) ≤
        C_init * δ k + C_sum * τ * ∑ i ∈ Finset.Icc 1 j, ‖-(1 / 2 : ℝ) • g_for i‖ := by
      set S := ∑ i ∈ Finset.Icc 1 j, ‖-(1 / 2 : ℝ) • g_for i‖
      have h1 := mul_le_mul_of_nonneg_right hc_den (norm_nonneg (forwardDiff τ z 0))
      have h2 := mul_le_mul_of_nonneg_right hc_sum
        (Finset.sum_nonneg fun i (_ : i ∈ Finset.Icc 1 j) ↦ norm_nonneg (-(1 / 2 : ℝ) • g_for i))
      have h3 := mul_le_mul_of_nonneg_left hz0_norm (by positivity : 0 ≤ 2 * (a₂ / a₁))
      have hlin_B' : ε (j + 1) - ‖forwardDiff τ z j‖ ≤ Real.sqrt 2 * βz 0 +
          2 / (a₁ * (1 + τ * (a₂ / a₁)) * Real.sqrt mB) * ‖forwardDiff τ z 0‖ +
          τ * ‖B.posRpow (1 / 2) ⟨forwardDiff τ z 0,
            forwardDiff_mem (hzB 1 hn.le) (hzB 0 (Nat.zero_le n))⟩‖ +
          2 * τ / (a₁ * (1 + τ * (a₂ / a₁)) * Real.sqrt mB) * S := by
        dsimp only [ε, βz]; simp only [hj_n, Nat.zero_le n, ↓reduceDIte, Nat.add_sub_cancel]
        rwa [add_sub_cancel_right]
      have hstep1 : ε (j + 1) ≤ (Real.sqrt 2 + 2 * (a₂ / a₁) * (1 / Real.sqrt mB)) * βz 0 +
          C_sum * ‖forwardDiff τ z 0‖ +
          τ * ‖B.posRpow (1 / 2) ⟨forwardDiff τ z 0,
            forwardDiff_mem (hzB 1 hn.le) (hzB 0 (Nat.zero_le n))⟩‖ + C_sum * τ * S := by
        linarith [hlin_fd,
          show C_sum * ‖forwardDiff τ z 0‖ = (2 / (a₁ * Real.sqrt mB)) *
            ‖forwardDiff τ z 0‖ + Real.sqrt 2 * ‖forwardDiff τ z 0‖ by dsimp only [C_sum]; ring,
          show C_sum * τ * S = ((2 / (a₁ * Real.sqrt mB)) * τ) * S +
            Real.sqrt 2 * τ * S by dsimp only [C_sum]; ring,
          show (Real.sqrt 2 + 2 * (a₂ / a₁) * (1 / Real.sqrt mB)) * βz 0 =
            Real.sqrt 2 * βz 0 + 2 * (a₂ / a₁) * (1 / Real.sqrt mB * βz 0) by ring]
      have hc1 : 0 ≤ 2 * (a₂ / a₁) * (1 / Real.sqrt mB) := by positivity
      have hc2 : 0 ≤ 2 / (a₁ * Real.sqrt mB) := by positivity
      have hC_init_ge1 : 1 ≤ C_init := by dsimp [C_init]; linarith [Real.sqrt_nonneg 2]
      have hb0_c : Real.sqrt 2 + 2 * (a₂ / a₁) * (1 / Real.sqrt mB) ≤ C_init := by
        dsimp [C_init]; linarith
      have hcsum_c : C_sum ≤ C_init := by dsimp [C_init, C_sum]; linarith
      have hβ0_nn' : 0 ≤ βz 0 := by
        dsimp only [βz]; simp only [Nat.zero_le n, ↓reduceDIte]; positivity
      have h4 := add_le_add (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right hb0_c hβ0_nn')
          (mul_le_mul_of_nonneg_right hcsum_c (norm_nonneg (forwardDiff τ z 0))))
        (le_mul_of_one_le_left (mul_nonneg hτ.le (norm_nonneg (B.posRpow (1 / 2) ⟨forwardDiff τ z 0,
          forwardDiff_mem (hzB 1 hn.le) (hzB 0 (Nat.zero_le n))⟩))) hC_init_ge1))
        (mul_nonneg (zero_le_one.trans hC_init_ge1)
          (mul_nonneg hτ.le
            (Finset.sum_nonneg fun i (_ : i ∈ Finset.Icc 1 k) ↦ norm_nonneg (f i - f_bar i))))
      linarith [show C_init * δ k = C_init * βz 0 + C_init * ‖forwardDiff τ z 0‖ +
        C_init * (τ * ‖B.posRpow (1 / 2) ⟨forwardDiff τ z 0,
          forwardDiff_mem (hzB 1 hn.le) (hzB 0 (Nat.zero_le n))⟩‖) +
        C_init * (τ * ∑ i ∈ Finset.Icc 1 k, ‖f i - f_bar i‖) by dsimp only [δ]; ring]
    have hfd0_B_nn : 0 ≤ ‖B.posRpow (1 / 2) ⟨forwardDiff τ z 0,
        forwardDiff_mem (hzB 1 hn.le) (hzB 0 (Nat.zero_le n))⟩‖ := norm_nonneg _
    have hβ0_le : βz 0 ≤ δ k := by
      dsimp only [δ]; linarith [norm_nonneg (forwardDiff τ z 0), mul_nonneg hτ.le hfd0_B_nn,
        mul_nonneg hτ.le
          (Finset.sum_nonneg fun i (_ : i ∈ Finset.Icc 1 k) ↦ norm_nonneg (f i - f_bar i))]
    have hfsum_le : τ * ∑ i ∈ Finset.Icc 1 k, ‖f i - f_bar i‖ ≤ δ k := by
      dsimp only [δ]; linarith [norm_nonneg (forwardDiff τ z 0), mul_nonneg hτ.le hfd0_B_nn,
        show 0 ≤ βz 0 by dsimp only [βz]; simp only [Nat.zero_le n, ↓reduceDIte]; positivity]
    have hmul_fs := mul_le_mul_of_nonneg_left (hforcing_sum j hj₁ hj₂)
      (mul_nonneg hC_sum_pos.le hτ.le)
    have hraw2 : ε (j + 1) ≤ C_init * δ k + C_sum * δ k +
        C_sum * τ * ((C_g / 2) * (ε (j + 1) + 3 * (∑ m ∈ Finset.Icc 1 j, ε m) + δ k)) := by
      have hlin_in : (∑ i ∈ Finset.Icc 1 k, ‖f i - f_bar i‖) +
          (C_g / 2) * (ε (j + 1) + 3 * (∑ m ∈ Finset.Icc 1 j, ε m) + βz 0) ≤
          (∑ i ∈ Finset.Icc 1 k, ‖f i - f_bar i‖) +
            (C_g / 2) * (ε (j + 1) + 3 * (∑ m ∈ Finset.Icc 1 j, ε m) + δ k) := by
        nlinarith [(half_pos hC_g_pos).le]
      have h1 := hε_raw.trans (add_le_add_right (hmul_fs.trans
        (mul_le_mul_of_nonneg_left hlin_in (mul_nonneg hC_sum_pos.le hτ.le))) (C_init * δ k))
      have hsplit : C_sum * τ * ((∑ i ∈ Finset.Icc 1 k, ‖f i - f_bar i‖) +
          (C_g / 2) * (ε (j + 1) + 3 * (∑ m ∈ Finset.Icc 1 j, ε m) + δ k)) =
          C_sum * (τ * ∑ i ∈ Finset.Icc 1 k, ‖f i - f_bar i‖) +
          C_sum * τ * ((C_g / 2) * (ε (j + 1) + 3 * (∑ m ∈ Finset.Icc 1 j, ε m) + δ k)) := by ring
      have h2 := mul_le_mul_of_nonneg_left hfsum_le hC_sum_pos.le
      linarith
    exact absorb_half_step hC_sum_pos.le hC_g_pos.le hτ.le hτ_le_tbar (hε_nn (j + 1))
      (Finset.sum_nonneg fun _ _ ↦ hε_nn _) (hδ_nn k) habs_le hraw2
  have hK_nn : 0 ≤ K_gr := by dsimp [K_gr]; positivity
  have hD_nn : 0 ≤ D_scale := by dsimp [D_scale]; positivity
  have hkτ : ((k - 1 : ℕ) : ℝ) * (K_gr * τ) ≤ K_gr * t_bar := by
    have hkn : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    have hgrid : ((k - 1 : ℕ) : ℝ) * τ ≤ t_bar := by
      dsimp only [τ]; rw [← mul_div_assoc, div_le_iff₀ hn_pos]
      exact (mul_le_mul_of_nonneg_right hkn ht_bar.le).trans_eq (mul_comm _ _)
    rw [← mul_assoc, mul_comm ((k - 1 : ℕ) : ℝ) K_gr, mul_assoc]
    exact mul_le_mul_of_nonneg_left hgrid hK_nn
  have hgr := discrete_gronwall_sum_Icc_pert hk₁ (mul_nonneg hK_nn hτ.le)
    (mul_nonneg hD_nn (hδ_nn k)) (hε_nn 1) hstep_ε
  have hεk1 : ε (k + 1) =
      ‖B.posRpow (1 / 2) ⟨z (k + 1), hzB (k + 1) (by omega)⟩‖ + ‖forwardDiff τ z k‖ := by
    dsimp only [ε, βz]; simp only [(by omega : k + 1 ≤ n), ↓reduceDIte, Nat.add_sub_cancel]
  rw [hεk1] at hgr
  have h1 : D_scale * δ k + K_gr * τ * ε 1 ≤ (D_scale + K_gr * t_bar) * δ k := by
    have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le_tbar hK_nn) (hε_nn 1)
    have hb := mul_le_mul_of_nonneg_left hε1_le_δ (mul_nonneg hK_nn ht_bar.le)
    linarith [show (D_scale + K_gr * t_bar) * δ k = D_scale * δ k + (K_gr * t_bar) * δ k by ring]
  have h2 := mul_le_mul h1 (Real.exp_le_exp.mpr hkτ) (Real.exp_nonneg _)
    (mul_nonneg (add_nonneg hD_nn (mul_nonneg hK_nn ht_bar.le)) (hδ_nn k))
  have h3 := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one : (D_scale + K_gr * t_bar) * Real.exp (K_gr * t_bar) ≤ c)
    (hδ_nn k)
  have hδ_eq : δ k = ‖B.posRpow (1 / 2) ⟨z 0, hzB 0 (Nat.zero_le n)⟩‖ + ‖forwardDiff τ z 0‖ +
      τ * ‖B.posRpow (1 / 2) ⟨forwardDiff τ z 0,
        forwardDiff_mem (hzB 1 hn.le) (hzB 0 (Nat.zero_le n))⟩‖ +
      τ * ∑ i ∈ Finset.Icc 1 k, ‖f i - f_bar i‖ := by
    dsimp only [δ, βz]; simp only [Nat.zero_le n, ↓reduceDIte]
  rw [← hδ_eq]
  exact hgr.trans (h2.trans ((by ring :
    ((D_scale + K_gr * t_bar) * δ k) * Real.exp (K_gr * t_bar) =
      ((D_scale + K_gr * t_bar) * Real.exp (K_gr * t_bar)) * δ k).le.trans h3))

/-- **Perturbation stability of the nonlinear three-layer semi-discrete scheme:** under the
coercive self-adjoint operator hierarchy $D(B) \subseteq D(A) \subseteq D(C)$, Lipschitz
nonlinearity $M$, $C^2$ nonnegative $\psi_1, \psi_3$, $C^2$ nonnegative monotone $\psi_2$, and
uniform bounds on the initial data and forcing of $(u, f)$ and $(\overline{u}, \overline{f})$,
there exist $\tau_0 > 0$ and $c > 0$ independent of $n$, $u$, $\overline{u}$, $f$, and
$\overline{f}$ such that for every $n > 1$ with $\tau = \bar{t} / n \le \tau_0$ and every
$1 \le k \le n - 1$,
$\|B^{1/2}(u_{k+1} - \overline{u}_{k+1})\| + \|\Delta(u_k - \overline{u}_k)/\tau\| \le
c (\|B^{1/2}(u_0 - \overline{u}_0)\| + \|\Delta(u_0 - \overline{u}_0)/\tau\| +
\tau \|B^{1/2}(\Delta(u_0 - \overline{u}_0)/\tau)\| + \tau \sum_{i=1}^k \|f_i - \overline{f}_i\|)$.
-/
theorem ball_discrete_perturbation_bound {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {K_M : ℝ≥0} (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hM : LipschitzWith K_M M) {a₁ a₂ t_bar : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ht_bar : 0 < t_bar) {ψ₁ ψ₂ ψ₃ : ℝ → ℝ}
    (hψ₁ : ContDiffOn ℝ 2 ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂ : ContDiffOn ℝ 2 ψ₂ (Ici 0)) (hψ₂_mono : MonotoneOn ψ₂ (Ici 0))
    (hψ₃ : ContDiffOn ℝ 2 ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s)
    (R_d0 R_B0 R_B1 R_f : ℝ) :
    ∃ τ₀ > 0, ∃ c > 0,
      ∀ (n : ℕ) (hn : 1 < n),
        let τ : ℝ := t_bar / (n : ℝ)
        τ ≤ τ₀ →
        ∀ (u v f f_bar : ℕ → H)
          (hu : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u f)
          (hv : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n v f_bar),
          ‖forwardDiff τ u 0‖ ≤ R_d0 →
          ‖B.posRpow (1 / 2) ⟨u 0, hu.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le n)⟩‖ ≤ R_B0 →
          ‖B.posRpow (1 / 2) ⟨u 1, hu.mem_posRpow_half_B hB hmB_pos hmB hn.le⟩‖ ≤ R_B1 →
          (∀ k, 1 ≤ k → k ≤ n - 1 → ‖f k‖ ≤ R_f) →
          ‖forwardDiff τ v 0‖ ≤ R_d0 →
          ‖B.posRpow (1 / 2) ⟨v 0, hv.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le n)⟩‖ ≤ R_B0 →
          ‖B.posRpow (1 / 2) ⟨v 1, hv.mem_posRpow_half_B hB hmB_pos hmB hn.le⟩‖ ≤ R_B1 →
          (∀ k, 1 ≤ k → k ≤ n - 1 → ‖f_bar k‖ ≤ R_f) →
          let z : ℕ → H := u - v
          let hzB : ∀ j ≤ n, z j ∈ (B.posRpow (1 / 2)).domain := fun j hj ↦
            (B.posRpow (1 / 2)).domain.sub_mem
              (hu.mem_posRpow_half_B hB hmB_pos hmB hj)
              (hv.mem_posRpow_half_B hB hmB_pos hmB hj)
          ∀ (k : ℕ), 1 ≤ k → ∀ (hk₂ : k ≤ n - 1),
            ‖B.posRpow (1 / 2) ⟨z (k + 1), hzB (k + 1) (by omega)⟩‖ + ‖forwardDiff τ z k‖ ≤
              c * (‖B.posRpow (1 / 2) ⟨z 0, hzB 0 (Nat.zero_le n)⟩‖ + ‖forwardDiff τ z 0‖ +
                τ * ‖B.posRpow (1 / 2) ⟨forwardDiff τ z 0,
                  forwardDiff_mem (hzB 1 hn.le) (hzB 0 (Nat.zero_le n))⟩‖ +
                τ * ∑ i ∈ Finset.Icc 1 k, ‖f i - f_bar i‖) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hunif⟩ := ball_discrete_uniform_bound hA hmA_pos hmA hB hmB_pos hmB
    hdom_BA hb₀ hAB hdom_AC ha₀ hCA hM ha₁ ha₂ ht_bar hψ₁.continuousOn hψ₁_nn hψ₂_mono
    hψ₃.continuousOn hψ₃_nn R_d0 R_B0 R_B1 R_f
  obtain ⟨τ₁, hτ₁_pos, c, hc_pos, hpert⟩ := ball_discrete_perturbation_bound_of_trajectory_bounds
    hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀ hAB hdom_AC ha₀.le hCA hM ha₁ ha₂ ht_bar
    (hψ₁.of_le one_le_two) hψ₂ (hψ₃.of_le one_le_two) c₁ c₂
  let τ₀ : ℝ := min τ₁ (1 / (2 * (‖N‖ + 1)))
  refine ⟨τ₀, by positivity, c, hc_pos, ?_⟩
  intro n hn τ hτ_le u v f f_bar hu hv hdu0 hBu0 hBu1 hfu hdv0 hBv0 hBv1 hfv z hzB k hk₁ hk₂
  have hτ_pos : 0 < τ := div_pos ht_bar (by exact_mod_cast (zero_lt_one.trans hn))
  have hτN : 0 < 1 - τ * ‖N‖ := by
    have hN1_pos : 0 < ‖N‖ + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hτ_le.trans (min_le_right _ _)) hN1_pos.le
    rw [show (‖N‖ + 1) * (1 / (2 * (‖N‖ + 1))) = 1 / 2 by field_simp [hN1_pos.ne']] at hmul
    nlinarith [norm_nonneg N]
  obtain ⟨hfdu, hBu⟩ := hunif n hn hτN u f hu hdu0 hBu0 hBu1 hfu
  obtain ⟨hfdv, hBv⟩ := hunif n hn hτN v f_bar hv hdv0 hBv0 hBv1 hfv
  exact hpert n hn (hτ_le.trans (min_le_left _ _)) u v f f_bar hu hv hBu hBv hfdu hfdv k hk₁ hk₂

end PerturbationStability

/-! ### 4. Infinite-Dimensional Counterexample Without Step-Size Smallness -/

section SmallStepCounterexample

/-- On the infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ equipped with the
unbounded coercive self-adjoint operators $A = \mathrm{natLinShiftDiag}$ and
$B = \mathrm{natSqShiftDiag}$, $C = \frac{1}{2} A$, $N = -4 I$, $t_{\mathrm{bar}} = 2$, and
$n = 2$ ($\tau = 1$), omitting a step-size smallness guard allows two discrete solutions $u = 0$
and $\overline{u} = (0, 0, e_0)$ sharing identical initial values $u_0 = \overline{u}_0 = 0$,
$u_1 = \overline{u}_1 = 0$ and zero forcing $f = \overline{f} = 0$, refuting the perturbation
estimate for every constant $c \in \mathbb{R}$. -/
theorem not_perturbation_bound_without_small_step :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let A : H →ₗ.[ℝ] H := natLinShiftDiag
    let B : H →ₗ.[ℝ] H := natSqShiftDiag
    let C : H →ₗ.[ℝ] H := (1 / 2 : ℝ) • natLinShiftDiag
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
      A.domain ≤ C.domain ∧
      (∀ v : A.domain, ‖C ⟨(v : H), by rw [LinearPMap.smul_domain]; exact v.2⟩‖ ≤
        (1 / 2 : ℝ) * ‖A v‖) ∧
      LipschitzWith 0 M ∧ ContDiffOn ℝ 2 ψ (Ici 0) ∧
      (∀ s ≥ 0, 0 ≤ ψ s) ∧ MonotoneOn ψ (Ici 0) ∧
      ∃ (u v f f_bar : ℕ → H)
        (hu : IsBallDiscreteSolution A B C N M ψ ψ ψ 1 1 τ n u f)
        (hv : IsBallDiscreteSolution A B C N M ψ ψ ψ 1 1 τ n v f_bar),
        u 0 = v 0 ∧ u 1 = v 1 ∧ f = f_bar ∧
        ∀ c : ℝ,
          let z : ℕ → H := u - v
          let hzB : ∀ j ≤ n, z j ∈ (B.posRpow (1 / 2)).domain := fun j hj ↦
            (B.posRpow (1 / 2)).domain.sub_mem
              (hu.mem_posRpow_half_B isSelfAdjoint_natSqShiftDiag zero_lt_one
                hasLowerBound_natSqShiftDiag hj)
              (hv.mem_posRpow_half_B isSelfAdjoint_natSqShiftDiag zero_lt_one
                hasLowerBound_natSqShiftDiag hj)
          c * (‖B.posRpow (1 / 2) ⟨z 0, hzB 0 (Nat.zero_le n)⟩‖ + ‖forwardDiff τ z 0‖ +
              τ * ‖B.posRpow (1 / 2) ⟨forwardDiff τ z 0,
                forwardDiff_mem (hzB 1 (by omega)) (hzB 0 (Nat.zero_le n))⟩‖ +
              τ * ∑ i ∈ Finset.Icc 1 1, ‖f i - f_bar i‖) <
            ‖B.posRpow (1 / 2) ⟨z 2, hzB 2 le_rfl⟩‖ + ‖forwardDiff τ z 1‖ := by
  intro H A B C N M ψ t_bar n τ
  have hτ_eq : τ = 1 := by dsimp [τ, t_bar, n]; norm_num
  have hdom_AC : A.domain ≤ C.domain := by rw [LinearPMap.smul_domain]
  let e₀ : H := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]; rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  refine ⟨not_finiteDimensional_lp_two_real, isSelfAdjoint_natLinShiftDiag,
    hasLowerBound_natLinShiftDiag, isSelfAdjoint_natSqShiftDiag, hasLowerBound_natSqShiftDiag,
    natSqShiftDiag_domain_lt_natLinShiftDiag_domain, natLinShiftDiag_domain_ne_top,
    fun v ↦ by rw [one_pow, one_mul, norm_sq_natLinShiftDiag_eq_inner_natSqShiftDiag v],
    hdom_AC, fun v ↦ ?_, LipschitzWith.const 0, contDiffOn_const, fun _ _ ↦ le_rfl,
    monotoneOn_const, ?_⟩
  · dsimp [C, A]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · let u : ℕ → H := fun _ ↦ 0
    let v : ℕ → H := fun k ↦ if k = 2 then e₀ else 0
    let f : ℕ → H := fun _ ↦ 0
    have hv0 : v 0 = 0 := by simp [v]
    have hv1 : v 1 = 0 := by simp [v]
    have hv2 : v 2 = e₀ := by simp [v]
    have huB : ∀ k ≤ n, u k ∈ B.domain := fun _ _ ↦ natSqShiftDiag.domain.zero_mem
    have hvB : ∀ k ≤ n, v k ∈ B.domain := fun k _ ↦ by
      dsimp [v, B]; split_ifs
      · exact single_mem_natSqShiftDiag_domain 0
      · exact natSqShiftDiag.domain.zero_mem
    have hu_sol : IsBallDiscreteSolution A B C N M ψ ψ ψ 1 1 τ n u f :=
      IsBallDiscreteSolution.of_mem_domain_B natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le
        hdom_AC isSelfAdjoint_natLinShiftDiag zero_lt_one hasLowerBound_natLinShiftDiag huB
        fun k _ _ ↦ by
          have h0 : ∀ (T : H →ₗ.[ℝ] H) (h : (0 : H) ∈ T.domain), T ⟨0, h⟩ = 0 :=
            fun T _ ↦ T.map_zero
          dsimp only [u, f, ψ, M]
          simp only [secondDiff_def, centralDiff_def, symAvg_def, sub_self, add_zero, smul_zero,
            h0, integralMean_const, zero_div, _root_.map_zero]
    have hv_sol : IsBallDiscreteSolution A B C N M ψ ψ ψ 1 1 τ n v f :=
      IsBallDiscreteSolution.of_mem_domain_B natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le
        hdom_AC isSelfAdjoint_natLinShiftDiag zero_lt_one hasLowerBound_natLinShiftDiag hvB
        fun k hk₁ hk₂ ↦ by
          obtain rfl : k = 1 := by dsimp [n] at hk₂; omega
          dsimp only [ψ, M, f]; simp only [integralMean_const, sub_self, zero_div, zero_smul,
            one_smul, add_zero]
          have hsec : secondDiff τ v 1 = e₀ := by rw [secondDiff_def, hτ_eq, hv2, hv1, hv0]; simp
          have hcd : centralDiff τ v 1 = (1 / 2 : ℝ) • e₀ := by
            rw [centralDiff_def, hτ_eq, hv2, hv0, sub_zero]; congr 1; norm_num
          have hsym : symAvg v 1 = (1 / 2 : ℝ) • e₀ := by
            rw [symAvg_def, hv2, hv0, add_zero]; congr 1; norm_num
          have hB_half : ∀ (w : H) (hw : w ∈ B.domain), w = (1 / 2 : ℝ) • e₀ →
              B ⟨w, hw⟩ = (1 / 2 : ℝ) • e₀ := fun w hw hw_eq ↦ by
            have he₀B := single_mem_natSqShiftDiag_domain 0
            rw [show (⟨w, hw⟩ : B.domain) = (1 / 2 : ℝ) • ⟨e₀, he₀B⟩ from Subtype.ext hw_eq,
              B.map_smul, show B ⟨e₀, he₀B⟩ = e₀ by simpa [B, e₀] using natSqShiftDiag_single 0]
          have hC1 : ∀ (hm : v 1 ∈ C.domain), C ⟨v 1, hm⟩ = 0 := fun hm ↦ by
            rw [show (⟨v 1, hm⟩ : C.domain) = 0 from Subtype.ext hv1, C.map_zero]
          have hN1 : N (centralDiff τ v 1) = (-2 : ℝ) • e₀ := by
            rw [hcd]; change (-4 : ℝ) • ((1 / 2 : ℝ) • e₀) = (-2 : ℝ) • e₀; rw [smul_smul]; congr 1
            norm_num
          rw [hsec, hB_half _ _ hcd, hB_half _ _ hsym, hC1, hN1, add_zero]; module
    refine ⟨u, v, f, f, hu_sol, hv_sol, by simp [u, hv0], by simp [u, hv1], rfl, fun c ↦ ?_⟩
    dsimp only; set z : ℕ → H := u - v
    let hzB : ∀ j ≤ n, z j ∈ (B.posRpow (1 / 2)).domain := fun j hj ↦
      (B.posRpow (1 / 2)).domain.sub_mem
        (hu_sol.mem_posRpow_half_B isSelfAdjoint_natSqShiftDiag zero_lt_one
          hasLowerBound_natSqShiftDiag hj)
        (hv_sol.mem_posRpow_half_B isSelfAdjoint_natSqShiftDiag zero_lt_one
          hasLowerBound_natSqShiftDiag hj)
    have hz0 : z 0 = 0 := by dsimp [z, u]; rw [hv0, sub_zero]
    have hz1 : z 1 = 0 := by dsimp [z, u]; rw [hv1, sub_zero]
    have hz2 : z 2 = -e₀ := by dsimp [z, u]; rw [hv2, zero_sub]
    have hfdz0 : forwardDiff τ z 0 = 0 := by rw [forwardDiff_def, hz1, hz0, sub_zero, smul_zero]
    have hfdz1 : forwardDiff τ z 1 = -e₀ := by
      rw [forwardDiff_def, hτ_eq, hz2, hz1, sub_zero, inv_one, one_smul]
    have hBz0 : ∀ (w : H) (hw : w ∈ (B.posRpow (1 / 2)).domain), w = 0 →
        B.posRpow (1 / 2) ⟨w, hw⟩ = 0 := fun w hw h ↦ by
      rw [show (⟨w, hw⟩ : (B.posRpow (1 / 2)).domain) = 0 from Subtype.ext h,
        (B.posRpow (1 / 2)).map_zero]
    have hB_z2 : ‖B.posRpow (1 / 2) ⟨z 2, hzB 2 le_rfl⟩‖ = 1 := by
      rw [show (⟨z 2, hzB 2 le_rfl⟩ : (B.posRpow (1 / 2)).domain) =
          -⟨e₀, single_mem_natSqShiftDiag_posRpow_half_domain 0⟩ from Subtype.ext hz2,
        (B.posRpow (1 / 2)).map_neg, norm_neg,
        show B.posRpow (1 / 2) ⟨e₀, single_mem_natSqShiftDiag_posRpow_half_domain 0⟩ = e₀ by
          simpa [B, e₀] using posRpow_half_natSqShiftDiag_single 0, he₀_norm]
    rw [hBz0 _ _ hz0, hBz0 _ _ hfdz0, hfdz0, hB_z2, hfdz1, norm_neg, he₀_norm]; simp

end SmallStepCounterexample

end Papers.arxiv_2201_12345

end
