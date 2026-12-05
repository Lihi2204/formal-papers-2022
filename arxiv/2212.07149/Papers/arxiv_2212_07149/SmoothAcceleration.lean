module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Beier Chen and Hui Zhang,
"On proximal gradient mapping and its minimization in norm via potential function-based
acceleration", arXiv:2212.07149 (v1), https://arxiv.org/abs/2212.07149v1.
Original paper copyright (c) 2022 Beier Chen and Hui Zhang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors or copyright holders is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2212_07149.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Potential Function-Based Acceleration for Smooth Convex Optimization

This module formalizes the potential-based convergence analysis of the smooth fast gradient
method `(FGM)` from Section 2.3 of Beier Chen and Hui Zhang,
*On proximal gradient mapping and its minimization in norm via potential function-based
acceleration* (`arXiv:2212.07149v1`), together with the transposed-factor, parameter-ordering, and
`(FGM)` index-typo counterexamples on `EuclideanSpace ℝ (Fin n)` and a joint non-vacuity witness
on a non-isotropic quadratic in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2212_07149.smoothFgmState`,
  `Papers.arxiv_2212_07149.smoothFgmX`,
  `Papers.arxiv_2212_07149.smoothFgmV`,
  `Papers.arxiv_2212_07149.smoothFgmPotential`:
  the coupled state `(x^k, v^k)` and potential function $\mathcal{C}_k$ of the smooth fast
  gradient method `(FGM)`.
* `Papers.arxiv_2212_07149.smoothFgm_smul_sub_eq_zero`,
  `Papers.arxiv_2212_07149.smoothFgmPotential_succ_sub_le`,
  `Papers.arxiv_2212_07149.smoothFgmPotential_le_zero_add_norm_v1_sq`,
  `Papers.arxiv_2212_07149.smoothFgmPotential_le_half_lip_norm_sq`:
  the coupling identity, one-step potential inequality
  $\mathcal{C}_{k+1} - \mathcal{C}_k \le \frac{L}{2}(\|x^* - v^{k+1}\|^2 - \|x^* - v^{k+2}\|^2)$,
  and telescoped potential upper bounds.
* `Papers.arxiv_2212_07149.smoothFgm_concrete_suboptimality_le`,
  `Papers.arxiv_2212_07149.smoothFgm_concrete_min_grad_sq_le`:
  simultaneous $O(1 / ((k + 1)(k + 2)))$ objective suboptimality and
  $O(1 / (k(k + 1)(k + 2)))$ minimum squared gradient norm guarantees under the concrete
  parameter schedule $b_k = (k + 1)/2$, $B_k = (k + 1)(k + 2)/4$,
  $a_k = (k + 1)(k + 2)/(8L)$.
* `Papers.arxiv_2212_07149.exists_transposed_bregman_cocoercive_counterexample`,
  `Papers.arxiv_2212_07149.exists_inner_grad_sub_ge_not_isSmoothStronglyConvex`,
  `Papers.arxiv_2212_07149.exists_smoothFgmPotential_index_typo_counterexample`,
  `Papers.arxiv_2212_07149.smoothFgm_joint_nonvacuity`:
  transposed-factor, parameter-ordering, and `(FGM)` index-typo counterexamples on
  `EuclideanSpace ℝ (Fin n)` and joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2212_07149.proximalMap_charIndicator_eq_metricProj`,
  `Papers.arxiv_2212_07149.gradMapping_charIndicator_eq_sub_metricProj`:
  reduction of the proximal and proximal-gradient mappings of `VariationalAnalysis.charIndicator Q`
  to the Euclidean metric projection `Optimization.metricProj Q`.

## Source correspondence

Read against `main.tex` (`arXiv:2212.07149v1`):

* `\label{unif1}`, `\label{unif1p}` (transposed-factor counterexamples):
  `Papers.arxiv_2212_07149.exists_transposed_bregman_cocoercive_counterexample`.
* `\label{fac:ML}`, `\label{unif2}` (parameter-ordering `μ ≤ L` necessity counterexample):
  `Papers.arxiv_2212_07149.exists_inner_grad_sub_ge_not_isSmoothStronglyConvex`.
* `\label{def:PGM}` ($g = \delta_Q$ metric projection specialization):
  `Papers.arxiv_2212_07149.proximalMap_charIndicator_eq_metricProj`,
  `Papers.arxiv_2212_07149.gradMapping_charIndicator_eq_sub_metricProj`.
* `\label{eq:AG}`, `\label{pfun}` (Section 2.3 smooth `(FGM)` potential analysis; note that
  `main.tex:236` writes $\|x^* - v^k\|^2 - \|x^* - v^{k+1}\|^2$ as an off-by-one index typo
  relative to the indexing of `(FGM)`, where
  $v^{k+1} = v^k - \frac{b_k}{L}\nabla f(x^k)$ and the
  exact telescoping difference is $\frac{L}{2}(\|x^* - v^{k+1}\|^2 - \|x^* - v^{k+2}\|^2)$):
  `Papers.arxiv_2212_07149.smoothFgmState`, `Papers.arxiv_2212_07149.smoothFgmX`,
  `Papers.arxiv_2212_07149.smoothFgmV`, `Papers.arxiv_2212_07149.smoothFgmPotential`,
  `Papers.arxiv_2212_07149.smoothFgm_smul_sub_eq_zero`,
  `Papers.arxiv_2212_07149.smoothFgmPotential_succ_sub_le`,
  `Papers.arxiv_2212_07149.smoothFgmPotential_le_zero_add_norm_v1_sq`,
  `Papers.arxiv_2212_07149.smoothFgmPotential_le_half_lip_norm_sq`,
  `Papers.arxiv_2212_07149.smoothFgm_concrete_suboptimality_le`,
  `Papers.arxiv_2212_07149.smoothFgm_concrete_min_grad_sq_le`,
  `Papers.arxiv_2212_07149.exists_smoothFgmPotential_index_typo_counterexample`,
  `Papers.arxiv_2212_07149.smoothFgm_joint_nonvacuity`.
-/

public section

namespace Papers.arxiv_2212_07149

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Smooth Fast Gradient Method `(FGM)` and Potential Analysis -/

section SmoothFgmPotential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coupled state sequence `(x^k, v^k)` of the smooth fast gradient method `(FGM)` initialized at
`(x₀, x₀)` with step parameters `b, B : ℕ → ℝ` and smoothness constant `L : ℝ`. -/
noncomputable def smoothFgmState (L : ℝ) (gradf : H → H) (b B : ℕ → ℝ) (x₀ : H) : ℕ → H × H
  | 0 => (x₀, x₀)
  | k + 1 =>
      let xk := (smoothFgmState L gradf b B x₀ k).1
      let vk := (smoothFgmState L gradf b B x₀ k).2
      let gk := gradf xk
      let vk1 := vk - (b k / L) • gk
      let xk1 := (B k / B (k + 1)) • (xk - (1 / L) • gk) + (b (k + 1) / B (k + 1)) • vk1
      (xk1, vk1)

/-- Defining recursion for `Papers.arxiv_2212_07149.smoothFgmState`. -/
theorem smoothFgmState_def (L : ℝ) (gradf : H → H) (b B : ℕ → ℝ) (x₀ : H) :
    smoothFgmState L gradf b B x₀ = fun
      | 0 => (x₀, x₀)
      | k + 1 =>
          let xk := (smoothFgmState L gradf b B x₀ k).1
          let vk := (smoothFgmState L gradf b B x₀ k).2
          let gk := gradf xk
          let vk1 := vk - (b k / L) • gk
          let xk1 := (B k / B (k + 1)) • (xk - (1 / L) • gk) + (b (k + 1) / B (k + 1)) • vk1
          (xk1, vk1) := by
  funext k
  cases k <;> rfl

/-- Initial state of `smoothFgmState` at `k = 0`. -/
@[simp, grind =]
theorem smoothFgmState_zero (L : ℝ) (gradf : H → H) (b B : ℕ → ℝ) (x₀ : H) :
    smoothFgmState L gradf b B x₀ 0 = (x₀, x₀) := by rfl

/-- Recursive step of `smoothFgmState` at `k + 1`. -/
theorem smoothFgmState_succ (L : ℝ) (gradf : H → H) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    smoothFgmState L gradf b B x₀ (k + 1) =
      let xk := (smoothFgmState L gradf b B x₀ k).1
      let vk := (smoothFgmState L gradf b B x₀ k).2
      let gk := gradf xk
      let vk1 := vk - (b k / L) • gk
      let xk1 := (B k / B (k + 1)) • (xk - (1 / L) • gk) + (b (k + 1) / B (k + 1)) • vk1
      (xk1, vk1) := by rfl

/-- Primary iterate `x^k` of the smooth fast gradient method `(FGM)`. -/
noncomputable def smoothFgmX (L : ℝ) (gradf : H → H) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  (smoothFgmState L gradf b B x₀ k).1

/-- Auxiliary sequence `v^k` of the smooth fast gradient method `(FGM)`. -/
noncomputable def smoothFgmV (L : ℝ) (gradf : H → H) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  (smoothFgmState L gradf b B x₀ k).2

/-- Defining formula for `Papers.arxiv_2212_07149.smoothFgmX`. -/
theorem smoothFgmX_def (L : ℝ) (gradf : H → H) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    smoothFgmX L gradf b B x₀ k = (smoothFgmState L gradf b B x₀ k).1 := by rfl

/-- Defining formula for `Papers.arxiv_2212_07149.smoothFgmV`. -/
theorem smoothFgmV_def (L : ℝ) (gradf : H → H) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    smoothFgmV L gradf b B x₀ k = (smoothFgmState L gradf b B x₀ k).2 := by rfl

/-- Initial primary iterate `smoothFgmX L gradf b B x₀ 0 = x₀`. -/
@[simp, grind =]
theorem smoothFgmX_zero (L : ℝ) (gradf : H → H) (b B : ℕ → ℝ) (x₀ : H) :
    smoothFgmX L gradf b B x₀ 0 = x₀ := by rfl

/-- Initial auxiliary iterate `smoothFgmV L gradf b B x₀ 0 = x₀`. -/
@[simp, grind =]
theorem smoothFgmV_zero (L : ℝ) (gradf : H → H) (b B : ℕ → ℝ) (x₀ : H) :
    smoothFgmV L gradf b B x₀ 0 = x₀ := by rfl

/-- Update equation for `v^{k + 1}` in the smooth fast gradient method `(FGM)`. -/
@[simp, grind =]
theorem smoothFgmV_succ (L : ℝ) (gradf : H → H) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    smoothFgmV L gradf b B x₀ (k + 1) =
      smoothFgmV L gradf b B x₀ k - (b k / L) • gradf (smoothFgmX L gradf b B x₀ k) := by rfl

/-- Update equation for `x^{k + 1}` in the smooth fast gradient method `(FGM)`. -/
@[simp, grind =]
theorem smoothFgmX_succ (L : ℝ) (gradf : H → H) (b B : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    smoothFgmX L gradf b B x₀ (k + 1) =
      (B k / B (k + 1)) •
          (smoothFgmX L gradf b B x₀ k - (1 / L) • gradf (smoothFgmX L gradf b B x₀ k)) +
        (b (k + 1) / B (k + 1)) • smoothFgmV L gradf b B x₀ (k + 1) := by rfl

/-- Potential function
$\mathcal{C}_k = \sum_{i=0}^{k-1} a_i \|\nabla f(x^i)\|^2 + B_k (f(x^k) - f(x^*))$
associated with `(FGM)`. -/
noncomputable def smoothFgmPotential (L : ℝ) (f : H → ℝ) (gradf : H → H) (a b B : ℕ → ℝ)
    (x₀ xStar : H) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range k, a i * ‖gradf (smoothFgmX L gradf b B x₀ i)‖ ^ 2) +
    B k * (f (smoothFgmX L gradf b B x₀ k) - f xStar)

/-- Defining formula for `Papers.arxiv_2212_07149.smoothFgmPotential`. -/
theorem smoothFgmPotential_def (L : ℝ) (f : H → ℝ) (gradf : H → H) (a b B : ℕ → ℝ)
    (x₀ xStar : H) (k : ℕ) :
    smoothFgmPotential L f gradf a b B x₀ xStar k =
      (∑ i ∈ Finset.range k, a i * ‖gradf (smoothFgmX L gradf b B x₀ i)‖ ^ 2) +
        B k * (f (smoothFgmX L gradf b B x₀ k) - f xStar) := by rfl

/-- Initial potential value
`smoothFgmPotential L f gradf a b B x₀ xStar 0 = B 0 * (f x₀ - f xStar)`. -/
@[simp, grind =]
theorem smoothFgmPotential_zero (L : ℝ) (f : H → ℝ) (gradf : H → H) (a b B : ℕ → ℝ)
    (x₀ xStar : H) :
    smoothFgmPotential L f gradf a b B x₀ xStar 0 = B 0 * (f x₀ - f xStar) := by
  simp [smoothFgmPotential_def]

/-- Linear coupling identity linking `x^{k + 1}`, `x^k - (1 / L) • gradf x^k`, and `v^{k + 1}`
whenever `B (k + 1) ≠ 0`. -/
theorem smoothFgm_smul_sub_eq_zero {L : ℝ} {gradf : H → H} {b B : ℕ → ℝ} {x₀ : H} {k : ℕ}
    (hB : B (k + 1) ≠ 0) :
    B (k + 1) • smoothFgmX L gradf b B x₀ (k + 1) -
        B k • (smoothFgmX L gradf b B x₀ k - (1 / L) • gradf (smoothFgmX L gradf b B x₀ k)) -
        b (k + 1) • smoothFgmV L gradf b B x₀ (k + 1) = 0 := by
  rw [smoothFgmX_succ, smul_add, smul_smul, mul_div_cancel₀ _ hB,
    smul_smul, mul_div_cancel₀ _ hB]
  abel

/-- At any global minimizer `xStar` of `f ∈ F^{1,1}_L`, `gradf xStar = 0`. -/
private lemma grad_eq_zero_of_isMinOn {L : ℝ} {f : H → ℝ} {gradf : H → H} {xStar : H}
    (hf : IsSmoothConvex L f gradf) (hmin : IsMinOn f univ xStar) : gradf xStar = 0 := by
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  have hupp := hf.smooth_upper xStar (xStar - (1 / L) • gradf xStar)
  have hlow := hmin (mem_univ (xStar - (1 / L) • gradf xStar))
  simp only [Set.mem_ofPred_eq] at hlow
  have hdiff : xStar - (1 / L) • gradf xStar - xStar = -((1 / L) • gradf xStar) := by abel
  rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at hupp
  have halg : -(1 / L * ‖gradf xStar‖ ^ 2) + L / 2 * (1 / L * ‖gradf xStar‖) ^ 2 =
      -(1 / (2 * L) * ‖gradf xStar‖ ^ 2) := by
    field_simp
    ring
  rw [add_assoc, halg, ← sub_eq_add_neg] at hupp
  have hnonpos : 1 / (2 * L) * ‖gradf xStar‖ ^ 2 ≤ 0 := by linarith [hupp, hlow]
  have hsq_le : ‖gradf xStar‖ ^ 2 ≤ 0 := by
    nlinarith [one_div_pos.mpr (mul_pos (two_pos : (0 : ℝ) < 2) hL)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))

/-- One-step potential inequality for `(FGM)`:
$\mathcal{C}_{k+1} - \mathcal{C}_k \le \frac{L}{2} (\|x^* - v^{k+1}\|^2 - \|x^* - v^{k+2}\|^2)$. -/
theorem smoothFgmPotential_succ_sub_le {L : ℝ} {f : H → ℝ} {gradf : H → H} {a b B : ℕ → ℝ}
    {xStar : H} (hf : IsSmoothConvex L f gradf) (hmin : IsMinOn f univ xStar)
    (hB_pos : ∀ k, 0 < B k) (hb_succ : ∀ k, b (k + 1) = B (k + 1) - B k)
    (hb_nonneg : ∀ k, 0 ≤ b (k + 1)) (ha_le : ∀ k, a k ≤ B k / (2 * L))
    (hb_sq_le : ∀ k, b (k + 1) ^ 2 ≤ B (k + 1)) (x₀ : H) (k : ℕ) :
    smoothFgmPotential L f gradf a b B x₀ xStar (k + 1) -
        smoothFgmPotential L f gradf a b B x₀ xStar k ≤
      L / 2 *
        (‖xStar - smoothFgmV L gradf b B x₀ (k + 1)‖ ^ 2 -
          ‖xStar - smoothFgmV L gradf b B x₀ (k + 2)‖ ^ 2) := by
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  have hg_star : gradf xStar = 0 := grad_eq_zero_of_isMinOn hf hmin
  set xk := smoothFgmX L gradf b B x₀ k
  set xk1 := smoothFgmX L gradf b B x₀ (k + 1)
  set vk1 := smoothFgmV L gradf b B x₀ (k + 1)
  set vk2 := smoothFgmV L gradf b B x₀ (k + 2)
  set gk := gradf xk
  set gk1 := gradf xk1
  have hbreg := (isSmoothConvex_iff_bregman_ge hL hf.hasFDerivAt).mp hf
  have h1 := hbreg xk1 xStar
  rw [hg_star, sub_zero, show xStar - xk1 = -(xk1 - xStar) by abel, inner_neg_right] at h1
  have h2 := hbreg xk1 xk
  rw [show xk - xk1 = -(xk1 - xk) by abel, inner_neg_right] at h2
  have hm1 : b (k + 1) * (f xk1 - f xStar) ≤
      b (k + 1) * ⟪gk1, xk1 - xStar⟫_ℝ - b (k + 1) / (2 * L) * ‖gk1‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      f xk1 - f xStar ≤ ⟪gk1, xk1 - xStar⟫_ℝ - 1 / (2 * L) * ‖gk1‖ ^ 2) (hb_nonneg k)
    linarith [show b (k + 1) * (⟪gk1, xk1 - xStar⟫_ℝ - 1 / (2 * L) * ‖gk1‖ ^ 2) =
      b (k + 1) * ⟪gk1, xk1 - xStar⟫_ℝ - b (k + 1) / (2 * L) * ‖gk1‖ ^ 2 by ring]
  have hm2 : B k * (f xk1 - f xk) ≤
      B k * ⟪gk1, xk1 - xk⟫_ℝ - B k / (2 * L) * ‖gk1 - gk‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      f xk1 - f xk ≤ ⟪gk1, xk1 - xk⟫_ℝ - 1 / (2 * L) * ‖gk1 - gk‖ ^ 2) (hB_pos k).le
    linarith [show B k * (⟪gk1, xk1 - xk⟫_ℝ - 1 / (2 * L) * ‖gk1 - gk‖ ^ 2) =
      B k * ⟪gk1, xk1 - xk⟫_ℝ - B k / (2 * L) * ‖gk1 - gk‖ ^ 2 by ring]
  have hvec : b (k + 1) • (xk1 - xStar) + B k • (xk1 - xk) =
      b (k + 1) • (vk1 - xStar) - (B k / L) • gk := by
    have hcoup := smoothFgm_smul_sub_eq_zero (L := L) (gradf := gradf) (b := b) (B := B)
      (x₀ := x₀) (k := k) (hB_pos (k + 1)).ne'
    change B (k + 1) • xk1 - B k • (xk - (1 / L) • gk) - b (k + 1) • vk1 = 0 at hcoup
    have hBsplit : B (k + 1) = B k + b (k + 1) := by linarith [hb_succ k]
    rw [hBsplit, add_smul, smul_sub, smul_smul, mul_one_div] at hcoup
    apply sub_eq_zero.mp
    rw [← hcoup]
    rw [smul_sub, smul_sub, smul_sub]
    abel
  have hinner_comb : b (k + 1) * ⟪gk1, xk1 - xStar⟫_ℝ + B k * ⟪gk1, xk1 - xk⟫_ℝ =
      b (k + 1) * ⟪gk1, vk1 - xStar⟫_ℝ + (-B k / L * ⟪gk1, gk⟫_ℝ) := by
    have hcongr := congr_arg (fun w : H ↦ ⟪gk1, w⟫_ℝ) hvec
    have hraw : b (k + 1) * ⟪gk1, xk1 - xStar⟫_ℝ + B k * ⟪gk1, xk1 - xk⟫_ℝ =
        b (k + 1) * ⟪gk1, vk1 - xStar⟫_ℝ - B k / L * ⟪gk1, gk⟫_ℝ := by
      simpa only [inner_add_right, inner_sub_right, real_inner_smul_right] using hcongr
    linarith [show b (k + 1) * ⟪gk1, vk1 - xStar⟫_ℝ - B k / L * ⟪gk1, gk⟫_ℝ =
      b (k + 1) * ⟪gk1, vk1 - xStar⟫_ℝ + (-B k / L * ⟪gk1, gk⟫_ℝ) by ring]
  have hv2 : xStar - vk2 = (xStar - vk1) + (b (k + 1) / L) • gk1 := by
    have hv_step : vk2 = vk1 - (b (k + 1) / L) • gk1 := smoothFgmV_succ L gradf b B x₀ (k + 1)
    rw [hv_step]
    abel
  have hrhs_id : L / 2 * (‖xStar - vk1‖ ^ 2 - ‖xStar - vk2‖ ^ 2) =
      b (k + 1) * ⟪gk1, vk1 - xStar⟫_ℝ - b (k + 1) ^ 2 / (2 * L) * ‖gk1‖ ^ 2 := by
    rw [hv2, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg
      (div_nonneg (hb_nonneg k) hL.le), show xStar - vk1 = -(vk1 - xStar) by abel,
      inner_neg_left, real_inner_comm (vk1 - xStar) gk1]
    field_simp
    ring
  have hnorm_gk1_gk : -B k / L * ⟪gk1, gk⟫_ℝ - B k / (2 * L) * ‖gk1 - gk‖ ^ 2 =
      -B k / (2 * L) * ‖gk‖ ^ 2 - B k / (2 * L) * ‖gk1‖ ^ 2 := by
    rw [norm_sub_sq_real]
    field_simp
    ring
  have ha_term : a k * ‖gk‖ ^ 2 - B k / (2 * L) * ‖gk‖ ^ 2 ≤ 0 := by
    have hle := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha_le k)) (sq_nonneg ‖gk‖)
    linarith [show (a k - B k / (2 * L)) * ‖gk‖ ^ 2 =
      a k * ‖gk‖ ^ 2 - B k / (2 * L) * ‖gk‖ ^ 2 by ring]
  have hb_term : b (k + 1) ^ 2 / (2 * L) * ‖gk1‖ ^ 2 - B (k + 1) / (2 * L) * ‖gk1‖ ^ 2 ≤ 0 := by
    have hle := mul_le_mul_of_nonneg_right (hb_sq_le k) (by positivity : 0 ≤ ‖gk1‖ ^ 2 / (2 * L))
    linarith [show b (k + 1) ^ 2 * (‖gk1‖ ^ 2 / (2 * L)) =
        b (k + 1) ^ 2 / (2 * L) * ‖gk1‖ ^ 2 by ring,
      show B (k + 1) * (‖gk1‖ ^ 2 / (2 * L)) = B (k + 1) / (2 * L) * ‖gk1‖ ^ 2 by ring]
  rw [smoothFgmPotential_def, smoothFgmPotential_def, Finset.sum_range_succ]
  change (∑ i ∈ Finset.range k, a i * ‖gradf (smoothFgmX L gradf b B x₀ i)‖ ^ 2) +
      a k * ‖gk‖ ^ 2 + B (k + 1) * (f xk1 - f xStar) -
    ((∑ i ∈ Finset.range k, a i * ‖gradf (smoothFgmX L gradf b B x₀ i)‖ ^ 2) +
      B k * (f xk - f xStar)) ≤
    L / 2 * (‖xStar - vk1‖ ^ 2 - ‖xStar - vk2‖ ^ 2)
  rw [hrhs_id]
  have hB_diff : B (k + 1) * (f xk1 - f xStar) - B k * (f xk - f xStar) =
      b (k + 1) * (f xk1 - f xStar) + B k * (f xk1 - f xk) := by
    have hBsplit : B (k + 1) = B k + b (k + 1) := by linarith [hb_succ k]
    rw [hBsplit]
    ring
  have hfinal_alg : -B k / (2 * L) * ‖gk1‖ ^ 2 - b (k + 1) / (2 * L) * ‖gk1‖ ^ 2 +
      b (k + 1) ^ 2 / (2 * L) * ‖gk1‖ ^ 2 =
      b (k + 1) ^ 2 / (2 * L) * ‖gk1‖ ^ 2 - B (k + 1) / (2 * L) * ‖gk1‖ ^ 2 := by
    have hBsplit : B (k + 1) = B k + b (k + 1) := by linarith [hb_succ k]
    rw [hBsplit]
    field_simp
    ring
  calc (∑ i ∈ Finset.range k, a i * ‖gradf (smoothFgmX L gradf b B x₀ i)‖ ^ 2) +
        a k * ‖gk‖ ^ 2 + B (k + 1) * (f xk1 - f xStar) -
      ((∑ i ∈ Finset.range k, a i * ‖gradf (smoothFgmX L gradf b B x₀ i)‖ ^ 2) +
        B k * (f xk - f xStar))
      = a k * ‖gk‖ ^ 2 + b (k + 1) * (f xk1 - f xStar) + B k * (f xk1 - f xk) := by
        linarith [hB_diff]
    _ ≤ a k * ‖gk‖ ^ 2 +
          (b (k + 1) * ⟪gk1, xk1 - xStar⟫_ℝ - b (k + 1) / (2 * L) * ‖gk1‖ ^ 2) +
          (B k * ⟪gk1, xk1 - xk⟫_ℝ - B k / (2 * L) * ‖gk1 - gk‖ ^ 2) := by
        linarith [hm1, hm2]
    _ = (a k * ‖gk‖ ^ 2 + b (k + 1) * ⟪gk1, xk1 - xStar⟫_ℝ + B k * ⟪gk1, xk1 - xk⟫_ℝ) -
          b (k + 1) / (2 * L) * ‖gk1‖ ^ 2 - B k / (2 * L) * ‖gk1 - gk‖ ^ 2 := by
        ring
    _ = a k * ‖gk‖ ^ 2 + b (k + 1) * ⟪gk1, vk1 - xStar⟫_ℝ +
          (-B k / L * ⟪gk1, gk⟫_ℝ - B k / (2 * L) * ‖gk1 - gk‖ ^ 2) -
          b (k + 1) / (2 * L) * ‖gk1‖ ^ 2 := by
        linarith [hinner_comb]
    _ = (a k * ‖gk‖ ^ 2 - B k / (2 * L) * ‖gk‖ ^ 2) +
          (-B k / (2 * L) * ‖gk1‖ ^ 2 - b (k + 1) / (2 * L) * ‖gk1‖ ^ 2 +
            b (k + 1) ^ 2 / (2 * L) * ‖gk1‖ ^ 2) +
          (b (k + 1) * ⟪gk1, vk1 - xStar⟫_ℝ - b (k + 1) ^ 2 / (2 * L) * ‖gk1‖ ^ 2) := by
        rw [hnorm_gk1_gk]
        ring
    _ = (a k * ‖gk‖ ^ 2 - B k / (2 * L) * ‖gk‖ ^ 2) +
          (b (k + 1) ^ 2 / (2 * L) * ‖gk1‖ ^ 2 - B (k + 1) / (2 * L) * ‖gk1‖ ^ 2) +
          (b (k + 1) * ⟪gk1, vk1 - xStar⟫_ℝ - b (k + 1) ^ 2 / (2 * L) * ‖gk1‖ ^ 2) := by
        rw [hfinal_alg]
    _ ≤ b (k + 1) * ⟪gk1, vk1 - xStar⟫_ℝ - b (k + 1) ^ 2 / (2 * L) * ‖gk1‖ ^ 2 := by
        linarith [ha_term, hb_term]

/-- Telescoped potential bound for `(FGM)`: for all `k : ℕ`,
$\mathcal{C}_k \le \mathcal{C}_0 + \frac{L}{2} \|x^* - v^1\|^2$. -/
theorem smoothFgmPotential_le_zero_add_norm_v1_sq {L : ℝ} {f : H → ℝ} {gradf : H → H}
    {a b B : ℕ → ℝ} {xStar : H} (hf : IsSmoothConvex L f gradf) (hmin : IsMinOn f univ xStar)
    (hB_pos : ∀ k, 0 < B k) (hb_succ : ∀ k, b (k + 1) = B (k + 1) - B k)
    (hb_nonneg : ∀ k, 0 ≤ b (k + 1)) (ha_le : ∀ k, a k ≤ B k / (2 * L))
    (hb_sq_le : ∀ k, b (k + 1) ^ 2 ≤ B (k + 1)) (x₀ : H) (k : ℕ) :
    smoothFgmPotential L f gradf a b B x₀ xStar k ≤
      smoothFgmPotential L f gradf a b B x₀ xStar 0 +
        L / 2 * ‖xStar - smoothFgmV L gradf b B x₀ 1‖ ^ 2 := by
  have hL : 0 < L := hf.pos_lip
  have hinv : ∀ m : ℕ,
      smoothFgmPotential L f gradf a b B x₀ xStar m +
          L / 2 * ‖xStar - smoothFgmV L gradf b B x₀ (m + 1)‖ ^ 2 ≤
        smoothFgmPotential L f gradf a b B x₀ xStar 0 +
          L / 2 * ‖xStar - smoothFgmV L gradf b B x₀ 1‖ ^ 2 := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ j ih =>
        have hstep := smoothFgmPotential_succ_sub_le hf hmin hB_pos hb_succ hb_nonneg ha_le
          hb_sq_le x₀ j
        linarith
  have hnonneg : 0 ≤ L / 2 * ‖xStar - smoothFgmV L gradf b B x₀ (k + 1)‖ ^ 2 := by positivity
  linarith [hinv k]

/-- Initial-distance potential bound for `(FGM)`: when additionally `b 0 = B 0` and `b 0 ≤ 1`,
$\mathcal{C}_k \le \frac{L}{2} \|x^* - x_0\|^2$ for all `k : ℕ`. -/
theorem smoothFgmPotential_le_half_lip_norm_sq {L : ℝ} {f : H → ℝ} {gradf : H → H}
    {a b B : ℕ → ℝ} {xStar : H} (hf : IsSmoothConvex L f gradf) (hmin : IsMinOn f univ xStar)
    (hB_pos : ∀ k, 0 < B k) (hb_succ : ∀ k, b (k + 1) = B (k + 1) - B k)
    (hb_nonneg : ∀ k, 0 ≤ b (k + 1)) (ha_le : ∀ k, a k ≤ B k / (2 * L))
    (hb_sq_le : ∀ k, b (k + 1) ^ 2 ≤ B (k + 1)) (hb0 : b 0 = B 0) (hb0_le : b 0 ≤ 1)
    (x₀ : H) (k : ℕ) :
    smoothFgmPotential L f gradf a b B x₀ xStar k ≤ L / 2 * ‖xStar - x₀‖ ^ 2 := by
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  have hb0_pos : 0 < b 0 := hb0 ▸ hB_pos 0
  have hg_star : gradf xStar = 0 := grad_eq_zero_of_isMinOn hf hmin
  have hv1 : xStar - smoothFgmV L gradf b B x₀ 1 = (xStar - x₀) + (b 0 / L) • gradf x₀ := by
    rw [smoothFgmV_succ, smoothFgmV_zero, smoothFgmX_zero]
    abel
  have hv1_sq : L / 2 * ‖xStar - smoothFgmV L gradf b B x₀ 1‖ ^ 2 =
      L / 2 * ‖xStar - x₀‖ ^ 2 + b 0 * ⟪gradf x₀, xStar - x₀⟫_ℝ +
        b 0 ^ 2 / (2 * L) * ‖gradf x₀‖ ^ 2 := by
    rw [hv1, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (div_nonneg hb0_pos.le hL.le), real_inner_comm (xStar - x₀) (gradf x₀)]
    field_simp
  have hbreg0 := (isSmoothConvex_iff_bregman_ge hL hf.hasFDerivAt).mp hf x₀ xStar
  rw [hg_star, sub_zero] at hbreg0
  have hmul0 := mul_le_mul_of_nonneg_left hbreg0 hb0_pos.le
  have hb0_sq_le : b 0 ^ 2 / (2 * L) * ‖gradf x₀‖ ^ 2 ≤ b 0 / (2 * L) * ‖gradf x₀‖ ^ 2 := by
    have hsq : b 0 ^ 2 ≤ b 0 := by nlinarith
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hsq (by positivity)) (sq_nonneg _)
  have htel := smoothFgmPotential_le_zero_add_norm_v1_sq hf hmin hB_pos hb_succ hb_nonneg ha_le
    hb_sq_le x₀ k
  rw [smoothFgmPotential_zero, ← hb0, hv1_sq] at htel
  have halg0 : b 0 * (f x₀ + ⟪gradf x₀, xStar - x₀⟫_ℝ + 1 / (2 * L) * ‖gradf x₀‖ ^ 2) =
      b 0 * f x₀ + b 0 * ⟪gradf x₀, xStar - x₀⟫_ℝ + b 0 / (2 * L) * ‖gradf x₀‖ ^ 2 := by
    field_simp
  linarith

/-! ### Concrete Schedule Convergence Guarantees -/

section ConcreteSchedule

private lemma concrete_schedule_hyps {L : ℝ} (hL : 0 < L) :
    let b : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / 2
    let B : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * ((k : ℝ) + 2) / 4
    let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * ((k : ℝ) + 2) / (8 * L)
    (∀ k, 0 < B k) ∧ (∀ k, b (k + 1) = B (k + 1) - B k) ∧ (∀ k, 0 ≤ b (k + 1)) ∧
      (∀ k, a k ≤ B k / (2 * L)) ∧ (∀ k, b (k + 1) ^ 2 ≤ B (k + 1)) ∧
      b 0 = B 0 ∧ b 0 ≤ 1 := by
  intro b B a
  have hL_ne : L ≠ 0 := hL.ne'
  refine ⟨fun k ↦ by dsimp [B]; positivity, fun k ↦ ?_, fun k ↦ by dsimp [b]; positivity,
    fun k ↦ ?_, fun k ↦ ?_, by dsimp [b, B]; norm_num, by dsimp [b]; norm_num⟩
  · dsimp [b, B]
    push_cast
    ring
  · dsimp [a, B]
    exact le_of_eq (by field_simp; ring)
  · dsimp [b, B]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma sum_concrete_a_eq (L : ℝ) (hL : 0 < L) (k : ℕ) :
    (∑ i ∈ Finset.range k, ((i : ℝ) + 1) * ((i : ℝ) + 2) / (8 * L)) =
      (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / (24 * L) := by
  have hL_ne : L ≠ 0 := hL.ne'
  induction k with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring

/-- Objective suboptimality rate $O(1 / ((k + 1)(k + 2)))$ for `(FGM)` under the concrete
schedule $b_k = (k + 1)/2$, $B_k = (k + 1)(k + 2)/4$:
$f(x^k) - f(x^*) \le \frac{2 L \|x^* - x_0\|^2}{(k + 1)(k + 2)}$. -/
theorem smoothFgm_concrete_suboptimality_le {L : ℝ} {f : H → ℝ} {gradf : H → H} {xStar : H}
    (hf : IsSmoothConvex L f gradf) (hmin : IsMinOn f univ xStar) (x₀ : H) (k : ℕ) :
    let b : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / 2
    let B : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * ((k : ℝ) + 2) / 4
    f (smoothFgmX L gradf b B x₀ k) - f xStar ≤
      2 * L * ‖xStar - x₀‖ ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  intro b B
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * ((k : ℝ) + 2) / (8 * L)
  obtain ⟨hB_pos, hb_succ, hb_nonneg, ha_le, hb_sq_le, hb0, hb0_le⟩ := concrete_schedule_hyps hL
  have hpot := smoothFgmPotential_le_half_lip_norm_sq (a := a) (b := b) (B := B) hf hmin
    hB_pos hb_succ hb_nonneg ha_le hb_sq_le hb0 hb0_le x₀ k
  rw [smoothFgmPotential_def] at hpot
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range k, a i * ‖gradf (smoothFgmX L gradf b B x₀ i)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by dsimp [a]; positivity) (sq_nonneg _)
  have hBk_le : B k * (f (smoothFgmX L gradf b B x₀ k) - f xStar) ≤ L / 2 * ‖xStar - x₀‖ ^ 2 := by
    linarith
  have hden_pos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hBk_eq : B k = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 4 := rfl
  rw [hBk_eq] at hBk_le
  linarith [show (((k : ℝ) + 1) * ((k : ℝ) + 2) / 4) * (f (smoothFgmX L gradf b B x₀ k) - f xStar) =
    (f (smoothFgmX L gradf b B x₀ k) - f xStar) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) / 4 by ring]

/-- Minimum squared gradient norm rate $O(1 / (k(k + 1)(k + 2)))$ for `(FGM)` under the concrete
schedule $b_k = (k + 1)/2$, $B_k = (k + 1)(k + 2)/4$ for all `k ≥ 1`:
$\min_{0 \le i < k} \|\nabla f(x^i)\|^2 \le \frac{12 L^2 \|x^* - x_0\|^2}{k(k + 1)(k + 2)}$. -/
theorem smoothFgm_concrete_min_grad_sq_le {L : ℝ} {f : H → ℝ} {gradf : H → H} {xStar : H}
    (hf : IsSmoothConvex L f gradf) (hmin : IsMinOn f univ xStar) (x₀ : H) {k : ℕ}
    (hk : 1 ≤ k) :
    let b : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / 2
    let B : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * ((k : ℝ) + 2) / 4
    (Finset.range k).inf' (Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hk))
        (fun i ↦ ‖gradf (smoothFgmX L gradf b B x₀ i)‖ ^ 2) ≤
      12 * L ^ 2 * ‖xStar - x₀‖ ^ 2 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  intro b B
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * ((k : ℝ) + 2) / (8 * L)
  obtain ⟨hB_pos, hb_succ, hb_nonneg, ha_le, hb_sq_le, hb0, hb0_le⟩ := concrete_schedule_hyps hL
  have hpot := smoothFgmPotential_le_half_lip_norm_sq (a := a) (b := b) (B := B) hf hmin
    hB_pos hb_succ hb_nonneg ha_le hb_sq_le hb0 hb0_le x₀ k
  rw [smoothFgmPotential_def] at hpot
  have hopt_nonneg : 0 ≤ B k * (f (smoothFgmX L gradf b B x₀ k) - f xStar) :=
    mul_nonneg (hB_pos k).le (sub_nonneg.mpr (hmin (mem_univ _)))
  have hsum_le : ∑ i ∈ Finset.range k, a i * ‖gradf (smoothFgmX L gradf b B x₀ i)‖ ^ 2 ≤
      L / 2 * ‖xStar - x₀‖ ^ 2 := by
    linarith
  set hne := Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hk)
  set m := (Finset.range k).inf' hne (fun i ↦ ‖gradf (smoothFgmX L gradf b B x₀ i)‖ ^ 2)
  have hm_sum : (∑ i ∈ Finset.range k, a i) * m ≤
      ∑ i ∈ Finset.range k, a i * ‖gradf (smoothFgmX L gradf b B x₀ i)‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le _ hi) (by dsimp [a]; positivity)
  have hsum_a : ∑ i ∈ Finset.range k, a i = (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / (24 * L) :=
    sum_concrete_a_eq L hL k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hden_pos : 0 < (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  have hcomb : ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / (24 * L)) * m ≤
      L / 2 * ‖xStar - x₀‖ ^ 2 := by
    rw [← hsum_a]
    exact hm_sum.trans hsum_le
  rw [le_div_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 24 * L)
  have hlhs : 24 * L * (((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / (24 * L)) * m) =
      m * ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    field_simp
  have hrhs : 24 * L * (L / 2 * ‖xStar - x₀‖ ^ 2) = 12 * L ^ 2 * ‖xStar - x₀‖ ^ 2 := by ring
  linarith

end ConcreteSchedule

end SmoothFgmPotential

/-! ### Transposed-Factor Counterexamples and Joint Non-Vacuity Witness -/

section CounterexampleAndWitness

/-- Counterexamples on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) demonstrating that the transposed
constants `1 / L` and `1 / (2 * L)` appearing in `\label{unif1}` and `\label{unif1p}` of
`arXiv:2212.07149v1` are invalid:
1. `f₁(x) = (L / 2) ‖x‖^2` belongs to `IsSmoothConvex L f₁ gradf₁` yet violates the `(1 / L)`
   Bregman lower bound;
2. `f₂(x) = L ‖x‖^2` satisfies `(1 / (2 * L))`-cocoercivity of `gradf₂` yet fails
   `IsSmoothConvex L f₂ gradf₂`. -/
theorem exists_transposed_bregman_cocoercive_counterexample {n : ℕ} [NeZero n]
    {L : ℝ} (hL : 0 < L) :
    let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (L / 2) * ‖x‖ ^ 2
    let gradf₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ L • x
    let f₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ L * ‖x‖ ^ 2
    let gradf₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ (2 * L) • x
    IsSmoothConvex L f₁ gradf₁ ∧
      (∃ x y : EuclideanSpace ℝ (Fin n),
        f₁ y < f₁ x + ⟪gradf₁ x, y - x⟫_ℝ + (1 / L) * ‖gradf₁ x - gradf₁ y‖ ^ 2) ∧
      (∀ x, HasFDerivAt f₂ (innerSL ℝ (gradf₂ x)) x) ∧
      (∀ x y, (1 / (2 * L)) * ‖gradf₂ x - gradf₂ y‖ ^ 2 ≤ ⟪gradf₂ x - gradf₂ y, x - y⟫_ℝ) ∧
      ¬ IsSmoothConvex L f₂ gradf₂ := by
  intro f₁ gradf₁ f₂ gradf₂
  have hL_ne : L ≠ 0 := hL.ne'
  have hd₁ : ∀ x : EuclideanSpace ℝ (Fin n), HasFDerivAt f₁ (innerSL ℝ (gradf₁ x)) x := fun x ↦ by
    refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (L / 2)).congr_fderiv ?_
    ext v
    simp only [gradf₁, smul_apply, innerSL_apply_apply, real_inner_smul_left,
      nsmul_eq_mul, smul_eq_mul]
    ring
  have hf₁ : IsSmoothConvex L f₁ gradf₁ := by
    refine ⟨hL, hd₁, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have hid : f₁ y - (f₁ x + ⟪gradf₁ x, y - x⟫_ℝ) = (L / 2) * ‖y - x‖ ^ 2 := by
        dsimp only [f₁, gradf₁]
        rw [norm_sub_sq_real, real_inner_smul_left, inner_sub_right, real_inner_comm y x,
          real_inner_self_eq_norm_sq]
        ring
      have hnn : 0 ≤ (L / 2) * ‖y - x‖ ^ 2 := by positivity
      linarith
    · have hid : f₁ x + ⟪gradf₁ x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 - f₁ y = 0 := by
        dsimp only [f₁, gradf₁]
        rw [norm_sub_sq_real, real_inner_smul_left, inner_sub_right, real_inner_comm y x,
          real_inner_self_eq_norm_sq]
        ring
      linarith
  let e₀ : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, PiLp.norm_single]
  have hviol₁ : ∃ x y : EuclideanSpace ℝ (Fin n),
      f₁ y < f₁ x + ⟪gradf₁ x, y - x⟫_ℝ + (1 / L) * ‖gradf₁ x - gradf₁ y‖ ^ 2 := by
    refine ⟨0, e₀, ?_⟩
    dsimp only [f₁, gradf₁]
    rw [norm_zero, smul_zero, sub_zero, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hL.le,
      he₀_norm, inner_zero_left]
    have h1L : (1 / L) * (L * 1) ^ 2 = L := by field_simp
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num, show (1 : ℝ) ^ 2 = 1 by norm_num]
  have hd₂ : ∀ x : EuclideanSpace ℝ (Fin n), HasFDerivAt f₂ (innerSL ℝ (gradf₂ x)) x := fun x ↦ by
    refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul L).congr_fderiv ?_
    ext v
    simp only [gradf₂, smul_apply, innerSL_apply_apply, real_inner_smul_left,
      nsmul_eq_mul, smul_eq_mul]
    ring
  have hcoco₂ : ∀ x y : EuclideanSpace ℝ (Fin n),
      (1 / (2 * L)) * ‖gradf₂ x - gradf₂ y‖ ^ 2 ≤ ⟪gradf₂ x - gradf₂ y, x - y⟫_ℝ := fun x y ↦ by
    dsimp only [gradf₂]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have heq : 1 / (2 * L) * (2 * L * ‖x - y‖) ^ 2 = 2 * L * ‖x - y‖ ^ 2 := by
      field_simp
    linarith
  have hnot₂ : ¬ IsSmoothConvex L f₂ gradf₂ := by
    intro h2
    have hupp := h2.smooth_upper 0 e₀
    dsimp only [f₂, gradf₂] at hupp
    rw [norm_zero, smul_zero, sub_zero, he₀_norm, inner_zero_left] at hupp
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num, show (1 : ℝ) ^ 2 = 1 by norm_num]
  exact ⟨hf₁, hviol₁, hd₂, hcoco₂, hnot₂⟩

/-- Joint non-vacuity witness for `(FGM)` on `EuclideanSpace ℝ (Fin 2)` using the non-isotropic
quadratic $f(x) = \frac{1}{2}(x_0 - 1)^2 + (x_1 - 1)^2$ with smoothness constant `L = 2`,
minimizer $x^* = (1, 1)$, and initial point $x_0 = (0, 0)$ (where $\nabla f(x_0) \ne 0$). -/
theorem smoothFgm_joint_nonvacuity :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2) * (x 0 - 1) ^ 2 + (x 1 - 1) ^ 2
    let gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0 - 1, 2 * (x 1 - 1)]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let b : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / 2
    let B : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * ((k : ℝ) + 2) / 4
    IsSmoothConvex 2 f gradf ∧ IsMinOn f univ xStar ∧ gradf x₀ ≠ 0 ∧
      (∀ k : ℕ, f (smoothFgmX 2 gradf b B x₀ k) - f xStar ≤
        2 * 2 * ‖xStar - x₀‖ ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ∧
      (∀ k : ℕ, (hk : 1 ≤ k) →
        (Finset.range k).inf' (Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hk))
            (fun i ↦ ‖gradf (smoothFgmX 2 gradf b B x₀ i)‖ ^ 2) ≤
          12 * (2 : ℝ) ^ 2 * ‖xStar - x₀‖ ^ 2 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  intro f gradf xStar x₀ b B
  have hd : ∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt f (innerSL ℝ (gradf x)) x := fun x ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hnorm_sq : ‖h‖ ^ 2 = (h 0) ^ 2 + (h 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hrem : f (x + h) - f x - innerSL ℝ (gradf x) h =
        (1 / 2) * (h 0) ^ 2 + (h 1) ^ 2 := by
      dsimp only [f, gradf]
      simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      ring
    rw [hrem, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (1 / 2) * (h 0) ^ 2 + (h 1) ^ 2
        ≤ (h 0) ^ 2 + (h 1) ^ 2 := by nlinarith [sq_nonneg (h 0)]
      _ = ‖h‖ * ‖h‖ := by rw [← sq, hnorm_sq]
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  have hf : IsSmoothConvex 2 f gradf := by
    refine ⟨by norm_num, hd, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have hid : f y - (f x + ⟪gradf x, y - x⟫_ℝ) =
          (1 / 2) * (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
        dsimp only [f, gradf]
        simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        ring
      have hnn : 0 ≤ (1 / 2) * (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by positivity
      linarith
    · have hnorm_sq : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hid : f y - (f x + ⟪gradf x, y - x⟫_ℝ) =
          (1 / 2) * (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
        dsimp only [f, gradf]
        simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        ring
      nlinarith [sq_nonneg (y 0 - x 0)]
  have hmin : IsMinOn f univ xStar := by
    intro y _
    simp only [Set.mem_ofPred_eq]
    have hxStar_val : f xStar = 0 := by
      dsimp only [f, xStar]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hy_nonneg : 0 ≤ f y := by
      dsimp only [f]
      positivity
    linarith
  have hgrad0 : gradf x₀ ≠ 0 := by
    intro h0
    have hc := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    dsimp only [gradf, x₀] at hc
    simp only [PiLp.zero_apply, Matrix.cons_val_zero] at hc
    norm_num at hc
  exact ⟨hf, hmin, hgrad0,
    fun k ↦ smoothFgm_concrete_suboptimality_le hf hmin x₀ k,
    fun k hk ↦ smoothFgm_concrete_min_grad_sq_le hf hmin x₀ hk⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) showing that the symmetric
Nesterov interpolation inequality `\label{unif2}` holds for `f x = (L / 2) * ‖x‖ ^ 2` with
`gradf x = L • x` whenever `0 < L < μ`, whereas `IsSmoothStronglyConvex μ L f gradf` fails
since `μ ≤ L` is necessary on any nontrivial space. -/
theorem exists_inner_grad_sub_ge_not_isSmoothStronglyConvex {n : ℕ} [NeZero n]
    {μ L : ℝ} (hL : 0 < L) (hLμ : L < μ) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (L / 2) * ‖x‖ ^ 2
    let gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ L • x
    (∀ x, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
      (∀ x y, μ * L / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * ‖gradf x - gradf y‖ ^ 2 ≤
        ⟪gradf x - gradf y, x - y⟫_ℝ) ∧
      ¬ IsSmoothStronglyConvex μ L f gradf := by
  intro f gradf
  have hμ : 0 < μ := hL.trans hLμ
  have hsum_ne : μ + L ≠ 0 := (add_pos hμ hL).ne'
  have hd : ∀ x : EuclideanSpace ℝ (Fin n), HasFDerivAt f (innerSL ℝ (gradf x)) x := fun x ↦ by
    refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (L / 2)).congr_fderiv ?_
    ext v
    simp only [gradf, smul_apply, innerSL_apply_apply, real_inner_smul_left,
      nsmul_eq_mul, smul_eq_mul]
    ring
  have hineq : ∀ x y : EuclideanSpace ℝ (Fin n),
      μ * L / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * ‖gradf x - gradf y‖ ^ 2 ≤
        ⟪gradf x - gradf y, x - y⟫_ℝ := fun x y ↦ by
    dsimp only [gradf]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hL.le, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hid : μ * L / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * (L * ‖x - y‖) ^ 2 =
        L * ‖x - y‖ ^ 2 := by
      field_simp
    linarith
  have hnot : ¬ IsSmoothStronglyConvex μ L f gradf := fun hsc ↦
    not_le_of_gt hLμ hsc.le_lip
  exact ⟨hd, hineq, hnot⟩

/-- Explicit counterexample on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) demonstrating that the
off-by-one index typo in `main.tex:236` (`‖x^* - v^k‖^2 - ‖x^* - v^{k+1}‖^2` in place of
`‖x^* - v^{k+1}‖^2 - ‖x^* - v^{k+2}‖^2`) fails at `k = 0` under all parameter assumptions of
`(FGM)`. -/
theorem exists_smoothFgmPotential_index_typo_counterexample {n : ℕ} [NeZero n] :
    let L : ℝ := 1
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 16) * ‖x‖ ^ 2
    let gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ (1 / 8 : ℝ) • x
    let xStar : EuclideanSpace ℝ (Fin n) := 0
    let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
    let B : ℕ → ℝ := fun k ↦ if k = 0 then (1 / 4 : ℝ) else ((k : ℝ) + 1) ^ 2 / 4
    let b : ℕ → ℝ := fun k ↦ if k = 0 then (1 / 4 : ℝ) else (2 * (k : ℝ) + 1) / 4
    let a : ℕ → ℝ := fun k ↦ B k / (2 * L)
    IsSmoothConvex L f gradf ∧
      IsMinOn f univ xStar ∧
      (∀ k, 0 < B k) ∧ StrictMono B ∧ (∀ k, 0 < a k) ∧
        (∀ k, b (k + 1) = B (k + 1) - B k) ∧ (∀ k, 0 ≤ b (k + 1)) ∧
        (∀ k, a k ≤ B k / (2 * L)) ∧ (∀ k, b (k + 1) ^ 2 ≤ B (k + 1)) ∧
        b 0 = B 0 ∧ b 0 ≤ 1 ∧
      L / 2 * (‖xStar - smoothFgmV L gradf b B x₀ 0‖ ^ 2 -
          ‖xStar - smoothFgmV L gradf b B x₀ 1‖ ^ 2) <
        smoothFgmPotential L f gradf a b B x₀ xStar 1 -
          smoothFgmPotential L f gradf a b B x₀ xStar 0 := by
  intro L f gradf xStar x₀ B b a
  have hd : ∀ x : EuclideanSpace ℝ (Fin n), HasFDerivAt f (innerSL ℝ (gradf x)) x := fun x ↦ by
    refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 16 : ℝ)).congr_fderiv ?_
    ext v
    simp only [gradf, smul_apply, innerSL_apply_apply, real_inner_smul_left,
      nsmul_eq_mul, smul_eq_mul]
    ring
  have hf : IsSmoothConvex L f gradf := by
    refine ⟨by norm_num [L], hd, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have hid : f y - (f x + ⟪gradf x, y - x⟫_ℝ) = (1 / 16) * ‖y - x‖ ^ 2 := by
        dsimp only [f, gradf]
        rw [norm_sub_sq_real, real_inner_smul_left, inner_sub_right, real_inner_comm y x,
          real_inner_self_eq_norm_sq]
        ring
      have hnn : 0 ≤ (1 / 16 : ℝ) * ‖y - x‖ ^ 2 := by positivity
      linarith
    · have hid : f y - (f x + ⟪gradf x, y - x⟫_ℝ) = (1 / 16) * ‖y - x‖ ^ 2 := by
        dsimp only [f, gradf]
        rw [norm_sub_sq_real, real_inner_smul_left, inner_sub_right, real_inner_comm y x,
          real_inner_self_eq_norm_sq]
        ring
      dsimp only [L]
      nlinarith [sq_nonneg ‖y - x‖]
  have hmin : IsMinOn f univ xStar := by
    intro y _
    simp only [Set.mem_ofPred_eq]
    dsimp only [f, xStar]
    rw [norm_zero, zero_pow two_ne_zero, mul_zero]
    positivity
  have hB_pos : ∀ k, 0 < B k := fun k ↦ by
    cases k with
    | zero => norm_num [B]
    | succ m =>
        simp only [B, Nat.succ_ne_zero, ↓reduceIte]
        positivity
  have hB_mono : StrictMono B := strictMono_nat_of_lt_succ fun k ↦ by
    cases k with
    | zero =>
        dsimp only [B]
        norm_num
    | succ m =>
        simp only [B, Nat.succ_ne_zero, ↓reduceIte]
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by
    dsimp only [a, L]
    linarith [hB_pos k]
  have hb_succ : ∀ k, b (k + 1) = B (k + 1) - B k := fun k ↦ by
    cases k with
    | zero =>
        dsimp only [b, B]
        norm_num
    | succ m =>
        simp only [b, B, Nat.succ_ne_zero, ↓reduceIte]
        push_cast
        ring
  have hb_nonneg : ∀ k, 0 ≤ b (k + 1) := fun k ↦ by
    simp only [b, Nat.succ_ne_zero, ↓reduceIte]
    positivity
  have ha_le : ∀ k, a k ≤ B k / (2 * L) := fun k ↦ le_rfl
  have hb_sq_le : ∀ k, b (k + 1) ^ 2 ≤ B (k + 1) := fun k ↦ by
    simp only [b, B, Nat.succ_ne_zero, ↓reduceIte]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hb0 : b 0 = B 0 := by norm_num [b, B]
  have hb0_le : b 0 ≤ 1 := by norm_num [b]
  have hx₀_norm : ‖x₀‖ = 1 := by
    simp [x₀, PiLp.norm_single]
  have hv0 : smoothFgmV L gradf b B x₀ 0 = x₀ := smoothFgmV_zero L gradf b B x₀
  have hv1 : smoothFgmV L gradf b B x₀ 1 = (31 / 32 : ℝ) • x₀ := by
    rw [smoothFgmV_succ, smoothFgmV_zero, smoothFgmX_zero]
    have hb0_eq : b 0 = 1 / 4 := by norm_num [b]
    have hL_eq : L = 1 := rfl
    have hg0 : gradf x₀ = (1 / 8 : ℝ) • x₀ := rfl
    rw [hb0_eq, hL_eq, hg0, smul_smul]
    module
  have hx1 : smoothFgmX L gradf b B x₀ 1 = (121 / 128 : ℝ) • x₀ := by
    rw [smoothFgmX_succ, smoothFgmX_zero, hv1]
    have hB0_eq : B 0 = 1 / 4 := by norm_num [B]
    have hB1_eq : B 1 = 1 := by norm_num [B]
    have hb1_eq : b 1 = 3 / 4 := by norm_num [b]
    have hL_eq : L = 1 := rfl
    have hg0 : gradf x₀ = (1 / 8 : ℝ) • x₀ := rfl
    rw [hB0_eq, hB1_eq, hb1_eq, hL_eq, hg0]
    module
  have hlhs_val :
      L / 2 * (‖xStar - smoothFgmV L gradf b B x₀ 0‖ ^ 2 -
          ‖xStar - smoothFgmV L gradf b B x₀ 1‖ ^ 2) = 63 / 2048 := by
    rw [hv0, hv1]
    dsimp only [xStar, L]
    rw [zero_sub, zero_sub, norm_neg, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num),
      hx₀_norm]
    norm_num
  have hrhs_val :
      smoothFgmPotential L f gradf a b B x₀ xStar 1 -
          smoothFgmPotential L f gradf a b B x₀ xStar 0 = 11057 / 262144 := by
    rw [smoothFgmPotential_def, smoothFgmPotential_zero, Finset.sum_range_one, smoothFgmX_zero,
      hx1]
    have ha0_eq : a 0 = 1 / 8 := by norm_num [a, B, L]
    have hB0_eq : B 0 = 1 / 4 := by norm_num [B]
    have hB1_eq : B 1 = 1 := by norm_num [B]
    have hg0_norm : ‖gradf x₀‖ = 1 / 8 := by
      dsimp only [gradf]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hx₀_norm, mul_one]
    have fx0_val : f x₀ = 1 / 16 := by
      dsimp only [f]
      rw [hx₀_norm, one_pow, mul_one]
    have fxStar_val : f xStar = 0 := by
      dsimp only [f, xStar]
      rw [norm_zero, zero_pow two_ne_zero, mul_zero]
    have fx1_val : f ((121 / 128 : ℝ) • x₀) = 14641 / 262144 := by
      dsimp only [f]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hx₀_norm, mul_one]
      norm_num
    rw [ha0_eq, hB0_eq, hB1_eq, hg0_norm, fx0_val, fxStar_val, fx1_val]
    norm_num
  refine ⟨hf, hmin, hB_pos, hB_mono, ha_pos, hb_succ, hb_nonneg, ha_le, hb_sq_le, hb0, hb0_le, ?_⟩
  rw [hlhs_val, hrhs_val]
  norm_num

end CounterexampleAndWitness

/-! ### Euclidean Metric-Projection Reduction of Definition 2.1 -/

section MetricProjectionReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- When $g = \delta_Q$ (`VariationalAnalysis.charIndicator Q`) for a nonempty closed convex subset
`Q ⊆ H` of a real Hilbert space and `0 < t`, the proximal operator
`TauCeti.proximalMap (VariationalAnalysis.charIndicator Q) (Real.toNNReal t) u` coincides with the
Euclidean metric projection `Optimization.metricProj Q u`. -/
theorem proximalMap_charIndicator_eq_metricProj {Q : Set H} {t : ℝ}
    (hQne : Q.Nonempty) (hQcl : IsClosed Q) (hQconv : Convex ℝ Q) (ht : 0 < t) (u : H) :
    TauCeti.proximalMap (VariationalAnalysis.charIndicator Q) (Real.toNNReal t) u =
      Optimization.metricProj Q u := by
  set p := TauCeti.proximalMap (VariationalAnalysis.charIndicator Q) (Real.toNNReal t) u
  set q := Optimization.metricProj Q u
  have hp : p ∈ Q := proximalMap_charIndicator_mem hQne hQcl hQconv ht u
  have hq : q ∈ Q := Optimization.metricProj_mem hQne hQcl hQconv u
  have hmin_p : ‖u - p‖ ≤ ‖u - q‖ :=
    norm_sub_proximalMap_charIndicator_le hQne hQcl hQconv ht u hq
  have hproj_fix : Optimization.metricProj Q (q - (q - u)) = q := by
    have hsub : q - (q - u) = u := by abel
    rw [hsub]
  have hvar_all : ∀ y ∈ Q, 0 ≤ ⟪q - u, y - q⟫_ℝ :=
    ((Optimization.criticality_tfae hQcl hQconv hq (q - u)).out 1 2).mp hproj_fix
  have hvar : 0 ≤ ⟪q - u, p - q⟫_ℝ := hvar_all p hp
  have hexp : ‖u - p‖ ^ 2 = ‖u - q‖ ^ 2 + 2 * ⟪u - q, q - p⟫_ℝ + ‖q - p‖ ^ 2 := by
    have hsplit : u - p = (u - q) + (q - p) := by abel
    rw [hsplit, norm_add_sq_real]
  have hin_symm : ⟪u - q, q - p⟫_ℝ = ⟪q - u, p - q⟫_ℝ := by
    have h1 : u - q = -(q - u) := by abel
    have h2 : q - p = -(p - q) := by abel
    rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]
  have hsq_le : ‖u - p‖ ^ 2 ≤ ‖u - q‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmin_p 2
  have hqp_sq : ‖q - p‖ ^ 2 ≤ 0 := by linarith
  have hqp0 : q - p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hqp_sq (sq_nonneg _)))
  exact (sub_eq_zero.mp hqp0).symm

/-- Specialization of Definition 2.1 to $g = \delta_Q$: for a nonempty closed
convex subset `Q ⊆ H` of a real Hilbert space and `0 < t`, the proximal gradient mapping
`TauCeti.gradMapping gradf (VariationalAnalysis.charIndicator Q) (Real.toNNReal t) x` coincides with
Nesterov's projected gradient mapping `t⁻¹ • (x - Optimization.metricProj Q (x - t • gradf x))`. -/
theorem gradMapping_charIndicator_eq_sub_metricProj (gradf : H → H) {Q : Set H} {t : ℝ}
    (hQne : Q.Nonempty) (hQcl : IsClosed Q) (hQconv : Convex ℝ Q) (ht : 0 < t) (x : H) :
    TauCeti.gradMapping gradf (VariationalAnalysis.charIndicator Q) (Real.toNNReal t) x =
      t⁻¹ • (x - Optimization.metricProj Q (x - t • gradf x)) := by
  have hτ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have hτ_coe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht.le
  rw [TauCeti.gradMapping_of_pos gradf _ hτ x, TauCeti.proxGradStep_def, hτ_coe,
    proximalMap_charIndicator_eq_metricProj hQne hQcl hQconv ht]

end MetricProjectionReduction

end Papers.arxiv_2212_07149
