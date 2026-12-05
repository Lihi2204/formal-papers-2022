/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Nico Michele Schiavone,
   "Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces
   techniques", arXiv:2211.11377v1, https://arxiv.org/abs/2211.11377, DOI:
   https://doi.org/10.1007/s00028-023-00918-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LiZhouBlowup
public import Papers.arxiv_2211_11377.EulerSystem
public import Papers.arxiv_2211_11377.TestFunction

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2211.11377v1`

Collects machine-checked counterexamples witnessing the statement discrepancies documented in
`README.md#formalization-notes` for Ning-An Lai and Nico Michele Schiavone,
*Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces techniques*
(`arXiv:2211.11377v1`, `20221121_LaiSchiavone.tex`), each
instantiated on genuine carriers satisfying all standing assumptions of the paper:

1. **Initial density perturbation support (Equation (1.2), line 1108)**:
   `errata_data_support_counterexample` exhibits a smooth compactly supported perturbation of
   $\rho_0 - \overline{\rho}$ (namely $\rho_0 \equiv 1$ for $\overline{\rho} = 1$, $u_0 \equiv 0$,
   so $\mathrm{supp}(\rho_0 - \overline{\rho}) = \emptyset \subseteq \{|x| \le 1\}$) together with
   its exact classical $C^1$ positive-density solution $\rho \equiv 1 + \varepsilon$, $u \equiv 0$
   to Equation (1.1) ($\varepsilon > 0$), showing that $\rho(t, x) - 1 = \varepsilon \neq 0$ outside
   $\{|x| \le 1 + t\}$, contrary to Equation (3.2). Note that $\rho_0 \equiv 1 \notin
   C_0^\infty(\mathbb{R}^n)$ when $n \ge 1$; moreover,
   `errata_data_compact_support_incompatibility` shows that for $\overline{\rho} > 0$, no function
   $\rho_0 \in C_0^\infty(\mathbb{R}^n)$ can satisfy $\mathrm{supp}(\rho_0 - \overline{\rho})
   \subseteq \{|x| \le R\}$, because $\rho_0(x) = 0$ outside a compact set forces
   $\rho_0(x) - \overline{\rho} = -\overline{\rho} \neq 0$ for large $|x|$.
2. **Endpoint $b = 0$ in the ball integral bound (Equation (5.4), lines 1847–1850)**:
   `errata_intpsi_zero_exponent_counterexample` refutes the upper bound
   $\int_{|x| \le 1 + t} \psi(t, x)^0 \, dx \lesssim \langle t \rangle^{n - 1}$ for every
   $n \in \{1, 2, 3\}$, since $\int_{|x| \le 1 + t} 1 \, dx = \omega_n (1 + t)^n$ grows strictly
   faster than $\langle t \rangle^{n - 1}$ as $t \to +\infty$.
3. **Subsolution nonnegativity in the second-order comparison lemma (Lemma 5,
   lines 2523–2553)**: `errata_comparison_subsolution_sign_counterexample` constructs smooth
   functions $h, k \colon [0, \infty) \to \mathbb{R}$ (`h(t) = -1/4 + 2 t^2 - 2 t^3`, `k(t) = 0`)
   and $N(p) = p^2$ (`N(p) > 0` and `N'(p) > 0` for all `p > 0`) with $a \equiv 1 > 0$,
   $b \equiv 2000 > 0$, $h(0) < k(0)$, $h'(0) \le k'(0)$, and
   $a(t) h''(t) + h'(t) \le b(t) N(h(t))$, $a(t) k''(t) + k'(t) \ge b(t) N(k(t))$ for **all**
   $t \ge 0$, yet $h'(3/5) = 6/25 > 0 = k'(3/5)$.

## Main declarations

* `Papers.arxiv_2211_11377.errata_data_compact_support_incompatibility`
* `Papers.arxiv_2211_11377.errata_data_support_counterexample`
* `Papers.arxiv_2211_11377.errata_intpsi_zero_exponent_counterexample`
* `Papers.arxiv_2211_11377.errata_comparison_subsolution_sign_counterexample`

## Source correspondence

* Equation (1.2) (lines 1105–1109) vs Equation (1.1c) (line 1098) and
  Equation (3.2) (line 1437): `errata_data_compact_support_incompatibility`,
  `errata_data_support_counterexample`.
* Equation (5.4) (lines 1847–1850): `errata_intpsi_zero_exponent_counterexample`.
* Lemma 5 (lines 2523–2553):
  `errata_comparison_subsolution_sign_counterexample`.
-/

@[expose] public noncomputable section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2211_11377

/-- **Discrepancy 1a (Equation (1.2), lines 1105–1109)**: for `n ≥ 1` and `rhoBar > 0`, no
compactly supported function `ρ₀ : ℝ^n → ℝ` (`HasCompactSupport ρ₀`) can satisfy
`∀ x, R < ‖x‖ → ρ₀ x - rhoBar = 0`, because outside `tsupport ρ₀` and `{‖x‖ ≤ R}` one has
`ρ₀ x = 0` whereas `ρ₀ x - rhoBar = -rhoBar ≠ 0`. This confirms that Equation (1.2) is a typo for
`supp ρ₀ ⊆ {|x| ≤ R}`. -/
theorem errata_data_compact_support_incompatibility {n : ℕ} (hn : 0 < n) {rhoBar R : ℝ}
    (hρ : 0 < rhoBar) (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (hcpt : HasCompactSupport ρ₀) :
    ¬ ∀ x : EuclideanSpace ℝ (Fin n), R < ‖x‖ → ρ₀ x - rhoBar = 0 := by
  intro hsub
  obtain ⟨B, hB⟩ := hcpt.isCompact.isBounded.exists_norm_le
  let r : ℝ := max R (max B 0) + 1
  have hr_pos : 0 < r := by linarith [le_max_right R (max B 0), le_max_right B 0]
  let x : EuclideanSpace ℝ (Fin n) := r • EuclideanSpace.single ⟨0, hn⟩ 1
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
      abs_of_pos hr_pos]
  have hxR : R < ‖x‖ := by
    rw [hx_norm]; linarith [le_max_left R (max B 0)]
  have hxB : x ∉ tsupport ρ₀ := fun hmem ↦ by
    have hle := hB x hmem
    rw [hx_norm] at hle
    linarith [le_max_right R (max B 0), le_max_left B 0]
  have h0 : ρ₀ x = 0 := image_eq_zero_of_notMem_tsupport hxB
  linarith [hsub x hxR]

/-- **Discrepancy 1b (Equation (1.2) vs Equation (3.2), lines 1108 & 1437)**: if one instead
drops `HasCompactSupport ρ₀` and imposes Equation (1.2) literally (`ρ₀ x - 1 = 0` for `‖x‖ > 1`),
then `ρ₀ ≡ 1`, `u₀ ≡ 0` yields the classical `C^1` solution `ρ ≡ 1 + ε`, `u ≡ 0` to Equation (1.1)
violating Equation (3.2) (`ρ(t, x) - 1 ≠ 0` outside `{‖x‖ ≤ 1 + t}`). -/
theorem errata_data_support_counterexample {n : ℕ} (hn : 0 < n) {γ μ lam ε T : ℝ}
    (hε : 0 < ε) (hT : 0 < T) :
    let ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 1
    let u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun _ ↦ 0
    (∀ x, 1 < ‖x‖ → ρ₀ x - 1 = 0 ∧ u₀ x = 0) ∧
      IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ (fun _ _ ↦ 1 + ε) (fun _ _ ↦ 0) ∧
      (∀ t ∈ Ico 0 T, ∃ x : EuclideanSpace ℝ (Fin n), 1 + t < ‖x‖ ∧ (1 + ε : ℝ) ≠ 1) :=
  supp_rho0_sub_one_counterexample hε.ne' (by linarith) hT hn

/-- **Discrepancy 2 (Equation (5.4), lines 1847–1850)**: for every spatial dimension
`n ∈ {1, 2, 3}`, at the endpoint `b = 0` of `b ∈ [0, 2]` the upper bound
`∫_{|x| ≤ 1 + t} ψ(t, x)^0 dx ≤ c₂ (1 + t²)^{(n - 1)/2}` fails. -/
theorem errata_intpsi_zero_exponent_counterexample {n : ℕ} (hn : n ∈ ({1, 2, 3} : Set ℕ)) :
    ¬ ∃ c₂ : ℝ, ∀ t : ℝ, 0 ≤ t →
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 + t),
        (yzTestPsi n t x) ^ (0 : ℝ) ≤
        c₂ * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - (0 : ℝ))) := by
  have hn_pos : 0 < n := by rcases hn with rfl | rfl | rfl <;> omega
  exact not_integral_ball_yzTestPsi_rpow_zero_le hn_pos one_pos

/-- **Discrepancy 3 (Lemma 5, lines 2523–2553)**: on the full half-line `[0, ∞)`,
without the tacit hypothesis `0 ≤ h(t)` on the subsolution `h`, Lemma 5 fails:
with `a(t) = 1 > 0`, `b(t) = 2000 > 0`, `N(p) = p ^ 2` (`N(p) > 0` and `N'(p) = 2 p > 0` for all
`p > 0`), `h(t) = -1 / 4 + 2 * t ^ 2 - 2 * t ^ 3`, and `k(t) = 0`, all stated hypotheses hold on
`[0, ∞)` (`k(0) = 0 > -1/4 = h(0)` and `k'(0) = 0 ≥ 0 = h'(0)`), yet `h'(3 / 5) = 6 / 25 > 0 =
k'(3 / 5)`. -/
theorem errata_comparison_subsolution_sign_counterexample :
    let a : ℝ → ℝ := fun _ ↦ 1
    let b : ℝ → ℝ := fun _ ↦ 2000
    let N : ℝ → ℝ := fun p ↦ p ^ 2
    let h : ℝ → ℝ := fun t ↦ -1 / 4 + 2 * t ^ 2 - 2 * t ^ 3
    let h' : ℝ → ℝ := fun t ↦ 4 * t - 6 * t ^ 2
    let h'' : ℝ → ℝ := fun t ↦ 4 - 12 * t
    let k : ℝ → ℝ := fun _ ↦ 0
    (∀ t ≥ 0, 0 < a t ∧ 0 < b t) ∧
      (∀ p > 0, 0 < N p ∧ HasDerivAt N (2 * p) p ∧ 0 < 2 * p) ∧
      (∀ t : ℝ, HasDerivAt h (h' t) t ∧ HasDerivAt h' (h'' t) t ∧ HasDerivAt k 0 t) ∧
      (∀ t ≥ 0, a t * h'' t + h' t ≤ b t * N (h t) ∧ b t * N (k t) ≤ a t * 0 + 0) ∧
      (h 0 < k 0 ∧ h' 0 ≤ 0) ∧
      (0 : ℝ) < 3 / 5 ∧ ¬ (h' (3 / 5) < 0) := by
  intro a b N h h' h'' k
  refine ⟨fun _ _ ↦ ⟨zero_lt_one, by norm_num⟩,
    fun p hp ↦ ⟨sq_pos_of_pos hp, by simpa using hasDerivAt_pow 2 p, by linarith⟩,
    fun t ↦ ⟨?_, ?_, hasDerivAt_const t 0⟩,
    fun t ht ↦ ⟨?_, by simp [N, k]⟩,
    ⟨by norm_num [h, k], by norm_num [h']⟩,
    by norm_num, by norm_num [h']⟩
  · exact (((((hasDerivAt_pow 2 t).const_mul 2).const_add (-1 / 4)).sub
      ((hasDerivAt_pow 3 t).const_mul 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [h, Pi.sub_apply])).congr_deriv
      (by norm_num; ring)
  · exact ((((hasDerivAt_id t).const_mul 4).sub
      ((hasDerivAt_pow 2 t).const_mul 6)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [h', Pi.sub_apply, id_eq])).congr_deriv
      (by norm_num; ring)
  · simp only [a, b, N, h, h', h'', one_mul]
    rcases le_or_gt (2 / 5 : ℝ) t with ht_ge | ht_lt
    · exact (by nlinarith [ht_ge] : 4 - 12 * t + (4 * t - 6 * t ^ 2) ≤ 0).trans
        (mul_nonneg (by norm_num) (sq_nonneg _))
    · have hle : 2 * t ^ 2 - 2 * t ^ 3 ≤ 24 / 125 := by
        have hfact : 24 / 125 - (2 * t ^ 2 - 2 * t ^ 3) =
            (2 / 5 - t) * (12 / 25 + 6 / 5 * t - 2 * t ^ 2) := by ring
        linarith [mul_nonneg (by linarith : 0 ≤ 2 / 5 - t)
          (by nlinarith [ht, ht_lt] : 0 ≤ 12 / 25 + 6 / 5 * t - 2 * t ^ 2)]
      have hneg : -1 / 4 + 2 * t ^ 2 - 2 * t ^ 3 ≤ -29 / 500 := by linarith
      have hsq : (29 / 500 : ℝ) ^ 2 ≤ (-1 / 4 + 2 * t ^ 2 - 2 * t ^ 3) ^ 2 := by nlinarith
      nlinarith [ht]

end Papers.arxiv_2211_11377

end
