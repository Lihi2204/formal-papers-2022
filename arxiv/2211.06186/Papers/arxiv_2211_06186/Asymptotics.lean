module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rasulov Xaydar Raupovich, "Qualitative
   analysis of strictly non-Volterra quadratic dynamical systems with continuous time",
   arXiv:2211.06186v2, https://arxiv.org/abs/2211.06186, DOI: https://doi.org/10.46298/cm.10528.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06186.InvariantLines
public import Papers.arxiv_2211_06186.Linearization
public import Papers.arxiv_2211_06186.Reductions

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Global Exponential Convergence on the Simplex and Main Theorem

This module proves global exponential convergence of every trajectory of system `(1)` in
`Dynamics.simplex (Fin 3)` to the interior equilibrium $M_2 = (1/3, 1/3, 1/3)$ and establishes
the main theorem of `CiM-798-Rasulov.tex` (`arXiv:2211.06186v2`, Section 3).

## Main declarations

* `Papers.arxiv_2211_06186.rasulovField_sub_eq_of_sum_eq_one`: exact coordinate-difference
  identity $f_i(x) - f_j(x) = -\frac{3}{2}(1 + x_k)(x_i - x_j)$ on the simplex plane.
* `Papers.arxiv_2211_06186.abs_coord_sub_le_exp_of_mem_simplex`,
  `Papers.arxiv_2211_06186.norm_sub_eqM2_le_exp_of_mem_simplex`,
  `Papers.arxiv_2211_06186.tendsto_eqM2_of_globalForwardODESol_simplex`: uniform exponential
  decay $|x_i(t) - x_j(t)| \le |x_i(0) - x_j(0)| e^{-(3/2)t}$, explicit norm bound
  $\|x(t) - M_2\| \le 2 e^{-(3/2)t}$, and convergence to `eqM2` for every trajectory in
  `Dynamics.simplex (Fin 3)`.
* `Papers.arxiv_2211_06186.rasulov_main_theorem`: the main theorem of Rasulov (2022) combining
  uniqueness of the equilibrium $M_2 = (1/3, 1/3, 1/3)$ on `Dynamics.simplex (Fin 3)`, its
  hyperbolic saddle instability in $\mathbb{R}^3$, off-simplex exponential decay and convergence
  of the closed-form families `(12)` and `(13)`, and uniform exponential convergence of every
  simplex trajectory to `eqM2`.
* `Papers.arxiv_2211_06186.rasulov_intended_domain_witness`: unconditional realization exhibiting
  non-equilibrium simplex initial states and their global forward ODE trajectories.

## Source correspondence

* `CiM-798-Rasulov.tex`, Section 3:
  * Main Theorem: `rasulov_main_theorem`, together with the global simplex exponential convergence
    `abs_coord_sub_le_exp_of_mem_simplex`, `norm_sub_eqM2_le_exp_of_mem_simplex`, and
    `tendsto_eqM2_of_globalForwardODESol_simplex`.
-/

public section

namespace Papers.arxiv_2211_06186

open Filter Function Set
open scoped Topology

/-! ### 1. Global Exponential Convergence on the Standard 2-Simplex -/

section GlobalSimplexConvergence

/-- On the simplex plane `x 0 + x 1 + x 2 = 1`, the difference between distinct coordinates of
`rasulovField x` factors as `-(3 / 2) * (1 + x k) * (x i - x j)`. -/
theorem rasulovField_sub_eq_of_sum_eq_one {x : Fin 3 → ℝ} (hsum : x 0 + x 1 + x 2 = 1) :
    rasulovField x 0 - rasulovField x 1 = -(3 / 2 : ℝ) * (1 + x 2) * (x 0 - x 1) ∧
      rasulovField x 0 - rasulovField x 2 = -(3 / 2 : ℝ) * (1 + x 1) * (x 0 - x 2) ∧
      rasulovField x 1 - rasulovField x 2 = -(3 / 2 : ℝ) * (1 + x 0) * (x 1 - x 2) := by
  have hx2 : x 2 = 1 - x 0 - x 1 := by linarith
  have hx1 : x 1 = 1 - x 0 - x 2 := by linarith
  have hx0 : x 0 = 1 - x 1 - x 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [rasulovField_zero, rasulovField_one, hx2]; ring
  · rw [rasulovField_zero, rasulovField_two, hx1]; ring
  · rw [rasulovField_one, rasulovField_two, hx0]; ring

private lemma abs_sub_le_exp_of_deriv_factor {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0))
    (hdu : ∀ t ≥ 0, HasDerivWithinAt u (w t * u t) (Ici 0) t)
    (hw : ∀ t ≥ 0, w t ≤ -(3 / 2 : ℝ)) (t : ℝ) (ht : 0 ≤ t) :
    (u t) ^ 2 ≤ (u 0) ^ 2 * Real.exp (-3 * t) := by
  have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 3)
    (V := fun s ↦ u s ^ 2) (V' := fun s ↦ 2 * u s * (w s * u s))
    (hu.pow 2)
    (fun s hs ↦ by
      have hd := (hdu s hs).mono (Set.Ici_subset_Ici.mpr hs)
      simpa only [sq] using (hd.fun_mul hd).congr_deriv
        (show (w s * u s) * u s + u s * (w s * u s) = 2 * u s * (w s * u s) by ring))
    (fun s hs ↦ by
      have hws := hw s hs
      nlinarith [sq_nonneg (u s)])
    ht
  simpa only [sub_zero] using h

/-- Along any global forward ODE solution `x` of `rasulovField` starting in
`Dynamics.simplex (Fin 3)`, the pairwise coordinate differences decay exponentially at rate at
least `3 / 2`. -/
theorem abs_coord_sub_le_exp_of_mem_simplex {x₀ : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsGlobalForwardODESol rasulovField Set.univ x₀ x)
    (hx₀ : x₀ ∈ Dynamics.simplex (Fin 3)) {t : ℝ} (ht : 0 ≤ t) :
    |x t 0 - x t 1| ≤ |x 0 0 - x 0 1| * Real.exp (-(3 / 2 : ℝ) * t) ∧
      |x t 0 - x t 2| ≤ |x 0 0 - x 0 2| * Real.exp (-(3 / 2 : ℝ) * t) ∧
      |x t 1 - x t 2| ≤ |x 0 1 - x 0 2| * Real.exp (-(3 / 2 : ℝ) * t) := by
  have hx' : ODE.IsGlobalForwardODESol rasulovField Set.univ (x 0) x := by
    rwa [hx.apply_zero]
  have hmem : ∀ s ≥ 0, x s ∈ Dynamics.simplex (Fin 3) := fun s hs ↦
    isPositivelyInvariant_simplex x hx' (by rwa [hx.apply_zero]) s hs
  have hxi_cont : ∀ i : Fin 3, ContinuousOn (fun s ↦ x s i) (Ici 0) :=
    fun i ↦ continuousOn_pi.mp hx.continuousOn i
  have hxi_deriv : ∀ (i : Fin 3) (s : ℝ), 0 ≤ s →
      HasDerivWithinAt (fun r ↦ x r i) (rasulovField (x s) i) (Ici 0) s :=
    fun i s hs ↦ hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt hs) i
  have hdecay : ∀ (u w : ℝ → ℝ), ContinuousOn u (Ici 0) →
      (∀ s ≥ 0, HasDerivWithinAt u (w s * u s) (Ici 0) s) →
      (∀ s ≥ 0, w s ≤ -(3 / 2 : ℝ)) →
      |u t| ≤ |u 0| * Real.exp (-(3 / 2 : ℝ) * t) := by
    intro u w huc hdu hw
    have hsq := abs_sub_le_exp_of_deriv_factor huc hdu hw t ht
    have hsq' : |u t| ^ 2 ≤ (|u 0| * Real.exp (-(3 / 2 : ℝ) * t)) ^ 2 := by
      rw [sq_abs, mul_pow, sq_abs, ← Real.exp_nat_mul]
      have hexp_eq : Real.exp ((2 : ℕ) * (-(3 / 2 : ℝ) * t)) = Real.exp (-3 * t) := by
        congr 1; push_cast; ring
      rwa [hexp_eq]
    exact le_of_sq_le_sq hsq' (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  refine ⟨?_, ?_, ?_⟩
  · refine hdecay (fun s ↦ x s 0 - x s 1) (fun s ↦ -(3 / 2 : ℝ) * (1 + x s 2))
      ((hxi_cont 0).sub (hxi_cont 1)) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hsum := (mem_simplex_fin_three.mp (hmem s hs)).2.2.2
      exact ((hxi_deriv 0 s hs).sub (hxi_deriv 1 s hs)).congr_deriv
        (rasulovField_sub_eq_of_sum_eq_one hsum).1
    · have hx2 := (mem_simplex_fin_three.mp (hmem s hs)).2.2.1
      linarith
  · refine hdecay (fun s ↦ x s 0 - x s 2) (fun s ↦ -(3 / 2 : ℝ) * (1 + x s 1))
      ((hxi_cont 0).sub (hxi_cont 2)) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hsum := (mem_simplex_fin_three.mp (hmem s hs)).2.2.2
      exact ((hxi_deriv 0 s hs).sub (hxi_deriv 2 s hs)).congr_deriv
        (rasulovField_sub_eq_of_sum_eq_one hsum).2.1
    · have hx1 := (mem_simplex_fin_three.mp (hmem s hs)).2.1
      linarith
  · refine hdecay (fun s ↦ x s 1 - x s 2) (fun s ↦ -(3 / 2 : ℝ) * (1 + x s 0))
      ((hxi_cont 1).sub (hxi_cont 2)) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hsum := (mem_simplex_fin_three.mp (hmem s hs)).2.2.2
      exact ((hxi_deriv 1 s hs).sub (hxi_deriv 2 s hs)).congr_deriv
        (rasulovField_sub_eq_of_sum_eq_one hsum).2.2
    · have hx0 := (mem_simplex_fin_three.mp (hmem s hs)).1
      linarith

/-- Quantitative exponential convergence bound `‖x t - eqM2‖ ≤ 2 * exp (-(3 / 2) * t)` for all
`t ≥ 0` along any global forward ODE solution `x` of `rasulovField` starting in
`Dynamics.simplex (Fin 3)`. -/
theorem norm_sub_eqM2_le_exp_of_mem_simplex {x₀ : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsGlobalForwardODESol rasulovField Set.univ x₀ x)
    (hx₀ : x₀ ∈ Dynamics.simplex (Fin 3)) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - eqM2‖ ≤ 2 * Real.exp (-(3 / 2 : ℝ) * t) := by
  have hx' : ODE.IsGlobalForwardODESol rasulovField Set.univ (x 0) x := by
    rwa [hx.apply_zero]
  have hmem : x t ∈ Dynamics.simplex (Fin 3) :=
    isPositivelyInvariant_simplex x hx' (by rwa [hx.apply_zero]) t ht
  have hsum := (mem_simplex_fin_three.mp hmem).2.2.2
  obtain ⟨h01, h02, h12⟩ := abs_coord_sub_le_exp_of_mem_simplex hx hx₀ ht
  have h0_le : |x 0 0 - x 0 1| ≤ 1 := by
    rw [hx.apply_zero]
    obtain ⟨a0, a1, _, as⟩ := mem_simplex_fin_three.mp hx₀
    rw [abs_le]; constructor <;> linarith
  have h1_le : |x 0 0 - x 0 2| ≤ 1 := by
    rw [hx.apply_zero]
    obtain ⟨a0, _, a2, as⟩ := mem_simplex_fin_three.mp hx₀
    rw [abs_le]; constructor <;> linarith
  have h2_le : |x 0 1 - x 0 2| ≤ 1 := by
    rw [hx.apply_zero]
    obtain ⟨_, a1, a2, as⟩ := mem_simplex_fin_three.mp hx₀
    rw [abs_le]; constructor <;> linarith
  have hexp_pos : 0 < Real.exp (-(3 / 2 : ℝ) * t) := Real.exp_pos _
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) hexp_pos.le)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, eqM2_apply]
  fin_cases i
  · change |x t 0 - 1 / 3| ≤ 2 * Real.exp (-(3 / 2 : ℝ) * t)
    have hrepr : x t 0 - 1 / 3 = ((x t 0 - x t 1) + (x t 0 - x t 2)) / 3 := by linarith
    rw [hrepr, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have htri := abs_add_le (x t 0 - x t 1) (x t 0 - x t 2)
    nlinarith
  · change |x t 1 - 1 / 3| ≤ 2 * Real.exp (-(3 / 2 : ℝ) * t)
    have hrepr : x t 1 - 1 / 3 = ((x t 1 - x t 2) - (x t 0 - x t 1)) / 3 := by linarith
    rw [hrepr, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have htri := abs_sub (x t 1 - x t 2) (x t 0 - x t 1)
    nlinarith
  · change |x t 2 - 1 / 3| ≤ 2 * Real.exp (-(3 / 2 : ℝ) * t)
    have hrepr : x t 2 - 1 / 3 = -((x t 0 - x t 2) + (x t 1 - x t 2)) / 3 := by linarith
    rw [hrepr, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have htri := abs_add_le (x t 0 - x t 2) (x t 1 - x t 2)
    nlinarith

/-- Every global forward ODE solution of `rasulovField` starting in `Dynamics.simplex (Fin 3)`
converges exponentially fast to `eqM2 = (1/3, 1/3, 1/3)` as `t → +∞`. -/
theorem tendsto_eqM2_of_globalForwardODESol_simplex {x₀ : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsGlobalForwardODESol rasulovField Set.univ x₀ x)
    (hx₀ : x₀ ∈ Dynamics.simplex (Fin 3)) :
    Tendsto x atTop (𝓝 eqM2) := by
  have hdec : Tendsto (fun t : ℝ ↦ Real.exp (-(3 / 2 : ℝ) * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hdec.const_mul (2 : ℝ))
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact norm_sub_eqM2_le_exp_of_mem_simplex hx hx₀ ht

end GlobalSimplexConvergence

/-! ### 2. Main Theorem (Rasulov 2022, Section 3, Theorem) and Non-Vacuity Witness -/

section MainTheorem

/-- **Main Theorem** (`CiM-798-Rasulov.tex`, Section 3):
1. On the standard 2-simplex `Dynamics.simplex (Fin 3)`, `eqM2 = (1/3, 1/3, 1/3)` is the unique
   equilibrium of system `(1)`.
2. In the ambient space `ℝ³`, `eqM2` is a hyperbolic saddle (`ODE.IsHyperbolicSaddle rasulovField
   eqM2` and `¬ ODE.IsLyapunovStable rasulovField eqM2`).
3. Both closed-form families `(12)` and `(13)` of system `(10)` decay exponentially toward the
   simplex at rate `1` and converge to `eqM2` as `t → +∞`, and every global forward trajectory
   of system `(1)` starting in `Dynamics.simplex (Fin 3)` converges exponentially to `eqM2` with
   `‖x(t) - eqM2‖ ≤ 2 e^{-(3/2)t}`. -/
theorem rasulov_main_theorem :
    (∀ x : Fin 3 → ℝ, (x ∈ Dynamics.simplex (Fin 3) ∧ rasulovField x = 0) ↔ x = eqM2) ∧
      ODE.IsHyperbolicSaddle rasulovField eqM2 ∧
      ¬ ODE.IsLyapunovStable rasulovField eqM2 ∧
      (∀ C C₂ t : ℝ,
        ‖invariantLineSolLower C C₂ t - invariantLineSolLower C 0 t‖ =
          |C₂| * Real.exp (-t)) ∧
      (∀ C C₃ t : ℝ,
        ‖invariantLineSolUpper C C₃ t - invariantLineSolUpper C 0 t‖ =
          |C₃| * Real.exp (-t)) ∧
      (∀ C C₂ : ℝ, Tendsto (invariantLineSolLower C C₂) atTop (𝓝 eqM2)) ∧
      (∀ C C₃ : ℝ, Tendsto (invariantLineSolUpper C C₃) atTop (𝓝 eqM2)) ∧
      (∀ (x₀ : Fin 3 → ℝ) (x : ℝ → Fin 3 → ℝ),
        ODE.IsGlobalForwardODESol rasulovField Set.univ x₀ x →
        x₀ ∈ Dynamics.simplex (Fin 3) →
          (∀ t ≥ 0, ‖x t - eqM2‖ ≤ 2 * Real.exp (-(3 / 2 : ℝ) * t)) ∧
            Tendsto x atTop (𝓝 eqM2)) :=
  ⟨rasulovField_eq_zero_and_mem_simplex_iff,
    isHyperbolicSaddle_rasulovField_eqM2,
    not_isLyapunovStable_rasulovField_eqM2,
    norm_invariantLineSolLower_sub_simplex_eq,
    norm_invariantLineSolUpper_sub_simplex_eq,
    fun C C₂ ↦ (tendsto_invariantLineSol_atTop C C₂ 0).1,
    fun C C₃ ↦ (tendsto_invariantLineSol_atTop C 0 C₃).2,
    fun _ _ hx hx₀ ↦
      ⟨fun _ ht ↦ norm_sub_eqM2_le_exp_of_mem_simplex hx hx₀ ht,
        tendsto_eqM2_of_globalForwardODESol_simplex hx hx₀⟩⟩

/-- Unconditional non-vacuity witness on `Dynamics.simplex (Fin 3)`: at the non-equilibrium
initial states `![1 / 2, 1 / 4, 1 / 4]` and `![1 / 5, 2 / 5, 2 / 5]`, global forward ODE
solutions of `rasulovField` exist, remain in `Dynamics.simplex (Fin 3)`, coincide on `[0, +∞)`
with the closed-form trajectories `invariantLineSolLower (1 / 5) 0` and
`invariantLineSolUpper (1 / 7) 0`, and converge exponentially to `eqM2`. -/
theorem rasulov_intended_domain_witness :
    (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) ∈ Dynamics.simplex (Fin 3) ∧
      (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) ≠ eqM2 ∧
      (![1 / 5, 2 / 5, 2 / 5] : Fin 3 → ℝ) ∈ Dynamics.simplex (Fin 3) ∧
      (![1 / 5, 2 / 5, 2 / 5] : Fin 3 → ℝ) ≠ eqM2 ∧
      (∃ x : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol rasulovField Set.univ ![1 / 2, 1 / 4, 1 / 4] x ∧
          (∀ t ≥ 0, x t ∈ Dynamics.simplex (Fin 3)) ∧
          Set.EqOn x (invariantLineSolLower (1 / 5) 0) (Set.Ici 0) ∧
          (∀ t ≥ 0, ‖x t - eqM2‖ ≤ 2 * Real.exp (-(3 / 2 : ℝ) * t)) ∧
          Tendsto x atTop (𝓝 eqM2)) ∧
      (∃ y : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol rasulovField Set.univ ![1 / 5, 2 / 5, 2 / 5] y ∧
          (∀ t ≥ 0, y t ∈ Dynamics.simplex (Fin 3)) ∧
          Set.EqOn y (invariantLineSolUpper (1 / 7) 0) (Set.Ici 0) ∧
          (∀ t ≥ 0, ‖y t - eqM2‖ ≤ 2 * Real.exp (-(3 / 2 : ℝ) * t)) ∧
          Tendsto y atTop (𝓝 eqM2)) := by
  have hp1_mem : (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) ∈ Dynamics.simplex (Fin 3) := by
    rw [mem_simplex_fin_three]
    norm_num
  have hp1_ne : (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) ≠ eqM2 := by
    intro h
    have h0 := congrFun h 0
    norm_num [eqM2_apply] at h0
  have hp2_mem : (![1 / 5, 2 / 5, 2 / 5] : Fin 3 → ℝ) ∈ Dynamics.simplex (Fin 3) := by
    rw [mem_simplex_fin_three]
    norm_num
  have hp2_ne : (![1 / 5, 2 / 5, 2 / 5] : Fin 3 → ℝ) ≠ eqM2 := by
    intro h
    have h0 := congrFun h 0
    norm_num [eqM2_apply] at h0
  have hx_sol : ODE.IsGlobalForwardODESol rasulovField Set.univ ![1 / 2, 1 / 4, 1 / 4]
      (invariantLineSolLower (1 / 5) 0) :=
    ODE.isGlobalForwardODESol_iff.mpr
      ⟨invariantLineSol_benchmarks.1, fun _ _ ↦ Set.mem_univ _, fun t ht ↦
        (invariantLineSolLower_mem_simplex (by norm_num) (by norm_num) ht).2.2.2.hasDerivWithinAt⟩
  have hy_sol : ODE.IsGlobalForwardODESol rasulovField Set.univ ![1 / 5, 2 / 5, 2 / 5]
      (invariantLineSolUpper (1 / 7) 0) :=
    ODE.isGlobalForwardODESol_iff.mpr
      ⟨invariantLineSol_benchmarks.2, fun _ _ ↦ Set.mem_univ _, fun t ht ↦
        (invariantLineSolUpper_mem_simplex (by norm_num) (by norm_num) ht).2.2.2.hasDerivWithinAt⟩
  refine ⟨hp1_mem, hp1_ne, hp2_mem, hp2_ne, ?_, ?_⟩
  · refine ⟨invariantLineSolLower (1 / 5) 0, hx_sol, ?_, Set.eqOn_refl _ _, ?_, ?_⟩
    · exact fun t ht ↦ (invariantLineSolLower_mem_simplex (by norm_num) (by norm_num) ht).1
    · exact fun _ ht ↦ norm_sub_eqM2_le_exp_of_mem_simplex hx_sol hp1_mem ht
    · exact tendsto_eqM2_of_globalForwardODESol_simplex hx_sol hp1_mem
  · refine ⟨invariantLineSolUpper (1 / 7) 0, hy_sol, ?_, Set.eqOn_refl _ _, ?_, ?_⟩
    · exact fun t ht ↦ (invariantLineSolUpper_mem_simplex (by norm_num) (by norm_num) ht).1
    · exact fun _ ht ↦ norm_sub_eqM2_le_exp_of_mem_simplex hy_sol hp2_mem ht
    · exact tendsto_eqM2_of_globalForwardODESol_simplex hy_sol hp2_mem

end MainTheorem

end Papers.arxiv_2211_06186
