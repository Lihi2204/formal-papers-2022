module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import Papers.arxiv_2207_09116.BackgroundFlow
public import Papers.arxiv_2207_09116.ClassicalSystems
public import Papers.arxiv_2207_09116.CornerCompatibility
public import Papers.arxiv_2207_09116.PeriodicCauchySolver
public import Papers.arxiv_2207_09116.PeriodicEnergyNorms
public import Papers.arxiv_2207_09116.PeriodicExtension
public import Papers.arxiv_2207_09116.PeriodicSobolev
public import Papers.arxiv_2207_09116.PeriodicSobolevBridge
public import Papers.arxiv_2207_09116.PeriodicUniqueness
public import Papers.arxiv_2207_09116.PerturbationRhs
public import Papers.arxiv_2207_09116.SpacetimeCalculus
public import Papers.arxiv_2207_09116.Thermodynamics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Perturbation Initial-Boundary Value Problem Solver and Corner Compatibility Counterexample

Well-posedness of the finite-horizon supersonic perturbation initial-boundary value problem on
`[0, T₁] × [0, L]` in `C([0, L]; H²(0, T₁)) ∩ C¹([0, L]; H¹(0, T₁))` via Hermite
$Q$-periodization and characteristic domain-of-dependence vanishing, together with the
spacetime $BC^1$ bridge and the sharp corner-compatibility counterexample for
`arXiv:2207.09116v1`.

## Main declarations

- `Papers.arxiv_2207_09116.isAdmissibleForcing_nsmul_period`: stability of
  `IsAdmissibleForcing` under positive integer multiples `k * P` of the forcing period.
- `Papers.arxiv_2207_09116.lowerOrder_circleToWkp2OnL`: commutation of
  `TauCeti.Wkp.lowerOrder 1` with interval Sobolev restriction `circleToWkp2OnL` and
  `circleToW1pOnL`.
- `Papers.arxiv_2207_09116.memBC1On_rect_of_periodic_slice_solution`: spacetime $BC^1$
  regularity and `c1NormOn` linear estimate on bounded rectangles from periodic $H^2$ spatial
  slices.
- `Papers.arxiv_2207_09116.initial_partials_eq_zero_of_satisfiesPerturbationPDEOn_rect`:
  vanishing of both first-order partial derivatives along `{0} × [0, L]` for solutions with zero
  initial data.
- `Papers.arxiv_2207_09116.theorem4_2_initial_boundary_bc1`,
  `Papers.arxiv_2207_09116.theorem4_2_initial_boundary`,
  `Papers.arxiv_2207_09116.exists_time_horizon_initial_boundary`: existence, Sobolev and $BC^1$
  regularity, $H^2(0, T_1)$ and spatial-derivative $H^1(0, T_1)$ estimates, supersonicity,
  strict hyperbolicity, and uniqueness on `[0, T₁] × [0, L]`.
- `Papers.arxiv_2207_09116.not_exists_perturbationIBVP_without_firstOrderCompat`,
  `Papers.arxiv_2207_09116.counterexample_theorem4_2_without_firstOrderCompat`: general
  impossibility and smooth periodic physical boundary data with arbitrarily small $H^2(0, T_1)$
  norm violating solvability when first-order corner compatibility at `(0, 0)` is omitted.

## Source correspondence

Corresponds to the perturbation initial-boundary value problem `(4.24)`, the
initial-slice derivative vanishing on line 632 of `Manuscript1.tex`, and Theorem 4.2
(`\label{thm2}`, estimate `(4.25)` / `\label{1thm2}`) in Section 4 of `Manuscript1.tex`
(`arXiv:2207.09116v1`).

## Formalization notes

In Section 4 of `arXiv:2207.09116v1`, Theorem 4.2 states existence of a
classical solution $m \in C([0, L]; H^2([0, T_1])) \cap C^1([0, L]; H^1([0, T_1]))$ to `(4.24)`
under $\|m_0\|_{H^2([0, T_1])} \le \varepsilon$ alone, where $m_0$ arises from
`(1.4)`, which specifies only zero-order compatibility $m_0(0) = 0$. Because any
$C^1([0, T_1] \times [0, L])$ solution of `(4.24)` with $m(0, x) = 0$ necessarily satisfies both
$m_0(0) = 0$ and $m_0'(0^+) = 0$ (`firstOrderCompat_of_satisfiesPerturbationPDEOn_rect`), smooth
boundary data with $m_0(0) = 0$ and arbitrarily small $H^2(0, T_1)$ norm fail to admit any $C^1$
solution whenever $m_0'(0^+) \ne 0$ (`not_exists_perturbationIBVP_without_firstOrderCompat`,
`counterexample_theorem4_2_without_firstOrderCompat`). Including `m₀ 0 = 0` and
`HasDerivWithinAt m₀ 0 (Icc 0 T₁) 0` yields the sharp repaired statement
(`theorem4_2_initial_boundary`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open CompressibleEuler Filter MeasureTheory Set TauCeti intervalIntegral
open scoped ContDiff Real Topology

/-! ### 1. Multi-Period Admissible Forcing and Period Selection -/

section MultiPeriodForcing

/-- Any `P`-periodic admissible external forcing (`P > 0`) remains admissible with period
`(k : ℝ) * P` for every integer multiple `k ≥ 1`. -/
theorem isAdmissibleForcing_nsmul_period {P : ℝ} (hP : 0 < P) {α : ℝ → ℝ}
    (hα : IsAdmissibleForcing P α) {k : ℕ} (hk : 1 ≤ k) :
    IsAdmissibleForcing ((k : ℝ) * P) α := by
  rw [isAdmissibleForcing_def]
  refine ⟨hα.contDiff, fun t ↦ by simpa only [nsmul_eq_mul] using hα.periodic.nsmul k t,
    fun t _ ↦ forcingIntegral_nonneg_all hP hα t, ?_⟩
  refine Nat.le_induction (motive := fun m _ ↦ ∫ t in (0 : ℝ)..(m : ℝ) * P, α t = 0) ?_ ?_ k hk
  · simpa only [Nat.cast_one, one_mul] using hα.integral_period_eq_zero
  · intro m _ ih
    have hcont := hα.continuous
    let c : ℝ := (m : ℝ) * P
    have hcast : (((m + 1 : ℕ) : ℝ) * P) = c + P := by dsimp only [c]; push_cast; ring
    rw [hcast, ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 c) (hcont.intervalIntegrable c (c + P)),
      ih, zero_add]
    have hshift := intervalIntegral.integral_comp_add_right α c (a := 0) (b := P)
    rw [zero_add, add_comm P c] at hshift
    have hlhs : (∫ t in (0 : ℝ)..P, α (t + c)) = ∫ t in (0 : ℝ)..P, α t :=
      intervalIntegral.integral_congr fun t _ ↦ by
        simpa only [c, nsmul_eq_mul] using hα.periodic.nsmul m t
    rw [← hshift, hlhs, hα.integral_period_eq_zero]

private lemma exists_period_multiple_for_ibvp {P T₁ L lam₀ : ℝ} (hP : 0 < P)
    (hcone_nn : 0 ≤ L / lam₀) {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) :
    ∃ Q : ℝ, 0 < Q ∧ T₁ + 2 ≤ Q ∧ T₁ + 1 - Q < 0 ∧ T₁ + 1 - Q ≤ -L / lam₀ ∧
      IsAdmissibleForcing Q α := by
  let k : ℕ := max 1 (Nat.ceil ((T₁ + 2 + L / lam₀) / P))
  have hk1 : 1 ≤ k := le_max_left 1 _
  have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  let Q : ℝ := (k : ℝ) * P
  have hQ_pos : 0 < Q := mul_pos (zero_lt_one.trans_le hk_one) hP
  have hk_ceil : (T₁ + 2 + L / lam₀) / P ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hQ_all : T₁ + 2 + L / lam₀ ≤ Q := (div_le_iff₀ hP).mp hk_ceil
  have hneg_div : -L / lam₀ = -(L / lam₀) := by ring
  exact ⟨Q, hQ_pos, by linarith, by linarith, by linarith,
    isAdmissibleForcing_nsmul_period hP hα hk1⟩

end MultiPeriodForcing

/-! ### 2. Interval Restriction Commutation and Spacetime $BC^1$ Slice Bridge -/

section RestrictionAndSliceBridge

/-- Forgetting one weak derivative on `(a, b)` (`b - a ≤ P`) commutes with restricting a periodic
`CircleSobolev 2 ℂ` element via `circleToWkp2OnL` and `circleToW1pOnL`. -/
theorem lowerOrder_circleToWkp2OnL (P : ℝ) [Fact (0 < P)] {a b : ℝ} (hba : b - a ≤ P)
    (u : CircleSobolev 2 ℂ) :
    TauCeti.Wkp.lowerOrder 1 (circleToWkp2OnL P hba u) =
      circleToW1pOnL P hba (CircleSobolev.inclusion (by norm_num) u) := by
  apply W1p.ext_value; apply Lp.ext; rw [Wkp.value_lowerOrder_one]
  filter_upwards [value_circleToWkp2OnL_ae P hba u,
    value_circleToW1pOnL_ae P hba (CircleSobolev.inclusion (by norm_num) u)] with t h1 h2
  rw [h1, h2, realToContinuousMap_inclusion]

private lemma euclidean2_norm_le_abs_add (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ≤ |v 0| + |v 1| := by
  have hsq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), sq_abs (v 0), sq_abs (v 1)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg v) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    two_ne_zero).1 hsq

private def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun v := v i
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun v ↦ by
      rw [one_mul, Real.norm_eq_abs]
      have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        fin_cases i
        · exact le_add_of_nonneg_right (sq_nonneg _)
        · exact le_add_of_nonneg_left (sq_nonneg _)
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

private lemma satisfiesPerturbationPDEOn_mono {a γ ρBar uBar : ℝ} {α : ℝ → ℝ}
    {Ω₁ Ω₂ : Set (ℝ × ℝ)} {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsub : Ω₁ ⊆ Ω₂) (hΩ₁ : UniqueDiffOn ℝ Ω₁)
    (hm : SatisfiesPerturbationPDEOn a γ ρBar uBar α Ω₂ m) :
    SatisfiesPerturbationPDEOn a γ ρBar uBar α Ω₁ m := by
  rw [satisfiesPerturbationPDEOn_def] at hm ⊢
  refine ⟨hm.1.mono hsub, fun p hp ↦ hm.2.1 p (hsub hp), fun p hp ↦ ?_⟩
  have hmd := (hm.1.differentiableOn one_ne_zero p (hsub hp)).hasFDerivWithinAt.mono hsub
  have hT : partialT Ω₁ m p = partialT Ω₂ m p :=
    (partialT_eq_of_hasFDerivWithinAt hΩ₁ hp hmd).trans (partialT_def Ω₂ m p).symm
  have hX : partialX Ω₁ m p = partialX Ω₂ m p :=
    (partialX_eq_of_hasFDerivWithinAt hΩ₁ hp hmd).trans (partialX_def Ω₂ m p).symm
  dsimp only
  rw [hT, hX]
  exact hm.2.2 p (hsub hp)

private lemma circle_slice_sup_and_deriv_le (Q : ℝ) [hQ : Fact (0 < Q)] {c_Q C_en : ℝ}
    (hc_Q : 0 < c_Q) (hC_en : 0 < C_en)
    (hequiv : ∀ u : CircleSobolev 2 ℂ, c_Q * ‖u‖ ^ 2 ≤ periodicH2EnergySq Q u)
    {u : CircleSobolev 2 ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hen : periodicH2EnergySq Q u ≤ C_en * B ^ 2) (t : ℝ) :
    |realToContinuousMap Q (by norm_num : (1 : ℝ) / 2 < 2) u t| ≤
      circleEmbedConst 2 * Real.sqrt (C_en / c_Q) * B ∧
    |realToContinuousMap Q (by norm_num : (1 : ℝ) / 2 < 1)
        (CircleSobolev.derivative Q (s := 1) (by norm_num) u) t| ≤
      circleEmbedConst 1 * (2 * π / Q) * Real.sqrt (C_en / c_Q) * B := by
  have hQ_pos : 0 < Q := hQ.out
  have hdiv_nn : 0 ≤ C_en / c_Q := (div_pos hC_en hc_Q).le
  have hnorm_sq : ‖u‖ ^ 2 ≤ (Real.sqrt (C_en / c_Q) * B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hdiv_nn, div_mul_eq_mul_div, le_div_iff₀ hc_Q]
    linarith [hequiv u]
  have hnorm_u : ‖u‖ ≤ Real.sqrt (C_en / c_Q) * B :=
    (pow_le_pow_iff_left₀ (norm_nonneg u) (mul_nonneg (Real.sqrt_nonneg _) hB)
      two_ne_zero).1 hnorm_sq
  refine ⟨?_, ?_⟩
  · calc |realToContinuousMap Q (by norm_num : (1 : ℝ) / 2 < 2) u t|
        ≤ circleEmbedConst 2 * ‖u‖ := abs_realToContinuousMap_le Q (by norm_num) u t
      _ ≤ circleEmbedConst 2 * (Real.sqrt (C_en / c_Q) * B) :=
          mul_le_mul_of_nonneg_left hnorm_u (circleEmbedConst_nonneg 2)
      _ = circleEmbedConst 2 * Real.sqrt (C_en / c_Q) * B := by ring
  · calc |realToContinuousMap Q (by norm_num : (1 : ℝ) / 2 < 1)
          (CircleSobolev.derivative Q (s := 1) (by norm_num) u) t|
        ≤ circleEmbedConst 1 * ‖CircleSobolev.derivative Q (s := 1) (by norm_num) u‖ :=
          abs_realToContinuousMap_le Q (by norm_num) _ t
      _ ≤ circleEmbedConst 1 * (2 * π / Q * ‖u‖) :=
          mul_le_mul_of_nonneg_left
            (CircleSobolev.norm_derivative_le Q (show (1 : ℝ) + 1 ≤ 2 by norm_num) u)
            (circleEmbedConst_nonneg 1)
      _ ≤ circleEmbedConst 1 * (2 * π / Q * (Real.sqrt (C_en / c_Q) * B)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnorm_u (div_nonneg (by positivity) hQ_pos.le))
            (circleEmbedConst_nonneg 1)
      _ = circleEmbedConst 1 * (2 * π / Q) * Real.sqrt (C_en / c_Q) * B := by ring

/-- **Spacetime $BC^1$ bridge from periodic $H^2$ slices**: any perturbation solution `m` on
`fullStripDomain L` (`L > 0`) represented by `Q`-periodic `CircleSobolev 2 ℂ` spatial slices
`(u₁ x, u₂ x)` with uniform energy bound `C_en * B ^ 2` and characteristic lower bound `lam₀ > 0`
on `rectStripDomain ta tb L` (`ta < tb`) belongs to `MemBC1On (rectStripDomain ta tb L)` with
`c1NormOn (rectStripDomain ta tb L) m ≤ C_c1 * B`. -/
theorem memBC1On_rect_of_periodic_slice_solution {a γ L Q ta tb ρBar uBar lam₀ C_en : ℝ}
    [hQ : Fact (0 < Q)] (hL : 0 < L) (htab : ta < tb) (hlam₀ : 0 < lam₀) (hC_en : 0 < C_en)
    {α : ℝ → ℝ} (hα : IsAdmissibleForcing Q α) :
    ∃ C_c1 > 0, ∀ (u₁ u₂ : ℝ → CircleSobolev 2 ℂ) (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2))
      (B : ℝ), 0 ≤ B →
      (∀ t x, m (t, x) = vec2OfComponents
        (realToContinuousMap Q (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x) t)
        (realToContinuousMap Q (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x) t)) →
      SatisfiesPerturbationPDEOn a γ ρBar uBar α (fullStripDomain L) m →
      (∀ p ∈ rectStripDomain ta tb L,
        let r := bgRiemannR a γ ρBar uBar α p.1 + m p 0
        let s := bgRiemannS a γ ρBar uBar α p.1 + m p 1
        lam₀ ≤ lambda1OfRiemann γ r s ∧ lambda1OfRiemann γ r s < lambda2OfRiemann γ r s) →
      (∀ x ∈ Icc 0 L, periodicH2EnergySq Q (u₁ x) + periodicH2EnergySq Q (u₂ x) ≤
        C_en * B ^ 2) →
      MemBC1On (rectStripDomain ta tb L) m ∧
        c1NormOn (rectStripDomain ta tb L) m ≤ C_c1 * B := by
  have hQ_pos : 0 < Q := hQ.out
  obtain ⟨c_Q, _, hc_Q_pos, -, hequiv_Q⟩ := exists_periodicH2EnergySq_equiv Q
  obtain ⟨M_α, hM_α_nn, hM_α⟩ := exists_uniform_bound_of_isAdmissibleForcing hQ_pos hα
  let K₀ : ℝ := circleEmbedConst 2 * Real.sqrt (C_en / c_Q)
  let K₁ : ℝ := circleEmbedConst 1 * (2 * π / Q) * Real.sqrt (C_en / c_Q)
  let K_x : ℝ := (1 / lam₀) * K₁ + (M_α / (2 * lam₀)) * (2 * K₀)
  let C_c1 : ℝ := 2 * K₀ + 2 * K₁ + 2 * K_x + 1
  have hK₀_nn : 0 ≤ K₀ := mul_nonneg (circleEmbedConst_nonneg 2) (Real.sqrt_nonneg _)
  have hK₁_nn : 0 ≤ K₁ := mul_nonneg
    (mul_nonneg (circleEmbedConst_nonneg 1) (div_nonneg (by positivity) hQ_pos.le))
    (Real.sqrt_nonneg _)
  have hK_x_nn : 0 ≤ K_x := add_nonneg (mul_nonneg (one_div_pos.mpr hlam₀).le hK₁_nn)
    (mul_nonneg (div_nonneg hM_α_nn (by positivity)) (by linarith))
  have hC_c1_pos : 0 < C_c1 := by dsimp only [C_c1]; linarith
  refine ⟨C_c1, hC_c1_pos, fun u₁ u₂ m B hB hm_rep hm_pde_full hsup hen ↦ ?_⟩
  let R := rectStripDomain ta tb L
  let Ω := fullStripDomain L
  have hR_ud : UniqueDiffOn ℝ R := uniqueDiffOn_rectStripDomain htab hL
  have hsub : R ⊆ Ω := fun p hp ↦ by
    rw [mem_rectStripDomain_iff] at hp
    exact mem_fullStripDomain_iff.mpr ⟨hp.2.2.1, hp.2.2.2⟩
  have hm_pde_R := satisfiesPerturbationPDEOn_mono hsub hR_ud hm_pde_full
  rw [satisfiesPerturbationPDEOn_def] at hm_pde_full hm_pde_R
  refine memBC1On_and_c1NormOn_le_of_bound hm_pde_R.1 (mul_nonneg hC_c1_pos.le hB) ?_
  rintro ⟨t, x⟩ hp
  have hx : x ∈ Icc 0 L := ⟨(mem_rectStripDomain_iff.mp hp).2.2.1,
    (mem_rectStripDomain_iff.mp hp).2.2.2⟩
  have hen1 : periodicH2EnergySq Q (u₁ x) ≤ C_en * B ^ 2 := by
    linarith [hen x hx, periodicH2EnergySq_nonneg Q (u₂ x)]
  have hen2 : periodicH2EnergySq Q (u₂ x) ≤ C_en * B ^ 2 := by
    linarith [hen x hx, periodicH2EnergySq_nonneg Q (u₁ x)]
  obtain ⟨h0_bd, hd0_bd⟩ := circle_slice_sup_and_deriv_le Q hc_Q_pos hC_en
    (fun u ↦ (hequiv_Q u).1) hB hen1 t
  obtain ⟨h1_bd, hd1_bd⟩ := circle_slice_sup_and_deriv_le Q hc_Q_pos hC_en
    (fun u ↦ (hequiv_Q u).1) hB hen2 t
  have hm0_bd : |m (t, x) 0| ≤ K₀ * B := by
    rw [hm_rep t x, vec2OfComponents_zero_apply]; exact h0_bd
  have hm1_bd : |m (t, x) 1| ≤ K₀ * B := by
    rw [hm_rep t x, vec2OfComponents_one_apply]; exact h1_bd
  have hmd_full := hm_pde_full.1.differentiableOn one_ne_zero (t, x) (hsub hp)
  have hT_eq : partialT R m (t, x) = partialT Ω m (t, x) :=
    (partialT_eq_of_hasFDerivWithinAt hR_ud hp (hmd_full.hasFDerivWithinAt.mono hsub)).trans
      (partialT_def Ω m (t, x)).symm
  have hd_slice : HasDerivAt (fun τ ↦ m (τ, x)) (partialT Ω m (t, x)) t :=
    hasDerivAt_slice_t_fullStrip hx hmd_full
  let pr (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i
  have hT0_bd : |partialT R m (t, x) 0| ≤ K₁ * B := by
    have hd_m0 : HasDerivAt (fun τ ↦ m (τ, x) 0) (partialT Ω m (t, x) 0) t :=
      (pr 0).hasFDerivAt.comp_hasDerivAt t hd_slice
    have hfun0 : (fun τ ↦ m (τ, x) 0) =
        realToContinuousMap Q (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x) :=
      funext fun τ ↦ by rw [hm_rep τ x, vec2OfComponents_zero_apply]
    rw [hfun0] at hd_m0
    have hd_u0 := hasDerivAt_realToContinuousMap Q (by norm_num : (1 : ℝ) / 2 < 1)
      (by norm_num : (1 : ℝ) + 1 ≤ 2) (u₁ x) t
    rw [hT_eq, hd_m0.deriv.symm.trans hd_u0.deriv]
    exact hd0_bd
  have hT1_bd : |partialT R m (t, x) 1| ≤ K₁ * B := by
    have hd_m1 : HasDerivAt (fun τ ↦ m (τ, x) 1) (partialT Ω m (t, x) 1) t :=
      (pr 1).hasFDerivAt.comp_hasDerivAt t hd_slice
    have hfun1 : (fun τ ↦ m (τ, x) 1) =
        realToContinuousMap Q (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x) :=
      funext fun τ ↦ by rw [hm_rep τ x, vec2OfComponents_one_apply]
    rw [hfun1] at hd_m1
    have hd_u1 := hasDerivAt_realToContinuousMap Q (by norm_num : (1 : ℝ) / 2 < 1)
      (by norm_num : (1 : ℝ) + 1 ≤ 2) (u₂ x) t
    rw [hT_eq, hd_m1.deriv.symm.trans hd_u1.deriv]
    exact hd1_bd
  have hx_comp : ∀ {px pt lam : ℝ},
      px + (1 / lam) * pt = (α t / (2 * lam)) * (m (t, x) 0 + m (t, x) 1) →
      lam₀ ≤ lam → |pt| ≤ K₁ * B → |px| ≤ K_x * B := by
    intro px pt lam heq hlam_ge hpt
    have hlam_pos : 0 < lam := hlam₀.trans_le hlam_ge
    have hinv_le : 1 / lam ≤ 1 / lam₀ := one_div_le_one_div_of_le hlam₀ hlam_ge
    have hinv_pos : 0 < 1 / lam := one_div_pos.mpr hlam_pos
    have hdiv : (α t / 2) * (1 / lam) = α t / (2 * lam) := by rw [div_mul_div_comm, mul_one]
    have hpx : px = -((1 / lam) * pt) + (α t / 2) * (1 / lam) * (m (t, x) 0 + m (t, x) 1) := by
      rw [← hdiv] at heq; linarith
    rw [hpx]
    have hterm1 : |-((1 / lam) * pt)| ≤ (1 / lam₀) * (K₁ * B) := by
      rw [abs_neg, abs_mul, abs_of_pos hinv_pos]
      exact mul_le_mul hinv_le hpt (abs_nonneg pt) (one_div_pos.mpr hlam₀).le
    have hterm2 : |(α t / 2) * (1 / lam) * (m (t, x) 0 + m (t, x) 1)| ≤
        (M_α / (2 * lam₀)) * (2 * K₀ * B) := by
      rw [abs_mul, abs_mul, abs_div, abs_two, abs_of_pos hinv_pos]
      have hα_le : |α t| / 2 ≤ M_α / 2 :=
        div_le_div_of_nonneg_right (hM_α t).1 zero_le_two
      have hm_sum : |m (t, x) 0 + m (t, x) 1| ≤ 2 * K₀ * B :=
        (abs_add_le _ _).trans (by linarith)
      exact (mul_le_mul (mul_le_mul hα_le hinv_le hinv_pos.le (by positivity)) hm_sum
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by dsimp only [K_x]; linarith)
  have hsup_p := hsup (t, x) hp
  have hpde_p := hm_pde_R.2.2 (t, x) hp
  have hX0_bd : |partialX R m (t, x) 0| ≤ K_x * B := hx_comp hpde_p.1 hsup_p.1 hT0_bd
  have hX1_bd : |partialX R m (t, x) 1| ≤ K_x * B :=
    hx_comp hpde_p.2 (hsup_p.1.trans hsup_p.2.le) hT1_bd
  have hnm := euclidean2_norm_le_abs_add (m (t, x))
  have hnT := euclidean2_norm_le_abs_add (partialT R m (t, x))
  have hnX := euclidean2_norm_le_abs_add (partialX R m (t, x))
  dsimp only [C_c1]
  linarith

end RestrictionAndSliceBridge

/-! ### 3. Perturbation Initial-Boundary Value Problem Solver -/

section InitialBoundaryValueSolver

/-- For any $C^1$ solution of `SatisfiesPerturbationPDEOn` on `[0, T₁] × [0, L]` (`T₁ > 0`,
`L > 0`) satisfying zero initial data `m (0, x) = 0` on `[0, L]`, both first-order partial
derivatives `partialX` and `partialT` vanish identically along `{0} × [0, L]`. -/
theorem initial_partials_eq_zero_of_satisfiesPerturbationPDEOn_rect {a γ T₁ L ρBar uBar : ℝ}
    (hT₁ : 0 < T₁) (hL : 0 < L) {α : ℝ → ℝ} {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hm : SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain 0 T₁ L) m)
    (hinit : ∀ x ∈ Icc 0 L, m (0, x) = 0) :
    ∀ x ∈ Icc 0 L,
      partialX (rectStripDomain 0 T₁ L) m (0, x) = 0 ∧
      partialT (rectStripDomain 0 T₁ L) m (0, x) = 0 := by
  let Ω := rectStripDomain 0 T₁ L
  rw [satisfiesPerturbationPDEOn_def] at hm
  intro x hx
  have h0x : (0, x) ∈ Ω := mem_rectStripDomain_iff.mpr ⟨le_rfl, hT₁.le, hx.1, hx.2⟩
  have hm0x : m (0, x) = 0 := hinit x hx
  have hmd := hm.1.differentiableOn one_ne_zero (0, x) h0x
  have hX0 : partialX Ω m (0, x) = 0 := by
    have hinj : MapsTo (fun ξ : ℝ ↦ ((0 : ℝ), ξ)) (Icc 0 L) Ω :=
      fun ξ hξ ↦ mem_rectStripDomain_iff.mpr ⟨le_rfl, hT₁.le, hξ.1, hξ.2⟩
    have hγ : HasDerivWithinAt (fun ξ : ℝ ↦ ((0 : ℝ), ξ)) ((0 : ℝ), (1 : ℝ)) (Icc 0 L) x :=
      (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.prodMk (hasDerivAt_id x).hasDerivWithinAt
    have h1 : HasDerivWithinAt (fun ξ : ℝ ↦ m ((0 : ℝ), ξ)) (partialX Ω m (0, x))
        (Icc 0 L) x :=
      hmd.hasFDerivWithinAt.comp_hasDerivWithinAt x hγ hinj
    have h2 : HasDerivWithinAt (fun ξ : ℝ ↦ m ((0 : ℝ), ξ)) 0 (Icc 0 L) x :=
      (hasDerivWithinAt_const x (Icc 0 L) (0 : EuclideanSpace ℝ (Fin 2))).congr
        (fun ξ hξ ↦ hinit ξ hξ) hm0x
    exact (uniqueDiffOn_Icc hL x hx).eq_deriv _ h1 h2
  have hpde0x := hm.2.2 (0, x) h0x
  have hsup0x := hm.2.1 (0, x) h0x
  have hT0 : partialT Ω m (0, x) = 0 := by
    have hm_0 : m (0, x) 0 = 0 := congrArg (fun v ↦ v 0) hm0x
    have hm_1 : m (0, x) 1 = 0 := congrArg (fun v ↦ v 1) hm0x
    ext i; fin_cases i
    · have h0 := hpde0x.1
      have hX_i : partialX Ω m (0, x) 0 = 0 := congrArg (fun v ↦ v 0) hX0
      change partialX Ω m (0, x) 0 + (1 / _) * partialT Ω m (0, x) 0 = _ at h0
      rw [hX_i, hm_0, hm_1] at h0
      simp only [add_zero, mul_zero, zero_add] at h0
      have hne : (1 / lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α 0)
          (bgRiemannS a γ ρBar uBar α 0)) ≠ 0 :=
        one_div_ne_zero (by simpa [hm0x] using hsup0x.1.ne')
      simpa using (mul_eq_zero.mp h0).resolve_left hne
    · have h1 := hpde0x.2
      have hX_i : partialX Ω m (0, x) 1 = 0 := congrArg (fun v ↦ v 1) hX0
      change partialX Ω m (0, x) 1 + (1 / _) * partialT Ω m (0, x) 1 = _ at h1
      rw [hX_i, hm_0, hm_1] at h1
      simp only [add_zero, mul_zero, zero_add] at h1
      have hne : (1 / lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α 0)
          (bgRiemannS a γ ρBar uBar α 0)) ≠ 0 :=
        one_div_ne_zero (by simpa [hm0x] using hsup0x.2.ne')
      simpa using (mul_eq_zero.mp h1).resolve_left hne
  exact ⟨hX0, hT0⟩

/-- **Well-posedness and $BC^1$ estimate for the supersonic perturbation initial-boundary value
problem**: for any time horizon `T₁ > L / ((uBar - isenSoundSpeed a γ ρBar) / 2)` and small
$H^2(0, T_1)$ boundary data `m₀` (continuous on `[0, T₁]`, whence $C^1([0, T_1])$ by 1D Sobolev
embedding) satisfying zero- and first-order corner compatibility at `(0, 0)`, there exists a unique
$C^1([0, T_1] \times [0, L])$ perturbation solution `m` belonging to
`C([0, L]; H²(0, T₁)) ∩ C¹([0, L]; H¹(0, T₁))` with linear $H^2(0, T_1)$, spatial-derivative
$H^1(0, T_1)$, and $C^1$ bounds. -/
theorem theorem4_2_initial_boundary_bc1 {a γ L P T₁ ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hP : 0 < P) (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar)
    (hT₁ : L / ((uBar - isenSoundSpeed a γ ρBar) / 2) < T₁)
    {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) :
    ∃ ε > 0, ∃ C₁ > 0,
      ∀ (w₁ w₂ : TauCeti.Wkp volume (intervalOpens 0 T₁) 2 2)
        (m₀ : ℝ → EuclideanSpace ℝ (Fin 2)),
        ContinuousOn m₀ (Icc 0 T₁) →
        (TauCeti.Wkp.value 2 w₁ =ᵐ[volume.restrict (Ioo 0 T₁)] fun t ↦ m₀ t 0) →
        (TauCeti.Wkp.value 2 w₂ =ᵐ[volume.restrict (Ioo 0 T₁)] fun t ↦ m₀ t 1) →
        m₀ 0 = 0 →
        HasDerivWithinAt m₀ 0 (Icc 0 T₁) 0 →
        ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 ≤ ε ^ 2 →
        ∃ (v₁ v₂ : ℝ → TauCeti.Wkp volume (intervalOpens 0 T₁) 2 2)
          (dx₁ dx₂ : ℝ → TauCeti.W1p volume (intervalOpens 0 T₁) 2)
          (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)),
          ContinuousOn v₁ (Icc 0 L) ∧ ContinuousOn v₂ (Icc 0 L) ∧
          ContinuousOn dx₁ (Icc 0 L) ∧ ContinuousOn dx₂ (Icc 0 L) ∧
          ContDiffOn ℝ 1 (fun x ↦ TauCeti.Wkp.lowerOrder 1 (v₁ x)) (Icc 0 L) ∧
          ContDiffOn ℝ 1 (fun x ↦ TauCeti.Wkp.lowerOrder 1 (v₂ x)) (Icc 0 L) ∧
          (∀ x ∈ Icc 0 L,
            HasDerivWithinAt (fun ξ ↦ TauCeti.Wkp.lowerOrder 1 (v₁ ξ)) (dx₁ x) (Icc 0 L) x ∧
            HasDerivWithinAt (fun ξ ↦ TauCeti.Wkp.lowerOrder 1 (v₂ ξ)) (dx₂ x) (Icc 0 L) x) ∧
          (∀ x ∈ Icc 0 L,
            ‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2 ≤ C₁ * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) ∧
            Real.sqrt (‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2) + Real.sqrt (‖dx₁ x‖ ^ 2 + ‖dx₂ x‖ ^ 2) ≤
              C₁ * Real.sqrt (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2)) ∧
          (∀ x ∈ Icc 0 L,
            (TauCeti.Wkp.value 2 (v₁ x) =ᵐ[volume.restrict (Ioo 0 T₁)] fun t ↦ m (t, x) 0) ∧
            (TauCeti.Wkp.value 2 (v₂ x) =ᵐ[volume.restrict (Ioo 0 T₁)] fun t ↦ m (t, x) 1) ∧
            (TauCeti.W1p.value (dx₁ x) =ᵐ[volume.restrict (Ioo 0 T₁)]
              fun t ↦ partialX (rectStripDomain 0 T₁ L) m (t, x) 0) ∧
            (TauCeti.W1p.value (dx₂ x) =ᵐ[volume.restrict (Ioo 0 T₁)]
              fun t ↦ partialX (rectStripDomain 0 T₁ L) m (t, x) 1)) ∧
          SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain 0 T₁ L) m ∧
          MemBC1On (rectStripDomain 0 T₁ L) m ∧
          c1NormOn (rectStripDomain 0 T₁ L) m ≤ C₁ * Real.sqrt (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) ∧
          (∀ t ∈ Icc 0 T₁, m (t, 0) = m₀ t) ∧
          (∀ x ∈ Icc 0 L, m (0, x) = 0) ∧
          (∀ p ∈ rectStripDomain 0 T₁ L,
            let r := bgRiemannR a γ ρBar uBar α p.1 + m p 0
            let s := bgRiemannS a γ ρBar uBar α p.1 + m p 1
            (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ lambda1OfRiemann γ r s ∧
            lambda1OfRiemann γ r s < lambda2OfRiemann γ r s) ∧
          (∀ {m' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)},
            SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain 0 T₁ L) m' →
            (∀ t ∈ Icc 0 T₁, m' (t, 0) = m₀ t) →
            (∀ x ∈ Icc 0 L, m' (0, x) = 0) →
            ∀ p ∈ rectStripDomain 0 T₁ L, m' p = m p) := by
  let lam₀ : ℝ := (uBar - isenSoundSpeed a γ ρBar) / 2
  have hlam₀_pos : 0 < lam₀ := half_pos (sub_pos.mpr hsnc)
  have hcone_pos : 0 < L / lam₀ := div_pos hL hlam₀_pos
  have hT₁_pos : 0 < T₁ := hcone_pos.trans hT₁
  have hcBar_pos : 0 < isenSoundSpeed a γ ρBar :=
    isenSoundSpeed_pos ha (zero_lt_one.trans hγ) hρBar
  obtain ⟨Q, hQ_pos, hQ_ge, hta_neg, hta_cone, hαQ⟩ :=
    exists_period_multiple_for_ibvp hP hcone_pos.le hα
  have : Fact (0 < Q) := ⟨hQ_pos⟩
  obtain ⟨C_ext, hC_ext_pos, h_ext⟩ := exists_periodic_extension_of_wkp2_zero_init hT₁_pos hQ_ge
  obtain ⟨ε_per, hε_per_pos, C₀, hC₀_pos, h_cauchy⟩ :=
    theorem4_1_periodic_cauchy ha hγ hL hρBar huBar hsnc hαQ
  let C_en : ℝ := C₀ * C_ext
  have hC_en_pos : 0 < C_en := mul_pos hC₀_pos hC_ext_pos
  obtain ⟨c_Q, _, hc_Q_pos, -, hequiv_Q⟩ := exists_periodicH2EnergySq_equiv Q
  obtain ⟨C_c1, -, h_bc1⟩ :=
    memBC1On_rect_of_periodic_slice_solution (a := a) (γ := γ) (ρBar := ρBar) (uBar := uBar)
      hL hT₁_pos hlam₀_pos hC_en_pos hαQ
  let δ_rs : ℝ := (1 / (γ - 1)) * isenSoundSpeed a γ ρBar
  have hδ_rs_pos : 0 < δ_rs := mul_pos (one_div_pos.mpr (sub_pos.mpr hγ)) hcBar_pos
  let K_sup : ℝ := circleEmbedConst 2 * Real.sqrt (C_en / c_Q) + 1
  have hK_sup_pos : 0 < K_sup :=
    add_pos_of_nonneg_of_pos (mul_nonneg (circleEmbedConst_nonneg 2) (Real.sqrt_nonneg _)) one_pos
  let ε : ℝ := min (ε_per / Real.sqrt C_ext) ((δ_rs / 2) / K_sup)
  have hε_pos : 0 < ε := lt_min (div_pos hε_per_pos (Real.sqrt_pos.mpr hC_ext_pos))
    (div_pos (half_pos hδ_rs_pos) hK_sup_pos)
  let C₁ : ℝ := max (max C_en C_c1) (2 * Real.sqrt C_en)
  have hC₁_pos : 0 < C₁ := lt_max_of_lt_left (lt_max_of_lt_left hC_en_pos)
  refine ⟨ε, hε_pos, C₁, hC₁_pos,
    fun w₁ w₂ m₀ hm₀_cont hw₁ hw₂ hm₀_0 hm₀_d0 hw_le ↦ ?_⟩
  have hm₀_cd0 : ContDiffOn ℝ 1 (fun t ↦ m₀ t 0) (Icc 0 T₁) :=
    (contDiffOn_one_of_wkp_two_and_continuousOn_Icc hT₁_pos w₁
      ((coordCLM 0).continuous.comp_continuousOn hm₀_cont) hw₁).1
  have hm₀_cd1 : ContDiffOn ℝ 1 (fun t ↦ m₀ t 1) (Icc 0 T₁) :=
    (contDiffOn_one_of_wkp_two_and_continuousOn_Icc hT₁_pos w₂
      ((coordCLM 1).continuous.comp_continuousOn hm₀_cont) hw₂).1
  have hm₀_d0_coord : ∀ i : Fin 2, HasDerivWithinAt (fun t ↦ m₀ t i) 0 (Icc 0 T₁) 0 :=
    fun i ↦ (coordCLM i).hasFDerivAt.comp_hasDerivWithinAt 0 hm₀_d0
  obtain ⟨a₀₁, ha₀₁_real, ha₀₁_I1, ha₀₁_I3, ha₀₁_en⟩ :=
    h_ext w₁ (fun t ↦ m₀ t 0) hm₀_cd0 hw₁ (by simp [hm₀_0]) (hm₀_d0_coord 0)
  obtain ⟨a₀₂, ha₀₂_real, ha₀₂_I1, ha₀₂_I3, ha₀₂_en⟩ :=
    h_ext w₂ (fun t ↦ m₀ t 1) hm₀_cd1 hw₂ (by simp [hm₀_0]) (hm₀_d0_coord 1)
  have ha₀_en : periodicH2EnergySq Q a₀₁ + periodicH2EnergySq Q a₀₂ ≤
      C_ext * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) := by linarith
  have hε1_sq : C_ext * ε ^ 2 ≤ ε_per ^ 2 := by
    have hsq : ε ^ 2 ≤ (ε_per / Real.sqrt C_ext) ^ 2 :=
      pow_le_pow_left₀ hε_pos.le (min_le_left _ _) 2
    rw [div_pow, Real.sq_sqrt hC_ext_pos.le, le_div_iff₀ hC_ext_pos] at hsq
    linarith
  have ha₀_small : periodicH2EnergySq Q a₀₁ + periodicH2EnergySq Q a₀₂ ≤ ε_per ^ 2 :=
    ha₀_en.trans ((mul_le_mul_of_nonneg_left hw_le hC_ext_pos.le).trans hε1_sq)
  obtain ⟨u₁, u₂, u₁', u₂', m, hu₁_0, hu₂_0, -, -, hu₁_cont, hu₂_cont, hu₁'_c, hu₂'_c,
      hu₁_cd1, hu₂_cd1, hu'_der, hu_en, hu'_en, hm_rep, hpx_eq, hm_pde_full, hm_per, hm_lam, -⟩ :=
    h_cauchy ⟨le_rfl, hL.le⟩ ha₀₁_real ha₀₂_real ha₀_small
  let B : ℝ := Real.sqrt (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hB_sq : B ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hB_le_ε : B ≤ ε := (Real.sqrt_le_sqrt hw_le).trans_eq (Real.sqrt_sq hε_pos.le)
  have hu_en_B : ∀ x ∈ Icc 0 L,
      periodicH2EnergySq Q (u₁ x) + periodicH2EnergySq Q (u₂ x) ≤ C_en * B ^ 2 := fun x hx ↦ by
    have h2 := mul_le_mul_of_nonneg_left ha₀_en hC₀_pos.le
    rw [hB_sq]; dsimp only [C_en]; linarith [hu_en x hx]
  have hu'_en_B : ∀ x ∈ Icc 0 L,
      periodicH1EnergySq Q (u₁' x) + periodicH1EnergySq Q (u₂' x) ≤ C_en * B ^ 2 := fun x hx ↦ by
    have h2 := mul_le_mul_of_nonneg_left ha₀_en hC₀_pos.le
    rw [hB_sq]; dsimp only [C_en]; linarith [hu'_en x hx]
  have hrs_strip : ∀ p ∈ fullStripDomain L,
      lam₀ ≤ lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m p 0)
        (bgRiemannS a γ ρBar uBar α p.1 + m p 1) ∧
      lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m p 0)
        (bgRiemannS a γ ρBar uBar α p.1 + m p 1) <
      lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m p 0)
        (bgRiemannS a γ ρBar uBar α p.1 + m p 1) := by
    rintro ⟨t, x⟩ hp
    have hx : x ∈ Icc 0 L := mem_fullStripDomain_iff.mp hp
    have hm0 : m (t, x) 0 = realToContinuousMap Q (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x) t := by
      rw [hm_rep t x, vec2OfComponents_zero_apply]
    have hm1 : m (t, x) 1 = realToContinuousMap Q (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x) t := by
      rw [hm_rep t x, vec2OfComponents_one_apply]
    have hlam1_ge : lam₀ ≤ lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α t + m (t, x) 0)
        (bgRiemannS a γ ρBar uBar α t + m (t, x) 1) := by
      have hl := (hm_lam (t, x) hp).1
      rw [pertLambda1_def] at hl
      rw [hm0, hm1]; exact hl
    have hen1 : periodicH2EnergySq Q (u₁ x) ≤ C_en * B ^ 2 := by
      linarith [hu_en_B x hx, periodicH2EnergySq_nonneg Q (u₂ x)]
    have hen2 : periodicH2EnergySq Q (u₂ x) ≤ C_en * B ^ 2 := by
      linarith [hu_en_B x hx, periodicH2EnergySq_nonneg Q (u₁ x)]
    have h0_bd := (circle_slice_sup_and_deriv_le Q hc_Q_pos hC_en_pos
      (fun u ↦ (hequiv_Q u).1) hB_nn hen1 t).1
    have h1_bd := (circle_slice_sup_and_deriv_le Q hc_Q_pos hC_en_pos
      (fun u ↦ (hequiv_Q u).1) hB_nn hen2 t).1
    have hKB : circleEmbedConst 2 * Real.sqrt (C_en / c_Q) * B ≤ δ_rs / 2 := by
      have h1 : circleEmbedConst 2 * Real.sqrt (C_en / c_Q) * B ≤ K_sup * B := by
        dsimp only [K_sup]; rw [add_one_mul]; linarith
      have h2 : K_sup * B ≤ K_sup * ((δ_rs / 2) / K_sup) :=
        mul_le_mul_of_nonneg_left (hB_le_ε.trans (min_le_right _ _)) hK_sup_pos.le
      exact h1.trans (h2.trans_eq (mul_div_cancel₀ (δ_rs / 2) hK_sup_pos.ne'))
    have hm0_le : m (t, x) 0 ≤ δ_rs / 2 :=
      (le_abs_self _).trans (by rw [hm0]; exact h0_bd.trans hKB)
    have hm1_ge : -(δ_rs / 2) ≤ m (t, x) 1 :=
      (abs_le.mp (by rw [hm1]; exact h1_bd.trans hKB)).1
    have hbg_diff : bgRiemannS a γ ρBar uBar α t - bgRiemannR a γ ρBar uBar α t = 2 * δ_rs := by
      rw [bgRiemannS_sub_bgRiemannR]; dsimp only [δ_rs]; ring
    have hrs : bgRiemannR a γ ρBar uBar α t + m (t, x) 0 <
        bgRiemannS a γ ρBar uBar α t + m (t, x) 1 := by linarith
    exact ⟨hlam1_ge, lambda1OfRiemann_lt_lambda2OfRiemann hγ hrs⟩
  have hT₁_sub : T₁ - 0 ≤ Q := by linarith
  let v₁ : ℝ → TauCeti.Wkp volume (intervalOpens 0 T₁) 2 2 :=
    fun x ↦ circleToWkp2OnL Q hT₁_sub (u₁ x)
  let v₂ : ℝ → TauCeti.Wkp volume (intervalOpens 0 T₁) 2 2 :=
    fun x ↦ circleToWkp2OnL Q hT₁_sub (u₂ x)
  let L_w1 : CircleSobolev 1 ℂ →L[ℝ] TauCeti.W1p volume (intervalOpens 0 T₁) 2 :=
    circleToW1pOnL Q hT₁_sub
  let dx₁ : ℝ → TauCeti.W1p volume (intervalOpens 0 T₁) 2 := fun x ↦ L_w1 (u₁' x)
  let dx₂ : ℝ → TauCeti.W1p volume (intervalOpens 0 T₁) 2 := fun x ↦ L_w1 (u₂' x)
  have hv₁_low : (fun x ↦ TauCeti.Wkp.lowerOrder 1 (v₁ x)) =
      fun x ↦ L_w1 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₁ x)) :=
    funext fun x ↦ lowerOrder_circleToWkp2OnL Q hT₁_sub (u₁ x)
  have hv₂_low : (fun x ↦ TauCeti.Wkp.lowerOrder 1 (v₂ x)) =
      fun x ↦ L_w1 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₂ x)) :=
    funext fun x ↦ lowerOrder_circleToWkp2OnL Q hT₁_sub (u₂ x)
  have hsub_0T₁ : rectStripDomain 0 T₁ L ⊆ fullStripDomain L := fun p hp ↦
    mem_fullStripDomain_iff.mpr ⟨(mem_rectStripDomain_iff.mp hp).2.2.1,
      (mem_rectStripDomain_iff.mp hp).2.2.2⟩
  have hm_pde_rect : SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain 0 T₁ L) m :=
    satisfiesPerturbationPDEOn_mono hsub_0T₁ (uniqueDiffOn_rectStripDomain hT₁_pos hL) hm_pde_full
  have hsup_rect : ∀ p ∈ rectStripDomain 0 T₁ L,
      let r := bgRiemannR a γ ρBar uBar α p.1 + m p 0
      let s := bgRiemannS a γ ρBar uBar α p.1 + m p 1
      (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ lambda1OfRiemann γ r s ∧
      lambda1OfRiemann γ r s < lambda2OfRiemann γ r s :=
    fun p hp ↦ hrs_strip p (hsub_0T₁ hp)
  obtain ⟨hm_bc1, hm_c1_le⟩ := h_bc1 u₁ u₂ m B hB_nn hm_rep hm_pde_full hsup_rect hu_en_B
  have hm_bd : ∀ t ∈ Icc 0 T₁, m (t, 0) = m₀ t := fun t ht ↦ by
    rw [hm_rep t 0, hu₁_0, hu₂_0, ha₀₁_I1 t ht, ha₀₂_I1 t ht, vec2OfComponents_eta]
  let ta : ℝ := T₁ + 1 - Q
  have hsub_ta : rectStripDomain ta T₁ L ⊆ fullStripDomain L := fun p hp ↦
    mem_fullStripDomain_iff.mpr ⟨(mem_rectStripDomain_iff.mp hp).2.2.1,
      (mem_rectStripDomain_iff.mp hp).2.2.2⟩
  have hm_pde_ta : SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain ta T₁ L) m :=
    satisfiesPerturbationPDEOn_mono hsub_ta
      (uniqueDiffOn_rectStripDomain (hta_neg.trans hT₁_pos) hL) hm_pde_full
  have hbd_ta : ∀ t ∈ Icc ta 0, m (t, 0) = 0 := fun t ht ↦ by
    have htQ : t + Q ∈ Icc (T₁ + 1) Q :=
      ⟨by dsimp only [ta] at ht; linarith [ht.1], by linarith [ht.2]⟩
    have hper_t : m (t, 0) = m (t + Q, 0) := (hm_per 0 ⟨le_rfl, hL.le⟩ t).symm
    rw [hper_t, hm_rep (t + Q) 0, hu₁_0, hu₂_0,
      ha₀₁_I3 (t + Q) htQ, ha₀₂_I3 (t + Q) htQ, vec2OfComponents_zero_zero]
  have hm_init : ∀ x ∈ Icc 0 L, m (0, x) = 0 :=
    eq_zero_on_nonpos_time_of_zero_boundary hta_neg hT₁_pos hlam₀_pos hta_cone hα.continuous
      hm_pde_ta (fun p hp ↦ hrs_strip p (hsub_ta hp)) hbd_ta
  have hpx_rect : ∀ t ∈ Ioo 0 T₁, ∀ x ∈ Icc 0 L,
      partialX (rectStripDomain 0 T₁ L) m (t, x) = partialX (fullStripDomain L) m (t, x) := by
    intro t ht x hx
    have hp_r : (t, x) ∈ rectStripDomain 0 T₁ L :=
      mem_rectStripDomain_iff.mpr ⟨ht.1.le, ht.2.le, hx.1, hx.2⟩
    have hmd :=
      (hm_pde_full.1.differentiableOn one_ne_zero (t, x) (hsub_0T₁ hp_r)).hasFDerivWithinAt.mono
        hsub_0T₁
    exact (partialX_eq_of_hasFDerivWithinAt (uniqueDiffOn_rectStripDomain hT₁_pos hL)
      hp_r hmd).trans (partialX_def (fullStripDomain L) m (t, x)).symm
  refine ⟨v₁, v₂, dx₁, dx₂, m,
    (circleToWkp2OnL Q hT₁_sub).continuous.comp_continuousOn hu₁_cont,
    (circleToWkp2OnL Q hT₁_sub).continuous.comp_continuousOn hu₂_cont,
    L_w1.continuous.comp_continuousOn hu₁'_c,
    L_w1.continuous.comp_continuousOn hu₂'_c,
    by rw [hv₁_low]; exact L_w1.contDiff.comp_contDiffOn hu₁_cd1,
    by rw [hv₂_low]; exact L_w1.contDiff.comp_contDiffOn hu₂_cd1,
    fun x hx ↦ ⟨by rw [hv₁_low]; exact L_w1.hasFDerivAt.comp_hasDerivWithinAt x (hu'_der x hx).1,
      by rw [hv₂_low]; exact L_w1.hasFDerivAt.comp_hasDerivWithinAt x (hu'_der x hx).2⟩,
    fun x hx ↦ ?_, fun x hx ↦ ?_, hm_pde_rect, hm_bc1,
    hm_c1_le.trans (mul_le_mul_of_nonneg_right ((le_max_right C_en C_c1).trans
      (le_max_left _ _)) hB_nn),
    hm_bd, hm_init, hsup_rect, fun hm' hbd' hinit' ↦
      ibvp_perturbation_unique_on_rect hT₁_pos hL hα.continuous hm' hm_pde_rect
        (fun t ht ↦ (hbd' t ht).trans (hm_bd t ht).symm)
        (fun x hx ↦ (hinit' x hx).trans (hm_init x hx).symm)⟩
  · have hn1 := norm_sq_circleToWkp2OnL_le Q hT₁_sub (u₁ x)
    have hn2 := norm_sq_circleToWkp2OnL_le Q hT₁_sub (u₂ x)
    have hen := hu_en_B x hx
    rw [hB_sq] at hen
    have hv_sq : ‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2 ≤ C_en * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) := by
      dsimp only [v₁, v₂]; linarith
    have hv_le : ‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2 ≤ C₁ * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) :=
      hv_sq.trans (mul_le_mul_of_nonneg_right
        ((le_max_left C_en C_c1).trans (le_max_left _ _)) (by positivity))
    have hdx1 := norm_sq_circleToW1pOnL_le Q hT₁_sub (u₁' x)
    have hdx2 := norm_sq_circleToW1pOnL_le Q hT₁_sub (u₂' x)
    have hen' := hu'_en_B x hx
    rw [hB_sq] at hen'
    have hdx_sq : ‖dx₁ x‖ ^ 2 + ‖dx₂ x‖ ^ 2 ≤ C_en * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) := by
      dsimp only [dx₁, dx₂, L_w1]; linarith
    have hs1 : Real.sqrt (‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2) ≤
        Real.sqrt C_en * Real.sqrt (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) := by
      rw [← Real.sqrt_mul hC_en_pos.le]; exact Real.sqrt_le_sqrt hv_sq
    have hs2 : Real.sqrt (‖dx₁ x‖ ^ 2 + ‖dx₂ x‖ ^ 2) ≤
        Real.sqrt C_en * Real.sqrt (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) := by
      rw [← Real.sqrt_mul hC_en_pos.le]; exact Real.sqrt_le_sqrt hdx_sq
    have hsum_sqrt : Real.sqrt (‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2) +
        Real.sqrt (‖dx₁ x‖ ^ 2 + ‖dx₂ x‖ ^ 2) ≤ C₁ * Real.sqrt (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) := by
      have h2 := le_max_right (max C_en C_c1) (2 * Real.sqrt C_en)
      calc Real.sqrt (‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2) + Real.sqrt (‖dx₁ x‖ ^ 2 + ‖dx₂ x‖ ^ 2)
          ≤ (2 * Real.sqrt C_en) * Real.sqrt (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) := by linarith
        _ ≤ C₁ * Real.sqrt (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    exact ⟨hv_le, hsum_sqrt⟩
  · refine ⟨(value_circleToWkp2OnL_ae Q hT₁_sub (u₁ x)).trans
        (Eventually.of_forall fun t ↦ by
          dsimp only; rw [hm_rep t x, vec2OfComponents_zero_apply]),
      (value_circleToWkp2OnL_ae Q hT₁_sub (u₂ x)).trans
        (Eventually.of_forall fun t ↦ by
          dsimp only; rw [hm_rep t x, vec2OfComponents_one_apply]),
      ?_, ?_⟩
    · have hae := value_circleToW1pOnL_ae Q hT₁_sub (u₁' x)
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htI
      dsimp only [dx₁, L_w1]
      rw [ht, ← (hpx_eq t x hx).1, hpx_rect t htI x hx]
    · have hae := value_circleToW1pOnL_ae Q hT₁_sub (u₂' x)
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htI
      dsimp only [dx₂, L_w1]
      rw [ht, ← (hpx_eq t x hx).2, hpx_rect t htI x hx]

/-- **Well-posedness of the supersonic perturbation initial-boundary value problem on
`[0, T₁] × [0, L]`**: existence, `C([0, L]; H²(0, T₁)) ∩ C¹([0, L]; H¹(0, T₁))` regularity,
$H^2(0, T_1)$ and spatial-derivative $H^1(0, T_1)$ bounds, supersonicity, strict hyperbolicity, and
uniqueness under zero- and first-order corner compatibility at `(0, 0)`. -/
theorem theorem4_2_initial_boundary {a γ L P T₁ ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hP : 0 < P) (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar)
    (hT₁ : L / ((uBar - isenSoundSpeed a γ ρBar) / 2) < T₁)
    {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) :
    ∃ ε > 0, ∃ C₁ > 0,
      ∀ (w₁ w₂ : TauCeti.Wkp volume (intervalOpens 0 T₁) 2 2)
        (m₀ : ℝ → EuclideanSpace ℝ (Fin 2)),
        ContinuousOn m₀ (Icc 0 T₁) →
        (TauCeti.Wkp.value 2 w₁ =ᵐ[volume.restrict (Ioo 0 T₁)] fun t ↦ m₀ t 0) →
        (TauCeti.Wkp.value 2 w₂ =ᵐ[volume.restrict (Ioo 0 T₁)] fun t ↦ m₀ t 1) →
        m₀ 0 = 0 →
        HasDerivWithinAt m₀ 0 (Icc 0 T₁) 0 →
        ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 ≤ ε ^ 2 →
        ∃ (v₁ v₂ : ℝ → TauCeti.Wkp volume (intervalOpens 0 T₁) 2 2)
          (dx₁ dx₂ : ℝ → TauCeti.W1p volume (intervalOpens 0 T₁) 2)
          (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)),
          ContinuousOn v₁ (Icc 0 L) ∧ ContinuousOn v₂ (Icc 0 L) ∧
          ContinuousOn dx₁ (Icc 0 L) ∧ ContinuousOn dx₂ (Icc 0 L) ∧
          ContDiffOn ℝ 1 (fun x ↦ TauCeti.Wkp.lowerOrder 1 (v₁ x)) (Icc 0 L) ∧
          ContDiffOn ℝ 1 (fun x ↦ TauCeti.Wkp.lowerOrder 1 (v₂ x)) (Icc 0 L) ∧
          (∀ x ∈ Icc 0 L,
            HasDerivWithinAt (fun ξ ↦ TauCeti.Wkp.lowerOrder 1 (v₁ ξ)) (dx₁ x) (Icc 0 L) x ∧
            HasDerivWithinAt (fun ξ ↦ TauCeti.Wkp.lowerOrder 1 (v₂ ξ)) (dx₂ x) (Icc 0 L) x) ∧
          (∀ x ∈ Icc 0 L,
            ‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2 ≤ C₁ * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) ∧
            Real.sqrt (‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2) + Real.sqrt (‖dx₁ x‖ ^ 2 + ‖dx₂ x‖ ^ 2) ≤
              C₁ * Real.sqrt (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2)) ∧
          (∀ x ∈ Icc 0 L,
            (TauCeti.Wkp.value 2 (v₁ x) =ᵐ[volume.restrict (Ioo 0 T₁)] fun t ↦ m (t, x) 0) ∧
            (TauCeti.Wkp.value 2 (v₂ x) =ᵐ[volume.restrict (Ioo 0 T₁)] fun t ↦ m (t, x) 1) ∧
            (TauCeti.W1p.value (dx₁ x) =ᵐ[volume.restrict (Ioo 0 T₁)]
              fun t ↦ partialX (rectStripDomain 0 T₁ L) m (t, x) 0) ∧
            (TauCeti.W1p.value (dx₂ x) =ᵐ[volume.restrict (Ioo 0 T₁)]
              fun t ↦ partialX (rectStripDomain 0 T₁ L) m (t, x) 1)) ∧
          SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain 0 T₁ L) m ∧
          (∀ t ∈ Icc 0 T₁, m (t, 0) = m₀ t) ∧
          (∀ x ∈ Icc 0 L, m (0, x) = 0) ∧
          (∀ p ∈ rectStripDomain 0 T₁ L,
            let r := bgRiemannR a γ ρBar uBar α p.1 + m p 0
            let s := bgRiemannS a γ ρBar uBar α p.1 + m p 1
            (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ lambda1OfRiemann γ r s ∧
            lambda1OfRiemann γ r s < lambda2OfRiemann γ r s) ∧
          (∀ {m' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)},
            SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain 0 T₁ L) m' →
            (∀ t ∈ Icc 0 T₁, m' (t, 0) = m₀ t) →
            (∀ x ∈ Icc 0 L, m' (0, x) = 0) →
            ∀ p ∈ rectStripDomain 0 T₁ L, m' p = m p) := by
  obtain ⟨ε, hε, C₁, hC₁, hsol⟩ :=
    theorem4_2_initial_boundary_bc1 ha hγ hL hP hρBar huBar hsnc hT₁ hα
  refine ⟨ε, hε, C₁, hC₁, fun w₁ w₂ m₀ hm₀_cont hw₁ hw₂ hm₀_0 hm₀_d0 hw_le ↦ ?_⟩
  obtain ⟨v₁, v₂, dx₁, dx₂, m, hv₁_c, hv₂_c, hdx₁_c, hdx₂_c, hv₁_d, hv₂_d, hv_der, hv_en,
      hv_val, hm_pde, -, -, hm_bd, hm_init, hm_sup, hm_uniq⟩ :=
    hsol w₁ w₂ m₀ hm₀_cont hw₁ hw₂ hm₀_0 hm₀_d0 hw_le
  exact ⟨v₁, v₂, dx₁, dx₂, m, hv₁_c, hv₂_c, hdx₁_c, hdx₂_c, hv₁_d, hv₂_d, hv_der, hv_en,
    hv_val, hm_pde, hm_bd, hm_init, hm_sup, hm_uniq⟩

/-- Existential time-horizon form of `theorem4_2_initial_boundary_bc1`, producing an explicit
horizon `T₁ > L / ((uBar - isenSoundSpeed a γ ρBar) / 2)` together with `ε, C₁ > 0`. -/
theorem exists_time_horizon_initial_boundary {a γ L P ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hP : 0 < P) (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) :
    ∃ T₁ > L / ((uBar - isenSoundSpeed a γ ρBar) / 2), ∃ ε > 0, ∃ C₁ > 0,
      ∀ (w₁ w₂ : TauCeti.Wkp volume (intervalOpens 0 T₁) 2 2)
        (m₀ : ℝ → EuclideanSpace ℝ (Fin 2)),
        ContinuousOn m₀ (Icc 0 T₁) →
        (TauCeti.Wkp.value 2 w₁ =ᵐ[volume.restrict (Ioo 0 T₁)] fun t ↦ m₀ t 0) →
        (TauCeti.Wkp.value 2 w₂ =ᵐ[volume.restrict (Ioo 0 T₁)] fun t ↦ m₀ t 1) →
        m₀ 0 = 0 →
        HasDerivWithinAt m₀ 0 (Icc 0 T₁) 0 →
        ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 ≤ ε ^ 2 →
        ∃ (v₁ v₂ : ℝ → TauCeti.Wkp volume (intervalOpens 0 T₁) 2 2)
          (dx₁ dx₂ : ℝ → TauCeti.W1p volume (intervalOpens 0 T₁) 2)
          (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)),
          ContinuousOn v₁ (Icc 0 L) ∧ ContinuousOn v₂ (Icc 0 L) ∧
          ContinuousOn dx₁ (Icc 0 L) ∧ ContinuousOn dx₂ (Icc 0 L) ∧
          ContDiffOn ℝ 1 (fun x ↦ TauCeti.Wkp.lowerOrder 1 (v₁ x)) (Icc 0 L) ∧
          ContDiffOn ℝ 1 (fun x ↦ TauCeti.Wkp.lowerOrder 1 (v₂ x)) (Icc 0 L) ∧
          (∀ x ∈ Icc 0 L,
            HasDerivWithinAt (fun ξ ↦ TauCeti.Wkp.lowerOrder 1 (v₁ ξ)) (dx₁ x) (Icc 0 L) x ∧
            HasDerivWithinAt (fun ξ ↦ TauCeti.Wkp.lowerOrder 1 (v₂ ξ)) (dx₂ x) (Icc 0 L) x) ∧
          (∀ x ∈ Icc 0 L,
            ‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2 ≤ C₁ * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) ∧
            Real.sqrt (‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2) + Real.sqrt (‖dx₁ x‖ ^ 2 + ‖dx₂ x‖ ^ 2) ≤
              C₁ * Real.sqrt (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2)) ∧
          (∀ x ∈ Icc 0 L,
            (TauCeti.Wkp.value 2 (v₁ x) =ᵐ[volume.restrict (Ioo 0 T₁)] fun t ↦ m (t, x) 0) ∧
            (TauCeti.Wkp.value 2 (v₂ x) =ᵐ[volume.restrict (Ioo 0 T₁)] fun t ↦ m (t, x) 1) ∧
            (TauCeti.W1p.value (dx₁ x) =ᵐ[volume.restrict (Ioo 0 T₁)]
              fun t ↦ partialX (rectStripDomain 0 T₁ L) m (t, x) 0) ∧
            (TauCeti.W1p.value (dx₂ x) =ᵐ[volume.restrict (Ioo 0 T₁)]
              fun t ↦ partialX (rectStripDomain 0 T₁ L) m (t, x) 1)) ∧
          SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain 0 T₁ L) m ∧
          MemBC1On (rectStripDomain 0 T₁ L) m ∧
          c1NormOn (rectStripDomain 0 T₁ L) m ≤ C₁ * Real.sqrt (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) ∧
          (∀ t ∈ Icc 0 T₁, m (t, 0) = m₀ t) ∧
          (∀ x ∈ Icc 0 L, m (0, x) = 0) ∧
          (∀ p ∈ rectStripDomain 0 T₁ L,
            let r := bgRiemannR a γ ρBar uBar α p.1 + m p 0
            let s := bgRiemannS a γ ρBar uBar α p.1 + m p 1
            (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ lambda1OfRiemann γ r s ∧
            lambda1OfRiemann γ r s < lambda2OfRiemann γ r s) ∧
          (∀ {m' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)},
            SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain 0 T₁ L) m' →
            (∀ t ∈ Icc 0 T₁, m' (t, 0) = m₀ t) →
            (∀ x ∈ Icc 0 L, m' (0, x) = 0) →
            ∀ p ∈ rectStripDomain 0 T₁ L, m' p = m p) :=
  let T₀ := L / ((uBar - isenSoundSpeed a γ ρBar) / 2)
  ⟨T₀ + 1, lt_add_one T₀,
    theorem4_2_initial_boundary_bc1 ha hγ hL hP hρBar huBar hsnc (lt_add_one T₀) hα⟩

end InitialBoundaryValueSolver

/-! ### 4. Impossibility and Counterexample Without First-Order Corner Compatibility -/

section CornerIncompatibilityCounterexample

/-- **General impossibility without corner compatibility**: whenever `m₀ 0 ≠ 0` or
`¬ HasDerivWithinAt m₀ 0 (Icc 0 T₁) 0` (`T₁ > 0`, `L > 0`), the perturbation initial-boundary
value problem on `[0, T₁] × [0, L]` with `m (0, x) = 0` and `m (t, 0) = m₀ t` admits no $C^1$
solution. -/
theorem not_exists_perturbationIBVP_without_firstOrderCompat {a γ T₁ L ρBar uBar : ℝ}
    (hT₁ : 0 < T₁) (hL : 0 < L) {α : ℝ → ℝ} {m₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hincompat : m₀ 0 ≠ 0 ∨ ¬ HasDerivWithinAt m₀ 0 (Icc 0 T₁) 0) :
    ¬ ∃ m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2),
      SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain 0 T₁ L) m ∧
      (∀ t ∈ Icc 0 T₁, m (t, 0) = m₀ t) ∧
      (∀ x ∈ Icc 0 L, m (0, x) = 0) := by
  rintro ⟨m, hm, hbd, hinit⟩
  obtain ⟨h0, hd0⟩ := firstOrderCompat_of_satisfiesPerturbationPDEOn_rect hT₁ hL hm hinit hbd
  exact hincompat.elim (fun hne ↦ hne h0) (fun hnd ↦ hnd hd0)

/-- **Sharp counterexample when first-order corner compatibility is omitted**: for every
admissible supersonic background configuration and every `ε > 0`, there exist `P`-periodic $C^2$
supersonic boundary data `(ρL, uL)` satisfying zero-order compatibility `ρL 0 = ρBar`,
`uL 0 = uBar` whose induced perturbation boundary data `m₀` is smooth, `P`-periodic, satisfies
`m₀ 0 = 0` and `‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 ≤ ε ^ 2` on `(0, T₁)`, yet violates
`HasDerivWithinAt m₀ 0 (Icc 0 T₁) 0` and hence admits no $C^1([0, T₁] × [0, L])$ solution. -/
theorem counterexample_theorem4_2_without_firstOrderCompat {a γ L P T₁ ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hP : 0 < P) (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar)
    (hT₁ : L / ((uBar - isenSoundSpeed a γ ρBar) / 2) < T₁)
    {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρL uL : ℝ → ℝ) (m₀ : ℝ → EuclideanSpace ℝ (Fin 2))
      (w₁ w₂ : TauCeti.Wkp volume (intervalOpens 0 T₁) 2 2),
      ContDiff ℝ 2 ρL ∧ ContDiff ℝ 2 uL ∧
      Function.Periodic ρL P ∧ Function.Periodic uL P ∧
      ρL 0 = ρBar ∧ uL 0 = uBar ∧
      (∀ t : ℝ, 0 < ρL t ∧ isenSoundSpeed a γ (ρL t) < uL t ∧
        riemannBoundaryR a γ ρL uL t < riemannBoundaryS a γ ρL uL t) ∧
      (∀ t : ℝ, m₀ t = vec2OfComponents
        (riemannBoundaryR a γ ρL uL t - bgRiemannR a γ ρBar uBar α t)
        (riemannBoundaryS a γ ρL uL t - bgRiemannS a γ ρBar uBar α t)) ∧
      ContDiff ℝ ⊤ m₀ ∧ Function.Periodic m₀ P ∧ m₀ 0 = 0 ∧
      ¬ HasDerivWithinAt m₀ 0 (Icc 0 T₁) 0 ∧
      (TauCeti.Wkp.value 2 w₁ =ᵐ[volume.restrict (Ioo 0 T₁)] fun t ↦ m₀ t 0) ∧
      (TauCeti.Wkp.value 2 w₂ =ᵐ[volume.restrict (Ioo 0 T₁)] fun t ↦ m₀ t 1) ∧
      ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 ≤ ε ^ 2 ∧
      ¬ ∃ m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2),
        SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain 0 T₁ L) m ∧
        (∀ t ∈ Icc 0 T₁, m (t, 0) = m₀ t) ∧
        (∀ x ∈ Icc 0 L, m (0, x) = 0) := by
  let lam₀ : ℝ := (uBar - isenSoundSpeed a γ ρBar) / 2
  have hlam₀_pos : 0 < lam₀ := half_pos (sub_pos.mpr hsnc)
  have hT₁_pos : 0 < T₁ := (div_pos hL hlam₀_pos).trans hT₁
  let freq : ℝ := 2 * Real.pi / P
  have hfreq_pos : 0 < freq := div_pos (mul_pos two_pos Real.pi_pos) hP
  let K_w : ℝ := Real.sqrt (2 * T₁ * (1 + freq ^ 2 + freq ^ 4)) + 1
  have hK_w_pos : 0 < K_w := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos
  let δ : ℝ := min (ε / K_w) (lam₀ / 2)
  have hδ_pos : 0 < δ := lt_min (div_pos hε hK_w_pos) (half_pos hlam₀_pos)
  let g : ℝ → ℝ := fun t ↦ δ * Real.sin (freq * t)
  have hg_cd : ContDiff ℝ ⊤ g :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hg_per : Function.Periodic g P := fun t ↦ by
    have harg : freq * (t + P) = freq * t + 2 * Real.pi := by
      dsimp only [freq]; rw [mul_add, div_mul_cancel₀ _ hP.ne']
    dsimp only [g]; rw [harg, Real.sin_add_two_pi]
  have hg0 : g 0 = 0 := by simp [g]
  let ρL : ℝ → ℝ := fun _ ↦ ρBar
  let uL : ℝ → ℝ := fun t ↦ bgVelocity uBar α t + 2 * g t
  let m₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ vec2OfComponents (g t) (g t)
  have huBg_cd : ContDiff ℝ 2 (bgVelocity uBar α) := by
    have hF : ContDiff ℝ 2 (forcingIntegral α) :=
      (contDiff_forcingIntegral (n := 2) hα.contDiff).of_le (by norm_num)
    have heq : bgVelocity uBar α = fun t ↦ Real.exp (forcingIntegral α t) * uBar :=
      funext (bgVelocity_def uBar α)
    rw [heq]; exact (Real.contDiff_exp.comp hF).mul contDiff_const
  have huL_cd : ContDiff ℝ 2 uL := huBg_cd.add (contDiff_const.mul (hg_cd.of_le le_top))
  have huL_per : Function.Periodic uL P := fun t ↦ by
    dsimp only [uL]; rw [bgVelocity_periodic hα uBar t, hg_per t]
  have hphys : ∀ t : ℝ, 0 < ρL t ∧ isenSoundSpeed a γ (ρL t) < uL t ∧
      riemannBoundaryR a γ ρL uL t < riemannBoundaryS a γ ρL uL t := fun t ↦ by
    have hu_ge : uBar ≤ bgVelocity uBar α t := uBar_le_bgVelocity hP huBar.le hα t
    have hg_abs : |g t| ≤ δ := by
      dsimp only [g]; rw [abs_mul, abs_of_pos hδ_pos]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hδ_pos.le).trans_eq (mul_one δ)
    have hg_ge : -δ ≤ g t := (abs_le.mp hg_abs).1
    have hδ_lam : δ ≤ lam₀ / 2 := min_le_right _ _
    refine ⟨hρBar, ?_, ?_⟩
    · dsimp only [ρL, uL, lam₀] at hδ_lam ⊢; linarith
    · rw [riemannBoundaryR_def, riemannBoundaryS_def]
      exact riemannInvariantR_lt_riemannInvariantS ha hγ hρBar (uL t)
  have hm₀_eq : ∀ t : ℝ, m₀ t = vec2OfComponents
      (riemannBoundaryR a γ ρL uL t - bgRiemannR a γ ρBar uBar α t)
      (riemannBoundaryS a γ ρL uL t - bgRiemannS a γ ρBar uBar α t) := fun t ↦ by
    have hr : riemannBoundaryR a γ ρL uL t - bgRiemannR a γ ρBar uBar α t = g t := by
      rw [riemannBoundaryR_def, bgRiemannR_def, riemannInvariantR_eq_half_sub,
        riemannInvariantR_eq_half_sub]
      dsimp only [ρL, uL]; ring
    have hs : riemannBoundaryS a γ ρL uL t - bgRiemannS a γ ρBar uBar α t = g t := by
      rw [riemannBoundaryS_def, bgRiemannS_def, riemannInvariantS_eq_half_add,
        riemannInvariantS_eq_half_add]
      dsimp only [ρL, uL]; ring
    rw [hr, hs]
  have hm₀_cd : ContDiff ℝ ⊤ m₀ := by
    dsimp only [m₀]; simp only [vec2OfComponents_def]
    exact (hg_cd.smul contDiff_const).add (hg_cd.smul contDiff_const)
  have hm₀_per : Function.Periodic m₀ P := fun t ↦ by dsimp only [m₀]; rw [hg_per t]
  have hm₀_0 : m₀ 0 = 0 := by dsimp only [m₀]; rw [hg0, vec2OfComponents_zero_zero]
  have hdg : ∀ t : ℝ, HasDerivAt g (δ * freq * Real.cos (freq * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ ↦ freq * τ) freq t := by
      simpa using (hasDerivAt_id t).const_mul freq
    exact (((Real.hasDerivAt_sin (freq * t)).comp t h1).const_mul δ).congr_deriv (by ring)
  have hnot_d0 : ¬ HasDerivWithinAt m₀ 0 (Icc 0 T₁) 0 := fun hd0 ↦ by
    have hd_g0 : HasDerivWithinAt g 0 (Icc 0 T₁) 0 := by
      have h1 : HasDerivWithinAt (fun t ↦ m₀ t 0) 0 (Icc 0 T₁) 0 :=
        (coordCLM 0).hasFDerivAt.comp_hasDerivWithinAt 0 hd0
      have hfun : (fun t ↦ m₀ t 0) = g :=
        funext fun t ↦ vec2OfComponents_zero_apply (g t) (g t)
      rwa [hfun] at h1
    have heq := (uniqueDiffOn_Icc hT₁_pos 0 ⟨le_rfl, hT₁_pos.le⟩).eq_deriv _
      (hdg 0).hasDerivWithinAt hd_g0
    rw [mul_zero, Real.cos_zero, mul_one] at heq
    exact (mul_pos hδ_pos hfreq_pos).ne' heq
  have hg2 : ContDiff ℝ 2 g := hg_cd.of_le le_top
  obtain ⟨w, hw0, hw1, hw2⟩ := exists_wkp_two_of_contDiffOn_Icc hT₁_pos hg2.contDiffOn
  have hderiv_g : deriv g = fun t ↦ δ * freq * Real.cos (freq * t) := funext fun t ↦ (hdg t).deriv
  have hderiv2_g : iteratedDeriv 2 g = fun t ↦ -(δ * freq ^ 2 * Real.sin (freq * t)) :=
    funext fun t ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_g]
      have h1 : HasDerivAt (fun τ ↦ freq * τ) freq t := by
        simpa using (hasDerivAt_id t).const_mul freq
      exact (((Real.hasDerivAt_cos (freq * t)).comp t h1).const_mul (δ * freq)).congr_deriv
        (by ring) |>.deriv
  have hw_sq : ‖w‖ ^ 2 ≤ T₁ * ((1 + freq ^ 2 + freq ^ 4) * δ ^ 2) := by
    have hae : (fun x ↦ TauCeti.Wkp.value 2 w x ^ 2 +
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) x ^ 2 +
        TauCeti.Wkp.iteratedGradient 1 w x 1 ^ 2) =ᵐ[volume.restrict (Ioo 0 T₁)]
        fun x ↦ g x ^ 2 + deriv g x ^ 2 + iteratedDeriv 2 g x ^ 2 := by
      filter_upwards [hw0, hw1, hw2] with x hx0 hx1 hx2
      rw [hx0, hx1, hx2]
    rw [norm_sq_wkp_two_eq_setIntegral_Ioo w, integral_congr_ae hae,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT₁_pos.le]
    have hci : Continuous (fun t ↦ g t ^ 2 + deriv g t ^ 2 + iteratedDeriv 2 g t ^ 2) :=
      ((hg2.continuous.pow 2).add ((hg2.continuous_deriv one_le_two).pow 2)).add
        ((hg2.continuous_iteratedDeriv 2 le_rfl).pow 2)
    have hmono : ∫ t in (0 : ℝ)..T₁, (g t ^ 2 + deriv g t ^ 2 + iteratedDeriv 2 g t ^ 2) ≤
        ∫ _ in (0 : ℝ)..T₁, (1 + freq ^ 2 + freq ^ 4) * δ ^ 2 :=
      intervalIntegral.integral_mono_on hT₁_pos.le (hci.intervalIntegrable 0 T₁)
        intervalIntegrable_const fun t _ ↦ by
          rw [hderiv_g, hderiv2_g]
          have hs_sq : Real.sin (freq * t) ^ 2 ≤ 1 := by
            nlinarith [Real.sin_sq_add_cos_sq (freq * t), sq_nonneg (Real.cos (freq * t))]
          have hc_sq : Real.cos (freq * t) ^ 2 ≤ 1 := by
            nlinarith [Real.sin_sq_add_cos_sq (freq * t), sq_nonneg (Real.sin (freq * t))]
          dsimp only [g]
          have h0 : (δ * Real.sin (freq * t)) ^ 2 ≤ δ ^ 2 := by
            rw [mul_pow]; nlinarith [sq_nonneg δ]
          have h1 : (δ * freq * Real.cos (freq * t)) ^ 2 ≤ δ ^ 2 * freq ^ 2 := by
            rw [mul_pow, mul_pow]; nlinarith [sq_nonneg (δ * freq)]
          have h2 : (-(δ * freq ^ 2 * Real.sin (freq * t))) ^ 2 ≤ δ ^ 2 * freq ^ 4 := by
            rw [neg_sq, mul_pow, mul_pow, show (freq ^ 2) ^ 2 = freq ^ 4 by ring]
            nlinarith [sq_nonneg δ, sq_nonneg (freq ^ 2)]
          linarith
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  have hw_sum : ‖w‖ ^ 2 + ‖w‖ ^ 2 ≤ ε ^ 2 := by
    have h2w : ‖w‖ ^ 2 + ‖w‖ ^ 2 ≤ 2 * T₁ * (1 + freq ^ 2 + freq ^ 4) * δ ^ 2 := by linarith
    have hsqrt_le : Real.sqrt (2 * T₁ * (1 + freq ^ 2 + freq ^ 4)) ≤ K_w := by
      dsimp only [K_w]; linarith
    have hcoef_le : 2 * T₁ * (1 + freq ^ 2 + freq ^ 4) ≤ K_w ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * T₁ * (1 + freq ^ 2 + freq ^ 4))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    have hKδ_le : K_w * δ ≤ ε :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hK_w_pos.le).trans_eq
        (mul_div_cancel₀ ε hK_w_pos.ne')
    have hKδ_sq : K_w ^ 2 * δ ^ 2 ≤ ε ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hK_w_pos.le hδ_pos.le) hKδ_le 2
    exact h2w.trans ((mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg δ)).trans hKδ_sq)
  have hw0_m0 : TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo 0 T₁)] fun t ↦ m₀ t 0 :=
    hw0.trans (Eventually.of_forall fun t ↦ (vec2OfComponents_zero_apply (g t) (g t)).symm)
  have hw0_m1 : TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo 0 T₁)] fun t ↦ m₀ t 1 :=
    hw0.trans (Eventually.of_forall fun t ↦ (vec2OfComponents_one_apply (g t) (g t)).symm)
  exact ⟨ρL, uL, m₀, w, w, contDiff_const, huL_cd, fun _ ↦ rfl, huL_per, rfl,
    by simp [uL, hg0], hphys, hm₀_eq, hm₀_cd, hm₀_per, hm₀_0, hnot_d0, hw0_m0, hw0_m1, hw_sum,
    not_exists_perturbationIBVP_without_firstOrderCompat hT₁_pos hL (Or.inr hnot_d0)⟩

end CornerIncompatibilityCounterexample

end Papers.arxiv_2207_09116

end
