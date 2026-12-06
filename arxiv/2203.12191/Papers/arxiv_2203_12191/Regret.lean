module

/- Source paper attribution (adapted work):
Authors/Creators: Hailiang Liu, Xuping Tian
Title: An Adaptive Gradient Method with Energy and Momentum
Source: arXiv:2203.12191 (2022-03-23), https://arxiv.org/abs/2203.12191
Journal: Ann. Appl. Math. 38(2022)1-40, DOI: 10.4208/aam.OA-2021-0095
Copyright © 2022 Hailiang Liu and Xuping Tian
License: CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: provided without warranties (CC BY 4.0 Section 5).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the original authors or publisher is implied.
See README.md. -/

public import Papers.arxiv_2203_12191.Algorithm

import Papers.arxiv_2203_12191.EnergyBounds

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Convex.Strong

/-!
# Online Convex Optimization Regret Bounds for AEGDM

This module formalizes the online convex optimization regret analysis of AEGDM from Hailiang Liu
and Xuping Tian, *An Adaptive Gradient Method with Energy and Momentum* (`arXiv:2203.12191`,
Section 4.1 Theorem 4.3, Remark 4.4(i)–(ii), and Appendix C).

## Main declarations

- **Online regret and constants**: `onlineRegret`, `regretConstC1`,
  `regretConstC2`, with `_def`, `_zero`, `_succ`, and nonnegativity lemmas.
- **Box diameter helper**: `abs_sub_le_of_mem_boxSet`.
- **General Appendix C regret bound**: `traj_onlineRegret_le`,
  `traj_onlineRegret_le_of_energy_ge`.
- **Unprojected & projected regret guarantees (Theorem 4.3 & Remark 4.4(ii))**:
  `aegdm_regret_bound_of_mem`, `projectedAegdm_regret_bound`, `boxProjectedAegdm_regret_bound`.
- **Asymptotic average regret convergence (Remark 4.4(i))**:
  `aegdm_max_avg_regret_tendsto_zero_of_subhalf_decay`,
  `projectedAegdm_max_avg_regret_tendsto_zero_of_subhalf_decay`,
  `boxProjectedAegdm_max_avg_regret_tendsto_zero_of_subhalf_decay`,
  `aegdm_max_avg_regret_tendsto_zero_of_pos_inf`,
  `projectedAegdm_max_avg_regret_tendsto_zero_of_pos_inf`,
  `boxProjectedAegdm_max_avg_regret_tendsto_zero_of_pos_inf`,
  `aegdm_avg_regret_tendsto_zero_of_subhalf_decay`,
  `projectedAegdm_avg_regret_tendsto_zero_of_subhalf_decay`,
  `boxProjectedAegdm_avg_regret_tendsto_zero_of_subhalf_decay`,
  `aegdm_avg_regret_tendsto_zero_of_pos_inf`,
  `projectedAegdm_avg_regret_tendsto_zero_of_pos_inf`,
  `boxProjectedAegdm_avg_regret_tendsto_zero_of_pos_inf`.
- **Non-vacuity witnesses**: `projectedAegdm_regret_nontrivial_fin2`,
  `boxProjectedAegdm_regret_nontrivial_fin2`.

## Source correspondence

Anchored to `AEGDM.tex`:
- Section 4.1 (Theorem 4.3, Remark 4.4(i)–(ii), lines 441–491):
  `onlineRegret`, `regretConstC1`, `regretConstC2`,
  `aegdm_regret_bound_of_mem`, `projectedAegdm_regret_bound`, `boxProjectedAegdm_regret_bound`,
  `aegdm_max_avg_regret_tendsto_zero_of_pos_inf`,
  `aegdm_max_avg_regret_tendsto_zero_of_subhalf_decay`,
  `aegdm_avg_regret_tendsto_zero_of_pos_inf`,
  `aegdm_avg_regret_tendsto_zero_of_subhalf_decay`.
- Appendix C (lines 1315–1432):
  `traj_onlineRegret_le`, `traj_onlineRegret_le_of_energy_ge`.

## Formalization Notes

See `README.md#formalization-notes` (`Errata.lean`): Theorem 4.3 states
`\mu < 1` without `0 \le \mu` and omits an explicit iterate feasibility assumption
`\theta_t \in \Theta` for the unprojected update. Here `aegdm_regret_bound_of_mem` makes
`0 \le \mu`, `\theta_t \in \Theta`, and differentiability explicit; `projectedAegdm_regret_bound`
establishes the same regret bound unconditionally for metric-projected AEGDM onto an arbitrary
closed convex bounded set `\Theta`; and `boxProjectedAegdm_regret_bound` specializes to a
coordinate box `boxSet lo hi`.

For Remark 4.4(i) ("convergence in the sense that `\lim_{T \to \infty} R(T) / T = 0`" deduced from
the upper bound `R(T) = O(T^{(\alpha + 1) / 2})` for `\alpha < 1 / 2`), we state both the
unconditional no-regret upper-tail convergence `\max(R(T) / T, 0) \to 0`
(`*_max_avg_regret_tendsto_zero_*`, i.e. `\limsup_{T \to \infty} R(T) / T \le 0`) and the two-sided
corollary `R(T) / T \to 0` whenever `0 \le R(T)` (`*_avg_regret_tendsto_zero_*`, e.g. for stationary
`f_t = f` with `\theta^* = \mathrm{argmin}_{\theta \in \Theta} f(\theta)`).
-/

public section

open Filter Finset Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2203_12191

/-! ### Online regret definitions and constants -/

section Definitions

variable {n : ℕ}

/-- Cumulative online regret over `T` rounds relative to comparator `θStar`:
`R(T) = ∑ t ∈ Finset.range T, (f t (traj t) - f t θStar)`. -/
@[nolint defsWithUnderscore]
noncomputable def onlineRegret (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : ℕ → EuclideanSpace ℝ (Fin n)) (θStar : EuclideanSpace ℝ (Fin n)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, (f t (traj t) - f t θStar)

/-- Definitional unfolding of `onlineRegret`. -/
theorem onlineRegret_def (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : ℕ → EuclideanSpace ℝ (Fin n)) (θStar : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    onlineRegret f traj θStar T = ∑ t ∈ Finset.range T, (f t (traj t) - f t θStar) := by rfl

@[simp, grind =]
theorem onlineRegret_zero (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : ℕ → EuclideanSpace ℝ (Fin n)) (θStar : EuclideanSpace ℝ (Fin n)) :
    onlineRegret f traj θStar 0 = 0 := by
  simp [onlineRegret_def]

@[simp, grind =]
theorem onlineRegret_succ (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : ℕ → EuclideanSpace ℝ (Fin n)) (θStar : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    onlineRegret f traj θStar (T + 1) =
      onlineRegret f traj θStar T + (f T (traj T) - f T θStar) := by
  simp only [onlineRegret_def, Finset.sum_range_succ]

/-- Nonnegativity of `onlineRegret` when `f t θStar ≤ f t (traj t)` for each
`t < T`. -/
theorem onlineRegret_nonneg {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {traj : ℕ → EuclideanSpace ℝ (Fin n)} {θStar : EuclideanSpace ℝ (Fin n)} {T : ℕ}
    (hle : ∀ t < T, f t θStar ≤ f t (traj t)) :
    0 ≤ onlineRegret f traj θStar T := by
  rw [onlineRegret_def]
  exact Finset.sum_nonneg fun t ht ↦ sub_nonneg.mpr (hle t (Finset.mem_range.mp ht))

/-- Nonnegativity of `onlineRegret` from cumulative comparator optimality
`∑ t ∈ Finset.range T, f t θStar ≤ ∑ t ∈ Finset.range T, f t (traj t)`. -/
theorem onlineRegret_nonneg_of_sum_le {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {traj : ℕ → EuclideanSpace ℝ (Fin n)} {θStar : EuclideanSpace ℝ (Fin n)} {T : ℕ}
    (hle : ∑ t ∈ Finset.range T, f t θStar ≤ ∑ t ∈ Finset.range T, f t (traj t)) :
    0 ≤ onlineRegret f traj θStar T := by
  rw [onlineRegret_def, Finset.sum_sub_distrib]
  exact sub_nonneg.mpr hle

end Definitions

section Constants

/-- Leading regret constant `C₁ = √(2 n) (1 + μ) / (1 - μ) √B (f₀(θ₀) + c)^{1/4} D_∞` from
Theorem 4.3. -/
@[nolint defsWithUnderscore]
noncomputable def regretConstC1 (n : ℕ) (μ Dinf B f0c : ℝ) : ℝ :=
  Real.sqrt (2 * n) * (1 + μ) / (1 - μ) * Real.sqrt B * Real.sqrt (Real.sqrt f0c) * Dinf

/-- Definitional unfolding of `regretConstC1`. -/
theorem regretConstC1_def (n : ℕ) (μ Dinf B f0c : ℝ) :
    regretConstC1 n μ Dinf B f0c =
      Real.sqrt (2 * n) * (1 + μ) / (1 - μ) * Real.sqrt B *
        Real.sqrt (Real.sqrt f0c) * Dinf := by rfl

@[simp, grind =]
theorem regretConstC1_zero (μ Dinf B f0c : ℝ) :
    regretConstC1 0 μ Dinf B f0c = 0 := by
  simp [regretConstC1_def]

/-- Nonnegativity of `regretConstC1` when `0 ≤ μ < 1` and `0 ≤ Dinf`. -/
theorem regretConstC1_nonneg {μ Dinf : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hD : 0 ≤ Dinf)
    (n : ℕ) (B f0c : ℝ) :
    0 ≤ regretConstC1 n μ Dinf B f0c := by
  rw [regretConstC1_def]
  have h1 : 0 ≤ 1 + μ := by linarith
  have h2 : 0 ≤ 1 - μ := sub_nonneg.mpr hμ1.le
  positivity

/-- Additive regret constant `C₂ = n / (1 - μ)^2 √B √(f₀(θ₀) + c)` from Theorem 4.3. -/
@[nolint defsWithUnderscore]
noncomputable def regretConstC2 (n : ℕ) (μ B f0c : ℝ) : ℝ :=
  n / (1 - μ) ^ 2 * Real.sqrt B * Real.sqrt f0c

/-- Definitional unfolding of `regretConstC2`. -/
theorem regretConstC2_def (n : ℕ) (μ B f0c : ℝ) :
    regretConstC2 n μ B f0c = n / (1 - μ) ^ 2 * Real.sqrt B * Real.sqrt f0c := by rfl

@[simp, grind =]
theorem regretConstC2_zero (μ B f0c : ℝ) :
    regretConstC2 0 μ B f0c = 0 := by
  simp [regretConstC2_def]

/-- Successor formula in dimension `n` for `regretConstC2`. -/
theorem regretConstC2_succ (n : ℕ) (μ B f0c : ℝ) :
    regretConstC2 (n + 1) μ B f0c =
      regretConstC2 n μ B f0c + 1 / (1 - μ) ^ 2 * Real.sqrt B * Real.sqrt f0c := by
  simp only [regretConstC2_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Unconditional nonnegativity of `regretConstC2`. -/
theorem regretConstC2_nonneg (n : ℕ) (μ B f0c : ℝ) :
    0 ≤ regretConstC2 n μ B f0c := by
  rw [regretConstC2_def]
  positivity

/-- Coordinatewise `ℓ_∞` diameter bound on a box `boxSet lo hi` whose side lengths
satisfy `hi i - lo i ≤ Dinf`. -/
theorem abs_sub_le_of_mem_boxSet {n : ℕ} {lo hi : Fin n → ℝ} {Dinf : ℝ}
    (hwidth : ∀ i, hi i - lo i ≤ Dinf) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ boxSet lo hi) (hy : y ∈ boxSet lo hi) (i : Fin n) :
    |x i - y i| ≤ Dinf := by
  rw [mem_boxSet_iff] at hx hy
  obtain ⟨hx_lo, hx_hi⟩ := hx i
  obtain ⟨hy_lo, hy_hi⟩ := hy i
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (hwidth i)

end Constants

/-! ### Appendix C general regret decomposition and bounds -/

section AppendixC

variable {n : ℕ}

private lemma onlineRegret_le_sum_inner_gradient
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {traj : ℕ → EuclideanSpace ℝ (Fin n)}
    {Θ : Set (EuclideanSpace ℝ (Fin n))} {θStar : EuclideanSpace ℝ (Fin n)} {T : ℕ}
    (hθStar : θStar ∈ Θ) (hmem : ∀ t < T, traj t ∈ Θ)
    (hf_conv : ∀ t < T, ConvexOn ℝ Θ (f t))
    (hf_diff : ∀ t < T, DifferentiableAt ℝ (f t) (traj t)) :
    onlineRegret f traj θStar T ≤
      ∑ t ∈ Finset.range T, ⟪gradient (f t) (traj t), traj t - θStar⟫ := by
  rw [onlineRegret_def]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have htT : t < T := Finset.mem_range.mp ht
  have hsc : StrongConvexOn Θ 0 (f t) := strongConvexOn_zero.mpr (hf_conv t htT)
  have hfd : HasFDerivWithinAt (f t) (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (gradient (f t) (traj t))) Θ (traj t) :=
    (hf_diff t htT).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  have hle := hsc.add_add_le_of_hasFDerivWithinAt (hmem t htT) hθStar hfd
  simp only [zero_div, zero_mul, add_zero, InnerProductSpace.toDual_apply_apply] at hle
  have hneg : ⟪gradient (f t) (traj t), θStar - traj t⟫ =
      -⟪gradient (f t) (traj t), traj t - θStar⟫ := by
    rw [← inner_neg_right, neg_sub]
  linarith

private lemma onlineRegret_le_momentum_abs_sum
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {μ c Dinf B : ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin n))} {θStar : EuclideanSpace ℝ (Fin n)}
    {traj : ℕ → AEGDMState n} {T : ℕ}
    (hμ0 : 0 ≤ μ) (hD0 : 0 ≤ Dinf)
    (hm0 : ∀ i, (traj 0).momentum i = 0)
    (hm_succ : ∀ t i, (traj (t + 1)).momentum i =
      μ * (traj t).momentum i + transformedGrad (f t) c (traj t).theta i)
    (hθStar : θStar ∈ Θ) (hmem : ∀ t < T, (traj t).theta ∈ Θ)
    (hDinf : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i, |x i - y i| ≤ Dinf)
    (hf_conv : ∀ t < T, ConvexOn ℝ Θ (f t))
    (hf_diff : ∀ t < T, DifferentiableAt ℝ (f t) (traj t).theta)
    (hf_pos : ∀ t < T, 0 < f t (traj t).theta + c)
    (hf_le : ∀ t < T, f t (traj t).theta + c ≤ B) :
    onlineRegret f (fun t ↦ (traj t).theta) θStar T ≤
      2 * (1 + μ) * Real.sqrt B * Dinf *
        ∑ t ∈ Finset.range T, ∑ i : Fin n, |(traj (t + 1)).momentum i| := by
  have hgrad_le := onlineRegret_le_sum_inner_gradient hθStar hmem hf_conv hf_diff
  have hterm : ∀ t ∈ Finset.range T,
      ⟪gradient (f t) (traj t).theta, (traj t).theta - θStar⟫ ≤
        2 * Real.sqrt B * Dinf *
          ∑ i : Fin n, (|(traj (t + 1)).momentum i| + μ * |(traj t).momentum i|) := by
    intro t ht
    have htT : t < T := Finset.mem_range.mp ht
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsqrt_pos : 0 < Real.sqrt (f t (traj t).theta + c) :=
      Real.sqrt_pos.mpr (hf_pos t htT)
    have hgrad_eq : gradient (f t) (traj t).theta i =
        2 * Real.sqrt (f t (traj t).theta + c) *
          transformedGrad (f t) c (traj t).theta i := by
      rw [transformedGrad_apply]
      field_simp [hsqrt_pos.ne']
    have hv_eq : transformedGrad (f t) c (traj t).theta i =
        (traj (t + 1)).momentum i - μ * (traj t).momentum i := by
      linarith [hm_succ t i]
    have hv_abs : |transformedGrad (f t) c (traj t).theta i| ≤
        |(traj (t + 1)).momentum i| + μ * |(traj t).momentum i| := by
      rw [hv_eq, sub_eq_add_neg]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_neg, abs_mul, abs_of_nonneg hμ0]
    have hF_le : Real.sqrt (f t (traj t).theta + c) ≤ Real.sqrt B :=
      Real.sqrt_le_sqrt (hf_le t htT)
    have hθ_abs : |(traj t).theta i - θStar i| ≤ Dinf :=
      hDinf (traj t).theta (hmem t htT) θStar hθStar i
    have hin_le : inner ℝ (gradient (f t) (traj t).theta i) ((traj t).theta i - θStar i) ≤
        2 * Real.sqrt (f t (traj t).theta + c) *
          |transformedGrad (f t) c (traj t).theta i| * |(traj t).theta i - θStar i| := by
      simp only [RCLike.inner_apply, conj_trivial]
      calc ((traj t).theta i - θStar i) * gradient (f t) (traj t).theta i
          = 2 * Real.sqrt (f t (traj t).theta + c) *
              (transformedGrad (f t) c (traj t).theta i * ((traj t).theta i - θStar i)) := by
            rw [hgrad_eq]; ring
        _ ≤ 2 * Real.sqrt (f t (traj t).theta + c) *
              |transformedGrad (f t) c (traj t).theta i * ((traj t).theta i - θStar i)| := by
            exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ = 2 * Real.sqrt (f t (traj t).theta + c) *
              |transformedGrad (f t) c (traj t).theta i| * |(traj t).theta i - θStar i| := by
            rw [abs_mul]; ring
    calc inner ℝ (gradient (f t) (traj t).theta i) ((traj t).theta i - θStar i)
        ≤ 2 * Real.sqrt (f t (traj t).theta + c) *
            |transformedGrad (f t) c (traj t).theta i| * |(traj t).theta i - θStar i| := hin_le
      _ ≤ 2 * Real.sqrt B *
            (|(traj (t + 1)).momentum i| + μ * |(traj t).momentum i|) * Dinf := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hF_le (by positivity))
            hv_abs (abs_nonneg _) (by positivity)) hθ_abs (abs_nonneg _) (by positivity)
      _ = 2 * Real.sqrt B * Dinf *
            (|(traj (t + 1)).momentum i| + μ * |(traj t).momentum i|) := by ring
  have hsum_shift : ∑ t ∈ Finset.range T, ∑ i : Fin n, |(traj t).momentum i| ≤
      ∑ t ∈ Finset.range T, ∑ i : Fin n, |(traj (t + 1)).momentum i| := by
    cases T with
    | zero => simp
    | succ K =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [hm0, abs_zero, Finset.sum_const_zero, add_zero]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  calc onlineRegret f (fun t ↦ (traj t).theta) θStar T
      ≤ ∑ t ∈ Finset.range T, ⟪gradient (f t) (traj t).theta, (traj t).theta - θStar⟫ := hgrad_le
    _ ≤ ∑ t ∈ Finset.range T, 2 * Real.sqrt B * Dinf *
          ∑ i : Fin n, (|(traj (t + 1)).momentum i| + μ * |(traj t).momentum i|) :=
        Finset.sum_le_sum hterm
    _ = 2 * Real.sqrt B * Dinf *
          ((∑ t ∈ Finset.range T, ∑ i : Fin n, |(traj (t + 1)).momentum i|) +
            μ * (∑ t ∈ Finset.range T, ∑ i : Fin n, |(traj t).momentum i|)) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * Real.sqrt B * Dinf *
          ((∑ t ∈ Finset.range T, ∑ i : Fin n, |(traj (t + 1)).momentum i|) +
            μ * (∑ t ∈ Finset.range T, ∑ i : Fin n, |(traj (t + 1)).momentum i|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_shift hμ0)
    _ = 2 * (1 + μ) * Real.sqrt B * Dinf *
          ∑ t ∈ Finset.range T, ∑ i : Fin n, |(traj (t + 1)).momentum i| := by ring

private lemma sum_momentum_abs_le
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {η μ c f0c : ℝ}
    {traj : ℕ → AEGDMState n} (T : ℕ)
    (hη : 0 < η) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hf0c : 0 < f0c)
    (hr0 : ∀ i, (traj 0).energy i = Real.sqrt f0c)
    (hr_succ : ∀ t i, (traj (t + 1)).energy i =
      (traj t).energy i / (1 + 2 * η * (transformedGrad (f t) c (traj t).theta i) ^ 2))
    (hm0 : ∀ i, (traj 0).momentum i = 0)
    (hm_succ : ∀ t i, (traj (t + 1)).momentum i =
      μ * (traj t).momentum i + transformedGrad (f t) c (traj t).theta i) :
    ∑ t ∈ Finset.range T, ∑ i : Fin n, |(traj (t + 1)).momentum i| ≤
      Real.sqrt ((n : ℝ) * Real.sqrt f0c / (2 * η * (1 - μ) ^ 2)) *
        Real.sqrt ((T : ℝ) * ∑ i : Fin n, ((traj T).energy i)⁻¹) := by
  let S : Finset (ℕ × Fin n) := Finset.range T ×ˢ (Finset.univ : Finset (Fin n))
  have hr_pos : ∀ i t, 0 < (traj t).energy i := fun i t ↦
    seq_energy_pos (r := fun s ↦ (traj s).energy i)
      (v := fun s ↦ transformedGrad (f s) c (traj s).theta i)
      hη.le (by rw [hr0 i]; exact Real.sqrt_pos.mpr hf0c) (fun s ↦ hr_succ s i) t
  have hr_anti : ∀ i, Antitone (fun t ↦ (traj t).energy i) := fun i ↦
    seq_energy_antitone (r := fun s ↦ (traj s).energy i)
      (v := fun s ↦ transformedGrad (f s) c (traj s).theta i)
      hη.le (by rw [hr0 i]; exact Real.sqrt_nonneg _) (fun s ↦ hr_succ s i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun p ↦ (Real.sqrt ((traj (p.1 + 1)).energy p.2))⁻¹)
    (fun p ↦ Real.sqrt ((traj (p.1 + 1)).energy p.2) * |(traj (p.1 + 1)).momentum p.2|)
  have hLHS : ∑ p ∈ S,
      (Real.sqrt ((traj (p.1 + 1)).energy p.2))⁻¹ *
        (Real.sqrt ((traj (p.1 + 1)).energy p.2) * |(traj (p.1 + 1)).momentum p.2|) =
      ∑ t ∈ Finset.range T, ∑ i : Fin n, |(traj (t + 1)).momentum i| := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : Real.sqrt ((traj (t + 1)).energy i) ≠ 0 :=
      (Real.sqrt_pos.mpr (hr_pos i (t + 1))).ne'
    field_simp [hs]
  have hA : ∑ p ∈ S, ((Real.sqrt ((traj (p.1 + 1)).energy p.2))⁻¹) ^ 2 ≤
      (T : ℝ) * ∑ i : Fin n, ((traj T).energy i)⁻¹ := by
    calc ∑ p ∈ S, ((Real.sqrt ((traj (p.1 + 1)).energy p.2))⁻¹) ^ 2
        = ∑ p ∈ S, ((traj (p.1 + 1)).energy p.2)⁻¹ := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [inv_pow, Real.sq_sqrt (hr_pos p.2 (p.1 + 1)).le]
      _ = ∑ i : Fin n, ∑ t ∈ Finset.range T, ((traj (t + 1)).energy i)⁻¹ := by
          rw [Finset.sum_product_right]
      _ ≤ ∑ i : Fin n, ∑ _t ∈ Finset.range T, ((traj T).energy i)⁻¹ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t ht ↦ ?_
          have htT : t + 1 ≤ T := Finset.mem_range.mp ht
          exact inv_anti₀ (hr_pos i T) (hr_anti i htT)
      _ = (T : ℝ) * ∑ i : Fin n, ((traj T).energy i)⁻¹ := by
          simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  have hB : ∑ p ∈ S, (Real.sqrt ((traj (p.1 + 1)).energy p.2) *
        |(traj (p.1 + 1)).momentum p.2|) ^ 2 ≤
      (n : ℝ) * Real.sqrt f0c / (2 * η * (1 - μ) ^ 2) := by
    calc ∑ p ∈ S, (Real.sqrt ((traj (p.1 + 1)).energy p.2) *
            |(traj (p.1 + 1)).momentum p.2|) ^ 2
        = ∑ i : Fin n, ∑ t ∈ Finset.range T,
            (traj (t + 1)).energy i * ((traj (t + 1)).momentum i) ^ 2 := by
          rw [Finset.sum_product_right]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (hr_pos i (t + 1)).le, sq_abs]
      _ ≤ ∑ _i : Fin n, Real.sqrt f0c / (2 * η * (1 - μ) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hlem := seq_energy_momentum_sum_bound (r := fun t ↦ (traj t).energy i)
            (m := fun t ↦ (traj t).momentum i)
            (v := fun t ↦ transformedGrad (f t) c (traj t).theta i)
            hη hμ0 hμ1 (by rw [hr0 i]; exact Real.sqrt_nonneg _)
            (fun t ↦ hr_succ t i) (hm0 i) (fun t ↦ hm_succ t i) T
          simpa [hr0 i] using hlem
      _ = (n : ℝ) * Real.sqrt f0c / (2 * η * (1 - μ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_assoc']
  have hB_nonneg : 0 ≤ ∑ p ∈ S, (Real.sqrt ((traj (p.1 + 1)).energy p.2) *
      |(traj (p.1 + 1)).momentum p.2|) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod_le : (∑ t ∈ Finset.range T, ∑ i : Fin n, |(traj (t + 1)).momentum i|) ^ 2 ≤
      ((n : ℝ) * Real.sqrt f0c / (2 * η * (1 - μ) ^ 2)) *
        ((T : ℝ) * ∑ i : Fin n, ((traj T).energy i)⁻¹) := by
    rw [hLHS] at hcs
    calc (∑ t ∈ Finset.range T, ∑ i : Fin n, |(traj (t + 1)).momentum i|) ^ 2
        ≤ (∑ p ∈ S, ((Real.sqrt ((traj (p.1 + 1)).energy p.2))⁻¹) ^ 2) *
            (∑ p ∈ S, (Real.sqrt ((traj (p.1 + 1)).energy p.2) *
              |(traj (p.1 + 1)).momentum p.2|) ^ 2) := hcs
      _ ≤ ((T : ℝ) * ∑ i : Fin n, ((traj T).energy i)⁻¹) *
            ((n : ℝ) * Real.sqrt f0c / (2 * η * (1 - μ) ^ 2)) :=
          mul_le_mul hA hB hB_nonneg (mul_nonneg (Nat.cast_nonneg T)
            (Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (hr_pos i T)).le))
      _ = ((n : ℝ) * Real.sqrt f0c / (2 * η * (1 - μ) ^ 2)) *
            ((T : ℝ) * ∑ i : Fin n, ((traj T).energy i)⁻¹) := by ring
  refine (Real.le_sqrt_of_sq_le hprod_le).trans_eq ?_
  exact Real.sqrt_mul (by positivity) _

/-- **Appendix C general online regret bound**: any `AEGDMState` trajectory
`traj` satisfying the AEGDM energy and momentum recurrences, with iterates remaining in a convex
domain `Θ` of coordinate diameter `Dinf` on which `f t` is convex, differentiable at
`(traj t).theta`, and satisfies `0 < f t (traj t).theta + c ≤ B`, achieves the sharp `C₁`-bound
without the additive constant `C₂`. -/
theorem traj_onlineRegret_le (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (c : ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin n))} {θStar : EuclideanSpace ℝ (Fin n)} {Dinf B : ℝ}
    (traj : ℕ → AEGDMState n) (T : ℕ)
    (hr0 : ∀ i, (traj 0).energy i = Real.sqrt (f 0 (traj 0).theta + c))
    (hr_succ : ∀ t i, (traj (t + 1)).energy i =
      (traj t).energy i / (1 + 2 * η * (transformedGrad (f t) c (traj t).theta i) ^ 2))
    (hm0 : ∀ i, (traj 0).momentum i = 0)
    (hm_succ : ∀ t i, (traj (t + 1)).momentum i =
      μ * (traj t).momentum i + transformedGrad (f t) c (traj t).theta i)
    (hθStar : θStar ∈ Θ) (hmem : ∀ t < T, (traj t).theta ∈ Θ)
    (hDinf : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i, |x i - y i| ≤ Dinf)
    (hf_conv : ∀ t < T, ConvexOn ℝ Θ (f t))
    (hf_diff : ∀ t < T, DifferentiableAt ℝ (f t) (traj t).theta)
    (hf_pos : ∀ t < T, 0 < f t (traj t).theta + c)
    (hf_le : ∀ t < T, f t (traj t).theta + c ≤ B) :
    onlineRegret f (fun t ↦ (traj t).theta) θStar T ≤
      regretConstC1 n μ Dinf B (f 0 (traj 0).theta + c) *
        Real.sqrt (∑ i : Fin n, (η * (traj T).energy i)⁻¹) * Real.sqrt T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  by_cases hn : n = 0
  · subst hn
    have hgrad := onlineRegret_le_sum_inner_gradient hθStar hmem hf_conv hf_diff
    simp only [PiLp.inner_apply, Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero]
      at hgrad
    simpa [regretConstC1_zero] using hgrad
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have hD0 : 0 ≤ Dinf := by
    have h := hDinf θStar hθStar θStar hθStar i₀
    simpa only [sub_self, abs_zero] using h
  have hf0c : 0 < f 0 (traj 0).theta + c := hf_pos 0 hT
  have hreg_mom := onlineRegret_le_momentum_abs_sum hμ0 hD0 hm0 hm_succ hθStar hmem hDinf
    hf_conv hf_diff hf_pos hf_le
  have hmom_cs := sum_momentum_abs_le T hη hμ0 hμ1 hf0c hr0 hr_succ hm0 hm_succ
  have hr_pos : ∀ i, 0 < (traj T).energy i := fun i ↦
    seq_energy_pos (r := fun s ↦ (traj s).energy i)
      (v := fun s ↦ transformedGrad (f s) c (traj s).theta i)
      hη.le (by rw [hr0 i]; exact Real.sqrt_pos.mpr hf0c) (fun s ↦ hr_succ s i) T
  have hsum_inv_nonneg : 0 ≤ ∑ i : Fin n, ((traj T).energy i)⁻¹ :=
    Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (hr_pos i)).le
  have hcomb : onlineRegret f (fun t ↦ (traj t).theta) θStar T ≤
      2 * (1 + μ) * Real.sqrt B * Dinf *
        (Real.sqrt ((n : ℝ) * Real.sqrt (f 0 (traj 0).theta + c) / (2 * η * (1 - μ) ^ 2)) *
          Real.sqrt ((T : ℝ) * ∑ i : Fin n, ((traj T).energy i)⁻¹)) :=
    hreg_mom.trans (mul_le_mul_of_nonneg_left hmom_cs (by positivity))
  refine hcomb.trans_eq ?_
  have h1m_pos : 0 < 1 - μ := sub_pos.mpr hμ1
  have hη_sum : ∑ i : Fin n, (η * (traj T).energy i)⁻¹ =
      η⁻¹ * ∑ i : Fin n, ((traj T).energy i)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_inv]
  have hsqrt_T : Real.sqrt ((T : ℝ) * ∑ i : Fin n, ((traj T).energy i)⁻¹) =
      Real.sqrt (∑ i : Fin n, ((traj T).energy i)⁻¹) * Real.sqrt T := by
    rw [mul_comm, Real.sqrt_mul hsum_inv_nonneg]
  have hsqrt_const :
      Real.sqrt ((n : ℝ) * Real.sqrt (f 0 (traj 0).theta + c) / (2 * η * (1 - μ) ^ 2)) =
        Real.sqrt (2 * n) * Real.sqrt (Real.sqrt (f 0 (traj 0).theta + c)) /
          (2 * (1 - μ)) * Real.sqrt η⁻¹ := by
    have hsplit :
        (n : ℝ) * Real.sqrt (f 0 (traj 0).theta + c) / (2 * η * (1 - μ) ^ 2) =
          (2 * n * Real.sqrt (f 0 (traj 0).theta + c) / (2 * (1 - μ)) ^ 2) * η⁻¹ := by
      field_simp [hη.ne', h1m_pos.ne']
    rw [hsplit, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsqrt_eta : Real.sqrt η⁻¹ * Real.sqrt (∑ i : Fin n, ((traj T).energy i)⁻¹) =
      Real.sqrt (∑ i : Fin n, (η * (traj T).energy i)⁻¹) := by
    rw [← Real.sqrt_mul (inv_nonneg.mpr hη.le), hη_sum]
  rw [hsqrt_T, hsqrt_const, regretConstC1_def]
  calc 2 * (1 + μ) * Real.sqrt B * Dinf *
        ((Real.sqrt (2 * n) * Real.sqrt (Real.sqrt (f 0 (traj 0).theta + c)) /
            (2 * (1 - μ)) * Real.sqrt η⁻¹) *
          (Real.sqrt (∑ i : Fin n, ((traj T).energy i)⁻¹) * Real.sqrt T))
      = Real.sqrt (2 * n) * (1 + μ) / (1 - μ) * Real.sqrt B *
          Real.sqrt (Real.sqrt (f 0 (traj 0).theta + c)) * Dinf *
          (Real.sqrt η⁻¹ * Real.sqrt (∑ i : Fin n, ((traj T).energy i)⁻¹)) * Real.sqrt T := by
        field_simp [h1m_pos.ne']
    _ = Real.sqrt (2 * n) * (1 + μ) / (1 - μ) * Real.sqrt B *
          Real.sqrt (Real.sqrt (f 0 (traj 0).theta + c)) * Dinf *
          Real.sqrt (∑ i : Fin n, (η * (traj T).energy i)⁻¹) * Real.sqrt T := by
        rw [hsqrt_eta]

/-- Quantitative polynomial regret bound under a coordinatewise energy lower bound
`c_r * T ^ (-α) ≤ (traj T).energy i` for `1 ≤ T` (Remark 4.4(i) after Theorem 4.3):
`R(T) ≤ C₁ √(n / (η c_r)) T ^ ((α + 1) / 2) + C₂`. -/
theorem traj_onlineRegret_le_of_energy_ge (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (c : ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin n))} {θStar : EuclideanSpace ℝ (Fin n)} {Dinf B c_r α : ℝ}
    (traj : ℕ → AEGDMState n) {T : ℕ} (hT : 1 ≤ T) (hc_r : 0 < c_r)
    (hr0 : ∀ i, (traj 0).energy i = Real.sqrt (f 0 (traj 0).theta + c))
    (hr_succ : ∀ t i, (traj (t + 1)).energy i =
      (traj t).energy i / (1 + 2 * η * (transformedGrad (f t) c (traj t).theta i) ^ 2))
    (hm0 : ∀ i, (traj 0).momentum i = 0)
    (hm_succ : ∀ t i, (traj (t + 1)).momentum i =
      μ * (traj t).momentum i + transformedGrad (f t) c (traj t).theta i)
    (hθStar : θStar ∈ Θ) (hmem : ∀ t < T, (traj t).theta ∈ Θ)
    (hDinf : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i, |x i - y i| ≤ Dinf)
    (hf_conv : ∀ t < T, ConvexOn ℝ Θ (f t))
    (hf_diff : ∀ t < T, DifferentiableAt ℝ (f t) (traj t).theta)
    (hf_pos : ∀ t < T, 0 < f t (traj t).theta + c)
    (hf_le : ∀ t < T, f t (traj t).theta + c ≤ B)
    (h_r_ge : ∀ i, c_r * (T : ℝ) ^ (-α) ≤ (traj T).energy i) :
    onlineRegret f (fun t ↦ (traj t).theta) θStar T ≤
      regretConstC1 n μ Dinf B (f 0 (traj 0).theta + c) *
        Real.sqrt ((n : ℝ) / (η * c_r)) * (T : ℝ) ^ ((α + 1) / 2) +
        regretConstC2 n μ B (f 0 (traj 0).theta + c) := by
  have hbase := traj_onlineRegret_le f hη hμ0 hμ1 c traj T hr0 hr_succ hm0 hm_succ
    hθStar hmem hDinf hf_conv hf_diff hf_pos hf_le
  by_cases hn : n = 0
  · subst hn
    simpa [regretConstC1_zero, regretConstC2_zero] using hbase
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hD0 : 0 ≤ Dinf := by
    have h := hDinf θStar hθStar θStar hθStar ⟨0, hn_pos⟩
    simpa only [sub_self, abs_zero] using h
  have hC1 : 0 ≤ regretConstC1 n μ Dinf B (f 0 (traj 0).theta + c) :=
    regretConstC1_nonneg hμ0 hμ1 hD0 n B _
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hrpow_pos : 0 < c_r * (T : ℝ) ^ (-α) :=
    mul_pos hc_r (Real.rpow_pos_of_pos hT_pos (-α))
  have hsum_inv : ∑ i : Fin n, (η * (traj T).energy i)⁻¹ ≤
      (n : ℝ) / (η * c_r) * (T : ℝ) ^ α := by
    calc ∑ i : Fin n, (η * (traj T).energy i)⁻¹
        ≤ ∑ _i : Fin n, (η * (c_r * (T : ℝ) ^ (-α)))⁻¹ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact inv_anti₀ (mul_pos hη hrpow_pos) (mul_le_mul_of_nonneg_left (h_r_ge i) hη.le)
      _ = (n : ℝ) * (η * c_r)⁻¹ * ((T : ℝ) ^ (-α))⁻¹ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
      _ = (n : ℝ) / (η * c_r) * (T : ℝ) ^ α := by
          rw [← Real.rpow_neg hT_pos.le, neg_neg, div_eq_mul_inv]
  have hsqrt_le : Real.sqrt (∑ i : Fin n, (η * (traj T).energy i)⁻¹) * Real.sqrt T ≤
      Real.sqrt ((n : ℝ) / (η * c_r)) * (T : ℝ) ^ ((α + 1) / 2) := by
    have h1 := Real.sqrt_le_sqrt hsum_inv
    rw [Real.sqrt_mul (by positivity)] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (T : ℝ))
    refine hmul.trans_eq ?_
    have hpow : Real.sqrt ((T : ℝ) ^ α) * Real.sqrt (T : ℝ) = (T : ℝ) ^ ((α + 1) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le,
        ← Real.rpow_add hT_pos]
      congr 1
      ring
    rw [mul_assoc, hpow]
  rw [mul_assoc] at hbase
  have hmain := hbase.trans (mul_le_mul_of_nonneg_left hsqrt_le hC1)
  rw [← mul_assoc] at hmain
  exact le_add_of_le_of_nonneg hmain (regretConstC2_nonneg n μ B _)

end AppendixC

/-! ### Theorem 4.3 and box-projected variant (Remark 4.4(ii)) -/

section RegretBounds

variable {n : ℕ}

/-- **Theorem 4.3 for unprojected AEGDM**: under `0 < η`,
`0 ≤ μ < 1`, iterate feasibility `∀ t < T, (aegdmTraj f η μ c θ₀ t).theta ∈ Θ`, coordinate
diameter `Dinf` on `Θ`, convexity, differentiability, and `0 < f t θ_t + c ≤ B`,
`onlineRegret f (fun t ↦ (aegdmTraj f η μ c θ₀ t).theta) θStar T ≤
C₁ (∑ i, (η r_{T,i})⁻¹)^{1/2} √T + C₂`. -/
theorem aegdm_regret_bound_of_mem (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (c : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin n)} {Θ : Set (EuclideanSpace ℝ (Fin n))}
    {θStar : EuclideanSpace ℝ (Fin n)} {Dinf B : ℝ} (T : ℕ)
    (hθStar : θStar ∈ Θ)
    (hmem : ∀ t < T, (aegdmTraj f η μ c θ₀ t).theta ∈ Θ)
    (hDinf : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i, |x i - y i| ≤ Dinf)
    (hf_conv : ∀ t < T, ConvexOn ℝ Θ (f t))
    (hf_diff : ∀ t < T, DifferentiableAt ℝ (f t) (aegdmTraj f η μ c θ₀ t).theta)
    (hf_pos : ∀ t < T, 0 < f t (aegdmTraj f η μ c θ₀ t).theta + c)
    (hf_le : ∀ t < T, f t (aegdmTraj f η μ c θ₀ t).theta + c ≤ B) :
    onlineRegret f (fun t ↦ (aegdmTraj f η μ c θ₀ t).theta) θStar T ≤
      regretConstC1 n μ Dinf B (f 0 θ₀ + c) *
        Real.sqrt (∑ i : Fin n, (η * (aegdmTraj f η μ c θ₀ T).energy i)⁻¹) *
          Real.sqrt T +
        regretConstC2 n μ B (f 0 θ₀ + c) := by
  have hsharp := traj_onlineRegret_le f hη hμ0 hμ1 c (aegdmTraj f η μ c θ₀) T
    (fun i ↦ by simp)
    (fun t i ↦ by simp)
    (fun i ↦ by simp)
    (fun t i ↦ by simp)
    hθStar hmem hDinf hf_conv hf_diff hf_pos hf_le
  simp only [aegdmTraj_zero, AEGDMState.init_theta] at hsharp
  exact le_add_of_le_of_nonneg hsharp (regretConstC2_nonneg n μ B _)

/-- **Theorem 4.3 and Remark 4.4(ii) for general closed-convex projected AEGDM**:
for an arbitrary closed convex set `Θ` with coordinate diameter `Dinf` (`∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i,
|x i - y i| ≤ Dinf`), every iterate of `projectedAegdmTraj` starting from `θ₀ ∈ Θ` automatically
remains in `Θ`, yielding the unconditional Theorem 4.3 regret bound without an extra iterate
feasibility assumption. -/
theorem projectedAegdm_regret_bound {Θ : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ) {Dinf : ℝ}
    (hDinf : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i, |x i - y i| ≤ Dinf)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hθ₀ : θ₀ ∈ Θ) (hθStar : θStar ∈ Θ)
    {B : ℝ} (T : ℕ)
    (hf_conv : ∀ t < T, ConvexOn ℝ Θ (f t))
    (hf_diff : ∀ t < T, DifferentiableAt ℝ (f t)
      (projectedAegdmTraj Θ f η μ c θ₀ t).theta)
    (hf_pos : ∀ t < T, 0 < f t (projectedAegdmTraj Θ f η μ c θ₀ t).theta + c)
    (hf_le : ∀ t < T, f t (projectedAegdmTraj Θ f η μ c θ₀ t).theta + c ≤ B) :
    onlineRegret f (fun t ↦ (projectedAegdmTraj Θ f η μ c θ₀ t).theta) θStar T ≤
      regretConstC1 n μ Dinf B (f 0 θ₀ + c) *
        Real.sqrt (∑ i : Fin n,
          (η * (projectedAegdmTraj Θ f η μ c θ₀ T).energy i)⁻¹) *
          Real.sqrt T +
        regretConstC2 n μ B (f 0 θ₀ + c) := by
  have hsharp := traj_onlineRegret_le f hη hμ0 hμ1 c
    (projectedAegdmTraj Θ f η μ c θ₀) T
    (fun i ↦ by simp)
    (fun t i ↦ by simp)
    (fun i ↦ by simp)
    (fun t i ↦ by simp)
    hθStar
    (fun t _ ↦ projectedAegdmTraj_mem hclosed hconv f η μ c hθ₀ t)
    hDinf hf_conv hf_diff hf_pos hf_le
  simp only [projectedAegdmTraj_zero, AEGDMState.init_theta] at hsharp
  exact le_add_of_le_of_nonneg hsharp (regretConstC2_nonneg n μ B _)

/-- **Theorem 4.3 and Remark 4.4(ii) for box-projected AEGDM**: specialization of
`projectedAegdm_regret_bound` to a coordinate box `boxSet lo hi` with `∀ i, lo i ≤ hi i` and
side widths `hi i - lo i ≤ Dinf`; every iterate starting from `θ₀ ∈ boxSet lo hi` automatically
remains feasible, yielding the unconditional regret bound without assuming trajectory
feasibility. -/
theorem boxProjectedAegdm_regret_bound {lo hi : Fin n → ℝ} (hlo : ∀ i, lo i ≤ hi i)
    {Dinf : ℝ} (hwidth : ∀ i, hi i - lo i ≤ Dinf)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hθ₀ : θ₀ ∈ boxSet lo hi) (hθStar : θStar ∈ boxSet lo hi)
    {B : ℝ} (T : ℕ)
    (hf_conv : ∀ t < T, ConvexOn ℝ (boxSet lo hi) (f t))
    (hf_diff : ∀ t < T, DifferentiableAt ℝ (f t)
      (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta)
    (hf_pos : ∀ t < T, 0 < f t (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta + c)
    (hf_le : ∀ t < T, f t (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta + c ≤ B) :
    onlineRegret f (fun t ↦ (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta) θStar T ≤
      regretConstC1 n μ Dinf B (f 0 θ₀ + c) *
        Real.sqrt (∑ i : Fin n,
          (η * (boxProjectedAegdmTraj lo hi f η μ c θ₀ T).energy i)⁻¹) *
          Real.sqrt T +
        regretConstC2 n μ B (f 0 θ₀ + c) := by
  have heq : boxProjectedAegdmTraj lo hi f η μ c θ₀ =
      projectedAegdmTraj (boxSet lo hi) f η μ c θ₀ :=
    funext fun t ↦ (projectedAegdmTraj_boxSet_eq_boxProjectedAegdmTraj hlo f η μ c θ₀ t).symm
  rw [heq] at hf_diff hf_pos hf_le ⊢
  exact projectedAegdm_regret_bound (isClosed_boxSet lo hi) (convex_boxSet lo hi)
    (fun _ hx _ hy i ↦ abs_sub_le_of_mem_boxSet hwidth hx hy i)
    f hη hμ0 hμ1 c hθ₀ hθStar T hf_conv hf_diff hf_pos hf_le

end RegretBounds

/-! ### Remark 4.4(i): average regret convergence `R(T) / T → 0` -/

section AverageRegret

variable {n : ℕ}

private theorem traj_max_avg_regret_tendsto_zero_of_decay
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {Θ : Set (EuclideanSpace ℝ (Fin n))}
    {θStar : ℕ → EuclideanSpace ℝ (Fin n)} {Dinf B c_r α : ℝ}
    (traj : ℕ → AEGDMState n) (hc_r : 0 < c_r) (hα : α < 1 / 2)
    (hr0 : ∀ i, (traj 0).energy i = Real.sqrt (f 0 (traj 0).theta + c))
    (hr_succ : ∀ t i, (traj (t + 1)).energy i =
      (traj t).energy i / (1 + 2 * η * (transformedGrad (f t) c (traj t).theta i) ^ 2))
    (hm0 : ∀ i, (traj 0).momentum i = 0)
    (hm_succ : ∀ t i, (traj (t + 1)).momentum i =
      μ * (traj t).momentum i + transformedGrad (f t) c (traj t).theta i)
    (hθStar : ∀ T, θStar T ∈ Θ) (hmem : ∀ t, (traj t).theta ∈ Θ)
    (hDinf : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i, |x i - y i| ≤ Dinf)
    (hf_conv : ∀ t, ConvexOn ℝ Θ (f t))
    (hf_diff : ∀ t, DifferentiableAt ℝ (f t) (traj t).theta)
    (hf_pos : ∀ t, 0 < f t (traj t).theta + c)
    (hf_le : ∀ t, f t (traj t).theta + c ≤ B)
    (h_r_ge : ∀ᶠ (T : ℕ) in atTop, ∀ i, c_r * (T : ℝ) ^ (-α) ≤ (traj T).energy i) :
    Tendsto (fun T : ℕ ↦
      max (onlineRegret f (fun t ↦ (traj t).theta) (θStar T) T / (T : ℝ)) 0)
      atTop (𝓝 0) := by
  let K : ℝ := regretConstC1 n μ Dinf B (f 0 (traj 0).theta + c) *
    Real.sqrt ((n : ℝ) / (η * c_r))
  let C2 : ℝ := regretConstC2 n μ B (f 0 (traj 0).theta + c)
  have hupper_tendsto :
      Tendsto (fun T : ℕ ↦ max (K * (T : ℝ) ^ (-((1 - α) / 2)) + C2 / (T : ℝ)) 0)
        atTop (𝓝 0) := by
    have hexp_pos : 0 < (1 - α) / 2 := by linarith
    have hpow : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-((1 - α) / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun T : ℕ ↦ K * (T : ℝ) ^ (-((1 - α) / 2))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hpow
    have h2 : Tendsto (fun T : ℕ ↦ C2 / (T : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum_t : Tendsto (fun T : ℕ ↦ K * (T : ℝ) ^ (-((1 - α) / 2)) + C2 / (T : ℝ))
        atTop (𝓝 0) := by simpa using h1.add h2
    simpa using hsum_t.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hlow : ∀ᶠ T in atTop,
      (0 : ℝ) ≤ max (onlineRegret f (fun t ↦ (traj t).theta) (θStar T) T / (T : ℝ)) 0 :=
    Eventually.of_forall fun _ ↦ le_max_right _ 0
  have hhigh : ∀ᶠ T in atTop,
      max (onlineRegret f (fun t ↦ (traj t).theta) (θStar T) T / (T : ℝ)) 0 ≤
        max (K * (T : ℝ) ^ (-((1 - α) / 2)) + C2 / (T : ℝ)) 0 := by
    filter_upwards [eventually_ge_atTop 1, h_r_ge] with T hT h_ge
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hreg := traj_onlineRegret_le_of_energy_ge f hη hμ0 hμ1 c traj hT hc_r
      hr0 hr_succ hm0 hm_succ (hθStar T) (fun t _ ↦ hmem t) hDinf
      (fun t _ ↦ hf_conv t) (fun t _ ↦ hf_diff t) (fun t _ ↦ hf_pos t)
      (fun t _ ↦ hf_le t) h_ge
    have hdiv : onlineRegret f (fun t ↦ (traj t).theta) (θStar T) T / (T : ℝ) ≤
        K * (T : ℝ) ^ (-((1 - α) / 2)) + C2 / (T : ℝ) := by
      refine (div_le_div_of_nonneg_right hreg hT_pos.le).trans_eq ?_
      have hrpow_div : (T : ℝ) ^ ((α + 1) / 2) / (T : ℝ) = (T : ℝ) ^ (-((1 - α) / 2)) := by
        conv_lhs => rhs; rw [← Real.rpow_one (T : ℝ)]
        rw [← Real.rpow_sub hT_pos]
        congr 1
        ring
      rw [add_div, mul_div_assoc, hrpow_div]
    exact max_le_max_right 0 hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto hlow hhigh

private theorem traj_avg_regret_tendsto_zero_of_decay
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {Θ : Set (EuclideanSpace ℝ (Fin n))}
    {θStar : ℕ → EuclideanSpace ℝ (Fin n)} {Dinf B c_r α : ℝ}
    (traj : ℕ → AEGDMState n) (hc_r : 0 < c_r) (hα : α < 1 / 2)
    (hr0 : ∀ i, (traj 0).energy i = Real.sqrt (f 0 (traj 0).theta + c))
    (hr_succ : ∀ t i, (traj (t + 1)).energy i =
      (traj t).energy i / (1 + 2 * η * (transformedGrad (f t) c (traj t).theta i) ^ 2))
    (hm0 : ∀ i, (traj 0).momentum i = 0)
    (hm_succ : ∀ t i, (traj (t + 1)).momentum i =
      μ * (traj t).momentum i + transformedGrad (f t) c (traj t).theta i)
    (hθStar : ∀ T, θStar T ∈ Θ) (hmem : ∀ t, (traj t).theta ∈ Θ)
    (hDinf : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i, |x i - y i| ≤ Dinf)
    (hf_conv : ∀ t, ConvexOn ℝ Θ (f t))
    (hf_diff : ∀ t, DifferentiableAt ℝ (f t) (traj t).theta)
    (hf_pos : ∀ t, 0 < f t (traj t).theta + c)
    (hf_le : ∀ t, f t (traj t).theta + c ≤ B)
    (h_sum : ∀ T, ∑ t ∈ Finset.range T, f t (θStar T) ≤
      ∑ t ∈ Finset.range T, f t (traj t).theta)
    (h_r_ge : ∀ᶠ (T : ℕ) in atTop, ∀ i, c_r * (T : ℝ) ^ (-α) ≤ (traj T).energy i) :
    Tendsto (fun T : ℕ ↦
      onlineRegret f (fun t ↦ (traj t).theta) (θStar T) T / (T : ℝ)) atTop (𝓝 0) := by
  have hmax := traj_max_avg_regret_tendsto_zero_of_decay f hη hμ0 hμ1 c traj hc_r hα
    hr0 hr_succ hm0 hm_succ hθStar hmem hDinf hf_conv hf_diff hf_pos hf_le h_r_ge
  refine hmax.congr fun T ↦ max_eq_left ?_
  exact div_nonneg (onlineRegret_nonneg_of_sum_le (h_sum T)) (Nat.cast_nonneg T)

/-- **Unconditional Remark 4.4(i) after Theorem 4.3 for unprojected AEGDM**: under an algebraic
energy decay lower bound `c_r * T ^ (-α) ≤ r_{T, i}` for large `T` with `α < 1 / 2`, the positive
part `max (R(T) / T) 0` of time-averaged regret converges to `0` (`limsup_{T → ∞} R(T) / T ≤ 0`)
without assuming `0 ≤ R(T)`. -/
theorem aegdm_max_avg_regret_tendsto_zero_of_subhalf_decay
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)}
    {Θ : Set (EuclideanSpace ℝ (Fin n))} {θStar : ℕ → EuclideanSpace ℝ (Fin n)}
    {Dinf B c_r α : ℝ} (hc_r : 0 < c_r) (hα : α < 1 / 2)
    (hθStar : ∀ T, θStar T ∈ Θ)
    (hmem : ∀ t, (aegdmTraj f η μ c θ₀ t).theta ∈ Θ)
    (hDinf : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i, |x i - y i| ≤ Dinf)
    (hf_conv : ∀ t, ConvexOn ℝ Θ (f t))
    (hf_diff : ∀ t, DifferentiableAt ℝ (f t) (aegdmTraj f η μ c θ₀ t).theta)
    (hf_pos : ∀ t, 0 < f t (aegdmTraj f η μ c θ₀ t).theta + c)
    (hf_le : ∀ t, f t (aegdmTraj f η μ c θ₀ t).theta + c ≤ B)
    (h_r_ge : ∀ᶠ (T : ℕ) in atTop, ∀ i, c_r * (T : ℝ) ^ (-α) ≤
      (aegdmTraj f η μ c θ₀ T).energy i) :
    Tendsto (fun T : ℕ ↦
      max (onlineRegret f (fun t ↦ (aegdmTraj f η μ c θ₀ t).theta) (θStar T) T / (T : ℝ)) 0)
      atTop (𝓝 0) :=
  traj_max_avg_regret_tendsto_zero_of_decay f hη hμ0 hμ1 c (aegdmTraj f η μ c θ₀) hc_r hα
    (fun i ↦ by simp) (fun t i ↦ by simp) (fun i ↦ by simp) (fun t i ↦ by simp)
    hθStar hmem hDinf hf_conv hf_diff hf_pos hf_le h_r_ge

/-- **Unconditional Remark 4.4(i)–(ii) for box-projected AEGDM under sub-half energy decay**:
`max (R(T) / T) 0 → 0` when `c_r * T ^ (-α) ≤ r_{T, i}` for large `T` with `α < 1 / 2`. -/
theorem boxProjectedAegdm_max_avg_regret_tendsto_zero_of_subhalf_decay
    {lo hi : Fin n → ℝ} (hlo : ∀ i, lo i ≤ hi i) {Dinf : ℝ}
    (hwidth : ∀ i, hi i - lo i ≤ Dinf)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ boxSet lo hi)
    {θStar : ℕ → EuclideanSpace ℝ (Fin n)} {B c_r α : ℝ} (hc_r : 0 < c_r)
    (hα : α < 1 / 2) (hθStar : ∀ T, θStar T ∈ boxSet lo hi)
    (hf_conv : ∀ t, ConvexOn ℝ (boxSet lo hi) (f t))
    (hf_diff : ∀ t, DifferentiableAt ℝ (f t)
      (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta)
    (hf_pos : ∀ t, 0 < f t (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta + c)
    (hf_le : ∀ t, f t (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta + c ≤ B)
    (h_r_ge : ∀ᶠ (T : ℕ) in atTop, ∀ i, c_r * (T : ℝ) ^ (-α) ≤
      (boxProjectedAegdmTraj lo hi f η μ c θ₀ T).energy i) :
    Tendsto (fun T : ℕ ↦
      max (onlineRegret f (fun t ↦ (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta)
        (θStar T) T / (T : ℝ)) 0)
      atTop (𝓝 0) :=
  traj_max_avg_regret_tendsto_zero_of_decay f hη hμ0 hμ1 c
    (boxProjectedAegdmTraj lo hi f η μ c θ₀) hc_r hα
    (fun i ↦ by simp) (fun t i ↦ by simp) (fun i ↦ by simp) (fun t i ↦ by simp)
    hθStar (fun t ↦ boxProjectedAegdmTraj_mem hlo f η μ c hθ₀ t)
    (fun _ hx _ hy i ↦ abs_sub_le_of_mem_boxSet hwidth hx hy i)
    hf_conv hf_diff hf_pos hf_le h_r_ge

/-- **Unconditional Remark 4.4(i) after Theorem 4.3 for unprojected AEGDM (`r^*_i > 0`)**:
when energies stay bounded below by `rmin > 0`, `max (R(T) / T) 0 → 0`. -/
theorem aegdm_max_avg_regret_tendsto_zero_of_pos_inf
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)}
    {Θ : Set (EuclideanSpace ℝ (Fin n))} {θStar : ℕ → EuclideanSpace ℝ (Fin n)}
    {Dinf B rmin : ℝ} (hrmin : 0 < rmin)
    (hθStar : ∀ T, θStar T ∈ Θ)
    (hmem : ∀ t, (aegdmTraj f η μ c θ₀ t).theta ∈ Θ)
    (hDinf : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i, |x i - y i| ≤ Dinf)
    (hf_conv : ∀ t, ConvexOn ℝ Θ (f t))
    (hf_diff : ∀ t, DifferentiableAt ℝ (f t) (aegdmTraj f η μ c θ₀ t).theta)
    (hf_pos : ∀ t, 0 < f t (aegdmTraj f η μ c θ₀ t).theta + c)
    (hf_le : ∀ t, f t (aegdmTraj f η μ c θ₀ t).theta + c ≤ B)
    (h_r_ge : ∀ T i, rmin ≤ (aegdmTraj f η μ c θ₀ T).energy i) :
    Tendsto (fun T : ℕ ↦
      max (onlineRegret f (fun t ↦ (aegdmTraj f η μ c θ₀ t).theta) (θStar T) T / (T : ℝ)) 0)
      atTop (𝓝 0) :=
  aegdm_max_avg_regret_tendsto_zero_of_subhalf_decay f hη hμ0 hμ1 c hrmin
    (by norm_num : (0 : ℝ) < 1 / 2) hθStar hmem hDinf hf_conv hf_diff hf_pos hf_le
    (Eventually.of_forall fun (T : ℕ) i ↦ by simpa using h_r_ge T i)

/-- **Unconditional Remark 4.4(i)–(ii) for box-projected AEGDM (`r^*_i > 0`)**:
when energies stay bounded below by `rmin > 0`, `max (R(T) / T) 0 → 0`. -/
theorem boxProjectedAegdm_max_avg_regret_tendsto_zero_of_pos_inf
    {lo hi : Fin n → ℝ} (hlo : ∀ i, lo i ≤ hi i) {Dinf : ℝ}
    (hwidth : ∀ i, hi i - lo i ≤ Dinf)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ boxSet lo hi)
    {θStar : ℕ → EuclideanSpace ℝ (Fin n)} {B rmin : ℝ} (hrmin : 0 < rmin)
    (hθStar : ∀ T, θStar T ∈ boxSet lo hi)
    (hf_conv : ∀ t, ConvexOn ℝ (boxSet lo hi) (f t))
    (hf_diff : ∀ t, DifferentiableAt ℝ (f t)
      (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta)
    (hf_pos : ∀ t, 0 < f t (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta + c)
    (hf_le : ∀ t, f t (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta + c ≤ B)
    (h_r_ge : ∀ T i, rmin ≤ (boxProjectedAegdmTraj lo hi f η μ c θ₀ T).energy i) :
    Tendsto (fun T : ℕ ↦
      max (onlineRegret f (fun t ↦ (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta)
        (θStar T) T / (T : ℝ)) 0)
      atTop (𝓝 0) :=
  boxProjectedAegdm_max_avg_regret_tendsto_zero_of_subhalf_decay hlo hwidth f hη hμ0 hμ1 c hθ₀
    hrmin (by norm_num : (0 : ℝ) < 1 / 2) hθStar hf_conv hf_diff hf_pos hf_le
    (Eventually.of_forall fun (T : ℕ) i ↦ by simpa using h_r_ge T i)

/-- **Remark 4.4(i) after Theorem 4.3 for unprojected AEGDM**: when the coordinate energies
satisfy an algebraic decay lower bound `c_r * T ^ (-α) ≤ r_{T, i}` for large `T` with
`α < 1 / 2` (covering the paper's `0 < α < 1 / 2` regime), and `0 ≤ R(T)`, the time-averaged
regret `R(T) / T` converges to `0`. -/
theorem aegdm_avg_regret_tendsto_zero_of_subhalf_decay
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)}
    {Θ : Set (EuclideanSpace ℝ (Fin n))} {θStar : ℕ → EuclideanSpace ℝ (Fin n)}
    {Dinf B c_r α : ℝ} (hc_r : 0 < c_r) (hα : α < 1 / 2)
    (hθStar : ∀ T, θStar T ∈ Θ)
    (hmem : ∀ t, (aegdmTraj f η μ c θ₀ t).theta ∈ Θ)
    (hDinf : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i, |x i - y i| ≤ Dinf)
    (hf_conv : ∀ t, ConvexOn ℝ Θ (f t))
    (hf_diff : ∀ t, DifferentiableAt ℝ (f t) (aegdmTraj f η μ c θ₀ t).theta)
    (hf_pos : ∀ t, 0 < f t (aegdmTraj f η μ c θ₀ t).theta + c)
    (hf_le : ∀ t, f t (aegdmTraj f η μ c θ₀ t).theta + c ≤ B)
    (h_sum : ∀ T, ∑ t ∈ Finset.range T, f t (θStar T) ≤
      ∑ t ∈ Finset.range T, f t (aegdmTraj f η μ c θ₀ t).theta)
    (h_r_ge : ∀ᶠ (T : ℕ) in atTop, ∀ i, c_r * (T : ℝ) ^ (-α) ≤
      (aegdmTraj f η μ c θ₀ T).energy i) :
    Tendsto (fun T : ℕ ↦
      onlineRegret f (fun t ↦ (aegdmTraj f η μ c θ₀ t).theta) (θStar T) T / (T : ℝ))
      atTop (𝓝 0) :=
  traj_avg_regret_tendsto_zero_of_decay f hη hμ0 hμ1 c (aegdmTraj f η μ c θ₀) hc_r hα
    (fun i ↦ by simp) (fun t i ↦ by simp) (fun i ↦ by simp) (fun t i ↦ by simp)
    hθStar hmem hDinf hf_conv hf_diff hf_pos hf_le h_sum h_r_ge

/-- **Remark 4.4(i)–(ii) for box-projected AEGDM under sub-half energy decay**:
`R(T) / T → 0` when `c_r * T ^ (-α) ≤ r_{T, i}` for large `T` with `α < 1 / 2` and `0 ≤ R(T)`. -/
theorem boxProjectedAegdm_avg_regret_tendsto_zero_of_subhalf_decay
    {lo hi : Fin n → ℝ} (hlo : ∀ i, lo i ≤ hi i) {Dinf : ℝ}
    (hwidth : ∀ i, hi i - lo i ≤ Dinf)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ boxSet lo hi)
    {θStar : ℕ → EuclideanSpace ℝ (Fin n)} {B c_r α : ℝ} (hc_r : 0 < c_r)
    (hα : α < 1 / 2) (hθStar : ∀ T, θStar T ∈ boxSet lo hi)
    (hf_conv : ∀ t, ConvexOn ℝ (boxSet lo hi) (f t))
    (hf_diff : ∀ t, DifferentiableAt ℝ (f t)
      (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta)
    (hf_pos : ∀ t, 0 < f t (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta + c)
    (hf_le : ∀ t, f t (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta + c ≤ B)
    (h_sum : ∀ T, ∑ t ∈ Finset.range T, f t (θStar T) ≤
      ∑ t ∈ Finset.range T, f t (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta)
    (h_r_ge : ∀ᶠ (T : ℕ) in atTop, ∀ i, c_r * (T : ℝ) ^ (-α) ≤
      (boxProjectedAegdmTraj lo hi f η μ c θ₀ T).energy i) :
    Tendsto (fun T : ℕ ↦
      onlineRegret f (fun t ↦ (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta)
        (θStar T) T / (T : ℝ))
      atTop (𝓝 0) :=
  traj_avg_regret_tendsto_zero_of_decay f hη hμ0 hμ1 c
    (boxProjectedAegdmTraj lo hi f η μ c θ₀) hc_r hα
    (fun i ↦ by simp) (fun t i ↦ by simp) (fun i ↦ by simp) (fun t i ↦ by simp)
    hθStar (fun t ↦ boxProjectedAegdmTraj_mem hlo f η μ c hθ₀ t)
    (fun _ hx _ hy i ↦ abs_sub_le_of_mem_boxSet hwidth hx hy i)
    hf_conv hf_diff hf_pos hf_le h_sum h_r_ge

/-- **Remark 4.4(i) after Theorem 4.3 for unprojected AEGDM (`r^*_i > 0`)**: when energies
stay bounded below by `rmin > 0` and `0 ≤ R(T)`, `R(T)` is `O(√T)` and `R(T) / T → 0`. -/
theorem aegdm_avg_regret_tendsto_zero_of_pos_inf
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)}
    {Θ : Set (EuclideanSpace ℝ (Fin n))} {θStar : ℕ → EuclideanSpace ℝ (Fin n)}
    {Dinf B rmin : ℝ} (hrmin : 0 < rmin)
    (hθStar : ∀ T, θStar T ∈ Θ)
    (hmem : ∀ t, (aegdmTraj f η μ c θ₀ t).theta ∈ Θ)
    (hDinf : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i, |x i - y i| ≤ Dinf)
    (hf_conv : ∀ t, ConvexOn ℝ Θ (f t))
    (hf_diff : ∀ t, DifferentiableAt ℝ (f t) (aegdmTraj f η μ c θ₀ t).theta)
    (hf_pos : ∀ t, 0 < f t (aegdmTraj f η μ c θ₀ t).theta + c)
    (hf_le : ∀ t, f t (aegdmTraj f η μ c θ₀ t).theta + c ≤ B)
    (h_sum : ∀ T, ∑ t ∈ Finset.range T, f t (θStar T) ≤
      ∑ t ∈ Finset.range T, f t (aegdmTraj f η μ c θ₀ t).theta)
    (h_r_ge : ∀ T i, rmin ≤ (aegdmTraj f η μ c θ₀ T).energy i) :
    Tendsto (fun T : ℕ ↦
      onlineRegret f (fun t ↦ (aegdmTraj f η μ c θ₀ t).theta) (θStar T) T / (T : ℝ))
      atTop (𝓝 0) :=
  aegdm_avg_regret_tendsto_zero_of_subhalf_decay f hη hμ0 hμ1 c hrmin
    (by norm_num : (0 : ℝ) < 1 / 2) hθStar hmem hDinf hf_conv hf_diff hf_pos hf_le h_sum
    (Eventually.of_forall fun (T : ℕ) i ↦ by simpa using h_r_ge T i)

/-- **Remark 4.4(i)–(ii) for box-projected AEGDM (`r^*_i > 0`)**: when energies stay bounded
below by `rmin > 0` and `0 ≤ R(T)`, `R(T) / T → 0`. -/
theorem boxProjectedAegdm_avg_regret_tendsto_zero_of_pos_inf
    {lo hi : Fin n → ℝ} (hlo : ∀ i, lo i ≤ hi i) {Dinf : ℝ}
    (hwidth : ∀ i, hi i - lo i ≤ Dinf)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ boxSet lo hi)
    {θStar : ℕ → EuclideanSpace ℝ (Fin n)} {B rmin : ℝ} (hrmin : 0 < rmin)
    (hθStar : ∀ T, θStar T ∈ boxSet lo hi)
    (hf_conv : ∀ t, ConvexOn ℝ (boxSet lo hi) (f t))
    (hf_diff : ∀ t, DifferentiableAt ℝ (f t)
      (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta)
    (hf_pos : ∀ t, 0 < f t (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta + c)
    (hf_le : ∀ t, f t (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta + c ≤ B)
    (h_sum : ∀ T, ∑ t ∈ Finset.range T, f t (θStar T) ≤
      ∑ t ∈ Finset.range T, f t (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta)
    (h_r_ge : ∀ T i, rmin ≤ (boxProjectedAegdmTraj lo hi f η μ c θ₀ T).energy i) :
    Tendsto (fun T : ℕ ↦
      onlineRegret f (fun t ↦ (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta)
        (θStar T) T / (T : ℝ))
      atTop (𝓝 0) :=
  boxProjectedAegdm_avg_regret_tendsto_zero_of_subhalf_decay hlo hwidth f hη hμ0 hμ1 c hθ₀ hrmin
    (by norm_num : (0 : ℝ) < 1 / 2) hθStar hf_conv hf_diff hf_pos hf_le h_sum
    (Eventually.of_forall fun (T : ℕ) i ↦ by simpa using h_r_ge T i)

/-- **Unconditional Remark 4.4(i)–(ii) for general closed-convex projected AEGDM under sub-half
energy decay**: `max (R(T) / T) 0 → 0` when `c_r * T ^ (-α) ≤ r_{T, i}` for large `T` with
`α < 1 / 2`. -/
theorem projectedAegdm_max_avg_regret_tendsto_zero_of_subhalf_decay
    {Θ : Set (EuclideanSpace ℝ (Fin n))} (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    {Dinf : ℝ} (hDinf : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i, |x i - y i| ≤ Dinf)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ Θ)
    {θStar : ℕ → EuclideanSpace ℝ (Fin n)} {B c_r α : ℝ} (hc_r : 0 < c_r)
    (hα : α < 1 / 2) (hθStar : ∀ T, θStar T ∈ Θ)
    (hf_conv : ∀ t, ConvexOn ℝ Θ (f t))
    (hf_diff : ∀ t, DifferentiableAt ℝ (f t) (projectedAegdmTraj Θ f η μ c θ₀ t).theta)
    (hf_pos : ∀ t, 0 < f t (projectedAegdmTraj Θ f η μ c θ₀ t).theta + c)
    (hf_le : ∀ t, f t (projectedAegdmTraj Θ f η μ c θ₀ t).theta + c ≤ B)
    (h_r_ge : ∀ᶠ (T : ℕ) in atTop, ∀ i, c_r * (T : ℝ) ^ (-α) ≤
      (projectedAegdmTraj Θ f η μ c θ₀ T).energy i) :
    Tendsto (fun T : ℕ ↦
      max (onlineRegret f (fun t ↦ (projectedAegdmTraj Θ f η μ c θ₀ t).theta)
        (θStar T) T / (T : ℝ)) 0)
      atTop (𝓝 0) :=
  traj_max_avg_regret_tendsto_zero_of_decay f hη hμ0 hμ1 c
    (projectedAegdmTraj Θ f η μ c θ₀) hc_r hα
    (fun i ↦ by simp) (fun t i ↦ by simp) (fun i ↦ by simp) (fun t i ↦ by simp)
    hθStar (fun t ↦ projectedAegdmTraj_mem hclosed hconv f η μ c hθ₀ t)
    hDinf hf_conv hf_diff hf_pos hf_le h_r_ge

/-- **Unconditional Remark 4.4(i)–(ii) for general closed-convex projected AEGDM (`r^*_i > 0`)**:
when energies stay bounded below by `rmin > 0`, `max (R(T) / T) 0 → 0`. -/
theorem projectedAegdm_max_avg_regret_tendsto_zero_of_pos_inf
    {Θ : Set (EuclideanSpace ℝ (Fin n))} (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    {Dinf : ℝ} (hDinf : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i, |x i - y i| ≤ Dinf)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ Θ)
    {θStar : ℕ → EuclideanSpace ℝ (Fin n)} {B rmin : ℝ} (hrmin : 0 < rmin)
    (hθStar : ∀ T, θStar T ∈ Θ)
    (hf_conv : ∀ t, ConvexOn ℝ Θ (f t))
    (hf_diff : ∀ t, DifferentiableAt ℝ (f t) (projectedAegdmTraj Θ f η μ c θ₀ t).theta)
    (hf_pos : ∀ t, 0 < f t (projectedAegdmTraj Θ f η μ c θ₀ t).theta + c)
    (hf_le : ∀ t, f t (projectedAegdmTraj Θ f η μ c θ₀ t).theta + c ≤ B)
    (h_r_ge : ∀ T i, rmin ≤ (projectedAegdmTraj Θ f η μ c θ₀ T).energy i) :
    Tendsto (fun T : ℕ ↦
      max (onlineRegret f (fun t ↦ (projectedAegdmTraj Θ f η μ c θ₀ t).theta)
        (θStar T) T / (T : ℝ)) 0)
      atTop (𝓝 0) :=
  projectedAegdm_max_avg_regret_tendsto_zero_of_subhalf_decay hclosed hconv hDinf f hη hμ0 hμ1 c
    hθ₀ hrmin (by norm_num : (0 : ℝ) < 1 / 2) hθStar hf_conv hf_diff hf_pos hf_le
    (Eventually.of_forall fun (T : ℕ) i ↦ by simpa using h_r_ge T i)

/-- **Remark 4.4(i)–(ii) for general closed-convex projected AEGDM under sub-half energy decay**:
`R(T) / T → 0` when `c_r * T ^ (-α) ≤ r_{T, i}` for large `T` with `α < 1 / 2` and `0 ≤ R(T)`. -/
theorem projectedAegdm_avg_regret_tendsto_zero_of_subhalf_decay
    {Θ : Set (EuclideanSpace ℝ (Fin n))} (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    {Dinf : ℝ} (hDinf : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i, |x i - y i| ≤ Dinf)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ Θ)
    {θStar : ℕ → EuclideanSpace ℝ (Fin n)} {B c_r α : ℝ} (hc_r : 0 < c_r)
    (hα : α < 1 / 2) (hθStar : ∀ T, θStar T ∈ Θ)
    (hf_conv : ∀ t, ConvexOn ℝ Θ (f t))
    (hf_diff : ∀ t, DifferentiableAt ℝ (f t) (projectedAegdmTraj Θ f η μ c θ₀ t).theta)
    (hf_pos : ∀ t, 0 < f t (projectedAegdmTraj Θ f η μ c θ₀ t).theta + c)
    (hf_le : ∀ t, f t (projectedAegdmTraj Θ f η μ c θ₀ t).theta + c ≤ B)
    (h_sum : ∀ T, ∑ t ∈ Finset.range T, f t (θStar T) ≤
      ∑ t ∈ Finset.range T, f t (projectedAegdmTraj Θ f η μ c θ₀ t).theta)
    (h_r_ge : ∀ᶠ (T : ℕ) in atTop, ∀ i, c_r * (T : ℝ) ^ (-α) ≤
      (projectedAegdmTraj Θ f η μ c θ₀ T).energy i) :
    Tendsto (fun T : ℕ ↦
      onlineRegret f (fun t ↦ (projectedAegdmTraj Θ f η μ c θ₀ t).theta)
        (θStar T) T / (T : ℝ))
      atTop (𝓝 0) :=
  traj_avg_regret_tendsto_zero_of_decay f hη hμ0 hμ1 c
    (projectedAegdmTraj Θ f η μ c θ₀) hc_r hα
    (fun i ↦ by simp) (fun t i ↦ by simp) (fun i ↦ by simp) (fun t i ↦ by simp)
    hθStar (fun t ↦ projectedAegdmTraj_mem hclosed hconv f η μ c hθ₀ t)
    hDinf hf_conv hf_diff hf_pos hf_le h_sum h_r_ge

/-- **Remark 4.4(i)–(ii) for general closed-convex projected AEGDM (`r^*_i > 0`)**:
when energies stay bounded below by `rmin > 0` and `0 ≤ R(T)`, `R(T) / T → 0`. -/
theorem projectedAegdm_avg_regret_tendsto_zero_of_pos_inf
    {Θ : Set (EuclideanSpace ℝ (Fin n))} (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    {Dinf : ℝ} (hDinf : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i, |x i - y i| ≤ Dinf)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ Θ)
    {θStar : ℕ → EuclideanSpace ℝ (Fin n)} {B rmin : ℝ} (hrmin : 0 < rmin)
    (hθStar : ∀ T, θStar T ∈ Θ)
    (hf_conv : ∀ t, ConvexOn ℝ Θ (f t))
    (hf_diff : ∀ t, DifferentiableAt ℝ (f t) (projectedAegdmTraj Θ f η μ c θ₀ t).theta)
    (hf_pos : ∀ t, 0 < f t (projectedAegdmTraj Θ f η μ c θ₀ t).theta + c)
    (hf_le : ∀ t, f t (projectedAegdmTraj Θ f η μ c θ₀ t).theta + c ≤ B)
    (h_sum : ∀ T, ∑ t ∈ Finset.range T, f t (θStar T) ≤
      ∑ t ∈ Finset.range T, f t (projectedAegdmTraj Θ f η μ c θ₀ t).theta)
    (h_r_ge : ∀ T i, rmin ≤ (projectedAegdmTraj Θ f η μ c θ₀ T).energy i) :
    Tendsto (fun T : ℕ ↦
      onlineRegret f (fun t ↦ (projectedAegdmTraj Θ f η μ c θ₀ t).theta)
        (θStar T) T / (T : ℝ))
      atTop (𝓝 0) :=
  projectedAegdm_avg_regret_tendsto_zero_of_subhalf_decay hclosed hconv hDinf f hη hμ0 hμ1 c hθ₀
    hrmin (by norm_num : (0 : ℝ) < 1 / 2) hθStar hf_conv hf_diff hf_pos hf_le h_sum
    (Eventually.of_forall fun (T : ℕ) i ↦ by simpa using h_r_ge T i)

end AverageRegret

/-! ### Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Non-vacuity witness for Theorem 4.3 and Remark 4.4(ii) on a non-box closed convex set: for
`Θ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2`, `f t θ = (1 / 2) * ‖θ - !₂[1, 0]‖ ^ 2`,
`θ₀ = !₂[0, 0]`, `θStar = !₂[1, 0]`, and `aegdmDefaultParams`, all hypotheses of
`projectedAegdm_regret_bound` hold simultaneously for every horizon `T` with `Dinf = 4`, `B = 6`,
strictly positive regret at `T = 1`, and the `C₁`-`C₂` regret bound. -/
theorem projectedAegdm_regret_nontrivial_fin2 :
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ θ ↦ (1 / 2 : ℝ) * ‖θ - !₂[1, 0]‖ ^ 2
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let θStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let cfg := aegdmDefaultParams
    let traj := projectedAegdmTraj Θ f cfg.lr cfg.momentum cfg.shift θ₀
    IsClosed Θ ∧ Convex ℝ Θ ∧
      (∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i : Fin 2, |x i - y i| ≤ (4 : ℝ)) ∧
      cfg.IsAdmissible ∧
      θ₀ ∈ Θ ∧
      θStar ∈ Θ ∧
      (∀ t, ConvexOn ℝ Θ (f t)) ∧
      (∀ t θ, DifferentiableAt ℝ (f t) θ) ∧
      (∀ t, 0 < f t (traj t).theta + cfg.shift) ∧
      (∀ t, f t (traj t).theta + cfg.shift ≤ (6 : ℝ)) ∧
      0 < onlineRegret f (fun t ↦ (traj t).theta) θStar 1 ∧
      (∀ T, onlineRegret f (fun t ↦ (traj t).theta) θStar T ≤
        regretConstC1 2 cfg.momentum 4 6 (f 0 θ₀ + cfg.shift) *
          Real.sqrt (∑ i : Fin 2, (cfg.lr * (traj T).energy i)⁻¹) * Real.sqrt T +
          regretConstC2 2 cfg.momentum 6 (f 0 θ₀ + cfg.shift)) := by
  intro f Θ θ₀ θStar cfg traj
  have hclosed : IsClosed Θ := Metric.isClosed_closedBall
  have hconv : Convex ℝ Θ := convex_closedBall 0 2
  have hDinf : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i : Fin 2, |x i - y i| ≤ (4 : ℝ) := by
    intro x hx y hy i
    have hx' : ‖x‖ ≤ 2 := by simpa [Θ] using hx
    have hy' : ‖y‖ ≤ 2 := by simpa [Θ] using hy
    have hcoord : |x i - y i| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i
    exact hcoord.trans ((norm_sub_le x y).trans (by linarith))
  have hadm : cfg.IsAdmissible := aegdmDefaultParams_isAdmissible
  have hθ₀ : θ₀ ∈ Θ := by
    have h0 : θ₀ = 0 := by ext i; fin_cases i <;> rfl
    rw [h0]; simp [Θ]
  have hθStar : θStar ∈ Θ := by
    have hnorm : ‖θStar‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [θStar]
    change dist θStar 0 ≤ 2
    rw [dist_zero_right, hnorm]
    norm_num
  have hf_conv : ∀ t, ConvexOn ℝ Θ (f t) := by
    intro t
    refine ⟨hconv, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [f]
    let u := x - θStar
    let v := y - θStar
    have hsplit : a • x + b • y - θStar = a • u + b • v := by
      have h1 : (a + b) • θStar = θStar := by rw [hab, one_smul]
      calc a • x + b • y - θStar
          = a • x + b • y - (a + b) • θStar := by rw [h1]
        _ = a • u + b • v := by rw [add_smul, smul_sub, smul_sub]; abel
    have hquad : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 =
        a * b * ‖u - v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real u v, norm_smul, norm_smul,
        real_inner_smul_left, real_inner_smul_right, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, mul_pow, mul_pow]
      obtain rfl : b = 1 - a := by linarith
      ring
    have hnonneg : 0 ≤ a * b * ‖u - v‖ ^ 2 := by positivity
    change (1 / 2 : ℝ) * ‖a • x + b • y - θStar‖ ^ 2 ≤
      a * ((1 / 2 : ℝ) * ‖u‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖v‖ ^ 2)
    rw [hsplit]
    linarith
  have hf_diff : ∀ t θ, DifferentiableAt ℝ (f t) θ := by
    intro t θ
    have hsub : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - θStar) θ :=
      differentiableAt_id.sub_const θStar
    have hsq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) (θ - θStar) :=
      (hasStrictFDerivAt_norm_sq (θ - θStar)).differentiableAt
    exact (hsq.comp θ hsub).const_mul (1 / 2 : ℝ)
  have hf_pos : ∀ t, 0 < f t (traj t).theta + cfg.shift := by
    intro t
    have hsq : 0 ≤ f t (traj t).theta := mul_nonneg (by positivity) (sq_nonneg _)
    have hc : cfg.shift = 1 := aegdmDefaultParams_shift
    linarith
  have hf_le : ∀ t, f t (traj t).theta + cfg.shift ≤ (6 : ℝ) := by
    intro t
    have hmem : (traj t).theta ∈ Θ :=
      projectedAegdmTraj_mem hclosed hconv f cfg.lr cfg.momentum cfg.shift hθ₀ t
    have hnorm_t : ‖(traj t).theta‖ ≤ 2 := by simpa [Θ] using hmem
    have hnorm_star : ‖θStar‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [θStar]
    have hdiff : ‖(traj t).theta - θStar‖ ≤ 3 :=
      (norm_sub_le _ _).trans (by linarith)
    have hsq : ‖(traj t).theta - θStar‖ ^ 2 ≤ 9 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
      linarith
    have hc : cfg.shift = 1 := aegdmDefaultParams_shift
    dsimp [f]
    linarith
  have hreg_pos : 0 < onlineRegret f (fun t ↦ (traj t).theta) θStar 1 := by
    rw [onlineRegret_succ, onlineRegret_zero, zero_add]
    have hθ_zero : (traj 0).theta = θ₀ := by simp [traj]
    have h0_norm : ‖θ₀ - !₂[1, 0]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [θ₀]
    have hstar_norm : ‖θStar - !₂[1, 0]‖ ^ 2 = 0 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [θStar]
    rw [hθ_zero]
    dsimp [f]
    rw [h0_norm, hstar_norm]
    norm_num
  have hbound : ∀ T, onlineRegret f (fun t ↦ (traj t).theta) θStar T ≤
      regretConstC1 2 cfg.momentum 4 6 (f 0 θ₀ + cfg.shift) *
        Real.sqrt (∑ i : Fin 2, (cfg.lr * (traj T).energy i)⁻¹) * Real.sqrt T +
        regretConstC2 2 cfg.momentum 6 (f 0 θ₀ + cfg.shift) := fun T ↦
    projectedAegdm_regret_bound hclosed hconv hDinf f hadm.lr_pos hadm.momentum_nonneg
      hadm.momentum_lt_one cfg.shift hθ₀ hθStar T
      (fun t _ ↦ hf_conv t) (fun t _ ↦ hf_diff t _) (fun t _ ↦ hf_pos t) (fun t _ ↦ hf_le t)
  exact ⟨hclosed, hconv, hDinf, hadm, hθ₀, hθStar, hf_conv, hf_diff, hf_pos, hf_le, hreg_pos,
    hbound⟩

/-- Non-vacuity witness for Theorem 4.3 and Remark 4.4(ii) on `EuclideanSpace ℝ (Fin 2)`:
for `f t θ = (1 / 2) * ‖θ - !₂[1, -1]‖ ^ 2`, `Θ = boxSet (fun _ ↦ -2) (fun _ ↦ 2)`,
`θ₀ = !₂[0, 0]`, `θStar = !₂[1, -1]`, and `aegdmDefaultParams`, all hypotheses of
`boxProjectedAegdm_regret_bound` hold simultaneously for every horizon `T`
with `Dinf = 4`, `B = 10`, strictly positive regret at `T = 1`, and the `C₁`-`C₂` regret bound. -/
theorem boxProjectedAegdm_regret_nontrivial_fin2 :
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ θ ↦ (1 / 2 : ℝ) * ‖θ - !₂[1, -1]‖ ^ 2
    let lo : Fin 2 → ℝ := fun _ ↦ -2
    let hi : Fin 2 → ℝ := fun _ ↦ 2
    let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let θStar : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
    let cfg := aegdmDefaultParams
    let traj := boxProjectedAegdmTraj lo hi f cfg.lr cfg.momentum cfg.shift θ₀
    (∀ i, lo i ≤ hi i) ∧
      (∀ i, hi i - lo i ≤ (4 : ℝ)) ∧
      cfg.IsAdmissible ∧
      θ₀ ∈ boxSet lo hi ∧
      θStar ∈ boxSet lo hi ∧
      (∀ t, ConvexOn ℝ (boxSet lo hi) (f t)) ∧
      (∀ t θ, DifferentiableAt ℝ (f t) θ) ∧
      (∀ t, 0 < f t (traj t).theta + cfg.shift) ∧
      (∀ t, f t (traj t).theta + cfg.shift ≤ (10 : ℝ)) ∧
      0 < onlineRegret f (fun t ↦ (traj t).theta) θStar 1 ∧
      (∀ T, onlineRegret f (fun t ↦ (traj t).theta) θStar T ≤
        regretConstC1 2 cfg.momentum 4 10 (f 0 θ₀ + cfg.shift) *
          Real.sqrt (∑ i : Fin 2, (cfg.lr * (traj T).energy i)⁻¹) * Real.sqrt T +
          regretConstC2 2 cfg.momentum 10 (f 0 θ₀ + cfg.shift)) := by
  intro f lo hi θ₀ θStar cfg traj
  have hlo : ∀ i, lo i ≤ hi i := fun _ ↦ by norm_num [lo, hi]
  have hwidth : ∀ i, hi i - lo i ≤ (4 : ℝ) := fun _ ↦ by norm_num [lo, hi]
  have hadm : cfg.IsAdmissible := aegdmDefaultParams_isAdmissible
  have hθ₀ : θ₀ ∈ boxSet lo hi := by
    rw [mem_boxSet_iff]
    intro i
    fin_cases i <;> norm_num [lo, hi, θ₀]
  have hθStar : θStar ∈ boxSet lo hi := by
    rw [mem_boxSet_iff]
    intro i
    fin_cases i <;> norm_num [lo, hi, θStar]
  have hf_conv : ∀ t, ConvexOn ℝ (boxSet lo hi) (f t) := by
    intro t
    refine ⟨convex_boxSet lo hi, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [f]
    let u := x - θStar
    let v := y - θStar
    have hsplit : a • x + b • y - θStar = a • u + b • v := by
      have h1 : (a + b) • θStar = θStar := by rw [hab, one_smul]
      calc a • x + b • y - θStar
          = a • x + b • y - (a + b) • θStar := by rw [h1]
        _ = a • u + b • v := by
            rw [add_smul, smul_sub, smul_sub]
            abel
    have hquad : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 =
        a * b * ‖u - v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real u v, norm_smul, norm_smul,
        real_inner_smul_left, real_inner_smul_right, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, mul_pow, mul_pow]
      obtain rfl : b = 1 - a := by linarith
      ring
    have hnonneg : 0 ≤ a * b * ‖u - v‖ ^ 2 := by positivity
    change (1 / 2 : ℝ) * ‖a • x + b • y - θStar‖ ^ 2 ≤
      a * ((1 / 2 : ℝ) * ‖u‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖v‖ ^ 2)
    rw [hsplit]
    linarith
  have hf_diff : ∀ t θ, DifferentiableAt ℝ (f t) θ := by
    intro t θ
    have hsub : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - θStar) θ :=
      differentiableAt_id.sub_const θStar
    have hsq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) (θ - θStar) :=
      (hasStrictFDerivAt_norm_sq (θ - θStar)).differentiableAt
    exact (hsq.comp θ hsub).const_mul (1 / 2 : ℝ)
  have hf_pos : ∀ t, 0 < f t (traj t).theta + cfg.shift := by
    intro t
    have hsq : 0 ≤ f t (traj t).theta := mul_nonneg (by positivity) (sq_nonneg _)
    have hc : cfg.shift = 1 := aegdmDefaultParams_shift
    linarith
  have hf_le : ∀ t, f t (traj t).theta + cfg.shift ≤ (10 : ℝ) := by
    intro t
    have hmem : (traj t).theta ∈ boxSet lo hi :=
      boxProjectedAegdmTraj_mem hlo f cfg.lr cfg.momentum cfg.shift hθ₀ t
    rw [mem_boxSet_iff] at hmem
    have h0 := hmem 0
    have h1 := hmem 1
    have hsq0 : ((traj t).theta 0 - 1) ^ 2 ≤ 9 := by
      have habs : |(traj t).theta 0 - 1| ≤ 3 := abs_le.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
      nlinarith [sq_abs ((traj t).theta 0 - 1)]
    have hsq1 : ((traj t).theta 1 - (-1)) ^ 2 ≤ 9 := by
      have habs : |(traj t).theta 1 - (-1)| ≤ 3 :=
        abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      nlinarith [sq_abs ((traj t).theta 1 - (-1))]
    have hnorm : ‖(traj t).theta - !₂[1, -1]‖ ^ 2 ≤ 18 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
    have hc : cfg.shift = 1 := aegdmDefaultParams_shift
    dsimp [f]
    linarith
  have hreg_pos : 0 < onlineRegret f (fun t ↦ (traj t).theta) θStar 1 := by
    rw [onlineRegret_succ, onlineRegret_zero, zero_add]
    have hθ_zero : (traj 0).theta = θ₀ := by simp [traj]
    have h0_norm : ‖θ₀ - !₂[1, -1]‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [θ₀]
    have hstar_norm : ‖θStar - !₂[1, -1]‖ ^ 2 = 0 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [θStar]
    rw [hθ_zero]
    dsimp [f]
    rw [h0_norm, hstar_norm]
    norm_num
  have hbound : ∀ T, onlineRegret f (fun t ↦ (traj t).theta) θStar T ≤
      regretConstC1 2 cfg.momentum 4 10 (f 0 θ₀ + cfg.shift) *
        Real.sqrt (∑ i : Fin 2, (cfg.lr * (traj T).energy i)⁻¹) * Real.sqrt T +
        regretConstC2 2 cfg.momentum 10 (f 0 θ₀ + cfg.shift) := fun T ↦
    boxProjectedAegdm_regret_bound hlo hwidth f hadm.lr_pos hadm.momentum_nonneg
      hadm.momentum_lt_one cfg.shift hθ₀ hθStar T
      (fun t _ ↦ hf_conv t) (fun t _ ↦ hf_diff t _) (fun t _ ↦ hf_pos t) (fun t _ ↦ hf_le t)
  exact ⟨hlo, hwidth, hadm, hθ₀, hθStar, hf_conv, hf_diff, hf_pos, hf_le, hreg_pos, hbound⟩

end Witness

end Papers.arxiv_2203_12191
