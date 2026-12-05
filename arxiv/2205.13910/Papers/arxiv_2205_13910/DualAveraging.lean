module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Akhavan, Evgenii Chzhen, Massimiliano
   Pontil, Alexandre B. Tsybakov, "A gradient estimator via L1-randomization for online
   zero-order optimization with two point feedback", arXiv:2205.13910,
   https://arxiv.org/abs/2205.13910. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2205_13910.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.ProbabilityMassFunction.Basic
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Online Dual Averaging Regret Bounds, Well-Posedness, and Mirror-Map Examples

Well-posedness, measurability, diameter bounds, non-adaptive and adaptive regret bounds for
Algorithm 1 (`daIter` / `daGrad`), and verification of the $\ell_p$-norm squared and negative
entropy mirror maps of `arXiv:2205.13910`.

## Main declarations

- `exists_isMaxOn_dualObj`, `daArgmax_mem`, `isMaxOn_daArgmax`, `daArgmax_eq_of_isMaxOn`,
  `lpNorm_daArgmax_sub_le`, `continuous_daArgmax`, `measurable_daArgmax`, `daIter_mem`,
  `measurable_daIter`, `measurable_daGrad`, `measurable_daIter_const`, `measurable_daGrad_const`,
  `measurable_daIter_adaptive`, `measurable_daGrad_adaptive`:
  existence, uniqueness, 1-Lipschitzness, continuity, and measurability of `daArgmax` and the
  Algorithm 1 iterates.
- `lpNorm_sub_le_sqrt_eight_mul`: mirror-map diameter bound $D \le \sqrt{8} R$.
- `da_constStep_regret_le`: constant-step dual averaging regret bound (Orabona, Corollary 7.9).
- `scaledAdaptiveStepRule`, `adaptiveStepRule_eq_scaledAdaptiveStepRule`,
  `da_scaledAdaptive_regret_le_sharp`, `da_scaledAdaptive_regret_le`,
  `da_adaptive_regret_le_paper`, `da_adaptive_regret_le_sharp_const`, `da_adaptive_regret_le`:
  adaptive dual averaging regret bounds (Orabona–Pál, Theorem 1 and sharper constant $8.3$).
- `isOneStronglyConvexOn_half_lpNorm_sq`: $1$-strong convexity of $\frac{1}{2(p-1)}\|x\|_p^2$
  for $p \in (1, 2]$ (Example 1).
- `probSimplex_eq_nonneg_l1Sphere`, `nonempty_probSimplex`, `isOneStronglyConvexOn_negEntropy`,
  `negEntropy_sub_le_log`: $1$-strong convexity and $\log d$ divergence bound for
  `Convex.negEntropy` on `Convex.probSimplex (Fin d)` (Example 2).

## Source correspondence

- `neurips_submission.tex` (`arXiv:2205.13910`):
  Section 3 (Examples 1 and 2, , ),
  Appendix  (Equations `\eqref{eq:meta_main}` and `\eqref{eq:meta_ad}`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Topology

namespace Papers.arxiv_2205_13910

public section

variable {d : ℕ}

/-! ### Existence, Uniqueness, Lipschitzness, and Measurability of `daArgmax` -/

/-- The dual averaging maximization problem $\max_{u \in \Theta} \{\langle y, u \rangle - V(u)\}$
attains its maximum when $\Theta$ is nonempty and compact and $V$ is lower semicontinuous on
$\Theta$. -/
theorem exists_isMaxOn_dualObj {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (y : EuclideanSpace ℝ (Fin d)) :
    ∃ x ∈ Θ, IsMaxOn (fun u ↦ ⟪y, u⟫ - V u) Θ x := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ -⟪y, u⟫) :=
    (continuous_const.inner continuous_id).neg
  have hlsc : LowerSemicontinuousOn (fun u ↦ V u + -⟪y, u⟫) Θ :=
    hV_lsc.add hcont.continuousOn.lowerSemicontinuousOn
  obtain ⟨x, hx, hmin⟩ := hlsc.exists_isMinOn hΘ_ne hΘ_cp
  refine ⟨x, hx, isMaxOn_iff.mpr fun u hu ↦ ?_⟩
  have hle := (isMinOn_iff.mp hmin) u hu
  linarith

/-- `daArgmax Θ V y` belongs to $\Theta$ under compactness and lower semicontinuity. -/
theorem daArgmax_mem {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (y : EuclideanSpace ℝ (Fin d)) : daArgmax Θ V y ∈ Θ :=
  (daArgmax_spec (exists_isMaxOn_dualObj hΘ_ne hΘ_cp hV_lsc y)).1

/-- `daArgmax Θ V y` maximizes $u \mapsto \langle y, u \rangle - V(u)$ on $\Theta$. -/
theorem isMaxOn_daArgmax {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (y : EuclideanSpace ℝ (Fin d)) : IsMaxOn (fun u ↦ ⟪y, u⟫ - V u) Θ (daArgmax Θ V y) :=
  (daArgmax_spec (exists_isMaxOn_dualObj hΘ_ne hΘ_cp hV_lsc y)).2

private theorem strong_convex_of_isMaxOn {p : ℝ≥0∞} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : IsOneStronglyConvexOn p Θ V)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ)
    (hmax : IsMaxOn (fun u ↦ ⟪y, u⟫ - V u) Θ x) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Θ) :
    V x + ⟪y, u - x⟫ + (1 / 2 : ℝ) * Convex.lpNorm p (x - u) ^ 2 ≤ V u := by
  rw [isOneStronglyConvexOn_iff] at hV
  refine hV.2 x hx y (fun z hz ↦ ?_) u hu
  have hle := isMaxOn_iff.mp hmax z hz
  rw [inner_sub_right]
  linarith

/-- Uniqueness of `daArgmax Θ V y` when $V$ is $1$-strongly convex on $\Theta$. -/
theorem daArgmax_eq_of_isMaxOn {p : ℝ≥0∞}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsOneStronglyConvexOn p Θ V) {y x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ)
    (hmax : IsMaxOn (fun u ↦ ⟪y, u⟫ - V u) Θ x) :
    daArgmax Θ V y = x := by
  obtain ⟨hx₀, hmax₀⟩ := daArgmax_spec ⟨x, hx, hmax⟩
  have hsc := strong_convex_of_isMaxOn hV hx hmax hx₀
  have hle := isMaxOn_iff.mp hmax₀ x hx
  rw [inner_sub_right] at hsc
  have hsq : Convex.lpNorm p (x - daArgmax Θ V y) ^ 2 ≤ 0 := by linarith
  have hnorm : Convex.lpNorm p (x - daArgmax Θ V y) = 0 := by
    nlinarith [Convex.lpNorm_nonneg p (x - daArgmax Θ V y)]
  have hsub : x - daArgmax Θ V y = 0 := (Convex.lpNorm_eq_zero_iff p _).mp hnorm
  exact (sub_eq_zero.mp hsub).symm

/-- Nonexpansiveness (1-Lipschitzness) of `daArgmax Θ V` from $(\mathbb{R}^d, \|\cdot\|_{p^*})$
to $(\mathbb{R}^d, \|\cdot\|_p)$. -/
theorem lpNorm_daArgmax_sub_le {p pStar : ℝ≥0∞}
    (hpq : p.HolderConjugate pStar) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm p (daArgmax Θ V y₁ - daArgmax Θ V y₂) ≤ Convex.lpNorm pStar (y₁ - y₂) := by
  set x₁ := daArgmax Θ V y₁
  set x₂ := daArgmax Θ V y₂
  have hx₁ : x₁ ∈ Θ := daArgmax_mem hΘ_ne hΘ_cp hV_lsc y₁
  have hx₂ : x₂ ∈ Θ := daArgmax_mem hΘ_ne hΘ_cp hV_lsc y₂
  have h₁ := strong_convex_of_isMaxOn hV hx₁ (isMaxOn_daArgmax hΘ_ne hΘ_cp hV_lsc y₁) hx₂
  have h₂ := strong_convex_of_isMaxOn hV hx₂ (isMaxOn_daArgmax hΘ_ne hΘ_cp hV_lsc y₂) hx₁
  rw [Convex.lpNorm_sub_comm p x₂ x₁] at h₂
  have hinner : ⟪y₁ - y₂, x₁ - x₂⟫ = -⟪y₁, x₂ - x₁⟫ - ⟪y₂, x₁ - x₂⟫ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hsq :
      Convex.lpNorm p (x₁ - x₂) ^ 2 ≤ Convex.lpNorm pStar (y₁ - y₂) * Convex.lpNorm p (x₁ - x₂) :=
    by
    calc Convex.lpNorm p (x₁ - x₂) ^ 2
        ≤ ⟪y₁ - y₂, x₁ - x₂⟫ := by linarith
      _ ≤ |⟪y₁ - y₂, x₁ - x₂⟫| := le_abs_self _
      _ ≤ Convex.lpNorm pStar (y₁ - y₂) * Convex.lpNorm p (x₁ - x₂) :=
        Convex.abs_inner_le_lpNorm_mul (hpq := hpq.symm) _ _
  rcases (Convex.lpNorm_nonneg p (x₁ - x₂)).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact Convex.lpNorm_nonneg _ _
  · rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos

private theorem norm_le_sqrt_mul_lpNorm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ≤ Real.sqrt d * Convex.lpNorm p x := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (d : ℝ) * Convex.lpNorm p x ^ 2 := by
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin d, Convex.lpNorm p x ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (x i), Convex.lpNorm_nonneg p x])
            (Convex.abs_apply_le_lpNorm (zero_lt_one.trans_le Fact.out) x i)
      _ = (d : ℝ) * Convex.lpNorm p x ^ 2 := by simp
  calc √(∑ i : Fin d, ‖x i‖ ^ 2)
      ≤ √((d : ℝ) * Convex.lpNorm p x ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √d * Convex.lpNorm p x := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (Convex.lpNorm_nonneg p x)]

/-- Continuity of `daArgmax Θ V` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_daArgmax {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (hV : IsOneStronglyConvexOn p Θ V) : Continuous (daArgmax Θ V) := by
  set pStar := ENNReal.conjExponent p
  have hpq : p.HolderConjugate pStar := ENNReal.HolderConjugate.conjExponent Fact.out
  let _ : Fact (1 ≤ pStar) := ⟨hpq.symm.one_le⟩
  set C : ℝ := Real.sqrt d * (d : ℝ) ^ ((min pStar 2)⁻¹.toReal - (1 / 2 : ℝ))
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C) fun y₁ y₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal C hC]
  calc ‖daArgmax Θ V y₁ - daArgmax Θ V y₂‖
      ≤ Real.sqrt d * Convex.lpNorm p (daArgmax Θ V y₁ - daArgmax Θ V y₂) :=
        norm_le_sqrt_mul_lpNorm p _
    _ ≤ Real.sqrt d * Convex.lpNorm pStar (y₁ - y₂) :=
        mul_le_mul_of_nonneg_left
          (lpNorm_daArgmax_sub_le hpq hΘ_ne hΘ_cp hV_lsc hV y₁ y₂) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt d * ((d : ℝ) ^ ((min pStar 2)⁻¹.toReal - (1 / 2 : ℝ)) * ‖y₁ - y₂‖) :=
        mul_le_mul_of_nonneg_left (lpNorm_le_rpow_mul_norm _) (Real.sqrt_nonneg _)
    _ = C * ‖y₁ - y₂‖ := by ring

/-- Measurability of `daArgmax Θ V`. -/
theorem measurable_daArgmax {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (hV : IsOneStronglyConvexOn p Θ V) : Measurable (daArgmax Θ V) :=
  (continuous_daArgmax hΘ_ne hΘ_cp hV_lsc hV).measurable

/-- Every dual averaging iterate `daIter ... t` belongs to $\Theta$. -/
theorem daIter_mem {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) (t : ℕ) :
    daIter Θ V f ηRule h ζ ξ' ξ'' t ∈ Θ := by
  rw [daIter_eq]; exact daArgmax_mem hΘ_ne hΘ_cp hV_lsc _

private theorem measurable_l1TwoPointEst {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (h : ℝ)
    {x ζ : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) (hζ : Measurable ζ)
    {ξ' ξ'' : Ω → ℝ} (hξ' : Measurable ξ') (hξ'' : Measurable ξ'') :
    Measurable (fun ω ↦ l1TwoPointEst f h (x ω) (ζ ω) (ξ' ω) (ξ'' ω)) := by
  simp_rw [l1TwoPointEst_def]
  have h1 := hf.comp (hx.add (hζ.const_smul h))
  have h2 := hf.comp (hx.sub (hζ.const_smul h))
  exact (((h1.add hξ').sub (h2.add hξ'')).const_mul ((d : ℝ) / (2 * h))).smul
    (measurable_signVec.comp hζ)

private theorem measurable_daGradHistory {Ω : Type*} [MeasurableSpace Ω] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (hV : IsOneStronglyConvexOn p Θ V)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t))
    {ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ} (hη : ∀ t, Measurable (ηRule t))
    (h : ℕ → ℝ) {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ : ∀ t, Measurable (ζ t))
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ' : ∀ t, Measurable (ξ' t)) (hξ'' : ∀ t, Measurable (ξ'' t))
    (t : ℕ) :
    Measurable (fun ω ↦
      daGradHistory Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) := by
  induction t with
  | zero => simp_rw [daGradHistory_zero]; exact measurable_const
  | succ n ih =>
    rw [measurable_pi_iff]
    refine Fin.lastCases ?_ (fun j ↦ ?_)
    · simp_rw [daGradHistory_apply_last, daGrad_eq]
      have hdual : Measurable (fun ω ↦ daDual Θ V f ηRule h
          (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) n) := by
        simp_rw [daDual_def]
        exact (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).comp ih).neg
      have hstep : Measurable (fun ω ↦ daStepSize Θ V f ηRule h
          (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) n) := by
        simp_rw [daStepSize_def]; exact (hη n).comp ih
      have hiter : Measurable (fun ω ↦ daIter Θ V f ηRule h
          (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) n) := by
        simp_rw [daIter_eq]
        exact (measurable_daArgmax hΘ_ne hΘ_cp hV_lsc hV).comp (hstep.smul hdual)
      exact measurable_l1TwoPointEst (hf n) (h n) hiter (hζ n) (hξ' n) (hξ'' n)
    · simp_rw [daGradHistory_apply_castSucc]; exact (measurable_pi_apply j).comp ih

/-- Measurability of `daIter ... t` for any measurable step-size rule `ηRule`. -/
theorem measurable_daIter {Ω : Type*} [MeasurableSpace Ω] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (hV : IsOneStronglyConvexOn p Θ V)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t))
    {ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ} (hη : ∀ t, Measurable (ηRule t))
    (h : ℕ → ℝ) {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ : ∀ t, Measurable (ζ t))
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ' : ∀ t, Measurable (ξ' t)) (hξ'' : ∀ t, Measurable (ξ'' t))
    (t : ℕ) :
    Measurable (fun ω ↦
      daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) := by
  have ih := measurable_daGradHistory hΘ_ne hΘ_cp hV_lsc hV hf hη h hζ hξ' hξ'' t
  have hdual : Measurable (fun ω ↦ daDual Θ V f ηRule h
      (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) := by
    simp_rw [daDual_def]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).comp ih).neg
  have hstep : Measurable (fun ω ↦ daStepSize Θ V f ηRule h
      (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) := by
    simp_rw [daStepSize_def]; exact (hη t).comp ih
  simp_rw [daIter_eq]; exact (measurable_daArgmax hΘ_ne hΘ_cp hV_lsc hV).comp (hstep.smul hdual)

/-- Measurability of `daGrad ... t` for any measurable step-size rule `ηRule`. -/
theorem measurable_daGrad {Ω : Type*} [MeasurableSpace Ω] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (hV : IsOneStronglyConvexOn p Θ V)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t))
    {ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ} (hη : ∀ t, Measurable (ηRule t))
    (h : ℕ → ℝ) {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ : ∀ t, Measurable (ζ t))
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ' : ∀ t, Measurable (ξ' t)) (hξ'' : ∀ t, Measurable (ξ'' t))
    (t : ℕ) :
    Measurable (fun ω ↦
      daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) := by
  simp_rw [daGrad_eq]
  exact measurable_l1TwoPointEst (hf t) (h t)
    (measurable_daIter hΘ_ne hΘ_cp hV_lsc hV hf hη h hζ hξ' hξ'' t) (hζ t) (hξ' t) (hξ'' t)

private theorem measurable_constStepRule (η : ℝ) (t : ℕ) :
    Measurable (constStepRule (d := d) η t) := by
  rw [show constStepRule (d := d) η t = fun _ ↦ η from funext (constStepRule_apply η t)]
  exact measurable_const

/-- Measurability of `daIter` under the constant step-size rule `constStepRule η`. -/
theorem measurable_daIter_const {Ω : Type*} [MeasurableSpace Ω] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (hV : IsOneStronglyConvexOn p Θ V)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t)) (η : ℝ)
    (h : ℕ → ℝ) {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ : ∀ t, Measurable (ζ t))
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ' : ∀ t, Measurable (ξ' t)) (hξ'' : ∀ t, Measurable (ξ'' t))
    (t : ℕ) :
    Measurable (fun ω ↦
      daIter Θ V f (constStepRule η) h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) :=
  measurable_daIter hΘ_ne hΘ_cp hV_lsc hV hf (measurable_constStepRule η) h hζ hξ' hξ'' t

/-- Measurability of `daGrad` under the constant step-size rule `constStepRule η`. -/
theorem measurable_daGrad_const {Ω : Type*} [MeasurableSpace Ω] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (hV : IsOneStronglyConvexOn p Θ V)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t)) (η : ℝ)
    (h : ℕ → ℝ) {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ : ∀ t, Measurable (ζ t))
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ' : ∀ t, Measurable (ξ' t)) (hξ'' : ∀ t, Measurable (ξ'' t))
    (t : ℕ) :
    Measurable (fun ω ↦
      daGrad Θ V f (constStepRule η) h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) :=
  measurable_daGrad hΘ_ne hΘ_cp hV_lsc hV hf (measurable_constStepRule η) h hζ hξ' hξ'' t

private theorem measurable_adaptiveStepRule (pStar : ℝ≥0∞) [Fact (1 ≤ pStar)] (R : ℝ) (t : ℕ) :
    Measurable (adaptiveStepRule (d := d) pStar R t) := by
  rw [show adaptiveStepRule (d := d) pStar R t = fun gs ↦
      if ∑ k, Convex.lpNorm pStar (gs k) ^ 2 = 0 then 1
      else R / Real.sqrt ((11 / 4 : ℝ) * ∑ k, Convex.lpNorm pStar (gs k) ^ 2)
    from funext (adaptiveStepRule_def pStar R t)]
  have hS : Measurable (fun gs : Fin t → EuclideanSpace ℝ (Fin d) ↦
      ∑ k : Fin t, Convex.lpNorm pStar (gs k) ^ 2) :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_lpNorm pStar).pow_const 2).comp (measurable_pi_apply k)
  exact Measurable.ite (hS (measurableSet_singleton 0)) measurable_const
    (measurable_const.div (Real.continuous_sqrt.measurable.comp (hS.const_mul _)))

/-- Measurability of `daIter` under the adaptive step-size rule `adaptiveStepRule pStar R`. -/
theorem measurable_daIter_adaptive {Ω : Type*} [MeasurableSpace Ω] {p pStar : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (hV : IsOneStronglyConvexOn p Θ V)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t)) (R : ℝ)
    (h : ℕ → ℝ) {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ : ∀ t, Measurable (ζ t))
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ' : ∀ t, Measurable (ξ' t)) (hξ'' : ∀ t, Measurable (ξ'' t))
    (t : ℕ) :
    Measurable (fun ω ↦
      daIter Θ V f (adaptiveStepRule pStar R) h
        (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) :=
  measurable_daIter hΘ_ne hΘ_cp hV_lsc hV hf (measurable_adaptiveStepRule pStar R) h hζ hξ' hξ'' t

/-- Measurability of `daGrad` under the adaptive step-size rule `adaptiveStepRule pStar R`. -/
theorem measurable_daGrad_adaptive {Ω : Type*} [MeasurableSpace Ω] {p pStar : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (hV : IsOneStronglyConvexOn p Θ V)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t)) (R : ℝ)
    (h : ℕ → ℝ) {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ : ∀ t, Measurable (ζ t))
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ' : ∀ t, Measurable (ξ' t)) (hξ'' : ∀ t, Measurable (ξ'' t))
    (t : ℕ) :
    Measurable (fun ω ↦
      daGrad Θ V f (adaptiveStepRule pStar R) h
        (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) :=
  measurable_daGrad hΘ_ne hΘ_cp hV_lsc hV hf (measurable_adaptiveStepRule pStar R) h hζ hξ' hξ'' t

/-! ### Diameter Bound -/

/-- Diameter bound $D = \sup_{u, w \in \Theta} \|u - w\|_p \le \sqrt{8}\, R$ for any
$1$-strongly convex mirror map $V$ with $\sup_{\Theta} V - \inf_{\Theta} V \le R^2$. -/
theorem lpNorm_sub_le_sqrt_eight_mul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (hV : IsOneStronglyConvexOn p Θ V) {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2)
    (hR0 : 0 ≤ R) :
    ∀ u ∈ Θ, ∀ w ∈ Θ, Convex.lpNorm p (u - w) ≤ Real.sqrt 8 * R := by
  set x₀ := daArgmax Θ V 0
  have hx₀ : x₀ ∈ Θ := daArgmax_mem hΘ_ne hΘ_cp hV_lsc 0
  have hmax₀ := isMaxOn_daArgmax hΘ_ne hΘ_cp hV_lsc 0
  have hhalf : ∀ u ∈ Θ, Convex.lpNorm p (u - x₀) ≤ Real.sqrt 2 * R := fun u hu ↦ by
    have hsc := strong_convex_of_isMaxOn hV hx₀ hmax₀ hu
    simp only [inner_zero_left, add_zero] at hsc; rw [Convex.lpNorm_sub_comm p x₀ u] at hsc
    have hle : Convex.lpNorm p (u - x₀) ^ 2 ≤ 2 * R ^ 2 := by linarith [hR u hu x₀ hx₀]
    rw [← Real.sqrt_sq (Convex.lpNorm_nonneg p _),
      ← Real.sqrt_sq hR0, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt hle
  intro u hu w hw
  have htri : Convex.lpNorm p (u - w) ≤ Convex.lpNorm p (u - x₀) + Convex.lpNorm p (w - x₀) := by
    calc Convex.lpNorm p (u - w)
        = Convex.lpNorm p ((u - x₀) + (x₀ - w)) := by congr 1; abel
      _ ≤ Convex.lpNorm p (u - x₀) + Convex.lpNorm p (x₀ - w) :=
        Convex.lpNorm_add_le Fact.out _ _
      _ = Convex.lpNorm p (u - x₀) + Convex.lpNorm p (w - x₀) := by
        rw [Convex.lpNorm_sub_comm p x₀ w]
  have h8 : Real.sqrt 2 + Real.sqrt 2 = Real.sqrt 8 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 + Real.sqrt 2)]
    congr 1; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc Convex.lpNorm p (u - w)
      ≤ Convex.lpNorm p (u - x₀) + Convex.lpNorm p (w - x₀) := htri
    _ ≤ Real.sqrt 2 * R + Real.sqrt 2 * R := add_le_add (hhalf u hu) (hhalf w hw)
    _ = Real.sqrt 8 * R := by rw [← add_mul, h8]

/-! ### Non-Adaptive Dual Averaging Regret -/

/-- Non-adaptive dual averaging regret bound:
$\sum_{t=0}^{T-1} \langle g_t, x_t - x \rangle \le \frac{R^2}{\eta} + \frac{\eta}{2}
\sum_{t=0}^{T-1} \|g_t\|_{p^*}^2$ for every horizon $T$ and competitor $x \in \Theta$. -/
theorem da_constStep_regret_le {p pStar : ℝ≥0∞}
    (hpq : p.HolderConjugate pStar) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R η : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hη : 0 < η)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d))
    (ξ' ξ'' : ℕ → ℝ) (T : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∑ t ∈ Finset.range T,
        ⟪daGrad Θ V f (constStepRule η) h ζ ξ' ξ'' t,
          daIter Θ V f (constStepRule η) h ζ ξ' ξ'' t - x⟫ ≤
      R ^ 2 / η + (η / 2) * ∑ t ∈ Finset.range T,
        Convex.lpNorm pStar (daGrad Θ V f (constStepRule η) h ζ ξ' ξ'' t) ^ 2 := by
  let g := daGrad Θ V f (constStepRule η) h ζ ξ' ξ''
  let xs := daIter Θ V f (constStepRule η) h ζ ξ' ξ''
  let z := daDual Θ V f (constStepRule η) h ζ ξ' ξ''
  let ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun t u ↦ V u - ⟪η • z t, u⟫
  have hxs_mem : ∀ t, xs t ∈ Θ := fun t ↦ daIter_mem hΘ_ne hΘ_cp hV_lsc _ _ _ _ _ _ t
  have hmax : ∀ t, IsMaxOn (fun u ↦ ⟪η • z t, u⟫ - V u) Θ (xs t) := fun t ↦ by
    rw [show xs t = daArgmax Θ V (η • z t) by
      dsimp only [xs, z]; rw [daIter_eq, daStepSize_constStepRule]]
    exact isMaxOn_daArgmax hΘ_ne hΘ_cp hV_lsc _
  have hstep : ∀ t, η * ⟪g t, xs t⟫ ≤
      (ψ (t + 1) (xs (t + 1)) - ψ t (xs t)) +
        (η ^ 2 / 2) * Convex.lpNorm pStar (g t) ^ 2 := fun t ↦ by
    have hsc := strong_convex_of_isMaxOn hV (hxs_mem t) (hmax t) (hxs_mem (t + 1))
    rw [inner_sub_right] at hsc
    have hψ_diff : (1 / 2 : ℝ) * Convex.lpNorm p (xs t - xs (t + 1)) ^ 2 ≤
        ψ t (xs (t + 1)) - ψ t (xs t) := by dsimp only [ψ]; linarith
    have hψ_next : ψ (t + 1) (xs (t + 1)) =
        ψ t (xs (t + 1)) + η * ⟪g t, xs t⟫ - η * ⟪g t, xs t - xs (t + 1)⟫ := by
      have hsplit : ⟪g t, xs (t + 1)⟫ = ⟪g t, xs t⟫ - ⟪g t, xs t - xs (t + 1)⟫ := by
        rw [inner_sub_right]; ring
      dsimp only [ψ, z, g] at hsplit ⊢
      rw [daDual_succ _ _ _ _ _ _ _ _ t, smul_sub, inner_sub_left, inner_smul_left,
        inner_smul_left, conj_trivial, hsplit]; ring
    have h1 := le_trans (le_abs_self _)
      (Convex.abs_inner_le_lpNorm_mul (hpq := hpq.symm) (g t) (xs t - xs (t + 1)))
    have h2 := mul_le_mul_of_nonneg_left h1 hη.le
    have hcs : η * ⟪g t, xs t - xs (t + 1)⟫ ≤
        (η ^ 2 / 2) * Convex.lpNorm pStar (g t) ^ 2 +
          (1 / 2 : ℝ) * Convex.lpNorm p (xs t - xs (t + 1)) ^ 2 := by
      nlinarith [sq_nonneg (η * Convex.lpNorm pStar (g t) - Convex.lpNorm p (xs t - xs (t + 1)))]
    linarith
  have hsum : ∑ t ∈ Finset.range T, η * ⟪g t, xs t⟫ ≤
      (ψ T (xs T) - ψ 0 (xs 0)) +
        ∑ t ∈ Finset.range T, (η ^ 2 / 2) * Convex.lpNorm pStar (g t) ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun t _ ↦ hstep t) ?_
    rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun t ↦ ψ t (xs t)) T]
  have hψ_T : ψ T (xs T) ≤ ψ T x := by
    have hle := isMaxOn_iff.mp (hmax T) x hx; dsimp only [ψ] at hle ⊢; linarith
  have hψ_0 : ψ 0 (xs 0) = V (xs 0) := by dsimp only [ψ, z]; simp [daDual_zero]
  have hψ_Tx : ψ T x = V x + ∑ t ∈ Finset.range T, η * ⟪g t, x⟫ := by
    dsimp only [ψ, z, g]
    rw [daDual_eq_neg_sum, smul_neg, inner_neg_left, inner_smul_left, conj_trivial, sum_inner,
      Finset.mul_sum]; ring
  have hsub : ∑ t ∈ Finset.range T, η * ⟪g t, xs t - x⟫ =
      (∑ t ∈ Finset.range T, η * ⟪g t, xs t⟫) - ∑ t ∈ Finset.range T, η * ⟪g t, x⟫ := by
    simp_rw [inner_sub_right, mul_sub, Finset.sum_sub_distrib]
  have hmul_sum : ∑ t ∈ Finset.range T, (η ^ 2 / 2) * Convex.lpNorm pStar (g t) ^ 2 =
      (η ^ 2 / 2) * ∑ t ∈ Finset.range T, Convex.lpNorm pStar (g t) ^ 2 := by
    rw [← Finset.mul_sum]
  have hVx := hR x hx (xs 0) (hxs_mem 0)
  have hscaled : ∑ t ∈ Finset.range T, η * ⟪g t, xs t - x⟫ ≤
      R ^ 2 + (η ^ 2 / 2) * ∑ t ∈ Finset.range T, Convex.lpNorm pStar (g t) ^ 2 := by linarith
  rw [show ∑ t ∈ Finset.range T, ⟪g t, xs t - x⟫ = (∑ t ∈ Finset.range T, η * ⟪g t, xs t - x⟫) / η
      by rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hη.ne'], div_le_iff₀ hη]
  calc ∑ t ∈ Finset.range T, η * ⟪g t, xs t - x⟫
      ≤ R ^ 2 + (η ^ 2 / 2) * ∑ t ∈ Finset.range T, Convex.lpNorm pStar (g t) ^ 2 := hscaled
    _ = (R ^ 2 / η + (η / 2) * ∑ t ∈ Finset.range T, Convex.lpNorm pStar (g t) ^ 2) * η := by
      field_simp [hη.ne']

/-! ### Adaptive Dual Averaging Regret -/

/-- Parameterized adaptive step-size rule $\eta_t = \lambda / \sqrt{\sum_{k < t} \|g_k\|_{p^*}^2}$
with convention $\eta_t = 1$ when the sum is $0$. -/
noncomputable def scaledAdaptiveStepRule (pStar : ℝ≥0∞) (lam : ℝ) :
    ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ :=
  fun _ gs ↦
    let S := ∑ k, Convex.lpNorm pStar (gs k) ^ 2
    if S = 0 then 1 else lam / Real.sqrt S

/-- Definitional expansion of `scaledAdaptiveStepRule`. -/
theorem scaledAdaptiveStepRule_def (pStar : ℝ≥0∞) (lam : ℝ) (t : ℕ)
    (gs : Fin t → EuclideanSpace ℝ (Fin d)) :
    scaledAdaptiveStepRule pStar lam t gs =
      if ∑ k, Convex.lpNorm pStar (gs k) ^ 2 = 0 then 1
      else lam / Real.sqrt (∑ k, Convex.lpNorm pStar (gs k) ^ 2) := by
  rfl

/-- `adaptiveStepRule pStar R` equals `scaledAdaptiveStepRule pStar (R / √(11/4))` for $R > 0$. -/
theorem adaptiveStepRule_eq_scaledAdaptiveStepRule (pStar : ℝ≥0∞) {R : ℝ} (hR : 0 < R) :
    adaptiveStepRule (d := d) pStar R = scaledAdaptiveStepRule pStar (R / Real.sqrt (11 / 4)) := by
  funext t gs
  rw [adaptiveStepRule_def, scaledAdaptiveStepRule_def]
  split_ifs with h0
  · rfl
  · have _ := hR
    rw [Real.sqrt_mul (by norm_num), ← div_div]

private theorem sum_history_sq_eq {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ}
    {h : ℕ → ℝ} {ζ : ℕ → EuclideanSpace ℝ (Fin d)} {ξ' ξ'' : ℕ → ℝ}
    (pStar : ℝ≥0∞) (t : ℕ) :
    ∑ k : Fin t, Convex.lpNorm pStar (daGradHistory Θ V f ηRule h ζ ξ' ξ'' t k) ^ 2 =
      ∑ k ∈ Finset.range t, Convex.lpNorm pStar (daGrad Θ V f ηRule h ζ ξ' ξ'' k) ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [daGradHistory_apply]

private theorem daGrad_eq_zero_of_sum_sq_eq_zero {pStar : ℝ≥0∞}
    {g : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (h0 : ∑ k ∈ Finset.range t, Convex.lpNorm pStar (g k) ^ 2 = 0) :
    ∀ k < t, g k = 0 := by
  intro k hk
  have hle : Convex.lpNorm pStar (g k) ^ 2 ≤
      ∑ j ∈ Finset.range t, Convex.lpNorm pStar (g j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (Convex.lpNorm pStar (g j)))
      (Finset.mem_range.mpr hk)
  have hsq : Convex.lpNorm pStar (g k) ^ 2 = 0 := le_antisymm (h0 ▸ hle) (sq_nonneg _)
  exact (Convex.lpNorm_eq_zero_iff pStar _).mp (sq_eq_zero_iff.mp hsq)

private theorem maxGradNorm_sq_le_sum_sq {pStar : ℝ≥0∞}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    (((Finset.range T).sup (fun t ↦ Real.toNNReal (Convex.lpNorm pStar (g t))) : ℝ≥0) : ℝ) ^ 2 ≤
      ∑ t ∈ Finset.range T, Convex.lpNorm pStar (g t) ^ 2 := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.range_add_one, Finset.sup_insert, sup_comm]
    push_cast
    rw [Real.coe_toNNReal _ (Convex.lpNorm_nonneg pStar _)]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, Convex.lpNorm pStar (g k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases le_total _ (Convex.lpNorm pStar (g n)) with hle | hle
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hle]; linarith [sq_nonneg (Convex.lpNorm pStar (g n))]

private theorem maxGradNorm_le_sqrt_sum_sq {pStar : ℝ≥0∞}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    (((Finset.range T).sup (fun t ↦ Real.toNNReal (Convex.lpNorm pStar (g t))) : ℝ≥0) : ℝ) ≤
      Real.sqrt (∑ t ∈ Finset.range T, Convex.lpNorm pStar (g t) ^ 2) := by
  rw [← Real.sqrt_sq (NNReal.coe_nonneg _)]
  exact Real.sqrt_le_sqrt (maxGradNorm_sq_le_sum_sq g T)

/-- Sharp adaptive dual averaging regret bound:
$\sum_{t < T} \langle g_t, x_t - x \rangle \le
\left(\frac{R^2}{\lambda} + \frac{1 + \sqrt{5}}{2}\lambda\right) \sqrt{S_T} + 2 D M_T$,
where $D = \sqrt{8} R$ and $M_T = \max_{t < T} \|g_t\|_{p^*}$. -/
theorem da_scaledAdaptive_regret_le_sharp {p pStar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate pStar) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R lam : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 ≤ R) (hlam : 0 < lam)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d))
    (ξ' ξ'' : ℕ → ℝ) (T : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∑ t ∈ Finset.range T,
        ⟪daGrad Θ V f (scaledAdaptiveStepRule pStar lam) h ζ ξ' ξ'' t,
          daIter Θ V f (scaledAdaptiveStepRule pStar lam) h ζ ξ' ξ'' t - x⟫ ≤
      (R ^ 2 / lam + ((1 + Real.sqrt 5) / 2) * lam) *
          Real.sqrt (∑ t ∈ Finset.range T,
            Convex.lpNorm pStar
              (daGrad Θ V f (scaledAdaptiveStepRule pStar lam) h ζ ξ' ξ'' t) ^ 2) +
        2 * (Real.sqrt 8 * R) *
          (((Finset.range T).sup (fun t ↦
            Real.toNNReal (Convex.lpNorm pStar
              (daGrad Θ V f (scaledAdaptiveStepRule pStar lam) h ζ ξ' ξ'' t))) :
            ℝ≥0) : ℝ) := by
  let ηRule := scaledAdaptiveStepRule (d := d) pStar lam
  let g := daGrad Θ V f ηRule h ζ ξ' ξ''
  let xs := daIter Θ V f ηRule h ζ ξ' ξ''
  let z := daDual Θ V f ηRule h ζ ξ' ξ''
  let x₀ := daArgmax Θ V 0
  let S : ℕ → ℝ := fun t ↦ ∑ k ∈ Finset.range t, Convex.lpNorm pStar (g k) ^ 2
  let M : ℕ → ℝ := fun t ↦
    (((Finset.range t).sup (fun k ↦ Real.toNNReal (Convex.lpNorm pStar (g k))) : ℝ≥0) : ℝ)
  let α : ℕ → ℝ := fun t ↦ Real.sqrt (S t) / lam
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun t u ↦ α t * (V u - V x₀) - ⟪z t, u⟫
  have hx₀ : x₀ ∈ Θ := daArgmax_mem hΘ_ne hΘ_cp hV_lsc 0
  have hmax₀ := isMaxOn_daArgmax hΘ_ne hΘ_cp hV_lsc 0
  have hVx₀ : ∀ u ∈ Θ, 0 ≤ V u - V x₀ := fun u hu ↦ by
    have hle := isMaxOn_iff.mp hmax₀ u hu
    simp only [inner_zero_left, zero_sub] at hle
    linarith
  have hxs_mem : ∀ t, xs t ∈ Θ := fun t ↦ daIter_mem hΘ_ne hΘ_cp hV_lsc _ _ _ _ _ _ t
  have hS_nn : ∀ t, 0 ≤ S t := fun t ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hS_succ : ∀ t, S (t + 1) = S t + Convex.lpNorm pStar (g t) ^ 2 :=
    fun t ↦ Finset.sum_range_succ _ t
  have hS_mono : ∀ t, S t ≤ S (t + 1) := fun t ↦ by
    rw [hS_succ]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hM_nn : ∀ t, 0 ≤ M t := fun t ↦ NNReal.coe_nonneg _
  have hM_succ : ∀ t, M (t + 1) = max (M t) (Convex.lpNorm pStar (g t)) := fun t ↦ by
    dsimp only [M]; rw [Finset.range_add_one, Finset.sup_insert, sup_comm]
    push_cast; rw [Real.coe_toNNReal _ (Convex.lpNorm_nonneg pStar _)]
  have hF_opt : ∀ t, ∀ u ∈ Θ,
      F t (xs t) + (α t / 2) * Convex.lpNorm p (xs t - u) ^ 2 ≤ F t u := by
    intro t u hu
    rcases (hS_nn t).eq_or_lt with hS0 | hSpos
    · have hz0 : z t = 0 := by
        dsimp only [z]; rw [daDual_eq_neg_sum]
        have hg0 := daGrad_eq_zero_of_sum_sq_eq_zero (pStar := pStar) hS0.symm
        rw [Finset.sum_eq_zero fun k hk ↦ hg0 k (Finset.mem_range.mp hk), neg_zero]
      have hα0 : α t = 0 := by dsimp only [α]; rw [← hS0, Real.sqrt_zero, zero_div]
      simp [F, hα0, hz0]
    · have hη_eq : daStepSize Θ V f ηRule h ζ ξ' ξ'' t = (α t)⁻¹ := by
        rw [daStepSize_def]; dsimp only [ηRule]; rw [scaledAdaptiveStepRule_def, sum_history_sq_eq]
        change (if S t = 0 then 1 else lam / Real.sqrt (S t)) = (Real.sqrt (S t) / lam)⁻¹
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hSpos.ne', inv_div]
      have hmax_t : IsMaxOn (fun v ↦ ⟪(α t)⁻¹ • z t, v⟫ - V v) Θ (xs t) := by
        rw [show xs t = daArgmax Θ V ((α t)⁻¹ • z t) by dsimp only [xs]; rw [daIter_eq, hη_eq]]
        exact isMaxOn_daArgmax hΘ_ne hΘ_cp hV_lsc _
      have hα_pos : 0 < α t := div_pos (Real.sqrt_pos.mpr hSpos) hlam
      have hsc := mul_le_mul_of_nonneg_left
        (strong_convex_of_isMaxOn hV (hxs_mem t) hmax_t hu) hα_pos.le
      rw [mul_add, mul_add, inner_smul_left, conj_trivial, ← mul_assoc,
        mul_inv_cancel₀ hα_pos.ne', one_mul, inner_sub_right] at hsc
      dsimp only [F]; linarith
  have hD : 0 ≤ Real.sqrt 8 * R := mul_nonneg (Real.sqrt_nonneg _) hR0
  have hstep : ∀ t, ⟪g t, xs t⟫ ≤ (F (t + 1) (xs (t + 1)) - F t (xs t)) +
      ((1 + Real.sqrt 5) / 2) * lam * (Real.sqrt (S (t + 1)) - Real.sqrt (S t)) +
      2 * (Real.sqrt 8 * R) * (M (t + 1) - M t) := fun t ↦ by
    have hα_mono : α t ≤ α (t + 1) :=
      div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hS_mono t)) hlam.le
    have hF_next : F (t + 1) (xs (t + 1)) =
        F t (xs (t + 1)) + (α (t + 1) - α t) * (V (xs (t + 1)) - V x₀) + ⟪g t, xs (t + 1)⟫ := by
      dsimp only [F, z, g]; rw [daDual_succ _ _ _ _ _ _ _ _ t, inner_sub_left]; ring
    have hmid_nn : 0 ≤ (α (t + 1) - α t) * (V (xs (t + 1)) - V x₀) :=
      mul_nonneg (sub_nonneg.mpr hα_mono) (hVx₀ _ (hxs_mem (t + 1)))
    have hopt := hF_opt t (xs (t + 1)) (hxs_mem (t + 1))
    set δ := ⟪g t, xs t - xs (t + 1)⟫ - (F t (xs (t + 1)) - F t (xs t))
    have hsplit : ⟪g t, xs (t + 1)⟫ = ⟪g t, xs t⟫ - ⟪g t, xs t - xs (t + 1)⟫ := by
      rw [inner_sub_right]; ring
    suffices hδ : δ ≤ ((1 + Real.sqrt 5) / 2) * lam * (Real.sqrt (S (t + 1)) - Real.sqrt (S t)) +
        2 * (Real.sqrt 8 * R) * (M (t + 1) - M t) by dsimp only [δ] at hδ; linarith
    have hcs_inner : ⟪g t, xs t - xs (t + 1)⟫ ≤
        Convex.lpNorm pStar (g t) * Convex.lpNorm p (xs t - xs (t + 1)) :=
      le_trans (le_abs_self _) (Convex.abs_inner_le_lpNorm_mul (hpq := hpq.symm) _ _)
    have hdiam : Convex.lpNorm p (xs t - xs (t + 1)) ≤ Real.sqrt 8 * R :=
      lpNorm_sub_le_sqrt_eight_mul hΘ_ne hΘ_cp hV_lsc hV hR hR0 _ (hxs_mem t) _ (hxs_mem (t + 1))
    have hF_diff : 0 ≤ F t (xs (t + 1)) - F t (xs t) := by
      have : 0 ≤ α t := div_nonneg (Real.sqrt_nonneg _) hlam.le
      have ha : 0 ≤ (α t / 2) * Convex.lpNorm p (xs t - xs (t + 1)) ^ 2 := by positivity
      linarith
    have hδ_diam : δ ≤ Real.sqrt 8 * R * Convex.lpNorm pStar (g t) := by
      have := mul_le_mul_of_nonneg_left hdiam (Convex.lpNorm_nonneg pStar (g t))
      dsimp only [δ]; linarith
    have hsqrt_nn : 0 ≤ Real.sqrt (S (t + 1)) - Real.sqrt (S t) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (hS_mono t))
    have hM_diff_nn : 0 ≤ M (t + 1) - M t := by
      rw [hM_succ]; linarith [le_max_left (M t) (Convex.lpNorm pStar (g t))]
    by_cases hcase : Convex.lpNorm pStar (g t) ^ 2 ≤ 4 * S t
    · have hM_term : 0 ≤ 2 * (Real.sqrt 8 * R) * (M (t + 1) - M t) :=
        mul_nonneg (mul_nonneg (by norm_num) hD) hM_diff_nn
      suffices h1 : δ ≤ ((1 + Real.sqrt 5) / 2) * lam * (Real.sqrt (S (t + 1)) - Real.sqrt (S t)) by
        linarith
      rcases (hS_nn t).eq_or_lt with hS0 | hSpos
      · have hg0 : Convex.lpNorm pStar (g t) = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
        rw [hg0, mul_zero] at hδ_diam; exact le_trans hδ_diam (by positivity)
      · have hα_pos : 0 < α t := div_pos (Real.sqrt_pos.mpr hSpos) hlam
        have hAM : Convex.lpNorm pStar (g t) * Convex.lpNorm p (xs t - xs (t + 1)) ≤
            Convex.lpNorm pStar (g t) ^ 2 / (2 * α t) +
              (α t / 2) * Convex.lpNorm p (xs t - xs (t + 1)) ^ 2 := by
          rw [← sub_nonneg, show Convex.lpNorm pStar (g t) ^ 2 / (2 * α t) +
              (α t / 2) * Convex.lpNorm p (xs t - xs (t + 1)) ^ 2 -
              Convex.lpNorm pStar (g t) * Convex.lpNorm p (xs t - xs (t + 1)) =
              (Convex.lpNorm pStar (g t) - α t * Convex.lpNorm p (xs t - xs (t + 1))) ^ 2 /
                (2 * α t) by
            field_simp [hα_pos.ne']; ring]
          positivity
        have hδ_quad : δ ≤ (lam / 2) * (Convex.lpNorm pStar (g t) ^ 2 / Real.sqrt (S t)) := by
          have hq : Convex.lpNorm pStar (g t) ^ 2 / (2 * α t) =
              (lam / 2) * (Convex.lpNorm pStar (g t) ^ 2 / Real.sqrt (S t)) := by
            dsimp only [α]; field_simp [hlam.ne', (Real.sqrt_pos.mpr hSpos).ne']
          dsimp only [δ]; linarith
        have hsqrt_pos : 0 < Real.sqrt (S t) := Real.sqrt_pos.mpr hSpos
        have hsqrt_le : Real.sqrt (S (t + 1)) ≤ Real.sqrt 5 * Real.sqrt (S t) := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
          exact Real.sqrt_le_sqrt (by rw [hS_succ]; linarith)
        have hdiff_id : (Real.sqrt (S (t + 1)) - Real.sqrt (S t)) *
            (Real.sqrt (S (t + 1)) + Real.sqrt (S t)) = Convex.lpNorm pStar (g t) ^ 2 := by
          nlinarith [Real.sq_sqrt (hS_nn (t + 1)), Real.sq_sqrt (hS_nn t), hS_succ t]
        have hfrac : Convex.lpNorm pStar (g t) ^ 2 / Real.sqrt (S t) ≤
            (1 + Real.sqrt 5) * (Real.sqrt (S (t + 1)) - Real.sqrt (S t)) := by
          rw [← hdiff_id, div_le_iff₀ hsqrt_pos]; nlinarith
        calc δ ≤ (lam / 2) * (Convex.lpNorm pStar (g t) ^ 2 / Real.sqrt (S t)) := hδ_quad
          _ ≤ (lam / 2) * ((1 + Real.sqrt 5) * (Real.sqrt (S (t + 1)) - Real.sqrt (S t))) :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = ((1 + Real.sqrt 5) / 2) * lam * (Real.sqrt (S (t + 1)) - Real.sqrt (S t)) := by ring
    · have hgt : 4 * S t < Convex.lpNorm pStar (g t) ^ 2 := lt_of_not_ge hcase
      have hM_lt : 2 * M t < Convex.lpNorm pStar (g t) := by
        have hsq := maxGradNorm_sq_le_sum_sq (pStar := pStar) g t
        change M t ^ 2 ≤ S t at hsq; nlinarith [hM_nn t, Convex.lpNorm_nonneg pStar (g t)]
      have hM_diff : Convex.lpNorm pStar (g t) ≤ 2 * (M (t + 1) - M t) := by
        rw [hM_succ, max_eq_right (by linarith [hM_nn t])]; linarith
      have hS_term : 0 ≤ ((1 + Real.sqrt 5) / 2) * lam *
          (Real.sqrt (S (t + 1)) - Real.sqrt (S t)) := by positivity
      calc δ ≤ Real.sqrt 8 * R * Convex.lpNorm pStar (g t) := hδ_diam
        _ ≤ Real.sqrt 8 * R * (2 * (M (t + 1) - M t)) := mul_le_mul_of_nonneg_left hM_diff hD
        _ ≤ ((1 + Real.sqrt 5) / 2) * lam * (Real.sqrt (S (t + 1)) - Real.sqrt (S t)) +
              2 * (Real.sqrt 8 * R) * (M (t + 1) - M t) := by linarith
  have hsum : ∑ t ∈ Finset.range T, ⟪g t, xs t⟫ ≤
      (F T (xs T) - F 0 (xs 0)) +
        ((1 + Real.sqrt 5) / 2) * lam * (Real.sqrt (S T) - Real.sqrt (S 0)) +
        2 * (Real.sqrt 8 * R) * (M T - M 0) := by
    refine le_trans (Finset.sum_le_sum fun t _ ↦ hstep t) ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub (fun t ↦ F t (xs t)) T,
      Finset.sum_range_sub (fun t ↦ Real.sqrt (S t)) T, Finset.sum_range_sub M T]
    exact le_rfl
  have hF0 : F 0 (xs 0) = 0 := by dsimp only [F, α, S, z]; simp [daDual_zero]
  have hS0 : S 0 = 0 := by simp [S]
  have hM0 : M 0 = 0 := by simp [M]
  have hFT : F T (xs T) ≤ (R ^ 2 / lam) * Real.sqrt (S T) + ∑ t ∈ Finset.range T, ⟪g t, x⟫ := by
    have hle : F T (xs T) ≤ F T x := by
      have : 0 ≤ α T := div_nonneg (Real.sqrt_nonneg _) hlam.le
      have ha : 0 ≤ (α T / 2) * Convex.lpNorm p (xs T - x) ^ 2 := by positivity
      linarith [hF_opt T x hx]
    have hFTx : F T x =
        (Real.sqrt (S T) / lam) * (V x - V x₀) + ∑ t ∈ Finset.range T, ⟪g t, x⟫ := by
      dsimp only [F, α, z]; rw [daDual_eq_neg_sum, inner_neg_left, sum_inner]; ring
    have hVb : (Real.sqrt (S T) / lam) * (V x - V x₀) ≤ (R ^ 2 / lam) * Real.sqrt (S T) := by
      have := mul_le_mul_of_nonneg_left (hR x hx x₀ hx₀)
        (div_nonneg (Real.sqrt_nonneg (S T)) hlam.le)
      linarith [show (Real.sqrt (S T) / lam) * R ^ 2 = (R ^ 2 / lam) * Real.sqrt (S T) by ring]
    linarith
  have hreg : ∑ t ∈ Finset.range T, ⟪g t, xs t - x⟫ =
      (∑ t ∈ Finset.range T, ⟪g t, xs t⟫) - ∑ t ∈ Finset.range T, ⟪g t, x⟫ := by
    simp_rw [inner_sub_right, Finset.sum_sub_distrib]
  rw [hS0, Real.sqrt_zero, sub_zero, hM0, sub_zero, hF0, sub_zero] at hsum
  dsimp only [g, xs, S, M] at hreg hsum hFT ⊢; linarith

/-- Adaptive dual averaging regret bound for `scaledAdaptiveStepRule`:
$\sum_{t < T} \langle g_t, x_t - x \rangle \le
\left(\frac{R^2}{\lambda} + 2.75\,\lambda\right)\sqrt{S_T} + 3.5\, D M_T$. -/
theorem da_scaledAdaptive_regret_le {p pStar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate pStar) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R lam : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 ≤ R) (hlam : 0 < lam)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d))
    (ξ' ξ'' : ℕ → ℝ) (T : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∑ t ∈ Finset.range T,
        ⟪daGrad Θ V f (scaledAdaptiveStepRule pStar lam) h ζ ξ' ξ'' t,
          daIter Θ V f (scaledAdaptiveStepRule pStar lam) h ζ ξ' ξ'' t - x⟫ ≤
      (R ^ 2 / lam + 2.75 * lam) *
          Real.sqrt (∑ t ∈ Finset.range T, Convex.lpNorm pStar
            (daGrad Θ V f (scaledAdaptiveStepRule pStar lam) h ζ ξ' ξ'' t) ^ 2) +
        3.5 * (Real.sqrt 8 * R) *
          (((Finset.range T).sup (fun t ↦
            Real.toNNReal (Convex.lpNorm pStar
              (daGrad Θ V f (scaledAdaptiveStepRule pStar lam) h ζ ξ' ξ'' t))) :
            ℝ≥0) : ℝ) := by
  have hsharp := da_scaledAdaptive_regret_le_sharp hpq hΘ_ne hΘ_cp hV_lsc hV hR hR0 hlam
    f h ζ ξ' ξ'' T hx
  have hsqrt5 : (1 + Real.sqrt 5) / 2 ≤ (2.75 : ℝ) := by
    have h5 : Real.sqrt 5 ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  set S := Real.sqrt (∑ t ∈ Finset.range T,
    Convex.lpNorm pStar (daGrad Θ V f (scaledAdaptiveStepRule pStar lam) h ζ ξ' ξ'' t) ^ 2)
  set M : ℝ := (↑((Finset.range T).sup fun t ↦ Real.toNNReal
    (Convex.lpNorm pStar (daGrad Θ V f (scaledAdaptiveStepRule pStar lam) h ζ ξ' ξ'' t))) : ℝ)
  have h1 := mul_le_mul_of_nonneg_right
    (show R ^ 2 / lam + ((1 + Real.sqrt 5) / 2) * lam ≤ R ^ 2 / lam + 2.75 * lam by
      linarith [mul_le_mul_of_nonneg_right hsqrt5 hlam.le]) (show 0 ≤ S by positivity)
  have h2 := mul_le_mul_of_nonneg_right
    (show 2 * (Real.sqrt 8 * R) ≤ 3.5 * (Real.sqrt 8 * R) by
      linarith [mul_nonneg (Real.sqrt_nonneg 8) hR0]) (show 0 ≤ M from NNReal.coe_nonneg _)
  change _ ≤ (R ^ 2 / lam + ((1 + Real.sqrt 5) / 2) * lam) * S + 2 * (Real.sqrt 8 * R) * M
    at hsharp
  change _ ≤ (R ^ 2 / lam + 2.75 * lam) * S + 3.5 * (Real.sqrt 8 * R) * M; linarith

/-- Adaptive regret bound with paper constant:
$\sum_{t < T} \langle g_t, x_t - x \rangle \le
\left(2\sqrt{2.75} + 3.5\sqrt{8}\right) R \sqrt{S_T}$. -/
theorem da_adaptive_regret_le_paper {p pStar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate pStar) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 < R)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d))
    (ξ' ξ'' : ℕ → ℝ) (T : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∑ t ∈ Finset.range T,
        ⟪daGrad Θ V f (adaptiveStepRule pStar R) h ζ ξ' ξ'' t,
          daIter Θ V f (adaptiveStepRule pStar R) h ζ ξ' ξ'' t - x⟫ ≤
      (2 * Real.sqrt (11 / 4) + (7 / 2) * Real.sqrt 8) * R *
        Real.sqrt (∑ t ∈ Finset.range T,
          Convex.lpNorm pStar (daGrad Θ V f (adaptiveStepRule pStar R) h ζ ξ' ξ'' t) ^ 2) := by
  have hsqrt_ne : Real.sqrt (11 / 4) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hlam : 0 < R / Real.sqrt (11 / 4) := div_pos hR0 (Real.sqrt_pos.mpr (by norm_num))
  have hbase := da_scaledAdaptive_regret_le hpq hΘ_ne hΘ_cp hV_lsc hV hR hR0.le hlam
    f h ζ ξ' ξ'' T hx
  rw [← adaptiveStepRule_eq_scaledAdaptiveStepRule pStar hR0] at hbase
  have hcoeff : R ^ 2 / (R / Real.sqrt (11 / 4)) + 2.75 * (R / Real.sqrt (11 / 4)) =
      2 * Real.sqrt (11 / 4) * R := by
    have hsq : Real.sqrt (11 / 4) ^ 2 = 11 / 4 := Real.sq_sqrt (by norm_num)
    field_simp [hsqrt_ne, hR0.ne']; nlinarith
  have hmax := maxGradNorm_le_sqrt_sum_sq (pStar := pStar)
    (daGrad Θ V f (adaptiveStepRule pStar R) h ζ ξ' ξ'') T
  have htail := mul_le_mul_of_nonneg_left hmax
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3.5) (mul_nonneg (Real.sqrt_nonneg 8) hR0.le))
  rw [hcoeff] at hbase
  set S := Real.sqrt (∑ t ∈ Finset.range T,
    Convex.lpNorm pStar (daGrad Θ V f (adaptiveStepRule pStar R) h ζ ξ' ξ'' t) ^ 2)
  change _ ≤ 2 * Real.sqrt (11 / 4) * R * S + 3.5 * (Real.sqrt 8 * R) * _ at hbase
  change _ ≤ 3.5 * (Real.sqrt 8 * R) * S at htail
  have hgoal : 2 * Real.sqrt (11 / 4) * R * S + 3.5 * (Real.sqrt 8 * R) * S =
      (2 * Real.sqrt (11 / 4) + (7 / 2) * Real.sqrt 8) * R * S := by ring
  change _ ≤ (2 * Real.sqrt (11 / 4) + (7 / 2) * Real.sqrt 8) * R * S; linarith

/-- Sharp adaptive regret bound with exact golden-ratio constant for `adaptiveStepRule pStar R`. -/
theorem da_adaptive_regret_le_sharp_const {p pStar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate pStar) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 < R)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d))
    (ξ' ξ'' : ℕ → ℝ) (T : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∑ t ∈ Finset.range T,
        ⟪daGrad Θ V f (adaptiveStepRule pStar R) h ζ ξ' ξ'' t,
          daIter Θ V f (adaptiveStepRule pStar R) h ζ ξ' ξ'' t - x⟫ ≤
      (Real.sqrt (11 / 4) + ((1 + Real.sqrt 5) / 2) / Real.sqrt (11 / 4) + 2 * Real.sqrt 8) *
        R * Real.sqrt (∑ t ∈ Finset.range T,
          Convex.lpNorm pStar (daGrad Θ V f (adaptiveStepRule pStar R) h ζ ξ' ξ'' t) ^ 2) := by
  have hsqrt_ne : Real.sqrt (11 / 4) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hlam : 0 < R / Real.sqrt (11 / 4) := div_pos hR0 (Real.sqrt_pos.mpr (by norm_num))
  have hbase := da_scaledAdaptive_regret_le_sharp hpq hΘ_ne hΘ_cp hV_lsc hV hR hR0.le hlam
    f h ζ ξ' ξ'' T hx
  rw [← adaptiveStepRule_eq_scaledAdaptiveStepRule pStar hR0] at hbase
  have hcoeff : R ^ 2 / (R / Real.sqrt (11 / 4)) +
      ((1 + Real.sqrt 5) / 2) * (R / Real.sqrt (11 / 4)) =
      (Real.sqrt (11 / 4) + ((1 + Real.sqrt 5) / 2) / Real.sqrt (11 / 4)) * R := by
    field_simp [hsqrt_ne, hR0.ne']
  have hmax := maxGradNorm_le_sqrt_sum_sq (pStar := pStar)
    (daGrad Θ V f (adaptiveStepRule pStar R) h ζ ξ' ξ'') T
  have htail := mul_le_mul_of_nonneg_left hmax
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (Real.sqrt_nonneg 8) hR0.le))
  rw [hcoeff] at hbase
  set S := Real.sqrt (∑ t ∈ Finset.range T,
    Convex.lpNorm pStar (daGrad Θ V f (adaptiveStepRule pStar R) h ζ ξ' ξ'' t) ^ 2)
  change _ ≤ (Real.sqrt (11 / 4) + ((1 + Real.sqrt 5) / 2) / Real.sqrt (11 / 4)) * R * S +
    2 * (Real.sqrt 8 * R) * _ at hbase
  change _ ≤ 2 * (Real.sqrt 8 * R) * S at htail
  have hgoal : (Real.sqrt (11 / 4) + ((1 + Real.sqrt 5) / 2) / Real.sqrt (11 / 4)) * R * S +
      2 * (Real.sqrt 8 * R) * S =
      (Real.sqrt (11 / 4) + ((1 + Real.sqrt 5) / 2) / Real.sqrt (11 / 4) + 2 * Real.sqrt 8) *
        R * S := by ring
  change _ ≤ _ * R * S; linarith

/-- Explicit numerical adaptive regret bound $\sum_{t < T} \langle g_t, x_t - x \rangle \le
8.3\, R \sqrt{S_T}$. -/
theorem da_adaptive_regret_le {p pStar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate pStar) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 < R)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d))
    (ξ' ξ'' : ℕ → ℝ) (T : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∑ t ∈ Finset.range T,
        ⟪daGrad Θ V f (adaptiveStepRule pStar R) h ζ ξ' ξ'' t,
          daIter Θ V f (adaptiveStepRule pStar R) h ζ ξ' ξ'' t - x⟫ ≤
      8.3 * R * Real.sqrt (∑ t ∈ Finset.range T,
        Convex.lpNorm pStar (daGrad Θ V f (adaptiveStepRule pStar R) h ζ ξ' ξ'' t) ^ 2) := by
  have hsharp := da_adaptive_regret_le_sharp_const hpq hΘ_ne hΘ_cp hV_lsc hV hR hR0
    f h ζ ξ' ξ'' T hx
  have hlo : (1658 / 1000 : ℝ) ≤ Real.sqrt (11 / 4) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1658 / 1000)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hhi : Real.sqrt (11 / 4) ≤ 1659 / 1000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1659 / 1000)]; exact Real.sqrt_le_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ≤ 2237 / 1000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2237 / 1000)]; exact Real.sqrt_le_sqrt (by norm_num)
  have h8 : 2 * Real.sqrt 8 ≤ 5657 / 1000 := by
    rw [show 2 * Real.sqrt 8 = Real.sqrt 32 by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]; norm_num,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5657 / 1000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hdiv : ((1 + Real.sqrt 5) / 2) / Real.sqrt (11 / 4) ≤ (3237 / 2000 : ℝ) / (1658 / 1000) :=
    div_le_div₀ (by positivity) (by linarith) (by norm_num) hlo
  have hconst : Real.sqrt (11 / 4) + ((1 + Real.sqrt 5) / 2) / Real.sqrt (11 / 4) +
      2 * Real.sqrt 8 ≤ 8.3 := by linarith
  set S := Real.sqrt (∑ t ∈ Finset.range T,
    Convex.lpNorm pStar (daGrad Θ V f (adaptiveStepRule pStar R) h ζ ξ' ξ'' t) ^ 2)
  exact le_trans hsharp (by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hconst (by positivity))

/-! ### Mirror-Map Examples -/

private theorem isOneStronglyConvexOn_of_midpoint_ineq {p : ℝ≥0∞}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ : Convex ℝ Θ)
    (hmid : ∀ x ∈ Θ, ∀ y ∈ Θ, ∀ t ∈ Icc (0 : ℝ) 1,
      V ((1 - t) • x + t • y) ≤
        (1 - t) * V x + t * V y - (t * (1 - t) / 2) * Convex.lpNorm p (x - y) ^ 2) :
    IsOneStronglyConvexOn p Θ V := by
  rw [isOneStronglyConvexOn_iff]
  refine ⟨⟨hΘ, fun x hx y hy a b ha hb hab ↦ ?_⟩, fun x hx w hw y hy ↦ ?_⟩
  · have ha1 : a = 1 - b := by linarith
    rw [ha1]
    have h1 := hmid x hx y hy b ⟨hb, by linarith⟩
    have hnn : 0 ≤ (b * (1 - b) / 2) * Convex.lpNorm p (x - y) ^ 2 := by
      have : 0 ≤ 1 - b := by linarith
      positivity
    simp only [smul_eq_mul]
    linarith
  · by_contra! hlt
    set L := Convex.lpNorm p (x - y) ^ 2
    set δ := V x + ⟪w, y - x⟫ + (1 / 2 : ℝ) * L - V y
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hL : 0 ≤ L := sq_nonneg _
    set t := min (1 / 2 : ℝ) (δ / (L + 1))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by linarith))
    have ht1 : t ≤ 1 / 2 := min_le_left _ _
    have ht_le : t ≤ δ / (L + 1) := min_le_right _ _
    have hz : (1 - t) • x + t • y ∈ Θ := hΘ hx hy (by linarith) ht0.le (by ring)
    have hdiff : (1 - t) • x + t • y - x = t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hsub := hw _ hz
    rw [hdiff, real_inner_smul_right] at hsub
    have hm := hmid x hx y hy t ⟨ht0.le, by linarith⟩
    have hcancel : V x + ⟪w, y - x⟫ + ((1 - t) / 2) * L ≤ V y :=
      le_of_mul_le_mul_left (by linarith) ht0
    have hδ_le : δ ≤ (t / 2) * L := by dsimp only [δ]; linarith
    have hδ_gt : t * (L + 1) ≤ δ := (le_div_iff₀ (by linarith)).mp ht_le
    nlinarith [mul_nonneg (show 0 ≤ t / 2 by linarith) hL]

/-- For $1 < p \le 2$, $V(x) = \frac{1}{2(p - 1)} \|x\|_p^2$ is $1$-strongly convex with respect
to $\|\cdot\|_p$ on any convex set $\Theta \subseteq \mathbb{R}^d$, deduced from
`Convex.lpSqPotential_convex_comb_le` (and `Convex.strongConvex_lpSqPotential`). -/
theorem isOneStronglyConvexOn_half_lpNorm_sq {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘ : Convex ℝ Θ) {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    IsOneStronglyConvexOn p Θ
      (fun x ↦ (1 / (2 * (p.toReal - 1))) * Convex.lpNorm p x ^ 2) := by
  refine isOneStronglyConvexOn_of_midpoint_ineq hΘ fun x hx y hy t ht ↦ ?_
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top (by simp) hp2
  set r : ℝ := p.toReal
  have hr1 : 1 < r := by simpa [r] using ENNReal.toReal_strict_mono hp_top hp1
  have hr2 : r ≤ 2 := by simpa [r] using ENNReal.toReal_mono (by simp) hp2
  have hcomb :=
    Convex.lpSqPotential_convex_comb_le hr1 hr2 0 x y (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hr_pos : 0 < r - 1 := sub_pos.mpr hr1
  have hp_ofReal : ENNReal.ofReal r = p := ENNReal.ofReal_toReal hp_top
  have hpot : ∀ z : EuclideanSpace ℝ (Fin d),
      Convex.lpSqPotential r 0 z = (1 / 2 : ℝ) * Convex.lpNorm p z ^ 2 := fun z ↦ by
    rw [Convex.lpSqPotential_def, sub_zero, hp_ofReal]
  simp_rw [hpot, hp_ofReal] at hcomb
  have hscaled := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr hr_pos).le
  have hL : (r - 1)⁻¹ * ((1 / 2 : ℝ) * Convex.lpNorm p ((1 - t) • x + t • y) ^ 2) =
      (1 / (2 * (r - 1))) * Convex.lpNorm p ((1 - t) • x + t • y) ^ 2 := by
    field_simp [hr_pos.ne']
  have hR : (r - 1)⁻¹ * ((1 - t) * ((1 / 2 : ℝ) * Convex.lpNorm p x ^ 2) +
        t * ((1 / 2 : ℝ) * Convex.lpNorm p y ^ 2) -
        (1 - t) * t * (((r - 1) / 2) * Convex.lpNorm p (x - y) ^ 2)) =
      (1 - t) * ((1 / (2 * (r - 1))) * Convex.lpNorm p x ^ 2) +
        t * ((1 / (2 * (r - 1))) * Convex.lpNorm p y ^ 2) -
        (t * (1 - t) / 2) * Convex.lpNorm p (x - y) ^ 2 := by
    field_simp [hr_pos.ne']
  linarith

/-- The probability simplex `Convex.probSimplex (Fin d)` coincides with
$\{x \in \mathbb{R}^d : x \ge 0,\ \|x\|_1 = 1\}$ (`neurips_submission.tex:275`). -/
theorem probSimplex_eq_nonneg_l1Sphere (d : ℕ) :
    Convex.probSimplex (Fin d) = {x | (∀ j, 0 ≤ x j) ∧ Convex.lpNorm 1 x = 1} := by
  ext x
  rw [Convex.mem_probSimplex_iff, Set.mem_ofPred_eq, Convex.lpNorm_one_eq]
  constructor
  · rintro ⟨hx0, hsum⟩
    exact ⟨hx0, by simpa [abs_of_nonneg (hx0 _)] using hsum⟩
  · rintro ⟨hx0, hnorm⟩
    exact ⟨hx0, by simpa [abs_of_nonneg (hx0 _)] using hnorm⟩

/-- The probability simplex `Convex.probSimplex (Fin d)` is nonempty when $d > 0$. -/
theorem nonempty_probSimplex {d : ℕ} (hd : 0 < d) : (Convex.probSimplex (Fin d)).Nonempty := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  exact ⟨Convex.simplexBarycenter (Fin d), Convex.simplexBarycenter_mem_probSimplex⟩

/-- Entropy divergence bound on `Convex.probSimplex (Fin d)`:
for $d > 0$ and all $x, y \in \Delta_d$, $V(x) - V(y) \le \log d$. -/
theorem negEntropy_sub_le_log {d : ℕ} (hd : 0 < d) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Convex.probSimplex (Fin d)) (hy : y ∈ Convex.probSimplex (Fin d)) :
    Convex.negEntropy x - Convex.negEntropy y ≤ Real.log d := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hx_nonpos : Convex.negEntropy x ≤ 0 := Convex.negEntropy_le_zero hx
  have hy_lo : -Real.log d ≤ Convex.negEntropy y := by
    simpa [Fintype.card_fin] using Convex.neg_log_card_le_negEntropy hy
  linarith

private theorem simplex_perturb {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Convex.probSimplex (Fin d)) (w : EuclideanSpace ℝ (Fin d))
    {i j : Fin d} (hij : i ≠ j) (t : ℝ) (hti : -x i ≤ t) (htj : t ≤ x j) :
    let z := x + t • EuclideanSpace.single i 1 - t • EuclideanSpace.single j 1
    z ∈ Convex.probSimplex (Fin d) ∧ ⟪w, z - x⟫ = t * (w i - w j) ∧
      Convex.negEntropy z - Convex.negEntropy x =
        ((x i + t) * Real.log (x i + t) - x i * Real.log (x i)) +
          ((x j - t) * Real.log (x j - t) - x j * Real.log (x j)) := by
  intro z
  rw [Convex.mem_probSimplex_iff] at hx
  have hz_coord : ∀ k : Fin d,
      z k = if k = i then x i + t else if k = j then x j - t else x k := fun k ↦ by
    dsimp only [z]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  refine ⟨Convex.mem_probSimplex_iff.mpr
      ⟨fun k ↦ by rw [hz_coord k]; split_ifs <;> linarith [hx.1 k], ?_⟩, ?_, ?_⟩
  · dsimp only [z]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2,
      PiLp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  · rw [show z - x = t • EuclideanSpace.single i 1 - t • EuclideanSpace.single j 1
        by dsimp only [z]; abel,
      inner_sub_right, inner_smul_right, inner_smul_right,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
      conj_trivial, conj_trivial]; ring
  · simp_rw [Convex.negEntropy_def]; rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin d, z k * Real.log (z k) - x k * Real.log (x k) =
        (if k = i then (x i + t) * Real.log (x i + t) - x i * Real.log (x i) else 0) +
        (if k = j then (x j - t) * Real.log (x j - t) - x j * Real.log (x j) else 0) :=
      fun k ↦ by
        rw [hz_coord k]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hki]
          · simp [hki, hkj]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem probSimplex_pos_of_subgradient {x w : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Convex.probSimplex (Fin d))
    (hw : ∀ y ∈ Convex.probSimplex (Fin d),
      Convex.negEntropy x + ⟪w, y - x⟫ ≤ Convex.negEntropy y) :
    ∀ j, 0 < x j := by
  have hx' := Convex.mem_probSimplex_iff.mp hx
  intro j; by_contra! hle
  have hxj0 : x j = 0 := le_antisymm hle (hx'.1 j)
  have hex : ∃ k : Fin d, 0 < x k := by
    by_contra! hall
    have h0 : ∑ k : Fin d, x k = 0 := Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall k) (hx'.1 k)
    linarith [hx'.2]
  obtain ⟨k, hxk⟩ := hex
  have hkj : k ≠ j := fun h ↦ by subst h; linarith
  set t : ℝ := min (x k / 2) (Real.exp (w j - w k + Real.log (x k) - Real.log 2))
  have ht0 : 0 < t := lt_min (half_pos hxk) (Real.exp_pos _)
  have htx : t ≤ x k / 2 := min_le_left _ _
  obtain ⟨hz_mem, hinner, hent⟩ := simplex_perturb hx w hkj.symm t (by linarith) (by linarith)
  have hsub := hw _ hz_mem
  rw [hxj0, zero_add, zero_mul, sub_zero] at hent
  have hml := Real.sub_mul_log_le ht0.le htx
  have hdiv : w j - w k + Real.log (x k) - Real.log 2 + 1 ≤ Real.log t :=
    le_of_mul_le_mul_left (by linarith) ht0
  have hlog : Real.log t ≤ w j - w k + Real.log (x k) - Real.log 2 :=
    (Real.log_le_iff_le_exp ht0).mpr (min_le_right _ _)
  linarith

private theorem subgradient_log_diff_eq {x w : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Convex.probSimplex (Fin d)) (hx_pos : ∀ j, 0 < x j)
    (hw : ∀ y ∈ Convex.probSimplex (Fin d),
      Convex.negEntropy x + ⟪w, y - x⟫ ≤ Convex.negEntropy y)
    (i j : Fin d) : w i - Real.log (x i) = w j - Real.log (x j) := by
  by_cases hij : i = j
  · subst hij; rfl
  · set m : ℝ := min (x i) (x j)
    have hm : 0 < m := lt_min (hx_pos i) (hx_pos j)
    let φ : ℝ → ℝ := fun t ↦
      (x i + t) * Real.log (x i + t) + (x j - t) * Real.log (x j - t) - t * (w i - w j)
    have hmin : IsLocalMin φ 0 := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hm) hm) fun t ht ↦ ?_
      obtain ⟨hz_mem, hinner, hent⟩ := simplex_perturb hx w hij t
        (by linarith [ht.1, min_le_left (x i) (x j)])
        (by linarith [ht.2, min_le_right (x i) (x j)])
      have hsub := hw _ hz_mem; simp only [φ, add_zero, sub_zero, zero_mul]; linarith
    have hd1 : HasDerivAt (fun t ↦ (x i + t) * Real.log (x i + t)) (Real.log (x i) + 1) 0 := by
      refine ((Real.hasDerivAt_mul_log (by simpa using (hx_pos i).ne')).comp 0
        ((hasDerivAt_const 0 (x i)).add (hasDerivAt_id 0))).congr_deriv ?_; simp
    have hd2 : HasDerivAt (fun t ↦ (x j - t) * Real.log (x j - t)) (-(Real.log (x j) + 1)) 0 := by
      refine ((Real.hasDerivAt_mul_log (by simpa using (hx_pos j).ne')).comp 0
        ((hasDerivAt_const 0 (x j)).sub (hasDerivAt_id 0))).congr_deriv ?_; simp
    have hd3 : HasDerivAt (fun t ↦ t * (w i - w j)) (w i - w j) 0 := by
      refine ((hasDerivAt_id 0).mul_const (w i - w j)).congr_deriv ?_; simp
    have hzero := hmin.hasDerivAt_eq_zero ((hd1.add hd2).sub hd3); linarith

/-- The negative Shannon entropy `Convex.negEntropy` is $1$-strongly convex with respect to the
$\ell_1$-norm on the probability simplex `Convex.probSimplex (Fin d)`. -/
theorem isOneStronglyConvexOn_negEntropy (d : ℕ) :
    IsOneStronglyConvexOn 1 (Convex.probSimplex (Fin d)) Convex.negEntropy := by
  rw [isOneStronglyConvexOn_iff]
  refine ⟨⟨Convex.convex_probSimplex (Fin d), fun x hx y hy a b ha hb hab ↦ ?_⟩,
      fun x hx w hw y hy ↦ ?_⟩
  · rw [Convex.mem_probSimplex_iff] at hx hy
    simp_rw [Convex.negEntropy_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa [smul_eq_mul] using Real.convexOn_mul_log.2 (hx.1 j) (hy.1 j) ha hb hab
  · have hx_pos := probSimplex_pos_of_subgradient hx hw
    rw [Convex.mem_probSimplex_iff] at hx hy
    have hne : Nonempty (Fin d) := by
      by_contra h
      have h0 : ∑ j : Fin d, x j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ((not_nonempty_iff.mp h).false j).elim
      linarith [hx.2]
    obtain ⟨k₀⟩ := hne
    set c : ℝ := w k₀ - Real.log (x k₀)
    have hw_eq : ∀ j : Fin d, w j = Real.log (x j) + c := fun j ↦ by
      have := subgradient_log_diff_eq (Convex.mem_probSimplex_iff.mpr hx) hx_pos hw j k₀; linarith
    have hkl_eq : Convex.negEntropy y - Convex.negEntropy x - ⟪w, y - x⟫ =
        ∑ j : Fin d, y j * Real.log (y j / x j) := by
      have hinner : ⟪w, y - x⟫ = ∑ j : Fin d, (Real.log (x j) + c) * (y j - x j) := by
        simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hw_eq j]; ring
      have hc : ∑ j : Fin d, (Real.log (x j) + c) * (y j - x j) =
          ∑ j : Fin d, y j * Real.log (x j) - Convex.negEntropy x := by
        have hexp : ∀ j : Fin d, (Real.log (x j) + c) * (y j - x j) =
            (y j * Real.log (x j) - x j * Real.log (x j)) + c * (y j - x j) := fun j ↦ by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hy.2, hx.2, sub_self, mul_zero, add_zero,
          Convex.negEntropy_def]
      rw [hinner, hc]
      have hsub : Convex.negEntropy y - Convex.negEntropy x -
            (∑ j : Fin d, y j * Real.log (x j) - Convex.negEntropy x) =
          ∑ j : Fin d, (y j * Real.log (y j) - y j * Real.log (x j)) := by
        simp_rw [Convex.negEntropy_def]; rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
      rw [hsub]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases (hy.1 j).eq_or_lt with hy0 | hy_pos
      · simp [← hy0]
      · rw [Real.log_div hy_pos.ne' (hx_pos j).ne', mul_sub]
    have hpy : ∑ j : Fin d, ENNReal.ofReal (y j) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hy.1 j), hy.2, ENNReal.ofReal_one]
    have hpx : ∑ j : Fin d, ENNReal.ofReal (x j) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hx.1 j), hx.2, ENNReal.ofReal_one]
    let py : PMF (Fin d) := ⟨fun j ↦ ENNReal.ofReal (y j), hpy ▸ hasSum_fintype _⟩
    let px : PMF (Fin d) := ⟨fun j ↦ ENNReal.ofReal (x j), hpx ▸ hasSum_fintype _⟩
    let μ : Measure (Fin d) := py.toMeasure
    let ν : Measure (Fin d) := px.toMeasure
    have hν_ne : ∀ j : Fin d, ν {j} ≠ 0 := fun j ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
      exact (ENNReal.ofReal_pos.mpr (hx_pos j)).ne'
    have hkl := TauCeti.klDiv_eq_ofReal_sum_log_singleton (μ := μ) (ν := ν) hν_ne
    have hμ_real : ∀ j : Fin d, μ.real {j} = y j := fun j ↦ by
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
      exact ENNReal.toReal_ofReal (hy.1 j)
    have hν_real : ∀ j : Fin d, ν.real {j} = x j := fun j ↦ by
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
      exact ENNReal.toReal_ofReal (hx.1 j)
    simp_rw [hμ_real, hν_real, MeasureTheory.probReal_univ, add_sub_cancel_right] at hkl
    let A : Finset (Fin d) := Finset.univ.filter fun j ↦ x j ≤ y j
    have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν)
      (s := (A : Set (Fin d))) A.measurableSet
    rw [hkl] at hpinsker
    have hkl_nn : 0 ≤ ∑ j : Fin d, y j * Real.log (y j / x j) := by
      have h1 : ∀ j : Fin d, y j - x j ≤ y j * Real.log (y j / x j) := fun j ↦ by
        rcases (hy.1 j).eq_or_lt with hy0 | hy_pos
        · simp [← hy0, hx.1 j]
        · rw [Real.log_div hy_pos.ne' (hx_pos j).ne', mul_sub]
          exact Real.sub_le_mul_log_sub_mul_log (hy.1 j) (hx.1 j) fun h0 ↦ absurd h0 (hx_pos j).ne'
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h1 j
      rw [Finset.sum_sub_distrib, hy.2, hx.2, sub_self] at hsum; exact hsum
    have hpinsker_real : 2 * (μ.real (A : Set (Fin d)) - ν.real (A : Set (Fin d))) ^ 2 ≤
        ∑ j : Fin d, y j * Real.log (y j / x j) :=
      (ENNReal.ofReal_le_ofReal_iff hkl_nn).mp hpinsker
    have hmeasA : ∀ (p : PMF (Fin d)) (v : Fin d → ℝ), (∀ j, 0 ≤ v j) →
        (∀ j, p j = ENNReal.ofReal (v j)) → p.toMeasure.real (A : Set (Fin d)) = ∑ j ∈ A, v j :=
      fun p v hv hp ↦ by
        rw [measureReal_def, PMF.toMeasure_apply_finset]; simp_rw [hp]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hv j),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ hv j)]
    have hμA : μ.real (A : Set (Fin d)) = ∑ j ∈ A, y j := hmeasA py (fun j ↦ y j) hy.1 fun _ ↦ rfl
    have hνA : ν.real (A : Set (Fin d)) = ∑ j ∈ A, x j := hmeasA px (fun j ↦ x j) hx.1 fun _ ↦ rfl
    have hnorm : Convex.lpNorm 1 (x - y) =
        2 * (μ.real (A : Set (Fin d)) - ν.real (A : Set (Fin d))) := by
      rw [hμA, hνA, Convex.lpNorm_one_eq]
      let B : Finset (Fin d) := Finset.univ.filter fun j ↦ ¬ x j ≤ y j
      have hsplit_xy : (∑ j ∈ A, y j - ∑ j ∈ A, x j) + (∑ j ∈ B, y j - ∑ j ∈ B, x j) = 0 := by
        have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ x j ≤ y j)
          (fun j ↦ y j - x j)
        simp_rw [Finset.sum_sub_distrib] at h; rw [hy.2, hx.2, sub_self] at h; exact h
      have hsplit_abs : ∑ j : Fin d, |(x - y) j| =
          (∑ j ∈ A, |(x - y) j|) + ∑ j ∈ B, |(x - y) j| :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ x j ≤ y j)
          (fun j ↦ |(x - y) j|)).symm
      have hA_eq : ∑ j ∈ A, |(x - y) j| = ∑ j ∈ A, (y j - x j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [PiLp.sub_apply, abs_of_nonpos (sub_nonpos.mpr (Finset.mem_filter.mp hj).2), neg_sub]
      have hB_eq : ∑ j ∈ B, |(x - y) j| = ∑ j ∈ B, (x j - y j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [PiLp.sub_apply, abs_of_pos (sub_pos.mpr (not_le.mp (Finset.mem_filter.mp hj).2))]
      have hB_neg : ∑ j ∈ B, (x j - y j) = -(∑ j ∈ B, (y j - x j)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit_abs, hA_eq, hB_eq, hB_neg]; simp_rw [Finset.sum_sub_distrib]; linarith
    have hhalf : (1 / 2 : ℝ) * Convex.lpNorm 1 (x - y) ^ 2 =
        2 * (μ.real (A : Set (Fin d)) - ν.real (A : Set (Fin d))) ^ 2 := by rw [hnorm]; ring
    linarith

end

end Papers.arxiv_2205_13910
