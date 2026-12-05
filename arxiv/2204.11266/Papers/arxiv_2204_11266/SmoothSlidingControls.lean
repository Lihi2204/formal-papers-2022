module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "On differential
   inclusions arising from some discontinuous systems", arXiv:2204.11266v2,
   https://arxiv.org/abs/2204.11266. Copyright © 2022–2023 Alexander Fominyh, licensed under CC
   BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Analysis.ODE.PiecewiseSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2204_11266.Basic
public import Papers.arxiv_2204_11266.SmoothSlidingControlsBase
public import Papers.arxiv_2204_11266.SmoothSlidingGradient
public import Papers.arxiv_2204_11266.VariationalReduction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Sliding-Mode Controls, Theorems 7.1 & 7.2, and Example 2

Main Section 7 module of Alexander Fominyh, *"On differential inclusions arising from some
discontinuous systems"* (`arXiv:2204.11266v2`, `sl_m.tex`) under standard Lean axioms.
Re-exports `SmoothSlidingControlsBase` and `SmoothSlidingGradient` and establishes Gâteaux
differentiability of $I(z, C, b)$ (Theorem 7.1), first-order necessary optimality conditions
(Theorem 7.2), zero-cost stationarity, Example 2, and non-vacuity sliding-mode witnesses.

## Main declarations

* **Gâteaux differentiability (Theorem 4)**: `theorem_4_of_contDiff`, `theorem_4_control1`,
  `theorem_4_control2`.
* **First-order necessary minimum conditions (Theorem 5)**: `theorem_5_of_contDiff`,
  `theorem_5_of_contDiff_of_isGlobalMin`, `theorem_5_control1`,
  `theorem_5_control1_of_isGlobalMin`, `theorem_5_control2`, `theorem_5_control2_of_isGlobalMin`.
* **Zero-functional stationarity**: `isGlobalMin_of_totalSmoothFunctional_eq_zero`,
  `smoothGrad_eq_zero_of_totalSmoothFunctional_eq_zero`,
  `smoothGrad1_eq_zero_of_totalSmoothFunctional1_eq_zero`,
  `smoothGrad2_eq_zero_of_totalSmoothFunctional2_eq_zero`.
* **Example 2 and sliding-mode witnesses**: `example2A`, `example2Alpha`,
  `example2X0`, `example2XT`, `example2J`, `example2Z0`, `example2C0`, `example2B0`,
  `example2_initial_value`, `example2_initial_bounds`,
  `exists_isProblem2Sol1_and_totalSmoothFunctional1_eq_zero`,
  `exists_isProblem2Sol2_and_totalSmoothFunctional2_eq_zero`.

## Source correspondence

* Section 7 (`arXiv:2204.11266v2`): Theorem 7.1 (`theorem_4_of_contDiff`,
  `theorem_4_control1`, `theorem_4_control2`), Theorem 7.2 (`theorem_5_of_contDiff`,
  `theorem_5_control1`, `theorem_5_control2`), zero-cost stationarity
  (`smoothGrad_eq_zero_of_totalSmoothFunctional_eq_zero`), and Example 2 (`example2_initial_value`,
  `example2_initial_bounds`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2204_11266

/-! ### 3B. Theorems 4 and 5, and Zero-Functional Stationarity -/

section Theorems4And5

private lemma intervalIntegral_finset_sum' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    have hsum : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b :=
      (IntervalIntegrable.sum s fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)).congr
        fun t _ ↦ Finset.sum_apply t s f
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hsum,
      ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)]

private lemma hasDerivAt_phiSmooth_unswitched_coord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 < T)
    (z δz : PiecewiseContOn n T) (i : Fin n) :
    HasDerivAt
      (fun r : ℝ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
        hUnswitchedCoord A i (trajectory x₀ (z + r • δz) t) ((z + r • δz) t) ^ 2)
      ((∫ t in (0 : ℝ)..T, hUnswitchedCoord A i (trajectory x₀ z t) (z t) * δz t i) -
        (∫ t in (0 : ℝ)..T, inner ℝ (∫ τ in t..T,
          hUnswitchedCoord A i (trajectory x₀ z τ) (z τ) • rowVec A i) (δz t))) 0 := by
  let x := trajectory x₀ z
  let δx := trajectory 0 δz
  let a : ℝ → ℝ := fun t ↦ hUnswitchedCoord A i (x t) (z t)
  let b : ℝ → ℝ := fun t ↦ δz t i - inner ℝ (rowVec A i) (δx t)
  have ha_int : IntervalIntegrable (fun t ↦ a t ^ 2) volume 0 T :=
    intervalIntegrable_comp_traj x₀ z ((continuous_hUnswitchedCoord_pair A i).pow 2) 0 T
  have hb_int : IntervalIntegrable (fun t ↦ b t ^ 2) volume 0 T :=
    intervalIntegrable_comp_traj 0 δz ((continuous_hUnswitchedCoord_pair A i).pow 2) 0 T
  have ha_aesm : AEStronglyMeasurable a volume :=
    (continuous_hUnswitchedCoord_pair A i).comp_aestronglyMeasurable
      ((continuous_trajectory x₀ z).aestronglyMeasurable.prodMk (piecewiseContOn_aesm z))
  obtain ⟨Ma, hMa0, hMa⟩ := comp_traj_norm_le_on_Icc T x₀ z (continuous_hUnswitchedCoord_pair A i)
  obtain ⟨Mb, _, hMb⟩ := comp_traj_norm_le_on_Icc T 0 δz (continuous_hUnswitchedCoord_pair A i)
  have hab_int : IntervalIntegrable (fun t ↦ a t * b t) volume 0 T :=
    intervalIntegrable_of_bounded_aesm
      (ha_aesm.mul ((continuous_hUnswitchedCoord_pair A i).comp_aestronglyMeasurable
        ((continuous_trajectory 0 δz).aestronglyMeasurable.prodMk (piecewiseContOn_aesm δz))))
      ⟨Ma * Mb, fun t ht ↦ by
        rw [Set.uIcc_of_le hT.le] at ht; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hMa t ht) (hMb t ht) (abs_nonneg _) hMa0⟩
  have hpoly_eq : ∀ r : ℝ, ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
      hUnswitchedCoord A i (trajectory x₀ (z + r • δz) t) ((z + r • δz) t) ^ 2) =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, a t ^ 2) + r * (∫ t in (0 : ℝ)..T, a t * b t) +
        r ^ 2 * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, b t ^ 2) := fun r ↦ by
    have hsq : (fun t ↦ hUnswitchedCoord A i (trajectory x₀ (z + r • δz) t) ((z + r • δz) t) ^ 2) =
        fun t ↦ a t ^ 2 + (2 * r) * (a t * b t) + r ^ 2 * b t ^ 2 := by
      funext t
      have hlin : hUnswitchedCoord A i (trajectory x₀ (z + r • δz) t) ((z + r • δz) t) =
          a t + r * b t := by
        simp only [a, b, hUnswitchedCoord_def, trajectory_zero_add_smul,
          PiecewiseContOn.add_apply, PiecewiseContOn.smul_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, inner_add_right, real_inner_smul_right]; ring
      rw [hlin]; ring
    rw [hsq, intervalIntegral.integral_add (ha_int.add (hab_int.const_mul _)) (hb_int.const_mul _),
      intervalIntegral.integral_add ha_int (hab_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
  have hd : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, a t ^ 2) +
      r * (∫ t in (0 : ℝ)..T, a t * b t) +
      r ^ 2 * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, b t ^ 2))
      (∫ t in (0 : ℝ)..T, a t * b t) 0 :=
    (((hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).mul_const _)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, b t ^ 2))).congr_deriv
      (by ring)
  obtain ⟨Cδx, _, hCδx⟩ := norm_le_on_Icc_of_continuous T (continuous_trajectory 0 δz)
  obtain ⟨Cδz, _, hCδz⟩ := piecewiseContOn_norm_le_nonneg δz
  have hi1 : IntervalIntegrable (fun t ↦ a t * δz t i) volume 0 T :=
    intervalIntegrable_of_bounded_aesm
      (ha_aesm.mul
        ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable (piecewiseContOn_aesm δz)))
      ⟨Ma * Cδz, fun t ht ↦ by
        rw [Set.uIcc_of_le hT.le] at ht; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hMa t ht) ((PiLp.norm_apply_le (δz t) i).trans (hCδz t))
          (abs_nonneg _) hMa0⟩
  have hi2 : IntervalIntegrable (fun t ↦ inner ℝ (a t • rowVec A i) (δx t)) volume 0 T := by
    have hmeas2 : AEStronglyMeasurable (fun t ↦ a t • rowVec A i) volume :=
      ha_aesm.smul (aestronglyMeasurable_const (b := rowVec A i))
    refine intervalIntegrable_of_bounded_aesm
      (hmeas2.inner (continuous_trajectory 0 δz).aestronglyMeasurable)
      ⟨Ma * ‖rowVec A i‖ * Cδx, fun t ht ↦ by
        rw [Set.uIcc_of_le hT.le] at ht; rw [Real.norm_eq_abs]
        refine (abs_real_inner_le_norm _ _).trans
          (mul_le_mul ?_ (hCδx t ht) (norm_nonneg _) (by positivity))
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hMa t ht) (norm_nonneg _)⟩
  have hsplit : (fun t ↦ a t * b t) = fun t ↦ a t * δz t i - inner ℝ (a t • rowVec A i) (δx t) := by
    funext t; dsimp only [b]; rw [real_inner_smul_left]; ring
  have hint_eq : (∫ t in (0 : ℝ)..T, a t * b t) =
      (∫ t in (0 : ℝ)..T, a t * δz t i) -
        ∫ t in (0 : ℝ)..T, inner ℝ (∫ τ in t..T, a τ • rowVec A i) (δz t) := by
    rw [hsplit, intervalIntegral.integral_sub hi1 hi2]; congr 1
    exact volterra_fubini hT.le (fun τ ↦ a τ • rowVec A i)
      (ha_aesm.smul (aestronglyMeasurable_const (b := rowVec A i)))
      ⟨Ma * ‖rowVec A i‖, by positivity, fun τ hτ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hMa τ hτ) (norm_nonneg _)⟩ δz
  rw [← hint_eq]
  exact hd.congr_of_eventuallyEq (Eventually.of_forall hpoly_eq)

private lemma hasDerivAt_chiFunctional_line {n : ℕ} (x₀ xT : EuclideanSpace ℝ (Fin n))
    (J : Finset (Fin n)) (T : ℝ) (z δz : PiecewiseContOn n T) :
    HasDerivAt (fun r : ℝ ↦ chiFunctional x₀ xT J T (z + r • δz))
      (∑ j ∈ J, (x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) *
        (∫ τ in (0 : ℝ)..T, δz τ j)) 0 := by
  have hterm : ∀ j ∈ J, HasDerivAt
      (fun r : ℝ ↦ (trajectory x₀ (z + r • δz) T j - xT j) ^ 2)
      (2 * ((x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) * (∫ τ in (0 : ℝ)..T, δz τ j))) 0 := by
    intro j _
    have hlin : HasDerivAt (fun r : ℝ ↦ trajectory x₀ (z + r • δz) T j - xT j)
        (∫ τ in (0 : ℝ)..T, δz τ j) 0 := by
      have heq : (fun r : ℝ ↦ trajectory x₀ (z + r • δz) T j - xT j) =
          fun r : ℝ ↦ (x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) +
            r * (∫ τ in (0 : ℝ)..T, δz τ j) := by
        funext r
        rw [trajectory_zero_add_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          trajectory_apply_eq, trajectory_apply_eq]
        simp only [PiLp.zero_apply, zero_add]
        ring
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ τ in (0 : ℝ)..T, δz τ j)).const_add
        (x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j)
    refine ((hasDerivAt_pow 2 _).comp (0 : ℝ) hlin).congr_deriv ?_
    rw [trajectory_zero_add_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      trajectory_apply_eq, trajectory_apply_eq]
    simp only [zero_mul, add_zero]
    ring
  have hsum := (HasDerivAt.sum hterm).const_mul (1 / 2 : ℝ)
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
  · rw [chiFunctional_def]; simp only [Finset.sum_apply]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoe : (⇑z + r • ⇑δz : ℝ → EuclideanSpace ℝ (Fin n)) = ⇑(z + r • δz) := rfl
    rw [hcoe, trajectory_apply_eq]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma piecewiseContOn_ae_zero_of_nonpos {n : ℕ} {T : ℝ} (hT : T ≤ 0)
    (f : PiecewiseContOn n T) : ∀ᵐ t ∂volume, f t = 0 := by
  rw [ae_iff]
  have hsub : {t : ℝ | f t ≠ 0} ⊆ {0} := by
    intro t ht; by_contra ht0
    have hnot : t ∉ Set.Icc 0 T := fun h ↦ ht0 (le_antisymm (h.2.trans hT) h.1)
    exact ht (f.eq_zero_of_notMem t hnot)
  exact measure_mono_null hsub (measure_singleton 0)

/-- **Theorem 4** (Gâteaux differentiability of $I(z, C, b)$ for any $C^1$ profile $\varphi$):
if $x(t) = \mathrm{trajectory}(x_0, z)(t)$ has isolated coordinate zeros on $[0, T]$, then
$I(\cdot, \cdot, \cdot)$ is Gâteaux differentiable at $(z, C, b)$ with continuous linear Gâteaux
derivative `smoothGradCLM`. -/
theorem theorem_4_of_contDiff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (hiso : HasIsolatedZerosOn T (trajectory x₀ z)) :
    HasGateauxDerivAt
      (fun p : SmoothControlSpace n m T ↦
        totalSmoothFunctional hm A α φ x₀ xT J T p.fst p.snd.1 p.snd.2)
      (smoothGradCLM hm A α φ hφ x₀ xT J T z C b)
      (WithLp.toLp 2 (z, C, b)) := by
  rintro ⟨δz, δC, δb⟩
  change HasDerivAt (fun r : ℝ ↦
    totalSmoothFunctional hm A α φ x₀ xT J T
      (WithLp.toLp 2 (z, C, b) + r • WithLp.toLp 2 (δz, δC, δb)).fst
      (WithLp.toLp 2 (z, C, b) + r • WithLp.toLp 2 (δz, δC, δb)).snd.1
      (WithLp.toLp 2 (z, C, b) + r • WithLp.toLp 2 (δz, δC, δb)).snd.2)
    ((smoothGradCLM hm A α φ hφ x₀ xT J T z C b) (WithLp.toLp 2 (δz, δC, δb))) 0
  have hplus : ∀ r : ℝ, ((WithLp.toLp 2 (z, C, b) + r • WithLp.toLp 2 (δz, δC, δb) :
      SmoothControlSpace n m T)) = WithLp.toLp 2 (z + r • δz, C + r • δC, b + r • δb) :=
    fun _ ↦ rfl
  simp only [hplus, WithLp.toLp_fst, WithLp.toLp_snd]
  rcases le_or_gt T 0 with hT | hT
  · have htraj_eq : ∀ f : PiecewiseContOn n T, ∀ t : ℝ, trajectory x₀ f t = x₀ := fun f t ↦ by
      rw [trajectory_def]
      have hint0 : ∫ τ in (0 : ℝ)..t, f τ = 0 := by
        rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict (ae_restrict_of_ae
          ((piecewiseContOn_ae_zero_of_nonpos hT f).mono fun τ hτ ↦ by rw [hτ]))),
          intervalIntegral.integral_zero]
      rw [hint0, add_zero]
    have htraj_lin : ∀ (r : ℝ) (t : ℝ), trajectory x₀ (⇑z + r • ⇑δz) t = x₀ := fun r t ↦ by
      have hcoe : (⇑z + r • ⇑δz : ℝ → EuclideanSpace ℝ (Fin n)) = ⇑(z + r • δz) := rfl
      rw [hcoe, htraj_eq]
    have hsw : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin m, ∫ t in (0 : ℝ)..T,
          hSmoothCoord hm A α φ i (trajectory x₀ (z + r • δz) t) ((z + r • δz) t)
            (C + r • δC) (b + r • δb) ^ 2)
        (inner ℝ (smoothGradC hm A α φ x₀ T z C b) δC +
          inner ℝ (smoothGradB hm A α φ x₀ T z C b) δb) 0 := by
      have hterm : ∀ i : Fin m, HasDerivAt
          (fun r : ℝ ↦ T * hSmoothCoord hm A α φ i x₀ 0 (C + r • δC) (b + r • δb) ^ 2)
          (2 * (T * (hSmoothCoord hm A α φ i x₀ 0 C b *
            (-inner ℝ (controlDerivC α φ x₀ C b i) δC -
              inner ℝ (controlDerivB α φ x₀ C b i) δb)))) 0 := fun i ↦ by
        have hu := hasDerivAt_controlOfProfile_CB α hφ x₀ C δC b δb i
        have hh : HasDerivAt (fun r : ℝ ↦ hSmoothCoord hm A α φ i x₀ 0 (C + r • δC) (b + r • δb))
            (-inner ℝ (controlDerivC α φ x₀ C b i) δC -
              inner ℝ (controlDerivB α φ x₀ C b i) δb) 0 := by
          have hsub : HasDerivAt (fun r : ℝ ↦
              (0 : EuclideanSpace ℝ (Fin n)) (Fin.castLE hm i) -
                inner ℝ (rowVec A (Fin.castLE hm i)) x₀ -
                controlOfProfile α φ x₀ (C + r • δC) (b + r • δb) i)
              (-inner ℝ (controlDerivC α φ x₀ C b i) δC -
                inner ℝ (controlDerivB α φ x₀ C b i) δb) 0 :=
            ((hasDerivAt_const (0 : ℝ) ((0 : EuclideanSpace ℝ (Fin n)) (Fin.castLE hm i) -
              inner ℝ (rowVec A (Fin.castLE hm i)) x₀)).sub hu).congr_deriv (by ring)
          refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        exact (((hasDerivAt_pow 2 _).comp 0 hh).const_mul T).congr_deriv
          (by simp only [zero_smul, add_zero]; ring)
      have hsum := (HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦
        hterm i).const_mul (1 / 2 : ℝ)
      refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
      · congr 1; simp only [Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hae : (fun t ↦ hSmoothCoord hm A α φ i (trajectory x₀ (z + r • δz) t)
            ((z + r • δz) t) (C + r • δC) (b + r • δb) ^ 2) =ᵐ[volume]
            fun _ ↦ hSmoothCoord hm A α φ i x₀ 0 (C + r • δC) (b + r • δb) ^ 2 := by
          filter_upwards [piecewiseContOn_ae_zero_of_nonpos hT (z + r • δz)] with t ht
          rw [ht, htraj_lin]
        rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict (ae_restrict_of_ae hae)),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      · rw [smoothGradC_def, smoothGradB_def, inner_neg_left, inner_neg_left,
          sum_inner, sum_inner]
        have hC_eq : ∀ i : Fin m, inner ℝ (∫ t in (0 : ℝ)..T,
            hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b •
              controlDerivC α φ (trajectory x₀ z t) C b i) δC =
            T * (hSmoothCoord hm A α φ i x₀ 0 C b * inner ℝ (controlDerivC α φ x₀ C b i) δC) := by
          intro i
          have hae : (fun t ↦ hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b •
              controlDerivC α φ (trajectory x₀ z t) C b i) =ᵐ[volume]
              fun _ ↦ hSmoothCoord hm A α φ i x₀ 0 C b • controlDerivC α φ x₀ C b i := by
            filter_upwards [piecewiseContOn_ae_zero_of_nonpos hT z] with t ht
            rw [ht, htraj_eq]
          rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict (ae_restrict_of_ae hae)),
            intervalIntegral.integral_const, sub_zero, real_inner_smul_left,
            real_inner_smul_left]
        have hB_eq : ∀ i : Fin m, inner ℝ (∫ t in (0 : ℝ)..T,
            hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b •
              controlDerivB α φ (trajectory x₀ z t) C b i) δb =
            T * (hSmoothCoord hm A α φ i x₀ 0 C b * inner ℝ (controlDerivB α φ x₀ C b i) δb) := by
          intro i
          have hae : (fun t ↦ hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b •
              controlDerivB α φ (trajectory x₀ z t) C b i) =ᵐ[volume]
              fun _ ↦ hSmoothCoord hm A α φ i x₀ 0 C b • controlDerivB α φ x₀ C b i := by
            filter_upwards [piecewiseContOn_ae_zero_of_nonpos hT z] with t ht
            rw [ht, htraj_eq]
          rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict (ae_restrict_of_ae hae)),
            intervalIntegral.integral_const, sub_zero, real_inner_smul_left,
            real_inner_smul_left]
        simp_rw [hC_eq, hB_eq]
        rw [Finset.mul_sum, ← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hun : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)), ∫ t in (0 : ℝ)..T,
          hUnswitchedCoord A i (trajectory x₀ (z + r • δz) t) ((z + r • δz) t) ^ 2) 0 0 := by
      refine (hasDerivAt_const 0 ((1 / 2 : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)),
          T * hUnswitchedCoord A i x₀ 0 ^ 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ ?_)
      dsimp only; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hae : (fun t ↦
          hUnswitchedCoord A i (trajectory x₀ (z + r • δz) t) ((z + r • δz) t) ^ 2) =ᵐ[volume]
          fun _ ↦ hUnswitchedCoord A i x₀ 0 ^ 2 := by
        filter_upwards [piecewiseContOn_ae_zero_of_nonpos hT (z + r • δz)] with t ht
        rw [ht, htraj_lin]
      rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict (ae_restrict_of_ae hae)),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hchi : HasDerivAt (fun r : ℝ ↦ chiFunctional x₀ xT J T (z + r • δz)) 0 0 := by
      refine (hasDerivAt_const 0 ((1 / 2 : ℝ) * ∑ j ∈ J, (x₀ j - xT j) ^ 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ ?_)
      dsimp only; rw [chiFunctional_def]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) (htraj_eq (z + r • δz) T)
      rw [trajectory_apply_eq] at hj
      rw [hj]
    refine (((hsw.add hun).add hchi).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦
        (totalSmoothFunctional_def hm A α φ x₀ xT J T _ _ _).symm)).congr_deriv ?_
    have hl2_0 : PiecewiseContOn.l2Inner (smoothGradZ hm A α φ hφ x₀ xT J T z C b) δz = 0 := by
      rw [PiecewiseContOn.l2Inner_def]
      calc (∫ t in (0 : ℝ)..T, inner ℝ (smoothGradZ hm A α φ hφ x₀ xT J T z C b t) (δz t))
          = ∫ _ in (0 : ℝ)..T, (0 : ℝ) := intervalIntegral.integral_congr_ae
              (ae_imp_of_ae_restrict (ae_restrict_of_ae
                ((piecewiseContOn_ae_zero_of_nonpos hT δz).mono fun t ht ↦ by
                  rw [ht, inner_zero_right])))
        _ = 0 := intervalIntegral.integral_zero
    simp only [smoothGradCLM_apply, WithLp.toLp_fst, WithLp.toLp_snd, hl2_0, zero_add, add_zero]
  · have hsw : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin m, ∫ t in (0 : ℝ)..T,
        hSmoothCoord hm A α φ i (trajectory x₀ (z + r • δz) t) ((z + r • δz) t)
          (C + r • δC) (b + r • δb) ^ 2)
        (∑ i : Fin m, ((∫ t in (0 : ℝ)..T,
            hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b * δz t (Fin.castLE hm i)) -
          (∫ t in (0 : ℝ)..T, inner ℝ (∫ τ in t..T,
            hSmoothCoord hm A α φ i (trajectory x₀ z τ) (z τ) C b •
              (rowVec A (Fin.castLE hm i) + controlDerivX α φ (trajectory x₀ z τ) C b i)) (δz t)) -
          inner ℝ (∫ t in (0 : ℝ)..T,
            hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b •
              controlDerivC α φ (trajectory x₀ z t) C b i) δC -
          inner ℝ (∫ t in (0 : ℝ)..T,
            hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b •
              controlDerivB α φ (trajectory x₀ z t) C b i) δb)) 0 := by
      have hs := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦
        hasDerivAt_phiSmooth_switched_coord hm A α hφ x₀ hT z δz C δC b δb hiso i
      refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
      · simp only [Finset.sum_apply, Finset.mul_sum]
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hun : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)), ∫ t in (0 : ℝ)..T,
          hUnswitchedCoord A i (trajectory x₀ (z + r • δz) t) ((z + r • δz) t) ^ 2)
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)),
          ((∫ t in (0 : ℝ)..T, hUnswitchedCoord A i (trajectory x₀ z t) (z t) * δz t i) -
            (∫ t in (0 : ℝ)..T, inner ℝ (∫ τ in t..T,
              hUnswitchedCoord A i (trajectory x₀ z τ) (z τ) • rowVec A i) (δz t)))) 0 := by
      have hs := HasDerivAt.sum (u := Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ))) fun i _ ↦
        hasDerivAt_phiSmooth_unswitched_coord A x₀ hT z δz i
      refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
      · simp only [Finset.sum_apply, Finset.mul_sum]
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hchi := hasDerivAt_chiFunctional_line x₀ xT J T z δz
    refine (((hsw.add hun).add hchi).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦
        (totalSmoothFunctional_def hm A α φ x₀ xT J T _ _ _).symm)).congr_deriv ?_
    have hl2_eq : (∫ t in (0 : ℝ)..T, inner ℝ (smoothGradZ hm A α φ hφ x₀ xT J T z C b t) (δz t)) =
        ∫ t in (0 : ℝ)..T, inner ℝ (smoothGradZRaw hm A α φ x₀ xT J T z C b t) (δz t) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hT.le]
      exact Eventually.of_forall fun t ht ↦ by
        rw [smoothGradZ_apply hm A α φ hφ x₀ xT J T z C b (Set.Ioc_subset_Icc_self ht)]
    simp only [smoothGradCLM_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      PiecewiseContOn.l2Inner_def, hl2_eq]
    let x := trajectory x₀ z
    let gSw : Fin m → ℝ → EuclideanSpace ℝ (Fin n) := fun i τ ↦
      hSmoothCoord hm A α φ i (x τ) (z τ) C b •
        (rowVec A (Fin.castLE hm i) + controlDerivX α φ (x τ) C b i)
    let gUn : Fin n → ℝ → EuclideanSpace ℝ (Fin n) := fun i τ ↦
      hUnswitchedCoord A i (x τ) (z τ) • rowVec A i
    have hi_traj : ∀ (F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)), Continuous F →
        IntervalIntegrable (fun t ↦ inner ℝ (F (x t, z t)) (δz t)) volume 0 T := fun F hF ↦ by
      refine (piecewiseContOnOfTraj x₀ z F hF).intervalIntegrable_inner δz |>.congr_ae ?_
      rw [Set.uIoc_of_le hT.le]
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        dsimp only; rw [piecewiseContOnOfTraj_apply x₀ z F hF (Set.Ioc_subset_Icc_self ht)]
    have hi_cont : ∀ (f : ℝ → EuclideanSpace ℝ (Fin n)), ContinuousOn f (Set.Icc 0 T) →
        IntervalIntegrable (fun t ↦ inner ℝ (f t) (δz t)) volume 0 T := fun f hf ↦ by
      refine (PiecewiseContOn.ofContinuousOn f hf).intervalIntegrable_inner δz |>.congr_ae ?_
      rw [Set.uIoc_of_le hT.le]
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        dsimp only; rw [PiecewiseContOn.ofContinuousOn_apply f hf (Set.Ioc_subset_Icc_self ht)]
    have hi1 : ∀ i : Fin m, IntervalIntegrable
        (fun t ↦ inner ℝ (hSmoothCoord hm A α φ i (x t) (z t) C b •
          EuclideanSpace.single (Fin.castLE hm i) (1 : ℝ)) (δz t)) volume 0 T := fun i ↦
      hi_traj _ ((continuous_hSmoothCoord_pair hm A α hφ.continuous i C b).smul continuous_const)
    have hgSw_cont :
        ∀ i : Fin m, ContinuousOn (fun t : ℝ ↦ ∫ τ in t..T, gSw i τ) (Set.Icc 0 T) := by
      intro i
      have hmeas : AEStronglyMeasurable (gSw i) volume :=
        ((continuous_hSmoothCoord_pair hm A α hφ.continuous i C b).comp_aestronglyMeasurable
          ((continuous_trajectory x₀ z).aestronglyMeasurable.prodMk (piecewiseContOn_aesm z))).smul
          ((aestronglyMeasurable_const (b := rowVec A (Fin.castLE hm i))).add
            (aesm_controlDerivX α hφ x₀ z C b i))
      obtain ⟨Mh, _, hMh⟩ := comp_traj_norm_le_on_Icc T x₀ z
        (continuous_hSmoothCoord_pair hm A α hφ.continuous i C b)
      obtain ⟨Mx, _, hMx⟩ := bdd_controlDerivX α hφ T x₀ z C b i
      refine continuousOn_intervalIntegral_right hmeas
        ⟨Mh * (‖rowVec A (Fin.castLE hm i)‖ + Mx), fun τ hτ ↦ ?_⟩
      dsimp only [gSw]; rw [norm_smul]
      exact mul_le_mul (hMh τ hτ) ((norm_add_le _ _).trans (add_le_add le_rfl (hMx τ hτ)))
        (norm_nonneg _) (by positivity)
    have hi2 : ∀ i : Fin m, IntervalIntegrable
        (fun t ↦ inner ℝ (∫ τ in t..T, gSw i τ) (δz t)) volume 0 T :=
      fun i ↦ hi_cont _ (hgSw_cont i)
    have hi3 : ∀ i : Fin n, IntervalIntegrable
        (fun t ↦ inner ℝ (hUnswitchedCoord A i (x t) (z t) •
          EuclideanSpace.single i (1 : ℝ)) (δz t)) volume 0 T :=
      fun i ↦ hi_traj _ ((continuous_hUnswitchedCoord_pair A i).smul continuous_const)
    have hgUn_cont :
        ∀ i : Fin n, ContinuousOn (fun t : ℝ ↦ ∫ τ in t..T, gUn i τ) (Set.Icc 0 T) := by
      intro i
      have hmeas : AEStronglyMeasurable (gUn i) volume :=
        ((continuous_hUnswitchedCoord_pair A i).comp_aestronglyMeasurable
          ((continuous_trajectory x₀ z).aestronglyMeasurable.prodMk (piecewiseContOn_aesm z))).smul
          (aestronglyMeasurable_const (b := rowVec A i))
      obtain ⟨Mh, _, hMh⟩ := comp_traj_norm_le_on_Icc T x₀ z (continuous_hUnswitchedCoord_pair A i)
      refine continuousOn_intervalIntegral_right hmeas ⟨Mh * ‖rowVec A i‖, fun τ hτ ↦ ?_⟩
      dsimp only [gUn]; rw [norm_smul]
      exact mul_le_mul (hMh τ hτ) le_rfl (norm_nonneg _) (by positivity)
    have hi4 : ∀ i : Fin n, IntervalIntegrable
        (fun t ↦ inner ℝ (∫ τ in t..T, gUn i τ) (δz t)) volume 0 T :=
      fun i ↦ hi_cont _ (hgUn_cont i)
    have hi5 : ∀ j : Fin n, IntervalIntegrable
        (fun t ↦ inner ℝ ((x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) •
          EuclideanSpace.single j (1 : ℝ)) (δz t)) volume 0 T :=
      fun j ↦ hi_cont _ continuousOn_const
    let S1 : ℝ → ℝ := fun t ↦ ∑ i : Fin m, inner ℝ
      (hSmoothCoord hm A α φ i (x t) (z t) C b •
        EuclideanSpace.single (Fin.castLE hm i) (1 : ℝ)) (δz t)
    let S2 : ℝ → ℝ := fun t ↦ ∑ i : Fin m, inner ℝ (∫ τ in t..T, gSw i τ) (δz t)
    let S3 : ℝ → ℝ := fun t ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)),
      inner ℝ (hUnswitchedCoord A i (x t) (z t) • EuclideanSpace.single i (1 : ℝ)) (δz t)
    let S4 : ℝ → ℝ := fun t ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)),
      inner ℝ (∫ τ in t..T, gUn i τ) (δz t)
    let S5 : ℝ → ℝ := fun t ↦ ∑ j ∈ J,
      inner ℝ ((x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) •
        EuclideanSpace.single j (1 : ℝ)) (δz t)
    have hS1 : IntervalIntegrable S1 volume 0 T :=
      (IntervalIntegrable.sum Finset.univ fun i _ ↦ hi1 i).congr fun t _ ↦
        Finset.sum_apply t Finset.univ _
    have hS2 : IntervalIntegrable S2 volume 0 T :=
      (IntervalIntegrable.sum Finset.univ fun i _ ↦ hi2 i).congr fun t _ ↦
        Finset.sum_apply t Finset.univ _
    have hS3 : IntervalIntegrable S3 volume 0 T :=
      (IntervalIntegrable.sum _ fun i _ ↦ hi3 i).congr fun t _ ↦ Finset.sum_apply t _ _
    have hS4 : IntervalIntegrable S4 volume 0 T :=
      (IntervalIntegrable.sum _ fun i _ ↦ hi4 i).congr fun t _ ↦ Finset.sum_apply t _ _
    have hS5 : IntervalIntegrable S5 volume 0 T :=
      (IntervalIntegrable.sum J fun j _ ↦ hi5 j).congr fun t _ ↦ Finset.sum_apply t J _
    have hS1_eq : (∫ t in (0 : ℝ)..T, S1 t) = ∑ i : Fin m, ∫ t in (0 : ℝ)..T,
        inner ℝ (hSmoothCoord hm A α φ i (x t) (z t) C b •
          EuclideanSpace.single (Fin.castLE hm i) (1 : ℝ)) (δz t) :=
      intervalIntegral_finset_sum' Finset.univ _ 0 T fun i _ ↦ hi1 i
    have hS2_eq : (∫ t in (0 : ℝ)..T, S2 t) =
        ∑ i : Fin m, ∫ t in (0 : ℝ)..T, inner ℝ (∫ τ in t..T, gSw i τ) (δz t) :=
      intervalIntegral_finset_sum' Finset.univ _ 0 T fun i _ ↦ hi2 i
    have hS3_eq : (∫ t in (0 : ℝ)..T, S3 t) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)), ∫ t in (0 : ℝ)..T,
          inner ℝ (hUnswitchedCoord A i (x t) (z t) • EuclideanSpace.single i (1 : ℝ)) (δz t) :=
      intervalIntegral_finset_sum' _ _ 0 T fun i _ ↦ hi3 i
    have hS4_eq : (∫ t in (0 : ℝ)..T, S4 t) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)),
          ∫ t in (0 : ℝ)..T, inner ℝ (∫ τ in t..T, gUn i τ) (δz t) :=
      intervalIntegral_finset_sum' _ _ 0 T fun i _ ↦ hi4 i
    have hS5_eq : (∫ t in (0 : ℝ)..T, S5 t) = ∑ j ∈ J, ∫ t in (0 : ℝ)..T,
        inner ℝ ((x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) •
          EuclideanSpace.single j (1 : ℝ)) (δz t) :=
      intervalIntegral_finset_sum' J _ 0 T fun j _ ↦ hi5 j
    have hsplit : (fun t ↦ inner ℝ (smoothGradZRaw hm A α φ x₀ xT J T z C b t) (δz t)) =
        fun t ↦ S1 t - S2 t + S3 t - S4 t + S5 t := by
      funext t; dsimp only [S1, S2, S3, S4, S5]
      simp only [smoothGradZRaw_def, inner_add_left, inner_sub_left, sum_inner]; rfl
    rw [hsplit, intervalIntegral.integral_add (((hS1.sub hS2).add hS3).sub hS4) hS5,
      intervalIntegral.integral_sub ((hS1.sub hS2).add hS3) hS4,
      intervalIntegral.integral_add (hS1.sub hS2) hS3, intervalIntegral.integral_sub hS1 hS2,
      hS1_eq, hS2_eq, hS3_eq, hS4_eq, hS5_eq]
    have ht1 : ∀ i : Fin m, (∫ t in (0 : ℝ)..T,
        inner ℝ (hSmoothCoord hm A α φ i (x t) (z t) C b •
          EuclideanSpace.single (Fin.castLE hm i) (1 : ℝ)) (δz t)) =
        ∫ t in (0 : ℝ)..T, hSmoothCoord hm A α φ i (x t) (z t) C b * δz t (Fin.castLE hm i) :=
      fun i ↦ intervalIntegral.integral_congr fun t _ ↦ by
        rw [real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    have ht3 : ∀ i : Fin n, (∫ t in (0 : ℝ)..T,
        inner ℝ (hUnswitchedCoord A i (x t) (z t) •
          EuclideanSpace.single i (1 : ℝ)) (δz t)) =
        ∫ t in (0 : ℝ)..T, hUnswitchedCoord A i (x t) (z t) * δz t i :=
      fun i ↦ intervalIntegral.integral_congr fun t _ ↦ by
        rw [real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    have ht5 : ∀ j : Fin n, (∫ t in (0 : ℝ)..T,
        inner ℝ ((x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) •
          EuclideanSpace.single j (1 : ℝ)) (δz t)) =
        (x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) * (∫ t in (0 : ℝ)..T, δz t j) := by
      intro j
      have heq : (fun t ↦ inner ℝ ((x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) •
          EuclideanSpace.single j (1 : ℝ)) (δz t)) =
          fun t ↦ (x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) * δz t j := by
        funext t; rw [real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      rw [heq, intervalIntegral.integral_const_mul]
    simp_rw [ht1, ht3, ht5, smoothGradC_def, smoothGradB_def, inner_neg_left, sum_inner]
    simp only [x, gSw, gUn, Finset.sum_sub_distrib]; ring

/-- **Theorem 4** for `totalSmoothFunctional1` (exponential smooth control $u^{[1]}$). -/
theorem theorem_4_control1 {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (hiso : HasIsolatedZerosOn T (trajectory x₀ z)) :
    HasGateauxDerivAt
      (fun p : SmoothControlSpace n m T ↦
        totalSmoothFunctional1 hm A α x₀ xT J T p.fst p.snd.1 p.snd.2)
      (smoothGradCLM hm A α smoothProfile1 contDiff_smoothProfile1 x₀ xT J T z C b)
      (WithLp.toLp 2 (z, C, b)) :=
  theorem_4_of_contDiff hm A α smoothProfile1 contDiff_smoothProfile1 x₀ xT J T z C b hiso

/-- **Theorem 4** for `totalSmoothFunctional2` (polynomial/square-root smooth control $u^{[2]}$)
under the $C^1$ parameter-matching conditions. -/
theorem theorem_4_control2 {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) {δ k e f : ℝ} (hδ : 0 < δ)
    (hval : e * δ ^ 3 + f * δ = k * Real.sqrt δ)
    (hder : 3 * e * δ ^ 2 + f = k / (2 * Real.sqrt δ))
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (hiso : HasIsolatedZerosOn T (trajectory x₀ z)) :
    HasGateauxDerivAt
      (fun p : SmoothControlSpace n m T ↦
        totalSmoothFunctional2 hm A α δ k e f x₀ xT J T p.fst p.snd.1 p.snd.2)
      (smoothGradCLM hm A α (smoothProfile2 δ k e f) (contDiff_smoothProfile2 hδ hval hder)
        x₀ xT J T z C b)
      (WithLp.toLp 2 (z, C, b)) :=
  theorem_4_of_contDiff hm A α (smoothProfile2 δ k e f)
    (contDiff_smoothProfile2 hδ hval hder) x₀ xT J T z C b hiso

/-- **Theorem 5** (First-order necessary minimum condition for $I(z, C, b)$):
if $(z^*, C^*, b^*)$ is a local minimizer of $I$ on `SmoothControlSpace n m T`, $0 < T$, and
$x^*(t) = \mathrm{trajectory}(x_0, z^*)(t)$ has isolated coordinate zeros on $[0, T]$, then
$\nabla I(z^*, C^*, b^*) = 0$ (both as a continuous linear functional and in each component
`smoothGradZ`, `smoothGradC`, `smoothGradB`, as well as pointwise on $[0, T]$). -/
theorem theorem_5_of_contDiff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) {T : ℝ} (hT : 0 < T)
    (zStar : PiecewiseContOn n T) (CStar : EuclideanSpace ℝ (Fin m × Fin n))
    (bStar : EuclideanSpace ℝ (Fin m)) (hiso : HasIsolatedZerosOn T (trajectory x₀ zStar))
    (hmin : IsLocalMin
      (fun p : SmoothControlSpace n m T ↦
        totalSmoothFunctional hm A α φ x₀ xT J T p.fst p.snd.1 p.snd.2)
      (WithLp.toLp 2 (zStar, CStar, bStar))) :
    smoothGradCLM hm A α φ hφ x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradZ hm A α φ hφ x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradC hm A α φ x₀ T zStar CStar bStar = 0 ∧
      smoothGradB hm A α φ x₀ T zStar CStar bStar = 0 ∧
      (∀ t ∈ Set.Icc 0 T, smoothGradZ hm A α φ hφ x₀ xT J T zStar CStar bStar t = 0) := by
  have hclm : smoothGradCLM hm A α φ hφ x₀ xT J T zStar CStar bStar = 0 :=
    hmin.hasGateauxDerivAt_eq_zero
      (theorem_4_of_contDiff hm A α φ hφ x₀ xT J T zStar CStar bStar hiso)
  obtain ⟨hz, hc, hb⟩ :=
    (smoothGradCLM_eq_zero_iff hm A α φ hφ x₀ xT J hT zStar CStar bStar).mp hclm
  exact ⟨hclm, hz, hc, hb, fun t _ ↦ by rw [hz, PiecewiseContOn.zero_apply]⟩

/-- **Theorem 5** for global minimizers of `totalSmoothFunctional`. -/
theorem theorem_5_of_contDiff_of_isGlobalMin {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) {T : ℝ} (hT : 0 < T)
    (zStar : PiecewiseContOn n T) (CStar : EuclideanSpace ℝ (Fin m × Fin n))
    (bStar : EuclideanSpace ℝ (Fin m)) (hiso : HasIsolatedZerosOn T (trajectory x₀ zStar))
    (hmin : ∀ z C b, totalSmoothFunctional hm A α φ x₀ xT J T zStar CStar bStar ≤
      totalSmoothFunctional hm A α φ x₀ xT J T z C b) :
    smoothGradCLM hm A α φ hφ x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradZ hm A α φ hφ x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradC hm A α φ x₀ T zStar CStar bStar = 0 ∧
      smoothGradB hm A α φ x₀ T zStar CStar bStar = 0 ∧
      (∀ t ∈ Set.Icc 0 T, smoothGradZ hm A α φ hφ x₀ xT J T zStar CStar bStar t = 0) :=
  theorem_5_of_contDiff hm A α φ hφ x₀ xT J hT zStar CStar bStar hiso
    (Eventually.of_forall fun p ↦ hmin p.fst p.snd.1 p.snd.2)

/-- **Theorem 5** (local minimum) for `totalSmoothFunctional1`. -/
theorem theorem_5_control1 {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    {T : ℝ} (hT : 0 < T) (zStar : PiecewiseContOn n T)
    (CStar : EuclideanSpace ℝ (Fin m × Fin n)) (bStar : EuclideanSpace ℝ (Fin m))
    (hiso : HasIsolatedZerosOn T (trajectory x₀ zStar))
    (hmin : IsLocalMin
      (fun p : SmoothControlSpace n m T ↦
        totalSmoothFunctional1 hm A α x₀ xT J T p.fst p.snd.1 p.snd.2)
      (WithLp.toLp 2 (zStar, CStar, bStar))) :
    smoothGradCLM hm A α smoothProfile1 contDiff_smoothProfile1 x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradZ hm A α smoothProfile1 contDiff_smoothProfile1 x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradC hm A α smoothProfile1 x₀ T zStar CStar bStar = 0 ∧
      smoothGradB hm A α smoothProfile1 x₀ T zStar CStar bStar = 0 ∧
      (∀ t ∈ Set.Icc 0 T,
        smoothGradZ hm A α smoothProfile1 contDiff_smoothProfile1
          x₀ xT J T zStar CStar bStar t = 0) :=
  theorem_5_of_contDiff hm A α smoothProfile1 contDiff_smoothProfile1
    x₀ xT J hT zStar CStar bStar hiso hmin

/-- **Theorem 5** (global minimum) for `totalSmoothFunctional1`. -/
theorem theorem_5_control1_of_isGlobalMin {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) {T : ℝ} (hT : 0 < T)
    (zStar : PiecewiseContOn n T) (CStar : EuclideanSpace ℝ (Fin m × Fin n))
    (bStar : EuclideanSpace ℝ (Fin m)) (hiso : HasIsolatedZerosOn T (trajectory x₀ zStar))
    (hmin : ∀ z C b, totalSmoothFunctional1 hm A α x₀ xT J T zStar CStar bStar ≤
      totalSmoothFunctional1 hm A α x₀ xT J T z C b) :
    smoothGradCLM hm A α smoothProfile1 contDiff_smoothProfile1 x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradZ hm A α smoothProfile1 contDiff_smoothProfile1 x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradC hm A α smoothProfile1 x₀ T zStar CStar bStar = 0 ∧
      smoothGradB hm A α smoothProfile1 x₀ T zStar CStar bStar = 0 ∧
      (∀ t ∈ Set.Icc 0 T,
        smoothGradZ hm A α smoothProfile1 contDiff_smoothProfile1
          x₀ xT J T zStar CStar bStar t = 0) :=
  theorem_5_of_contDiff_of_isGlobalMin hm A α smoothProfile1 contDiff_smoothProfile1
    x₀ xT J hT zStar CStar bStar hiso hmin

/-- **Theorem 5** (local minimum) for `totalSmoothFunctional2`. -/
theorem theorem_5_control2 {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) {δ k e f : ℝ} (hδ : 0 < δ)
    (hval : e * δ ^ 3 + f * δ = k * Real.sqrt δ)
    (hder : 3 * e * δ ^ 2 + f = k / (2 * Real.sqrt δ))
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) {T : ℝ} (hT : 0 < T)
    (zStar : PiecewiseContOn n T) (CStar : EuclideanSpace ℝ (Fin m × Fin n))
    (bStar : EuclideanSpace ℝ (Fin m)) (hiso : HasIsolatedZerosOn T (trajectory x₀ zStar))
    (hmin : IsLocalMin
      (fun p : SmoothControlSpace n m T ↦
        totalSmoothFunctional2 hm A α δ k e f x₀ xT J T p.fst p.snd.1 p.snd.2)
      (WithLp.toLp 2 (zStar, CStar, bStar))) :
    smoothGradCLM hm A α (smoothProfile2 δ k e f) (contDiff_smoothProfile2 hδ hval hder)
        x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradZ hm A α (smoothProfile2 δ k e f) (contDiff_smoothProfile2 hδ hval hder)
        x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradC hm A α (smoothProfile2 δ k e f) x₀ T zStar CStar bStar = 0 ∧
      smoothGradB hm A α (smoothProfile2 δ k e f) x₀ T zStar CStar bStar = 0 ∧
      (∀ t ∈ Set.Icc 0 T,
        smoothGradZ hm A α (smoothProfile2 δ k e f) (contDiff_smoothProfile2 hδ hval hder)
          x₀ xT J T zStar CStar bStar t = 0) :=
  theorem_5_of_contDiff hm A α (smoothProfile2 δ k e f)
    (contDiff_smoothProfile2 hδ hval hder) x₀ xT J hT zStar CStar bStar hiso hmin

/-- **Theorem 5** (global minimum) for `totalSmoothFunctional2`. -/
theorem theorem_5_control2_of_isGlobalMin {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) {δ k e f : ℝ} (hδ : 0 < δ)
    (hval : e * δ ^ 3 + f * δ = k * Real.sqrt δ)
    (hder : 3 * e * δ ^ 2 + f = k / (2 * Real.sqrt δ))
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) {T : ℝ} (hT : 0 < T)
    (zStar : PiecewiseContOn n T) (CStar : EuclideanSpace ℝ (Fin m × Fin n))
    (bStar : EuclideanSpace ℝ (Fin m)) (hiso : HasIsolatedZerosOn T (trajectory x₀ zStar))
    (hmin : ∀ z C b, totalSmoothFunctional2 hm A α δ k e f x₀ xT J T zStar CStar bStar ≤
      totalSmoothFunctional2 hm A α δ k e f x₀ xT J T z C b) :
    smoothGradCLM hm A α (smoothProfile2 δ k e f) (contDiff_smoothProfile2 hδ hval hder)
        x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradZ hm A α (smoothProfile2 δ k e f) (contDiff_smoothProfile2 hδ hval hder)
        x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradC hm A α (smoothProfile2 δ k e f) x₀ T zStar CStar bStar = 0 ∧
      smoothGradB hm A α (smoothProfile2 δ k e f) x₀ T zStar CStar bStar = 0 ∧
      (∀ t ∈ Set.Icc 0 T,
        smoothGradZ hm A α (smoothProfile2 δ k e f) (contDiff_smoothProfile2 hδ hval hder)
          x₀ xT J T zStar CStar bStar t = 0) :=
  theorem_5_of_contDiff_of_isGlobalMin hm A α (smoothProfile2 δ k e f)
    (contDiff_smoothProfile2 hδ hval hder) x₀ xT J hT zStar CStar bStar hiso hmin

/-- Global minimality from zero functional value ($0 \le T$). -/
theorem isGlobalMin_of_totalSmoothFunctional_eq_zero {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) (φ : ℝ → ℝ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) {T : ℝ} (hT : 0 ≤ T)
    (zStar : PiecewiseContOn n T) (CStar : EuclideanSpace ℝ (Fin m × Fin n))
    (bStar : EuclideanSpace ℝ (Fin m))
    (hzero : totalSmoothFunctional hm A α φ x₀ xT J T zStar CStar bStar = 0) :
    ∀ z C b, totalSmoothFunctional hm A α φ x₀ xT J T zStar CStar bStar ≤
      totalSmoothFunctional hm A α φ x₀ xT J T z C b := by
  intro z C b; rw [hzero]
  exact totalSmoothFunctional_nonneg hm A α φ x₀ xT J hT z C b

/-- Zero-functional stationarity remark: if $I(z^*, C^*, b^*) = 0$ and $0 < T$, then every
residual $h_i$ and boundary mismatch vanishes identically, so $\nabla I(z^*, C^*, b^*) = 0$
directly without requiring isolated zeros. -/
theorem smoothGrad_eq_zero_of_totalSmoothFunctional_eq_zero {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) {T : ℝ} (hT : 0 < T)
    (zStar : PiecewiseContOn n T) (CStar : EuclideanSpace ℝ (Fin m × Fin n))
    (bStar : EuclideanSpace ℝ (Fin m))
    (hzero : totalSmoothFunctional hm A α φ x₀ xT J T zStar CStar bStar = 0) :
    smoothGradCLM hm A α φ hφ x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradZ hm A α φ hφ x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradC hm A α φ x₀ T zStar CStar bStar = 0 ∧
      smoothGradB hm A α φ x₀ T zStar CStar bStar = 0 ∧
      (∀ t ∈ Set.Icc 0 T, smoothGradZ hm A α φ hφ x₀ xT J T zStar CStar bStar t = 0) := by
  obtain ⟨hphi, hchi⟩ :=
    (totalSmoothFunctional_eq_zero_iff hm A α φ x₀ xT J hT.le zStar CStar bStar).mp hzero
  obtain ⟨hsw, hun⟩ := (phiSmooth_eq_zero_iff hm A α hφ.continuous x₀ hT zStar CStar bStar).mp hphi
  have hJ := (chiFunctional_eq_zero_iff x₀ xT J T zStar).mp hchi
  have hhSw : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m,
      hSmoothCoord hm A α φ i (trajectory x₀ zStar t) (zStar t) CStar bStar = 0 := by
    intro t ht i; rw [hSmoothCoord_def, hsw t ht i]; ring
  have hhUn : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin n, m ≤ (i : ℕ) →
      hUnswitchedCoord A i (trajectory x₀ zStar t) (zStar t) = 0 := by
    intro t ht i hi; rw [hUnswitchedCoord_def, hun t ht i hi]; ring
  have hEnd : ∀ j ∈ J, x₀ j + (∫ τ in (0 : ℝ)..T, zStar τ j) - xT j = 0 := by
    intro j hj
    have hj' := hJ j hj
    rw [trajectory_apply_eq] at hj'
    exact sub_eq_zero.mpr hj'
  have hz : smoothGradZ hm A α φ hφ x₀ xT J T zStar CStar bStar = 0 := by
    ext1 t; rw [PiecewiseContOn.zero_apply]
    by_cases ht : t ∈ Set.Icc 0 T
    · rw [smoothGradZ_apply hm A α φ hφ x₀ xT J T zStar CStar bStar ht, smoothGradZRaw_def]
      dsimp only
      have hs1 : (∑ i : Fin m,
          hSmoothCoord hm A α φ i (trajectory x₀ zStar t) (zStar t) CStar bStar •
            EuclideanSpace.single (Fin.castLE hm i) (1 : ℝ)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hhSw t ht i, zero_smul]
      have hs2 : (∑ i : Fin m, ∫ τ in t..T,
          hSmoothCoord hm A α φ i (trajectory x₀ zStar τ) (zStar τ) CStar bStar •
            (rowVec A (Fin.castLE hm i) +
              controlDerivX α φ (trajectory x₀ zStar τ) CStar bStar i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [← intervalIntegral.integral_zero (a := t) (b := T)]
        refine intervalIntegral.integral_congr_ae ?_
        rw [Set.uIoc_of_le ht.2]
        exact Eventually.of_forall fun τ hτ ↦ by
          rw [hhSw τ ⟨ht.1.trans hτ.1.le, hτ.2⟩ i, zero_smul]
      have hs3 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)),
          hUnswitchedCoord A i (trajectory x₀ zStar t) (zStar t) •
            EuclideanSpace.single i (1 : ℝ)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hhUn t ht i (Finset.mem_filter.mp hi).2, zero_smul]
      have hs4 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)), ∫ τ in t..T,
          hUnswitchedCoord A i (trajectory x₀ zStar τ) (zStar τ) • rowVec A i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [← intervalIntegral.integral_zero (a := t) (b := T)]
        refine intervalIntegral.integral_congr_ae ?_
        rw [Set.uIoc_of_le ht.2]
        exact Eventually.of_forall fun τ hτ ↦ by
          rw [hhUn τ ⟨ht.1.trans hτ.1.le, hτ.2⟩ i (Finset.mem_filter.mp hi).2, zero_smul]
      have hs5 : (∑ j ∈ J, (x₀ j + (∫ τ in (0 : ℝ)..T, zStar τ j) - xT j) •
          EuclideanSpace.single j (1 : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hEnd j hj, zero_smul]
      rw [hs1, hs2, hs3, hs4, hs5]; simp
    · exact (smoothGradZ hm A α φ hφ x₀ xT J T zStar CStar bStar).eq_zero_of_notMem t ht
  have hc : smoothGradC hm A α φ x₀ T zStar CStar bStar = 0 := by
    rw [smoothGradC_def, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← intervalIntegral.integral_zero (a := 0) (b := T)
      (E := EuclideanSpace ℝ (Fin m × Fin n))]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hT.le]
    exact Eventually.of_forall fun t ht ↦ by rw [hhSw t (Set.Ioc_subset_Icc_self ht) i, zero_smul]
  have hb : smoothGradB hm A α φ x₀ T zStar CStar bStar = 0 := by
    rw [smoothGradB_def, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← intervalIntegral.integral_zero (a := 0) (b := T) (E := EuclideanSpace ℝ (Fin m))]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hT.le]
    exact Eventually.of_forall fun t ht ↦ by rw [hhSw t (Set.Ioc_subset_Icc_self ht) i, zero_smul]
  exact ⟨(smoothGradCLM_eq_zero_iff hm A α φ hφ x₀ xT J hT zStar CStar bStar).mpr ⟨hz, hc, hb⟩,
    hz, hc, hb, fun t _ ↦ by rw [hz, PiecewiseContOn.zero_apply]⟩

/-- Zero-functional stationarity remark for `totalSmoothFunctional1`. -/
theorem smoothGrad1_eq_zero_of_totalSmoothFunctional1_eq_zero {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) {T : ℝ} (hT : 0 < T)
    (zStar : PiecewiseContOn n T) (CStar : EuclideanSpace ℝ (Fin m × Fin n))
    (bStar : EuclideanSpace ℝ (Fin m))
    (hzero : totalSmoothFunctional1 hm A α x₀ xT J T zStar CStar bStar = 0) :
    smoothGradCLM hm A α smoothProfile1 contDiff_smoothProfile1 x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradZ hm A α smoothProfile1 contDiff_smoothProfile1 x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradC hm A α smoothProfile1 x₀ T zStar CStar bStar = 0 ∧
      smoothGradB hm A α smoothProfile1 x₀ T zStar CStar bStar = 0 ∧
      (∀ t ∈ Set.Icc 0 T,
        smoothGradZ hm A α smoothProfile1 contDiff_smoothProfile1
          x₀ xT J T zStar CStar bStar t = 0) :=
  smoothGrad_eq_zero_of_totalSmoothFunctional_eq_zero hm A α smoothProfile1
    contDiff_smoothProfile1 x₀ xT J hT zStar CStar bStar hzero

/-- Zero-functional stationarity remark for `totalSmoothFunctional2`. -/
theorem smoothGrad2_eq_zero_of_totalSmoothFunctional2_eq_zero {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) {δ k e f : ℝ} (hδ : 0 < δ)
    (hval : e * δ ^ 3 + f * δ = k * Real.sqrt δ)
    (hder : 3 * e * δ ^ 2 + f = k / (2 * Real.sqrt δ))
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) {T : ℝ} (hT : 0 < T)
    (zStar : PiecewiseContOn n T) (CStar : EuclideanSpace ℝ (Fin m × Fin n))
    (bStar : EuclideanSpace ℝ (Fin m))
    (hzero : totalSmoothFunctional2 hm A α δ k e f x₀ xT J T zStar CStar bStar = 0) :
    smoothGradCLM hm A α (smoothProfile2 δ k e f) (contDiff_smoothProfile2 hδ hval hder)
        x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradZ hm A α (smoothProfile2 δ k e f) (contDiff_smoothProfile2 hδ hval hder)
        x₀ xT J T zStar CStar bStar = 0 ∧
      smoothGradC hm A α (smoothProfile2 δ k e f) x₀ T zStar CStar bStar = 0 ∧
      smoothGradB hm A α (smoothProfile2 δ k e f) x₀ T zStar CStar bStar = 0 ∧
      (∀ t ∈ Set.Icc 0 T,
        smoothGradZ hm A α (smoothProfile2 δ k e f) (contDiff_smoothProfile2 hδ hval hder)
          x₀ xT J T zStar CStar bStar t = 0) :=
  smoothGrad_eq_zero_of_totalSmoothFunctional_eq_zero hm A α (smoothProfile2 δ k e f)
    (contDiff_smoothProfile2 hδ hval hder) x₀ xT J hT zStar CStar bStar hzero

end Theorems4And5

/-! ### 4. Example 2 and Non-Vacuity Sliding-Mode Witnesses -/

section Example2AndWitnesses

private lemma inner_cRow_eq_sum {m n : ℕ} (C : EuclideanSpace ℝ (Fin m × Fin n))
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (cRow C i) x = ∑ j : Fin n, C (i, j) * x j := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cRow_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- System matrix $A$ for Example 2. -/
def example2A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, -3, 1], ![5, 1, -1], ![5, -1, 1]]

/-- Control gains $\alpha_1 = \alpha_2 = 50$ for Example 2. -/
def example2Alpha : Fin 2 → ℝ := fun _ ↦ 50

/-- Initial state $x_0 = (2, -2, 2)'$ for Example 2. -/
noncomputable def example2X0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, -2, 2]

/-- Target terminal state $x_T = (11/20, 5/2, 59/20)'$ for Example 2. -/
noncomputable def example2XT : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![11 / 20, 5 / 2, 59 / 20]

/-- Terminal index set $J = \{0, 1, 2\}$ for Example 2. -/
def example2J : Finset (Fin 3) := Finset.univ

/-- Initial derivative iterate $z_{(0)} \equiv 0 \in P_3[0, 1/5]$ for Example 2. -/
noncomputable def example2Z0 : PiecewiseContOn 3 (1 / 5) := 0

/-- Initial hyperplane matrix $C_{(0)} = \begin{pmatrix} 9/50 & 0 & 0 \\ 0 & 1/5 & 0 \end{pmatrix}$
for Example 2. -/
noncomputable def example2C0 : EuclideanSpace ℝ (Fin 2 × Fin 3) :=
  ofMatrix (Matrix.of ![![9 / 50, 0, 0], ![0, 1 / 5, 0]])

/-- Initial threshold vector $b_{(0)} = (3/25, 51/100)'$ for Example 2. -/
noncomputable def example2B0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 / 25, 51 / 100]

/-- Exact closed-form evaluation of $I^{[1]}(z_{(0)}, C_{(0)}, b_{(0)})$ at the initial point of
Example 2 ($T = 1/5$). -/
theorem example2_initial_value :
    totalSmoothFunctional1 (by decide : 2 ≤ 3) example2A example2Alpha example2X0 example2XT
        example2J (1 / 5) example2Z0 example2C0 example2B0 =
      1 / 10 * ((72 * Real.exp (-6 / 25) - 10) ^ 2 +
        (6 + 273 * Real.exp (-91 / 100)) ^ 2 + 196) + 4651 / 400 := by
  have htraj : ∀ t : ℝ, trajectory example2X0 example2Z0 t = example2X0 := fun t ↦ by
    rw [trajectory_def]; ext i; simp [example2Z0]
  have hl1 : l1Norm example2X0 = 6 := by
    rw [l1Norm_def, Fin.sum_univ_three]
    simp [example2X0]; norm_num
  have hs0 : hyperplaneSurface example2C0 example2B0 example2X0 0 = 6 / 25 := by
    rw [hyperplaneSurface_apply, inner_cRow_eq_sum, Fin.sum_univ_three]
    simp [example2C0, example2B0, example2X0]; norm_num
  have hs1 : hyperplaneSurface example2C0 example2B0 example2X0 1 = -91 / 100 := by
    rw [hyperplaneSurface_apply, inner_cRow_eq_sum, Fin.sum_univ_three]
    simp [example2C0, example2B0, example2X0]; norm_num
  have hc0 : control1 example2Alpha example2X0 example2C0 example2B0 0 =
      -72 * Real.exp (-6 / 25) := by
    rw [control1_def, controlOfProfile_def, smoothProfile1_def, hl1, hs0]
    simp only [example2Alpha, abs_of_pos (by norm_num : (0 : ℝ) < 6 / 25)]
    have hnum : (-50 : ℝ) * 6 * (6 / 25) = -72 := by norm_num
    calc (-50 : ℝ) * 6 * (6 / 25 * Real.exp (-(6 / 25)))
        = (-50 * 6 * (6 / 25)) * Real.exp (-6 / 25) := by rw [neg_div]; ring
      _ = -72 * Real.exp (-6 / 25) := by rw [hnum]
  have hc1 : control1 example2Alpha example2X0 example2C0 example2B0 1 =
      273 * Real.exp (-91 / 100) := by
    rw [control1_def, controlOfProfile_def, smoothProfile1_def, hl1, hs1]
    simp only [example2Alpha, abs_of_neg (by norm_num : (-91 / 100 : ℝ) < 0)]
    have hexp : -(-(-91 / 100 : ℝ)) = -91 / 100 := by norm_num
    rw [hexp]; ring
  have hA0 : inner ℝ (rowVec example2A 0) example2X0 = 10 := by
    rw [inner_rowVec_eq_sum, Fin.sum_univ_three]; simp [example2A, example2X0]; norm_num
  have hA1 : inner ℝ (rowVec example2A 1) example2X0 = 6 := by
    rw [inner_rowVec_eq_sum, Fin.sum_univ_three]; simp [example2A, example2X0]; norm_num
  have hA2 : inner ℝ (rowVec example2A 2) example2X0 = 14 := by
    rw [inner_rowVec_eq_sum, Fin.sum_univ_three]; simp [example2A, example2X0]; norm_num
  have hfilt : (Finset.univ.filter (fun i : Fin 3 ↦ 2 ≤ (i : ℕ))) = {2} := by decide
  rw [totalSmoothFunctional1_def, totalSmoothFunctional_def, phiSmooth_def, chiFunctional_def]
  simp_rw [htraj]
  rw [Fin.sum_univ_two, hfilt, Finset.sum_singleton]
  simp only [example2J, Fin.sum_univ_three, hSmoothCoord_def, hUnswitchedCoord_def,
    ← control1_def, example2Z0, PiecewiseContOn.zero_apply, PiLp.zero_apply,
    intervalIntegral.integral_zero, add_zero]
  change (1 / 2 : ℝ) *
      ((∫ _ in (0 : ℝ)..1 / 5, (0 - inner ℝ (rowVec example2A 0) example2X0 -
          control1 example2Alpha example2X0 example2C0 example2B0 0) ^ 2) +
        (∫ _ in (0 : ℝ)..1 / 5, (0 - inner ℝ (rowVec example2A 1) example2X0 -
          control1 example2Alpha example2X0 example2C0 example2B0 1) ^ 2)) +
      (1 / 2 : ℝ) * (∫ _ in (0 : ℝ)..1 / 5, (0 - inner ℝ (rowVec example2A 2) example2X0) ^ 2) +
      (1 / 2 : ℝ) * ((example2X0 0 - example2XT 0) ^ 2 + (example2X0 1 - example2XT 1) ^ 2 +
        (example2X0 2 - example2XT 2) ^ 2) = _
  rw [hA0, hA1, hA2, hc0, hc1, intervalIntegral.integral_const, intervalIntegral.integral_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hx0 : example2X0 0 = 2 := rfl
  have hx1 : example2X0 1 = -2 := rfl
  have hx2 : example2X0 2 = 2 := rfl
  have hxt0 : example2XT 0 = 11 / 20 := rfl
  have hxt1 : example2XT 1 = 5 / 2 := rfl
  have hxt2 : example2XT 2 = 59 / 20 := rfl
  rw [hx0, hx1, hx2, hxt0, hxt1, hxt2]
  ring

/-- Rigorous numerical enclosure $1591.7 < I^{[1]}(z_{(0)}, C_{(0)}, b_{(0)}) < 1591.8$ for
Example 2. -/
theorem example2_initial_bounds :
    (15917 : ℝ) / 10 <
      totalSmoothFunctional1 (by decide : 2 ≤ 3) example2A example2Alpha example2X0 example2XT
        example2J (1 / 5) example2Z0 example2C0 example2B0 ∧
    totalSmoothFunctional1 (by decide : 2 ≤ 3) example2A example2Alpha example2X0 example2XT
        example2J (1 / 5) example2Z0 example2C0 example2B0 <
      (15918 : ℝ) / 10 := by
  rw [example2_initial_value]
  have hb1 := Real.exp_bound (x := -6 / 25) (n := 10) (by norm_num) (by decide)
  have hb2 := Real.exp_bound (x := -91 / 100) (n := 10) (by norm_num) (by decide)
  rw [abs_sub_le_iff] at hb1 hb2
  have hsum1_lo : (786627 / 1000000 : ℝ) <
      ∑ m ∈ Finset.range 10, (-6 / 25 : ℝ) ^ m / ↑(Nat.factorial m) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsum1_hi : (∑ m ∈ Finset.range 10, (-6 / 25 : ℝ) ^ m / ↑(Nat.factorial m)) <
      786629 / 1000000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsum2_lo : (402523 / 1000000 : ℝ) <
      ∑ m ∈ Finset.range 10, (-91 / 100 : ℝ) ^ m / ↑(Nat.factorial m) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsum2_hi : (∑ m ∈ Finset.range 10, (-91 / 100 : ℝ) ^ m / ↑(Nat.factorial m)) <
      402526 / 1000000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have herr1 : |(-6 / 25 : ℝ)| ^ 10 * ((10 + 1 : ℕ) / ((Nat.factorial 10 : ℝ) * 10)) <
      1 / 1000000 := by norm_num [Nat.factorial]
  have herr2 :
      |(-91 / 100 : ℝ)| ^ 10 * ((10 + 1 : ℕ) / ((Nat.factorial 10 : ℝ) * 10)) < 1 / 1000000 := by
    norm_num [Nat.factorial]
  have he1_lo : (786626 / 1000000 : ℝ) < Real.exp (-6 / 25) := by linarith [hb1.2, hsum1_lo, herr1]
  have he1_hi : Real.exp (-6 / 25) < 786630 / 1000000 := by linarith [hb1.1, hsum1_hi, herr1]
  have he2_lo : (402522 / 1000000 : ℝ) < Real.exp (-91 / 100) := by
    linarith [hb2.2, hsum2_lo, herr2]
  have he2_hi : Real.exp (-91 / 100) < 402527 / 1000000 := by linarith [hb2.1, hsum2_hi, herr2]
  have ha_lo : (46637 : ℝ) / 1000 < 72 * Real.exp (-6 / 25) - 10 := by linarith
  have ha_hi : 72 * Real.exp (-6 / 25) - 10 < (46638 : ℝ) / 1000 := by linarith
  have hb_lo : (115888 : ℝ) / 1000 < 6 + 273 * Real.exp (-91 / 100) := by linarith
  have hb_hi : 6 + 273 * Real.exp (-91 / 100) < (115890 : ℝ) / 1000 := by linarith
  have ha_sq_lo : ((46637 : ℝ) / 1000) ^ 2 < (72 * Real.exp (-6 / 25) - 10) ^ 2 :=
    sq_lt_sq' (by linarith) ha_lo
  have ha_sq_hi : (72 * Real.exp (-6 / 25) - 10) ^ 2 < ((46638 : ℝ) / 1000) ^ 2 :=
    sq_lt_sq' (by linarith) ha_hi
  have hb_sq_lo : ((115888 : ℝ) / 1000) ^ 2 < (6 + 273 * Real.exp (-91 / 100)) ^ 2 :=
    sq_lt_sq' (by linarith) hb_lo
  have hb_sq_hi : (6 + 273 * Real.exp (-91 / 100)) ^ 2 < ((115890 : ℝ) / 1000) ^ 2 :=
    sq_lt_sq' (by linarith) hb_hi
  constructor <;> linarith

/-- Non-vacuity witness for `IsProblem2Sol1`, zero functional cost, isolated zeros, and
vanishing Gâteaux gradient on a genuine 2D sliding-mode manifold $x_2 - 1 = 0$. -/
theorem exists_isProblem2Sol1_and_totalSmoothFunctional1_eq_zero :
    ∃ (hm : 1 ≤ 2) (A : Matrix (Fin 2) (Fin 2) ℝ) (α : Fin 1 → ℝ)
      (x₀ xT : EuclideanSpace ℝ (Fin 2)) (J : Finset (Fin 2))
      (z : PiecewiseContOn 2 1) (C : EuclideanSpace ℝ (Fin 1 × Fin 2))
      (b : EuclideanSpace ℝ (Fin 1)),
      IsProblem2Sol1 hm A α x₀ xT J 1 (trajectory x₀ z) C b ∧
      totalSmoothFunctional1 hm A α x₀ xT J 1 z C b = 0 ∧
      HasIsolatedZerosOn 1 (trajectory x₀ z) ∧
      smoothGradCLM hm A α smoothProfile1 contDiff_smoothProfile1 x₀ xT J 1 z C b = 0 := by
  let hm : 1 ≤ 2 := by decide
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let α : Fin 1 → ℝ := fun _ ↦ 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let xT : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let J : Finset (Fin 2) := Finset.univ
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let z : PiecewiseContOn 2 1 := PiecewiseContOn.ofContinuousOn (fun _ ↦ v) continuousOn_const
  let C : EuclideanSpace ℝ (Fin 1 × Fin 2) := ofMatrix (Matrix.of ![![0, 1]])
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have htraj : ∀ t ∈ Set.Icc (0 : ℝ) 1, trajectory x₀ z t = WithLp.toLp 2 ![1 + t, 1] := by
    intro t ht
    rw [trajectory_def]
    have hint : ∫ τ in (0 : ℝ)..t, z τ = t • v := by
      rw [← sub_zero t, ← intervalIntegral.integral_const v, sub_zero]
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le ht.1]
      exact Eventually.of_forall fun τ hτ ↦
        PiecewiseContOn.ofContinuousOn_apply (fun _ : ℝ ↦ v) continuousOn_const
          ⟨hτ.1.le, hτ.2.trans ht.2⟩
    rw [hint]
    ext i; fin_cases i <;> simp [x₀, v]
  have hs0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      hyperplaneSurface C b (trajectory x₀ z t) (0 : Fin 1) = 0 := by
    intro t ht
    rw [hyperplaneSurface_apply, htraj t ht, inner_cRow_eq_sum, Fin.sum_univ_two]
    simp [C, b]
  have hzero : totalSmoothFunctional1 hm A α x₀ xT J 1 z C b = 0 := by
    rw [totalSmoothFunctional1_def, totalSmoothFunctional_eq_zero_iff hm A α smoothProfile1
      x₀ xT J zero_le_one z C b]
    refine ⟨(phiSmooth_eq_zero_iff hm A α continuous_smoothProfile1 x₀ zero_lt_one z C b).mpr
        ⟨fun t ht i ↦ ?_, fun t ht i hi ↦ ?_⟩,
      (chiFunctional_eq_zero_iff x₀ xT J 1 z).mpr fun j _ ↦ ?_⟩
    · fin_cases i; dsimp only
      rw [PiecewiseContOn.ofContinuousOn_apply (fun _ : ℝ ↦ v) continuousOn_const ht,
        controlOfProfile_def]
      erw [hs0 t ht]
      rw [smoothProfile1_zero, mul_zero, add_zero, htraj t ht, inner_rowVec_eq_sum,
        Fin.sum_univ_two]
      simp [A, v]
    · have hi1 : i = 1 := by omega
      subst hi1
      rw [PiecewiseContOn.ofContinuousOn_apply (fun _ : ℝ ↦ v) continuousOn_const ht,
        htraj t ht, inner_rowVec_eq_sum, Fin.sum_univ_two]
      simp [A, v]
    · rw [htraj 1 ⟨zero_le_one, le_rfl⟩]
      fin_cases j <;> simp [xT]; norm_num
  have hsol : IsProblem2Sol1 hm A α x₀ xT J 1 (trajectory x₀ z) C b :=
    (totalSmoothFunctional1_eq_zero_iff_isProblem2Sol1 hm A α x₀ xT J zero_lt_one z C b).mp hzero
  have hiso : HasIsolatedZerosOn 1 (trajectory x₀ z) := by
    intro i t ht hzero_i
    rw [htraj t ht] at hzero_i
    fin_cases i
    · simp at hzero_i; linarith [ht.1]
    · simp at hzero_i
  exact ⟨hm, A, α, x₀, xT, J, z, C, b, hsol, hzero, hiso,
    (smoothGrad1_eq_zero_of_totalSmoothFunctional1_eq_zero hm A α x₀ xT J zero_lt_one z C b
      hzero).1⟩

/-- Non-vacuity witness for `IsProblem2Sol2` and zero functional cost on the same sliding-mode
manifold for any positive boundary-layer thickness $\delta > 0$ and gain $k \in \mathbb{R}$. -/
theorem exists_isProblem2Sol2_and_totalSmoothFunctional2_eq_zero {δ : ℝ} (hδ : 0 < δ) (k : ℝ) :
    ∃ (hm : 1 ≤ 2) (A : Matrix (Fin 2) (Fin 2) ℝ) (α : Fin 1 → ℝ)
      (e f : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin 2)) (J : Finset (Fin 2))
      (z : PiecewiseContOn 2 1) (C : EuclideanSpace ℝ (Fin 1 × Fin 2))
      (b : EuclideanSpace ℝ (Fin 1)),
      e * δ ^ 3 + f * δ = k * Real.sqrt δ ∧
      3 * e * δ ^ 2 + f = k / (2 * Real.sqrt δ) ∧
      IsProblem2Sol2 hm A α δ k e f x₀ xT J 1 (trajectory x₀ z) C b ∧
      totalSmoothFunctional2 hm A α δ k e f x₀ xT J 1 z C b = 0 := by
  let e : ℝ := -k / (4 * δ ^ 2 * Real.sqrt δ)
  let f : ℝ := 5 * k / (4 * Real.sqrt δ)
  have hparams := exists_smoothProfile2_c1_params hδ k
  let hm : 1 ≤ 2 := by decide
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let α : Fin 1 → ℝ := fun _ ↦ 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let xT : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let J : Finset (Fin 2) := Finset.univ
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let z : PiecewiseContOn 2 1 := PiecewiseContOn.ofContinuousOn (fun _ ↦ v) continuousOn_const
  let C : EuclideanSpace ℝ (Fin 1 × Fin 2) := ofMatrix (Matrix.of ![![0, 1]])
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have htraj : ∀ t ∈ Set.Icc (0 : ℝ) 1, trajectory x₀ z t = WithLp.toLp 2 ![1 + t, 1] := by
    intro t ht; rw [trajectory_def]
    have hint : ∫ τ in (0 : ℝ)..t, z τ = t • v := by
      rw [← sub_zero t, ← intervalIntegral.integral_const v, sub_zero]
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le ht.1]
      exact Eventually.of_forall fun τ hτ ↦
        PiecewiseContOn.ofContinuousOn_apply (fun _ : ℝ ↦ v) continuousOn_const
          ⟨hτ.1.le, hτ.2.trans ht.2⟩
    rw [hint]; ext i; fin_cases i <;> simp [x₀, v]
  have hs0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      hyperplaneSurface C b (trajectory x₀ z t) (0 : Fin 1) = 0 := by
    intro t ht; rw [hyperplaneSurface_apply, htraj t ht, inner_cRow_eq_sum, Fin.sum_univ_two]
    simp [C, b]
  have hzero : totalSmoothFunctional2 hm A α δ k e f x₀ xT J 1 z C b = 0 := by
    rw [totalSmoothFunctional2_def, totalSmoothFunctional_eq_zero_iff hm A α
      (smoothProfile2 δ k e f) x₀ xT J zero_le_one z C b]
    refine ⟨(phiSmooth_eq_zero_iff hm A α
        (contDiff_smoothProfile2 hδ hparams.1 hparams.2).continuous x₀ zero_lt_one z C b).mpr
        ⟨fun t ht i ↦ ?_, fun t ht i hi ↦ ?_⟩,
      (chiFunctional_eq_zero_iff x₀ xT J 1 z).mpr fun j _ ↦ ?_⟩
    · fin_cases i; dsimp only
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨neg_nonpos.mpr hδ.le, hδ.le⟩
      have hprof0 : smoothProfile2 δ k e f 0 = 0 := by
        rw [smoothProfile2_of_Icc hparams.1 h0_mem]; ring
      rw [PiecewiseContOn.ofContinuousOn_apply (fun _ : ℝ ↦ v) continuousOn_const ht,
        controlOfProfile_def]
      erw [hs0 t ht]
      rw [hprof0, mul_zero, add_zero, htraj t ht, inner_rowVec_eq_sum, Fin.sum_univ_two]
      simp [A, v]
    · have hi1 : i = 1 := by omega
      subst hi1
      rw [PiecewiseContOn.ofContinuousOn_apply (fun _ : ℝ ↦ v) continuousOn_const ht,
        htraj t ht, inner_rowVec_eq_sum, Fin.sum_univ_two]
      simp [A, v]
    · rw [htraj 1 ⟨zero_le_one, le_rfl⟩]
      fin_cases j <;> simp [xT]; norm_num
  exact ⟨hm, A, α, e, f, x₀, xT, J, z, C, b, hparams.1, hparams.2,
    (totalSmoothFunctional2_eq_zero_iff_isProblem2Sol2 hm A α hδ hparams.1 hparams.2
      x₀ xT J zero_lt_one z C b).mp hzero, hzero⟩

end Example2AndWitnesses

end Papers.arxiv_2204_11266
