module

public import Papers.arxiv_2206_08314.HighOrderDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Higher-Order Cauchy Operators: Hölder Regularity and Iterated Bounds

This module completes Section 3 of Yifei Pan's paper *On local existence of solutions for
nonlinear systems of Cauchy-Riemann operator of any order in the plane* (`arXiv:2206.08314v1`),
under standard Lean axioms:

- **Conjugation symmetries**: `wirtingerIter_conj`, `isDiskCkAlpha_conj`, `diskCkNorm_conj`.
- **Lemma 3.12**: `R`-independent `α`-Hölder estimate for `∂^k S_b f` on `ball 0 R`
  (`exists_const_holderOnWith_iteratedDeriv_conjCauchyBoundaryOp_ball`).
- **Theorem 3.13**: `R`-independent `α`-Hölder estimates for `^{k+2} T f` and `^{k+2} T̄ f` on
  `closedBall 0 R` (`exists_const_holderSeminorm_highOrderCauchyOp_le`,
  `exists_const_holderSeminorm_conjHighOrderCauchyOp_le`).
- **Theorem 3.4**: full `C^{k+1+α}(D_R)` regularity and derivative identifications for `T f` and
  `T̄ f` (`cauchyGreenOp_isDiskCkAlpha`, `conjCauchyGreenOp_isDiskCkAlpha`).
- **Lemma 3.14**: `R`-independent `C^{k+1+α}` norm bounds for `T` and `T̄`
  (`exists_const_diskCkNorm_cauchyGreenOp_le`, `exists_const_diskCkNorm_conjCauchyGreenOp_le`).
- **Theorem 3.15**: `C^{m+α}(D_R)` regularity, inversion identity `∂^μ ∂̄^ν (T^ν T̄^μ h) = h`, and
  `R`-independent norm bound for `T^ν T̄^μ h` (`iteratedCauchyOp_isDiskCkAlpha`,
  `exists_const_diskCkNorm_iteratedCauchyOp_le`).

## Source correspondence

- `main.tex` (`arXiv:2206.08314v1`), Section 3:
  Theorem 3.4 (lines 285, 289–296), Lemma 3.12 (lines 465–510), Theorem 3.13 (lines 512–525),
  Lemma 3.14 (lines 527–543), and Theorem 3.15 (lines 545–558).
-/

public section

namespace Papers.arxiv_2206_08314

open MeasureTheory Complex Set Metric Filter
open scoped NNReal Real Topology ComplexConjugate

/-! ### 1. Conjugation Symmetries on `wirtingerIter`, `IsDiskCkAlpha`, and `diskCkNorm` -/

section Conjugation

private theorem holderSeminorm_conj (α : ℝ≥0) (R : ℝ) (f : ℂ → ℂ) :
    holderSeminorm α R (fun z ↦ conj (f z)) = holderSeminorm α R f := by
  have hed : ∀ u v : ℂ, edist (conj u) (conj v) = edist u v := fun u v ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub, Complex.norm_conj]
  have hiff : ∀ C : ℝ≥0,
      HolderWith C α ((closedBall (0 : ℂ) R).domRestrict (fun z ↦ conj (f z))) ↔
        HolderWith C α ((closedBall (0 : ℂ) R).domRestrict f) := fun C ↦
    ⟨fun h x y ↦ by simpa only [domRestrict_apply, hed] using h x y,
     fun h x y ↦ by simpa only [domRestrict_apply, hed] using h x y⟩
  have he : eHolderNorm α ((closedBall (0 : ℂ) R).domRestrict (fun z ↦ conj (f z))) =
      eHolderNorm α ((closedBall (0 : ℂ) R).domRestrict f) := by simp only [eHolderNorm, hiff]
  rw [holderSeminorm_def, holderSeminorm_def]; simp only [nnHolderNorm, he]

/-- Complex conjugation swaps holomorphic and anti-holomorphic Wirtinger differentiation orders on
`closedBall 0 R`: `∂^i ∂̄^j (conj ∘ f) = conj ∘ (∂^j ∂̄^i f)`. -/
theorem wirtingerIter_conj {R : ℝ} (hR : 0 < R) (i j : ℕ) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ (i + j : ℕ) f (closedBall (0 : ℂ) R)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) R) :
    wirtingerIter (closedBall (0 : ℂ) R) i j (fun w ↦ conj (f w)) z =
      conj (wirtingerIter (closedBall (0 : ℂ) R) j i f z) := by
  set D := closedBall (0 : ℂ) R
  have hu := uniqueDiffOn_closedBall_zero hR
  induction i generalizing j z with
  | zero =>
    induction j generalizing z with
    | zero => simp [wirtingerIter_zero_zero]
    | succ j ih =>
      have hEq : EqOn (wirtingerIter D 0 j (fun w ↦ conj (f w)))
          (fun w ↦ conj (wirtingerIter D j 0 f w)) D :=
        fun w hw ↦ ih (hf.of_le (by norm_cast; omega)) hw
      rw [wirtingerIter_zero_succ, wirtingerIter_succ_left, conjWirtingerDerivOn_congr hEq hz]
      have hdiff : DifferentiableWithinAt ℝ (wirtingerIter D j 0 f) D z :=
        differentiableOn_wirtingerIter_of_succ hu (m := 0 + (j + 1)) (i := j) (j := 0) hf
          (by omega) z hz
      exact (conj_wirtingerDerivOn hdiff (hu z hz)).symm
  | succ i ih =>
    have hEq : EqOn (wirtingerIter D i j (fun w ↦ conj (f w)))
        (fun w ↦ conj (wirtingerIter D j i f w)) D :=
      fun w hw ↦ ih j (hf.of_le (by norm_cast; omega)) hw
    rw [wirtingerIter_succ_left, wirtingerDerivOn_congr hEq hz]
    have hdiff : DifferentiableWithinAt ℝ (wirtingerIter D j i f) D z :=
      differentiableOn_wirtingerIter_of_succ hu (m := i + 1 + j) (i := j) (j := i) hf
        (by omega) z hz
    rw [← conj_conjWirtingerDerivOn hdiff (hu z hz)]
    have hcomm := conjWirtingerDerivOn_wirtingerIter_eq hR (i := j) (j := i)
      (by rwa [show j + i + 1 = i + 1 + j by omega]) hz
    rw [hcomm]

/-- Complex conjugation preserves `IsDiskCkAlpha k α R` for `0 < R`. -/
theorem isDiskCkAlpha_conj {k : ℕ} {α : ℝ≥0} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha k α R f) :
    IsDiskCkAlpha k α R (fun z ↦ conj (f z)) := by
  set D := closedBall (0 : ℂ) R
  rcases isDiskCkAlpha_iff.mp hf with ⟨hcd, hhol⟩
  refine isDiskCkAlpha_iff.mpr ⟨Complex.conjCLE.contDiff.comp_contDiffOn hcd, fun i j hij ↦ ?_⟩
  have hEq : EqOn (wirtingerIter D i j (fun w ↦ conj (f w)))
      (fun w ↦ conj (wirtingerIter D j i f w)) D := fun w hw ↦
    wirtingerIter_conj hR i j (by rwa [hij]) hw
  exact (memHolder_domRestrict_congr hEq).mpr (memHolder_conj_closedBall (hhol j i (by omega)))

private theorem diskCkNorm_conj_le {k : ℕ} {α : ℝ≥0} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ k f (closedBall (0 : ℂ) R)) :
    diskCkNorm k α R (fun z ↦ conj (f z)) ≤ diskCkNorm k α R f := by
  set D := closedBall (0 : ℂ) R
  rw [diskCkNorm_def, diskCkNorm_def]
  refine Finset.sup'_le _ _ fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hEq : EqOn (wirtingerIter D i (k - i) (fun w ↦ conj (f w)))
      (fun w ↦ conj (wirtingerIter D (k - i) i f w)) D := fun w hw ↦
    wirtingerIter_conj hR i (k - i) (by rwa [show i + (k - i) = k by omega]) hw
  rw [diskHolderNorm_congr hEq, diskHolderNorm_conj]
  have hle := Finset.le_sup' (f := fun j ↦ diskHolderNorm α R (wirtingerIter D j (k - j) f))
    (Finset.mem_range.mpr (by omega : k - i < k + 1))
  rwa [show k - (k - i) = i by omega] at hle

/-- Complex conjugation preserves `diskCkNorm k α R` for `0 < R` and `C^k` functions on `D_R`. -/
theorem diskCkNorm_conj {k : ℕ} {α : ℝ≥0} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ k f (closedBall (0 : ℂ) R)) :
    diskCkNorm k α R (fun z ↦ conj (f z)) = diskCkNorm k α R f := by
  refine le_antisymm (diskCkNorm_conj_le hR hf) ?_
  have hfc : ContDiffOn ℝ k (fun z ↦ conj (f z)) (closedBall (0 : ℂ) R) :=
    Complex.conjCLE.contDiff.comp_contDiffOn hf
  have hle := diskCkNorm_conj_le (α := α) hR hfc
  simpa only [Complex.conj_conj] using hle

private theorem sum_holderSeminorm_wirtingerIter_conj {k : ℕ} {α : ℝ≥0} {R : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ k f (closedBall (0 : ℂ) R)) :
    ∑ i ∈ Finset.range (k + 1),
        holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) (fun z ↦ conj (f z))) =
      ∑ i ∈ Finset.range (k + 1),
        holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f) := by
  set D := closedBall (0 : ℂ) R
  refine Finset.sum_bij (fun i _ ↦ k - i) ?_ ?_ ?_ ?_
  · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
  · intro i₁ hi₁ i₂ hi₂ h
    have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega
  · intro j hj
    refine ⟨k - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), ?_⟩
    have := Finset.mem_range.mp hj; omega
  · intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hEq : EqOn (wirtingerIter D i (k - i) (fun w ↦ conj (f w)))
        (fun w ↦ conj (wirtingerIter D (k - i) i f w)) D := fun w hw ↦
      wirtingerIter_conj hR i (k - i) (by rwa [show i + (k - i) = k by omega]) hw
    rw [holderSeminorm_congr hEq, holderSeminorm_conj, show k - (k - i) = i by omega]

end Conjugation

/-! ### 2. Lemma 3.12: Hölder Bound for `∂^k S_b f` -/

section Lemma312

private theorem differentiableOn_iteratedDeriv_open {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) : ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n h) U
  | 0 => by simpa [iteratedDeriv_zero] using hh
  | n + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_open hU hh n).deriv hU

private theorem continuous_finset_sum_real {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℂ}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Circle orthogonality of the Wirtinger Taylor polynomial (`main.tex:475`): for `0 < R` and
`w ∈ ball 0 R`, `∫_0^{2π} conj(γ'(θ)) * P_k(γ(θ), w) / (γ(θ) - w)^{k+2} dθ = 0`. -/
private theorem integral_conj_deriv_circleMap_wirtingerTaylor_div_eq_zero
    {R : ℝ} (hR : 0 < R) (k : ℕ) (f : ℂ → ℂ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      conj (deriv (circleMap (0 : ℂ) R) θ) *
        wirtingerTaylor (closedBall (0 : ℂ) R) k f (circleMap (0 : ℂ) R θ) w /
        (circleMap (0 : ℂ) R θ - w) ^ (k + 2) = 0 := by
  set D := closedBall (0 : ℂ) R
  have hw_lt : ‖w‖ < R := by simpa [mem_ball, dist_zero_right] using hw
  have hne : ∀ θ : ℝ, circleMap (0 : ℂ) R θ - w ≠ 0 := fun θ ↦
    sub_ne_zero.mpr fun h ↦ by
      have h1 : ‖circleMap (0 : ℂ) R θ‖ = R := by simp [circleMap, Real.norm_of_nonneg hR.le]
      rw [h] at h1; linarith
  let term : ℕ → ℕ → ℝ → ℂ := fun l i θ ↦
    ((((Nat.factorial i * Nat.factorial (l - i) : ℕ) : ℂ)⁻¹) *
        wirtingerIter D i (l - i) f w) *
      (conj (deriv (circleMap (0 : ℂ) R) θ) *
        (conj (circleMap (0 : ℂ) R θ - w)) ^ (l - i) /
        (circleMap (0 : ℂ) R θ - w) ^ ((k - i) + 2))
  have hterm_cont : ∀ l i : ℕ, Continuous (term l i) := fun l i ↦
    continuous_const.mul (((continuous_conj_deriv_circleMap R).mul
      ((Complex.continuous_conj.comp ((continuous_circleMap (0 : ℂ) R).sub
        continuous_const)).pow (l - i))).div
      (((continuous_circleMap (0 : ℂ) R).sub continuous_const).pow ((k - i) + 2))
      fun θ ↦ pow_ne_zero _ (hne θ))
  have hpt : ∀ θ : ℝ,
      conj (deriv (circleMap (0 : ℂ) R) θ) *
          wirtingerTaylor D k f (circleMap (0 : ℂ) R θ) w /
          (circleMap (0 : ℂ) R θ - w) ^ (k + 2) =
        ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (l + 1), term l i θ := fun θ ↦ by
    rw [wirtingerTaylor_apply, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (circleMap (0 : ℂ) R θ - w) ^ (k + 2) =
        (circleMap (0 : ℂ) R θ - w) ^ i * (circleMap (0 : ℂ) R θ - w) ^ ((k - i) + 2) := by
      rw [← pow_add, show i + (k - i + 2) = k + 2 by omega]
    dsimp only [term]
    rw [hpow]
    have hzu := hne θ
    field_simp [hzu]
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp_rw [hpt]
  rw [intervalIntegral.integral_of_le h2pi,
    integral_finsetSum _ fun l _ ↦
      (continuous_finset_sum_real _ fun i _ ↦ hterm_cont l i).integrableOn_Ioc]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [integral_finsetSum _ fun i _ ↦ (hterm_cont l i).integrableOn_Ioc]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← intervalIntegral.integral_of_le h2pi]
  simp only [term, intervalIntegral.integral_const_mul]
  rw [integral_conj_deriv_circleMap_conj_sub_pow_div_sub_pow_eq_zero hR (k - i) (l - i) hw,
    mul_zero]

/-- **Lemma 3.12 (`main.tex:465–510`)**: for `k : ℕ` and `0 < α < 1`, there exists `C > 0`
independent of `R` and `f` such that for all `0 < R` and `f ∈ C^{k+α}(D_R)`, `∂^k S_b f` is
`α`-Hölder on `ball 0 R` with constant `C * ∑_{i=0}^k H_α[∂^i ∂̄^{k-i} f]`. -/
theorem exists_const_holderOnWith_iteratedDeriv_conjCauchyBoundaryOp_ball
    (k : ℕ) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : ℂ → ℂ, IsDiskCkAlpha k α R f →
      ∀ z ∈ ball (0 : ℂ) R, ∀ z' ∈ ball (0 : ℂ) R,
        ‖iteratedDeriv k (conjCauchyBoundaryOp R f) z -
            iteratedDeriv k (conjCauchyBoundaryOp R f) z'‖ ≤
          C * (∑ i ∈ Finset.range (k + 1),
            holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f)) *
            ‖z - z'‖ ^ (α : ℝ) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα1
  have h1α : 0 < 1 - (α : ℝ) := sub_pos.mpr hα_lt
  set C₁ : ℝ := ((k + 1).factorial : ℝ) * (4 * Real.pi) / (1 - (α : ℝ))
  set C : ℝ := (4 / (α : ℝ) + 1) * C₁
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C, by positivity, fun R hR f hf z hz z' hz' ↦ ?_⟩
  set D := closedBall (0 : ℂ) R
  set H : ℝ := ∑ i ∈ Finset.range (k + 1), holderSeminorm α R (wirtingerIter D i (k - i) f)
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ ↦ holderSeminorm_nonneg α R _
  have hf_cont : ContinuousOn f D := (isDiskCkAlpha_iff.mp hf).1.continuousOn
  have hf_sph : ContinuousOn f (sphere (0 : ℂ) R) := hf_cont.mono sphere_subset_closedBall
  have hh_holo : DifferentiableOn ℂ (iteratedDeriv k (conjCauchyBoundaryOp R f)) (ball (0 : ℂ) R) :=
    differentiableOn_iteratedDeriv_open isOpen_ball
      (differentiableOn_conjCauchyBoundaryOp hR hf_sph) k
  have hderiv_bd : ∀ w ∈ ball (0 : ℂ) R,
      ‖deriv (iteratedDeriv k (conjCauchyBoundaryOp R f)) w‖ ≤
        (C₁ * H) * (R - ‖w‖) ^ ((α : ℝ) - 1) := by
    intro w hw
    have hw_lt : ‖w‖ < R := by simpa [mem_ball, dist_zero_right] using hw
    have hRw_pos : 0 < R - ‖w‖ := sub_pos.mpr hw_lt
    have hne : ∀ θ : ℝ, circleMap (0 : ℂ) R θ - w ≠ 0 := fun θ ↦
      sub_ne_zero.mpr fun h ↦ by
        have h1 : ‖circleMap (0 : ℂ) R θ‖ = R := by simp [circleMap, Real.norm_of_nonneg hR.le]
        rw [h] at h1; linarith
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hcont_f : Continuous (fun θ : ℝ ↦
        conj (deriv (circleMap (0 : ℂ) R) θ) * f (circleMap (0 : ℂ) R θ) /
          (circleMap (0 : ℂ) R θ - w) ^ (k + 2)) :=
      ((continuous_conj_deriv_circleMap R).mul
        (hf_sph.comp_continuous (continuous_circleMap (0 : ℂ) R)
          fun θ ↦ circleMap_mem_sphere (0 : ℂ) hR.le θ)).div
        (((continuous_circleMap (0 : ℂ) R).sub continuous_const).pow (k + 2))
        fun θ ↦ pow_ne_zero _ (hne θ)
    have hcont_P : Continuous (fun θ : ℝ ↦
        conj (deriv (circleMap (0 : ℂ) R) θ) *
          wirtingerTaylor D k f (circleMap (0 : ℂ) R θ) w /
          (circleMap (0 : ℂ) R θ - w) ^ (k + 2)) := by
      have hP : Continuous (fun θ : ℝ ↦ wirtingerTaylor D k f (circleMap (0 : ℂ) R θ) w) := by
        simp_rw [wirtingerTaylor_apply]
        refine continuous_finset_sum_real _ fun l _ ↦ continuous_finset_sum_real _ fun i _ ↦ ?_
        exact (continuous_const.mul
          (((continuous_circleMap (0 : ℂ) R).sub continuous_const).pow i)).mul
          ((Complex.conjCLE.continuous.comp
            ((continuous_circleMap (0 : ℂ) R).sub continuous_const)).pow (l - i))
      exact ((continuous_conj_deriv_circleMap R).mul hP).div
        (((continuous_circleMap (0 : ℂ) R).sub continuous_const).pow (k + 2))
        fun θ ↦ pow_ne_zero _ (hne θ)
    have hsub_int :
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          conj (deriv (circleMap (0 : ℂ) R) θ) * f (circleMap (0 : ℂ) R θ) /
            (circleMap (0 : ℂ) R θ - w) ^ (k + 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          conj (deriv (circleMap (0 : ℂ) R) θ) *
            (f (circleMap (0 : ℂ) R θ) - wirtingerTaylor D k f (circleMap (0 : ℂ) R θ) w) /
            (circleMap (0 : ℂ) R θ - w) ^ (k + 2) := by
      have h0 := integral_conj_deriv_circleMap_wirtingerTaylor_div_eq_zero hR k f hw
      have hdiff := intervalIntegral.integral_sub (hcont_f.intervalIntegrable (μ := volume) 0
        (2 * Real.pi)) (hcont_P.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      calc ∫ θ in (0 : ℝ)..(2 * Real.pi),
              conj (deriv (circleMap (0 : ℂ) R) θ) * f (circleMap (0 : ℂ) R θ) /
                (circleMap (0 : ℂ) R θ - w) ^ (k + 2)
          = (∫ θ in (0 : ℝ)..(2 * Real.pi),
              conj (deriv (circleMap (0 : ℂ) R) θ) * f (circleMap (0 : ℂ) R θ) /
                (circleMap (0 : ℂ) R θ - w) ^ (k + 2)) -
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              conj (deriv (circleMap (0 : ℂ) R) θ) *
                wirtingerTaylor D k f (circleMap (0 : ℂ) R θ) w /
                (circleMap (0 : ℂ) R θ - w) ^ (k + 2) := by rw [h0, sub_zero]
        _ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (conj (deriv (circleMap (0 : ℂ) R) θ) * f (circleMap (0 : ℂ) R θ) /
                  (circleMap (0 : ℂ) R θ - w) ^ (k + 2) -
                conj (deriv (circleMap (0 : ℂ) R) θ) *
                  wirtingerTaylor D k f (circleMap (0 : ℂ) R θ) w /
                  (circleMap (0 : ℂ) R θ - w) ^ (k + 2)) := hdiff.symm
        _ = _ := intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [← iteratedDeriv_succ, iteratedDeriv_conjCauchyBoundaryOp hR hf_sph (k + 1) hw, hsub_int,
      norm_mul, norm_div, Complex.norm_natCast, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hcont_rhs : Continuous (fun θ : ℝ ↦
        (R * H) * ‖circleMap (0 : ℂ) R θ - w‖ ^ ((α : ℝ) - 2)) :=
      continuous_const.mul
        ((((continuous_circleMap (0 : ℂ) R).sub continuous_const).norm).rpow continuous_const
          fun θ ↦ Or.inl (norm_pos_iff.mpr (hne θ)).ne')
    have hint_le :
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          conj (deriv (circleMap (0 : ℂ) R) θ) *
            (f (circleMap (0 : ℂ) R θ) - wirtingerTaylor D k f (circleMap (0 : ℂ) R θ) w) /
            (circleMap (0 : ℂ) R θ - w) ^ (k + 2)‖ ≤
        (R * H) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖circleMap (0 : ℂ) R θ - w‖ ^ ((α : ℝ) - 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le h2pi
        (Filter.Eventually.of_forall fun θ _ ↦ ?_) (hcont_rhs.intervalIntegrable _ _)
      have hp : 0 < ‖circleMap (0 : ℂ) R θ - w‖ := norm_pos_iff.mpr (hne θ)
      have hcd : ‖conj (deriv (circleMap (0 : ℂ) R) θ)‖ = R := by
        rw [Complex.norm_conj, deriv_circleMap, norm_mul, Complex.norm_I, mul_one]
        simp [circleMap, Real.norm_of_nonneg hR.le]
      have hrem := wirtingerTaylor_remainder_le hR hf (ball_subset_closedBall hw)
        (sphere_subset_closedBall (circleMap_mem_sphere (0 : ℂ) hR.le θ))
      rw [norm_div, norm_mul, hcd, norm_pow]
      calc R * ‖f (circleMap (0 : ℂ) R θ) - wirtingerTaylor D k f (circleMap (0 : ℂ) R θ) w‖ /
            ‖circleMap (0 : ℂ) R θ - w‖ ^ (k + 2)
          ≤ R * (H * ‖circleMap (0 : ℂ) R θ - w‖ ^ ((k : ℝ) + (α : ℝ))) /
              ‖circleMap (0 : ℂ) R θ - w‖ ^ (k + 2) := by gcongr
        _ = (R * H) * ‖circleMap (0 : ℂ) R θ - w‖ ^ ((α : ℝ) - 2) := by
            rw [← Real.rpow_natCast ‖circleMap (0 : ℂ) R θ - w‖ (k + 2),
              show R * (H * ‖circleMap (0 : ℂ) R θ - w‖ ^ ((k : ℝ) + (α : ℝ))) /
                ‖circleMap (0 : ℂ) R θ - w‖ ^ ((k + 2 : ℕ) : ℝ) =
                (R * H) * (‖circleMap (0 : ℂ) R θ - w‖ ^ ((k : ℝ) + (α : ℝ)) /
                  ‖circleMap (0 : ℂ) R θ - w‖ ^ ((k + 2 : ℕ) : ℝ)) by ring,
              ← Real.rpow_sub hp]
            congr 2; push_cast; ring
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hu_mem : (R : ℂ)⁻¹ * w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hR.le]
      exact (inv_mul_lt_iff₀ hR).mpr (by linarith)
    have hrescale :
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖circleMap (0 : ℂ) R θ - w‖ ^ ((α : ℝ) - 2) =
          R ^ ((α : ℝ) - 2) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖circleMap (0 : ℂ) 1 θ - (R : ℂ)⁻¹ * w‖ ^ ((α : ℝ) - 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hfac : circleMap (0 : ℂ) R θ - w =
          (R : ℂ) * (circleMap (0 : ℂ) 1 θ - (R : ℂ)⁻¹ * w) := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, mul_sub]
        rw [mul_inv_cancel_left₀ hR_ne]
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
        Real.mul_rpow hR.le (norm_nonneg _)]
    have hcirc := integral_circleMap_sub_rpow_le hα hα1 hu_mem
    have hRpow : R * R ^ ((α : ℝ) - 2) * (1 - ‖(R : ℂ)⁻¹ * w‖) ^ ((α : ℝ) - 1) =
        (R - ‖w‖) ^ ((α : ℝ) - 1) := by
      have h1u : 1 - ‖(R : ℂ)⁻¹ * w‖ = (R - ‖w‖) / R := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
        field_simp [hR.ne']
      rw [h1u, Real.div_rpow hRw_pos.le hR.le,
        show R * R ^ ((α : ℝ) - 2) * ((R - ‖w‖) ^ ((α : ℝ) - 1) / R ^ ((α : ℝ) - 1)) =
          (R ^ (1 : ℝ) * R ^ ((α : ℝ) - 2) / R ^ ((α : ℝ) - 1)) * (R - ‖w‖) ^ ((α : ℝ) - 1) by
            rw [Real.rpow_one]; ring,
        ← Real.rpow_add hR, show (1 : ℝ) + ((α : ℝ) - 2) = (α : ℝ) - 1 by ring,
        div_self (Real.rpow_pos_of_pos hR _).ne', one_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc ((k + 1).factorial : ℝ) / (2 * Real.pi) *
          ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            conj (deriv (circleMap (0 : ℂ) R) θ) *
              (f (circleMap (0 : ℂ) R θ) - wirtingerTaylor D k f (circleMap (0 : ℂ) R θ) w) /
              (circleMap (0 : ℂ) R θ - w) ^ (k + 2)‖
        ≤ ((k + 1).factorial : ℝ) / (2 * Real.pi) *
            ((R * H) * (R ^ ((α : ℝ) - 2) *
              ((8 * Real.pi ^ 2 / (1 - (α : ℝ))) * (1 - ‖(R : ℂ)⁻¹ * w‖) ^ ((α : ℝ) - 1)))) := by
          gcongr
          exact hint_le.trans (by rw [hrescale]; gcongr)
      _ = C₁ * H * (R * R ^ ((α : ℝ) - 2) * (1 - ‖(R : ℂ)⁻¹ * w‖) ^ ((α : ℝ) - 1)) := by
          simp only [C₁]; field_simp [hpi, h1α.ne']; ring
      _ = (C₁ * H) * (R - ‖w‖) ^ ((α : ℝ) - 1) := by rw [hRpow]
  have hhl := hardyLittlewood_ball hR hα hα1 (mul_nonneg hC₁_pos.le hH) hh_holo hderiv_bd hz' hz
  simpa [C, mul_assoc] using hhl

end Lemma312

/-! ### 3. Theorem 3.13: Hölder Bounds for `^{k+2} T f` and `^{k+2} T̄ f` -/

section Theorem313

/-- **Theorem 3.13 (`main.tex:512–514`)**: for `0 < α < 1` and `k : ℕ`, there exists `C > 0`
independent of `R` and `f` such that for all `0 < R` and `f ∈ C^{k+α}(D_R)`, `^{k+2} T f` is
`α`-Hölder on `closedBall 0 R` with `H_α[^{k+2} T f] ≤ C ∑_{i=0}^k H_α[∂^i ∂̄^{k-i} f]`. -/
theorem exists_const_holderSeminorm_highOrderCauchyOp_le
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : ℂ → ℂ, IsDiskCkAlpha k α R f →
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict (highOrderCauchyOp k R f)) ∧
        holderSeminorm α R (highOrderCauchyOp k R f) ≤
          C * ∑ i ∈ Finset.range (k + 1),
            holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := holderSeminorm_highOrderCauchyOp_zero_le hα hα1
  let Cb : ℕ → ℝ := fun i ↦
    (exists_const_holderOnWith_iteratedDeriv_conjCauchyBoundaryOp_ball i hα hα1).choose
  have hCb_spec : ∀ i : ℕ, 0 < Cb i ∧ ∀ R : ℝ, 0 < R → ∀ g : ℂ → ℂ, IsDiskCkAlpha i α R g →
      ∀ z ∈ ball (0 : ℂ) R, ∀ z' ∈ ball (0 : ℂ) R,
        ‖iteratedDeriv i (conjCauchyBoundaryOp R g) z -
            iteratedDeriv i (conjCauchyBoundaryOp R g) z'‖ ≤
          Cb i * (∑ p ∈ Finset.range (i + 1),
            holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) p (i - p) g)) *
            ‖z - z'‖ ^ (α : ℝ) := fun i ↦
    (exists_const_holderOnWith_iteratedDeriv_conjCauchyBoundaryOp_ball i hα hα1).choose_spec
  set C : ℝ := C₀ + ∑ i ∈ Finset.Icc 1 k, Cb i
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 k, Cb i := Finset.sum_nonneg fun i _ ↦ (hCb_spec i).1.le
    linarith
  refine ⟨C, hC_pos, fun R hR f hf ↦ ?_⟩
  set D := closedBall (0 : ℂ) R
  set H : ℝ := ∑ i ∈ Finset.range (k + 1), holderSeminorm α R (wirtingerIter D i (k - i) f)
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ ↦ holderSeminorm_nonneg α R _
  let K : ℝ≥0 := ⟨C * H, mul_nonneg hC_pos.le hH⟩
  have hhol_ball : HolderOnWith K α (highOrderCauchyOp k R f) (ball (0 : ℂ) R) := by
    refine HolderOnWith.of_dist_le fun z hz z' hz' ↦ ?_
    rw [dist_eq_norm, dist_eq_norm,
      highOrderCauchyOp_eq_sub_sum_conjCauchyBoundaryOp hα hα1 hR k hf hz,
      highOrderCauchyOp_eq_sub_sum_conjCauchyBoundaryOp hα hα1 hR k hf hz']
    have hsplit :
        (highOrderCauchyOp 0 R (wirtingerIter D k 0 f) z -
            ∑ i ∈ Finset.Icc 1 k,
              iteratedDeriv i (conjCauchyBoundaryOp R (wirtingerIter D (k - i) 0 f)) z) -
          (highOrderCauchyOp 0 R (wirtingerIter D k 0 f) z' -
            ∑ i ∈ Finset.Icc 1 k,
              iteratedDeriv i (conjCauchyBoundaryOp R (wirtingerIter D (k - i) 0 f)) z') =
        (highOrderCauchyOp 0 R (wirtingerIter D k 0 f) z -
            highOrderCauchyOp 0 R (wirtingerIter D k 0 f) z') -
          ∑ i ∈ Finset.Icc 1 k,
            (iteratedDeriv i (conjCauchyBoundaryOp R (wirtingerIter D (k - i) 0 f)) z -
              iteratedDeriv i (conjCauchyBoundaryOp R (wirtingerIter D (k - i) 0 f)) z') := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsplit]
    have hfk : IsDiskCkAlpha 0 α R (wirtingerIter D k 0 f) :=
      isDiskCkAlpha_wirtingerIter hR (k := k) (i := k) (j := 0) (m := 0) (by omega) hf
    obtain ⟨hT0_ck, hT0_sem⟩ := hC₀ R hR _ hfk
    have hT0_mh : MemHolder α (D.domRestrict (highOrderCauchyOp 0 R (wirtingerIter D k 0 f))) := by
      simpa using (isDiskCkAlpha_iff.mp hT0_ck).2 0 0 rfl
    have hfk_le_H : holderSeminorm α R (wirtingerIter D k 0 f) ≤ H := by
      simpa [Nat.sub_self] using Finset.single_le_sum
        (fun i _ ↦ holderSeminorm_nonneg α R (wirtingerIter D i (k - i) f))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hterm0 : ‖highOrderCauchyOp 0 R (wirtingerIter D k 0 f) z -
        highOrderCauchyOp 0 R (wirtingerIter D k 0 f) z'‖ ≤
        C₀ * H * ‖z - z'‖ ^ (α : ℝ) := by
      calc _ ≤ holderSeminorm α R (highOrderCauchyOp 0 R (wirtingerIter D k 0 f)) *
              ‖z - z'‖ ^ (α : ℝ) :=
            norm_sub_le_holderSeminorm hT0_mh
              (ball_subset_closedBall hz) (ball_subset_closedBall hz')
        _ ≤ (C₀ * holderSeminorm α R (wirtingerIter D k 0 f)) * ‖z - z'‖ ^ (α : ℝ) := by gcongr
        _ ≤ C₀ * H * ‖z - z'‖ ^ (α : ℝ) := by gcongr
    have hterm_b : ∀ i ∈ Finset.Icc 1 k,
        ‖iteratedDeriv i (conjCauchyBoundaryOp R (wirtingerIter D (k - i) 0 f)) z -
            iteratedDeriv i (conjCauchyBoundaryOp R (wirtingerIter D (k - i) 0 f)) z'‖ ≤
          Cb i * H * ‖z - z'‖ ^ (α : ℝ) := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
      have hgi : IsDiskCkAlpha i α R (wirtingerIter D (k - i) 0 f) :=
        isDiskCkAlpha_wirtingerIter hR (k := k) (i := k - i) (j := 0) (m := i) (by omega) hf
      have hbd := (hCb_spec i).2 R hR _ hgi z hz z' hz'
      have hsum_le :
          ∑ p ∈ Finset.range (i + 1),
            holderSeminorm α R (wirtingerIter D p (i - p) (wirtingerIter D (k - i) 0 f)) ≤ H := by
        have hrew :
            ∑ p ∈ Finset.range (i + 1),
              holderSeminorm α R (wirtingerIter D p (i - p) (wirtingerIter D (k - i) 0 f)) =
            ∑ q ∈ Finset.Icc (k - i) k,
              holderSeminorm α R (wirtingerIter D q (k - q) f) := by
          refine Finset.sum_bij (fun p _ ↦ p + (k - i)) ?_ ?_ ?_ ?_
          · intro p hp; simp only [Finset.mem_Icc]; have := Finset.mem_range.mp hp; omega
          · intro p₁ _ p₂ _ h; omega
          · intro q hq
            have hq' := Finset.mem_Icc.mp hq
            exact ⟨q - (k - i), Finset.mem_range.mpr (by omega), by omega⟩
          · intro p hp
            have hpi : p ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            have hcomp := wirtingerIter_wirtingerIter hR (i₁ := p) (j₁ := i - p)
              (i₂ := k - i) (j₂ := 0)
              (by simpa [show p + (i - p) + (k - i) + 0 = k by omega] using
                (isDiskCkAlpha_iff.mp hf).1)
            rw [holderSeminorm_congr hcomp, add_zero, show i - p = k - (p + (k - i)) by omega]
        rw [hrew]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_)
          (fun q _ _ ↦ holderSeminorm_nonneg α R _)
        exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hq).2; omega)
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_le (hCb_spec i).1.le) (Real.rpow_nonneg (norm_nonneg _) _))
    calc ‖(highOrderCauchyOp 0 R (wirtingerIter D k 0 f) z -
              highOrderCauchyOp 0 R (wirtingerIter D k 0 f) z') -
            ∑ i ∈ Finset.Icc 1 k,
              (iteratedDeriv i (conjCauchyBoundaryOp R (wirtingerIter D (k - i) 0 f)) z -
                iteratedDeriv i (conjCauchyBoundaryOp R (wirtingerIter D (k - i) 0 f)) z')‖
        ≤ ‖highOrderCauchyOp 0 R (wirtingerIter D k 0 f) z -
              highOrderCauchyOp 0 R (wirtingerIter D k 0 f) z'‖ +
            ‖∑ i ∈ Finset.Icc 1 k,
              (iteratedDeriv i (conjCauchyBoundaryOp R (wirtingerIter D (k - i) 0 f)) z -
                iteratedDeriv i (conjCauchyBoundaryOp R (wirtingerIter D (k - i) 0 f)) z')‖ :=
          norm_sub_le _ _
      _ ≤ C₀ * H * ‖z - z'‖ ^ (α : ℝ) +
            ∑ i ∈ Finset.Icc 1 k, Cb i * H * ‖z - z'‖ ^ (α : ℝ) :=
          add_le_add hterm0 ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm_b))
      _ = (K : ℝ) * ‖z - z'‖ ^ (α : ℝ) := by
          have hK : (K : ℝ) = C * H := rfl
          rw [hK, show ∑ i ∈ Finset.Icc 1 k, Cb i * H * ‖z - z'‖ ^ (α : ℝ) =
              (∑ i ∈ Finset.Icc 1 k, Cb i) * H * ‖z - z'‖ ^ (α : ℝ) by
            rw [Finset.sum_mul, Finset.sum_mul]]
          simp only [C]; ring
  have hhol_cl := holderOnWith_closedBall_of_ball_of_continuousOn hR
    (continuousOn_highOrderCauchyOp_closedBall hα hR hf) hhol_ball
  refine ⟨⟨K, HolderWith.restrict_iff.mpr hhol_cl⟩, ?_⟩
  exact holderSeminorm_le_of_holderOnWith hhol_cl

/-- **Theorem 3.13 (conjugate counterpart, `main.tex:515`)**: for `0 < α < 1` and `k : ℕ`, there
exists `C > 0` independent of `R` and `f` such that for all `0 < R` and `f ∈ C^{k+α}(D_R)`,
`^{k+2} T̄ f` is `α`-Hölder on `closedBall 0 R` with
`H_α[^{k+2} T̄ f] ≤ C ∑_{i=0}^k H_α[∂^i ∂̄^{k-i} f]`. -/
theorem exists_const_holderSeminorm_conjHighOrderCauchyOp_le
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : ℂ → ℂ, IsDiskCkAlpha k α R f →
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict (conjHighOrderCauchyOp k R f)) ∧
        holderSeminorm α R (conjHighOrderCauchyOp k R f) ≤
          C * ∑ i ∈ Finset.range (k + 1),
            holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_holderSeminorm_highOrderCauchyOp_le hα hα1 k
  refine ⟨C, hC_pos, fun R hR f hf ↦ ?_⟩
  obtain ⟨hmh, hle⟩ := hC R hR (fun z ↦ conj (f z)) (isDiskCkAlpha_conj hR hf)
  rw [conjHighOrderCauchyOp_def]
  refine ⟨memHolder_conj_closedBall hmh, ?_⟩
  rw [holderSeminorm_conj, ← sum_holderSeminorm_wirtingerIter_conj hR (isDiskCkAlpha_iff.mp hf).1]
  exact hle

end Theorem313

/-! ### 4. Theorem 3.4: Full `C^{k+1+α}(D_R)` Regularity for `T` and `T̄` -/

section Theorem34Full

/-- Upgrading `ContDiffOn ℝ (m + 1)` on a `UniqueDiffOn` set from `ContDiffOn ℝ m` of both
Wirtinger derivatives `∂g` and `∂̄g`. -/
private theorem contDiffOn_succ_of_wirtingerDerivOn {s : Set ℂ} (hs : UniqueDiffOn ℝ s) {m : ℕ}
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℝ g s)
    (hw : ContDiffOn ℝ m (wirtingerDerivOn s g) s)
    (hc : ContDiffOn ℝ m (conjWirtingerDerivOn s g) s) :
    ContDiffOn ℝ (m + 1 : ℕ) g s := by
  rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
    contDiffOn_succ_iff_fderivWithin hs]
  refine ⟨hg_diff, by simp, ?_⟩
  let Ψ₁ : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) := ContinuousLinearMap.lsmul ℝ ℂ
  let Ψ₂ : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) :=
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip Complex.conjCLE.toContinuousLinearMap).comp
      (ContinuousLinearMap.lsmul ℝ ℂ)
  have hEq : fderivWithin ℝ g s =
      fun z ↦ Ψ₁ (wirtingerDerivOn s g z) + Ψ₂ (conjWirtingerDerivOn s g z) := by
    funext z; ext v
    rw [fderivWithin_apply_eq_wirtinger v]
    simp only [Ψ₁, Ψ₂, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.lsmul_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      smul_eq_mul]
    ring
  rw [hEq]
  exact (Ψ₁.contDiff.comp_contDiffOn hw).add (Ψ₂.contDiff.comp_contDiffOn hc)

/-- Closed-disk `C^1` regularity and Wirtinger derivatives of `highOrderCauchyOp k R f` when
`f ∈ C^{k+1+α}(D_R)`. -/
private theorem highOrderCauchyOp_contDiffOn_one
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {R : ℝ} (hR : 0 < R) (k : ℕ) {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha (k + 1) α R f) :
    ContDiffOn ℝ 1 (highOrderCauchyOp k R f) (closedBall (0 : ℂ) R) ∧
      EqOn (wirtingerDerivOn (closedBall (0 : ℂ) R) (highOrderCauchyOp k R f))
        (highOrderCauchyOp (k + 1) R f) (closedBall (0 : ℂ) R) ∧
      EqOn (conjWirtingerDerivOn (closedBall (0 : ℂ) R) (highOrderCauchyOp k R f))
        (wirtingerIter (closedBall (0 : ℂ) R) (k + 1) 0 f) (closedBall (0 : ℂ) R) := by
  set D := closedBall (0 : ℂ) R
  have hf_k : IsDiskCkAlpha k α R f := isDiskCkAlpha_of_succ hα1.le hR hf
  have hcont_k : ContinuousOn (highOrderCauchyOp k R f) D :=
    continuousOn_highOrderCauchyOp_closedBall hα hR hf_k
  have hcont_k1 : ContinuousOn (highOrderCauchyOp (k + 1) R f) D :=
    continuousOn_highOrderCauchyOp_closedBall hα hR hf
  have hcont_df : ContinuousOn (wirtingerIter D (k + 1) 0 f) D :=
    (contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := k + 1) (i := k + 1) (j := 0)
      (isDiskCkAlpha_iff.mp hf).1 (by omega)).continuousOn
  let G : ℂ → (ℂ →L[ℝ] ℂ) := fun z ↦
    ContinuousLinearMap.lsmul ℝ ℂ (highOrderCauchyOp (k + 1) R f z) +
      (ContinuousLinearMap.lsmul ℝ ℂ (wirtingerIter D (k + 1) 0 f z)).comp
        Complex.conjCLE.toContinuousLinearMap
  have hG_cont : ContinuousOn G D :=
    ((ContinuousLinearMap.lsmul ℝ ℂ).continuous.comp_continuousOn hcont_k1).add
      ((((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip Complex.conjCLE.toContinuousLinearMap).comp
        (ContinuousLinearMap.lsmul ℝ ℂ)).continuous.comp_continuousOn hcont_df)
  obtain ⟨_, hcd, hfd⟩ := contDiffOn_closedBall_of_contDiffOn_ball_of_continuousOn_fderiv hR
    hcont_k hG_cont (fun z hz ↦ hasFDerivAt_highOrderCauchyOp_ball hα hα1 hR k hf hz)
  refine ⟨hcd, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [wirtingerDerivOn_apply, hfd z hz]
    simp only [G, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.lsmul_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      smul_eq_mul, mul_one, map_one, Complex.conj_I]
    linear_combination -((2 : ℂ)⁻¹ * (highOrderCauchyOp (k + 1) R f z -
      wirtingerIter D (k + 1) 0 f z)) * Complex.I_sq
  · rw [conjWirtingerDerivOn_apply, hfd z hz]
    simp only [G, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.lsmul_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      smul_eq_mul, mul_one, map_one, Complex.conj_I]
    linear_combination ((2 : ℂ)⁻¹ * (highOrderCauchyOp (k + 1) R f z -
      wirtingerIter D (k + 1) 0 f z)) * Complex.I_sq

private theorem isDiskCkAlpha_of_le {α : ℝ≥0} (hα1 : α ≤ 1) {R : ℝ} (hR : 0 < R)
    {k m : ℕ} (hkm : k ≤ m) {f : ℂ → ℂ} (hf : IsDiskCkAlpha m α R f) :
    IsDiskCkAlpha k α R f := by
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; exact hf
  | succ m ih =>
    by_cases h : k = m + 1
    · subst h; exact hf
    · exact ih (by omega) (isDiskCkAlpha_of_succ hα1 hR hf)

private theorem contDiffOn_highOrderCauchyOp
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {R : ℝ} (hR : 0 < R) (m j : ℕ) {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha (j + m) α R f) :
    ContDiffOn ℝ m (highOrderCauchyOp j R f) (closedBall (0 : ℂ) R) := by
  set D := closedBall (0 : ℂ) R
  induction m generalizing j with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_highOrderCauchyOp_closedBall hα hR (by simpa using hf)
  | succ m ih =>
    have hfj1 : IsDiskCkAlpha (j + 1) α R f :=
      isDiskCkAlpha_of_le hα1.le hR (by omega) hf
    obtain ⟨hcd1, hw, hc⟩ := highOrderCauchyOp_contDiffOn_one hα hα1 hR j hfj1
    have hcd_w : ContDiffOn ℝ m (wirtingerDerivOn D (highOrderCauchyOp j R f)) D :=
      (ih (j + 1) (by rwa [show j + 1 + m = j + (m + 1) by omega])).congr hw
    have hcd_c : ContDiffOn ℝ m (conjWirtingerDerivOn D (highOrderCauchyOp j R f)) D := by
      have h1 := contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := j + (m + 1))
        (i := j + 1) (j := 0) (isDiskCkAlpha_iff.mp hf).1 (by omega)
      rw [show j + (m + 1) - (j + 1 + 0) = m by omega] at h1
      exact h1.congr hc
    exact contDiffOn_succ_of_wirtingerDerivOn (uniqueDiffOn_closedBall_zero hR)
      (hcd1.differentiableOn one_ne_zero) hcd_w hcd_c

/-- **Theorem 3.4 (full `C^{k+1+α}(D_R)` statement, `main.tex:285, 289–296`)**: for `0 < α < 1`,
`0 < R`, `k : ℕ`, and `f ∈ C^{k+α}(D_R)`, we have `T f ∈ C^{k+1+α}(D_R)`,
`∂^i ∂̄^j (T f) = ∂^i ∂̄^{j-1} f` for `1 ≤ j` and `i + j ≤ k + 1`, and
`∂^{k+1} (T f) = ^{k+2} T f` on `closedBall 0 R`. -/
theorem cauchyGreenOp_isDiskCkAlpha
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {R : ℝ} (hR : 0 < R) {k : ℕ} {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha k α R f) :
    IsDiskCkAlpha (k + 1) α R (cauchyGreenOp R f) ∧
      (∀ i j : ℕ, 1 ≤ j → i + j ≤ k + 1 →
        EqOn (wirtingerIter (closedBall (0 : ℂ) R) i j (cauchyGreenOp R f))
          (wirtingerIter (closedBall (0 : ℂ) R) i (j - 1) f) (closedBall (0 : ℂ) R)) ∧
      EqOn (wirtingerIter (closedBall (0 : ℂ) R) (k + 1) 0 (cauchyGreenOp R f))
        (highOrderCauchyOp k R f) (closedBall (0 : ℂ) R) := by
  set D := closedBall (0 : ℂ) R
  have hf0 : IsDiskCkAlpha 0 α R f := isDiskCkAlpha_of_le hα1.le hR (Nat.zero_le k) hf
  obtain ⟨hT1, hdbar, hdel⟩ := cauchyGreenOp_isDiskC1Alpha hα hα1 hR hf0
  have hcd_T : ContDiffOn ℝ (k + 1 : ℕ) (cauchyGreenOp R f) D := by
    have hdiff : DifferentiableOn ℝ (cauchyGreenOp R f) D :=
      (isDiskCkAlpha_iff.mp hT1).1.differentiableOn one_ne_zero
    have hcd_w : ContDiffOn ℝ k (wirtingerDerivOn D (cauchyGreenOp R f)) D :=
      (contDiffOn_highOrderCauchyOp hα hα1 hR k 0 (by simpa using hf)).congr hdel
    have hcd_c : ContDiffOn ℝ k (conjWirtingerDerivOn D (cauchyGreenOp R f)) D :=
      (isDiskCkAlpha_iff.mp hf).1.congr hdbar
    exact contDiffOn_succ_of_wirtingerDerivOn (uniqueDiffOn_closedBall_zero hR) hdiff hcd_w hcd_c
  have hbar_id : ∀ i j : ℕ, 1 ≤ j → i + j ≤ k + 1 →
      EqOn (wirtingerIter D i j (cauchyGreenOp R f)) (wirtingerIter D i (j - 1) f) D := by
    intro i j hj _
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hstep : wirtingerIter D i (j' + 1) (cauchyGreenOp R f) =
        wirtingerIter D i j' (conjWirtingerDerivOn D (cauchyGreenOp R f)) := by
      simp only [wirtingerIter_def, Function.iterate_succ_apply]
    rw [Nat.succ_eq_add_one, hstep, Nat.add_sub_cancel]
    exact wirtingerIter_congr hdbar
  have htop_id : ∀ m : ℕ, m ≤ k →
      EqOn (wirtingerIter D (m + 1) 0 (cauchyGreenOp R f)) (highOrderCauchyOp m R f) D := by
    intro m hm
    induction m with
    | zero =>
      rw [wirtingerIter_one_zero]
      exact hdel
    | succ m ih =>
      have hfm1 : IsDiskCkAlpha (m + 1) α R f := isDiskCkAlpha_of_le hα1.le hR hm hf
      have hw := (highOrderCauchyOp_contDiffOn_one hα hα1 hR m hfm1).2.1
      intro z hz
      rw [wirtingerIter_succ_left, wirtingerDerivOn_congr (ih (by omega)) hz]
      exact hw hz
  have htop_k := htop_id k le_rfl
  obtain ⟨_, _, hThm313⟩ := exists_const_holderSeminorm_highOrderCauchyOp_le hα hα1 k
  have hho_mh : MemHolder α (D.domRestrict (highOrderCauchyOp k R f)) := (hThm313 R hR f hf).1
  refine ⟨isDiskCkAlpha_iff.mpr ⟨hcd_T, fun i j hij ↦ ?_⟩, hbar_id, htop_k⟩
  by_cases hj : 1 ≤ j
  · exact (memHolder_domRestrict_congr (hbar_id i j hj (by omega))).mpr
      ((isDiskCkAlpha_iff.mp hf).2 i (j - 1) (by omega))
  · have hj0 : j = 0 := by omega
    have hi : i = k + 1 := by omega
    subst hj0; subst hi
    exact (memHolder_domRestrict_congr htop_k).mpr hho_mh

/-- **Theorem 3.4 (conjugate counterpart)**: for `0 < α < 1`, `0 < R`, `k : ℕ`, and
`f ∈ C^{k+α}(D_R)`, we have `T̄ f ∈ C^{k+1+α}(D_R)`, `∂^i ∂̄^j (T̄ f) = ∂^{i-1} ∂̄^j f` for
`1 ≤ i` and `i + j ≤ k + 1`, and `∂̄^{k+1} (T̄ f) = ^{k+2} T̄ f` on `closedBall 0 R`. -/
theorem conjCauchyGreenOp_isDiskCkAlpha
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {R : ℝ} (hR : 0 < R) {k : ℕ} {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha k α R f) :
    IsDiskCkAlpha (k + 1) α R (conjCauchyGreenOp R f) ∧
      (∀ i j : ℕ, 1 ≤ i → i + j ≤ k + 1 →
        EqOn (wirtingerIter (closedBall (0 : ℂ) R) i j (conjCauchyGreenOp R f))
          (wirtingerIter (closedBall (0 : ℂ) R) (i - 1) j f) (closedBall (0 : ℂ) R)) ∧
      EqOn (wirtingerIter (closedBall (0 : ℂ) R) 0 (k + 1) (conjCauchyGreenOp R f))
        (conjHighOrderCauchyOp k R f) (closedBall (0 : ℂ) R) := by
  set D := closedBall (0 : ℂ) R
  let g : ℂ → ℂ := fun z ↦ conj (f z)
  have hg : IsDiskCkAlpha k α R g := isDiskCkAlpha_conj hR hf
  obtain ⟨hTg, hTg_bar, hTg_top⟩ := cauchyGreenOp_isDiskCkAlpha hα hα1 hR hg
  have hTg_cd : ContDiffOn ℝ (k + 1 : ℕ) (cauchyGreenOp R g) D := (isDiskCkAlpha_iff.mp hTg).1
  refine ⟨by rw [conjCauchyGreenOp_def]; exact isDiskCkAlpha_conj hR hTg, ?_, ?_⟩
  · intro i j hi hij z hz
    rw [conjCauchyGreenOp_def,
      wirtingerIter_conj hR i j (hTg_cd.of_le (by exact_mod_cast hij)) hz,
      hTg_bar j i hi (by omega) hz,
      wirtingerIter_conj hR j (i - 1)
        ((isDiskCkAlpha_iff.mp hf).1.of_le (by norm_cast; omega)) hz,
      Complex.conj_conj]
  · intro z hz
    rw [conjCauchyGreenOp_def,
      wirtingerIter_conj hR 0 (k + 1) (by simpa using hTg_cd) hz,
      hTg_top hz, conjHighOrderCauchyOp_apply]

end Theorem34Full

/-! ### 5. Lemma 3.14: `C^{k+1+α}` Operator Norm Bounds for `T` and `T̄` -/

section Lemma314

private theorem diskCkNorm_nonneg {k : ℕ} {α : ℝ≥0} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ k f (closedBall (0 : ℂ) R)) : 0 ≤ diskCkNorm k α R f := by
  set D := closedBall (0 : ℂ) R
  rw [diskCkNorm_def]
  have h0 : ContinuousOn (wirtingerIter D 0 (k - 0) f) D :=
    (contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := k) (i := 0) (j := k - 0)
      hf (by omega)).continuousOn
  exact (diskHolderNorm_nonneg hR.le h0).trans
    (Finset.le_sup' (f := fun i ↦ diskHolderNorm α R (wirtingerIter D i (k - i) f))
      (Finset.mem_range.mpr (Nat.zero_lt_succ k)))

/-- **Lemma 3.14 (`main.tex:527–529`)**: for `0 < α < 1` and `k : ℕ`, there exists `C > 0`
independent of `R` and `h` such that for all `0 < R` and `h ∈ C^{k+α}(D_R)`,
`‖T h‖^{(k+1)} ≤ C ‖h‖^{(k)}`. -/
theorem exists_const_diskCkNorm_cauchyGreenOp_le
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ h : ℂ → ℂ, IsDiskCkAlpha k α R h →
      diskCkNorm (k + 1) α R (cauchyGreenOp R h) ≤ C * diskCkNorm k α R h := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_const_norm_highOrderCauchyOp_le hα k
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_const_holderSeminorm_highOrderCauchyOp_le hα hα1 k
  set C : ℝ := max 1 ((C₁ + C₂) * ((k + 1 : ℕ) : ℝ))
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC_ge1, fun R hR h hh ↦ ?_⟩
  set D := closedBall (0 : ℂ) R
  have hh_cd : ContDiffOn ℝ k h D := (isDiskCkAlpha_iff.mp hh).1
  have hck_nn : 0 ≤ diskCkNorm k α R h := diskCkNorm_nonneg hR hh_cd
  obtain ⟨_, hbar_id, htop_id⟩ := cauchyGreenOp_isDiskCkAlpha hα hα1 hR hh
  rw [diskCkNorm_def]
  refine Finset.sup'_le _ _ fun i hi ↦ ?_
  have hi_le : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hik : i = k + 1
  · subst hik
    rw [Nat.sub_self, diskHolderNorm_congr htop_id, diskHolderNorm_def]
    set S : ℝ := ∑ p ∈ Finset.range (k + 1), holderSeminorm α R (wirtingerIter D p (k - p) h)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun p _ ↦ holderSeminorm_nonneg α R _
    have hR_le_2R : R ^ (α : ℝ) ≤ (2 * R) ^ (α : ℝ) :=
      Real.rpow_le_rpow hR.le (by linarith) (NNReal.coe_nonneg α)
    have hsup_le : diskSupNorm R (highOrderCauchyOp k R h) ≤ C₁ * (2 * R) ^ (α : ℝ) * S := by
      have h1 : diskSupNorm R (highOrderCauchyOp k R h) ≤ C₁ * R ^ (α : ℝ) * S :=
        diskSupNorm_le hR.le fun z hz ↦ hC₁ R hR h hh z hz
      exact h1.trans (by gcongr)
    have hhol_le : (2 * R) ^ (α : ℝ) * holderSeminorm α R (highOrderCauchyOp k R h) ≤
        C₂ * (2 * R) ^ (α : ℝ) * S := by
      have h2 := (hC₂ R hR h hh).2
      calc (2 * R) ^ (α : ℝ) * holderSeminorm α R (highOrderCauchyOp k R h)
          ≤ (2 * R) ^ (α : ℝ) * (C₂ * S) := by gcongr
        _ = C₂ * (2 * R) ^ (α : ℝ) * S := by ring
    have h2RS_le : (2 * R) ^ (α : ℝ) * S ≤ ((k + 1 : ℕ) : ℝ) * diskCkNorm k α R h := by
      rw [Finset.mul_sum]
      calc ∑ p ∈ Finset.range (k + 1),
              (2 * R) ^ (α : ℝ) * holderSeminorm α R (wirtingerIter D p (k - p) h)
          ≤ ∑ _p ∈ Finset.range (k + 1), diskCkNorm k α R h := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            have hpc : ContinuousOn (wirtingerIter D p (k - p) h) D :=
              (contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := k) (i := p)
                (j := k - p) hh_cd (by omega)).continuousOn
            have hle_dh : (2 * R) ^ (α : ℝ) * holderSeminorm α R (wirtingerIter D p (k - p) h) ≤
                diskHolderNorm α R (wirtingerIter D p (k - p) h) := by
              rw [diskHolderNorm_def]
              exact le_add_of_nonneg_left (diskSupNorm_nonneg hR.le hpc)
            exact hle_dh.trans (by
              rw [diskCkNorm_def]
              exact Finset.le_sup'
                (f := fun q ↦ diskHolderNorm α R (wirtingerIter D q (k - q) h)) hp)
        _ = ((k + 1 : ℕ) : ℝ) * diskCkNorm k α R h := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc diskSupNorm R (highOrderCauchyOp k R h) +
          (2 * R) ^ (α : ℝ) * holderSeminorm α R (highOrderCauchyOp k R h)
        ≤ (C₁ + C₂) * ((2 * R) ^ (α : ℝ) * S) := by linarith
      _ ≤ (C₁ + C₂) * (((k + 1 : ℕ) : ℝ) * diskCkNorm k α R h) :=
          mul_le_mul_of_nonneg_left h2RS_le (by positivity)
      _ = ((C₁ + C₂) * ((k + 1 : ℕ) : ℝ)) * diskCkNorm k α R h := by ring
      _ ≤ C * diskCkNorm k α R h := mul_le_mul_of_nonneg_right (le_max_right _ _) hck_nn
  · have hEq := hbar_id i (k + 1 - i) (by omega) (by omega)
    rw [show k + 1 - i - 1 = k - i by omega] at hEq
    rw [diskHolderNorm_congr hEq]
    have hle : diskHolderNorm α R (wirtingerIter D i (k - i) h) ≤ diskCkNorm k α R h := by
      rw [diskCkNorm_def]
      exact Finset.le_sup' (f := fun q ↦ diskHolderNorm α R (wirtingerIter D q (k - q) h))
        (Finset.mem_range.mpr (by omega))
    exact hle.trans (le_mul_of_one_le_left hck_nn hC_ge1)

/-- **Lemma 3.14 (conjugate counterpart, `main.tex:530`)**: for `0 < α < 1` and `k : ℕ`, there
exists `C > 0` independent of `R` and `h` such that for all `0 < R` and `h ∈ C^{k+α}(D_R)`,
`‖T̄ h‖^{(k+1)} ≤ C ‖h‖^{(k)}`. -/
theorem exists_const_diskCkNorm_conjCauchyGreenOp_le
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ h : ℂ → ℂ, IsDiskCkAlpha k α R h →
      diskCkNorm (k + 1) α R (conjCauchyGreenOp R h) ≤ C * diskCkNorm k α R h := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_diskCkNorm_cauchyGreenOp_le hα hα1 k
  refine ⟨C, hC_pos, fun R hR h hh ↦ ?_⟩
  let g : ℂ → ℂ := fun z ↦ conj (h z)
  have hg : IsDiskCkAlpha k α R g := isDiskCkAlpha_conj hR hh
  have hTg_cd : ContDiffOn ℝ (k + 1 : ℕ) (cauchyGreenOp R g) (closedBall (0 : ℂ) R) :=
    (isDiskCkAlpha_iff.mp (cauchyGreenOp_isDiskCkAlpha hα hα1 hR hg).1).1
  rw [conjCauchyGreenOp_def, diskCkNorm_conj hR hTg_cd]
  exact (hC R hR g hg).trans_eq (by rw [diskCkNorm_conj hR (isDiskCkAlpha_iff.mp hh).1])

end Lemma314

/-! ### 6. Theorem 3.15: Regularity, Inversion, and Norm Bounds for `T^ν T̄^μ` -/

section Theorem315

/-- **Theorem 3.15 (regularity and inversion identity)**: for `0 < α < 1`, `0 < R`, `μ, ν : ℕ`,
and `h ∈ C^α(D_R)`, `T^ν T̄^μ h ∈ C^{μ + ν + α}(D_R)` and `∂^μ ∂̄^ν (T^ν T̄^μ h) = h` on
`closedBall 0 R`. -/
theorem iteratedCauchyOp_isDiskCkAlpha
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {R : ℝ} (hR : 0 < R) (μ ν : ℕ) {h : ℂ → ℂ}
    (hh : IsDiskCkAlpha 0 α R h) :
    IsDiskCkAlpha (μ + ν) α R (iteratedCauchyOp R ν μ h) ∧
      EqOn (wirtingerIter (closedBall (0 : ℂ) R) μ ν (iteratedCauchyOp R ν μ h)) h
        (closedBall (0 : ℂ) R) := by
  set D := closedBall (0 : ℂ) R
  induction ν with
  | zero =>
    rw [add_zero]
    induction μ with
    | zero =>
      rw [iteratedCauchyOp_zero_zero, wirtingerIter_zero_zero]
      exact ⟨hh, fun _ _ ↦ rfl⟩
    | succ μ ih =>
      obtain ⟨hu_ck, hu_eq⟩ := ih
      obtain ⟨hnext_ck, hnext_id, _⟩ := conjCauchyGreenOp_isDiskCkAlpha hα hα1 hR hu_ck
      refine ⟨by simpa [iteratedCauchyOp_zero_succ] using hnext_ck, ?_⟩
      intro z hz
      rw [iteratedCauchyOp_zero_succ, hnext_id (μ + 1) 0 (by omega) (by omega) hz,
        Nat.add_sub_cancel]
      exact hu_eq hz
  | succ ν ih =>
    obtain ⟨hu_ck, hu_eq⟩ := ih
    obtain ⟨hnext_ck, hnext_id, _⟩ := cauchyGreenOp_isDiskCkAlpha hα hα1 hR hu_ck
    refine ⟨by simpa [iteratedCauchyOp_succ_left, add_assoc] using hnext_ck, ?_⟩
    intro z hz
    rw [iteratedCauchyOp_succ_left, hnext_id μ (ν + 1) (by omega) (by omega) hz,
      Nat.add_sub_cancel]
    exact hu_eq hz

/-- **Theorem 3.15 (`main.tex:545–558`)**: for `0 < α < 1` and `μ + ν = m`, there exists `C > 0`
independent of `R` and `h` such that for all `0 < R` and `h ∈ C^α(D_R)`,
`‖T^ν T̄^μ h‖^{(m)} ≤ C ‖h‖`. -/
theorem exists_const_diskCkNorm_iteratedCauchyOp_le
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (μ ν m : ℕ) (hm : μ + ν = m) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ h : ℂ → ℂ, IsDiskCkAlpha 0 α R h →
      diskCkNorm m α R (iteratedCauchyOp R ν μ h) ≤ C * diskHolderNorm α R h := by
  subst hm
  induction ν with
  | zero =>
    rw [add_zero]
    induction μ with
    | zero =>
      refine ⟨1, zero_lt_one, fun R _ h _ ↦ ?_⟩
      simp [iteratedCauchyOp_zero_zero, diskCkNorm_zero]
    | succ μ ih =>
      obtain ⟨C₁, hC₁_pos, hC₁⟩ := ih
      obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_const_diskCkNorm_conjCauchyGreenOp_le hα hα1 μ
      refine ⟨C₂ * C₁, mul_pos hC₂_pos hC₁_pos, fun R hR h hh ↦ ?_⟩
      have hu : IsDiskCkAlpha μ α R (iteratedCauchyOp R 0 μ h) := by
        simpa using (iteratedCauchyOp_isDiskCkAlpha hα hα1 hR μ 0 hh).1
      rw [iteratedCauchyOp_zero_succ]
      calc diskCkNorm (μ + 1) α R (conjCauchyGreenOp R (iteratedCauchyOp R 0 μ h))
          ≤ C₂ * diskCkNorm μ α R (iteratedCauchyOp R 0 μ h) := hC₂ R hR _ hu
        _ ≤ C₂ * (C₁ * diskHolderNorm α R h) := mul_le_mul_of_nonneg_left (hC₁ R hR h hh) hC₂_pos.le
        _ = C₂ * C₁ * diskHolderNorm α R h := by ring
  | succ ν ih =>
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := ih
    obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_const_diskCkNorm_cauchyGreenOp_le hα hα1 (μ + ν)
    refine ⟨C₂ * C₁, mul_pos hC₂_pos hC₁_pos, fun R hR h hh ↦ ?_⟩
    have hu : IsDiskCkAlpha (μ + ν) α R (iteratedCauchyOp R ν μ h) :=
      (iteratedCauchyOp_isDiskCkAlpha hα hα1 hR μ ν hh).1
    rw [iteratedCauchyOp_succ_left, ← add_assoc]
    calc diskCkNorm (μ + ν + 1) α R (cauchyGreenOp R (iteratedCauchyOp R ν μ h))
        ≤ C₂ * diskCkNorm (μ + ν) α R (iteratedCauchyOp R ν μ h) := hC₂ R hR _ hu
      _ ≤ C₂ * (C₁ * diskHolderNorm α R h) := mul_le_mul_of_nonneg_left (hC₁ R hR h hh) hC₂_pos.le
      _ = C₂ * C₁ * diskHolderNorm α R h := by ring

end Theorem315

end Papers.arxiv_2206_08314
