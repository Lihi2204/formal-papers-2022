module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2206_08314.BoundaryHolder
public import Papers.arxiv_2206_08314.HolderSpaces
public import Papers.arxiv_2206_08314.PompeiuIntegrals

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.Topology.MetricSpace.Holder

/-!
# Higher-Order Singular Cauchy Operators: Bounds, Differentiation, and Decomposition

This module formalizes the core interior analysis of the higher-order singular Cauchy operators
`^{k+2} T` (`highOrderCauchyOp k R`) from Section 3 of Yifei Pan's paper *On local existence of
solutions for nonlinear systems of Cauchy-Riemann operator of any order in the plane*
(`arXiv:2206.08314v1`), under standard Lean axioms:

- **Integrability, Lemma 3.9, and Continuity**: integrability of the Wirtinger Taylor-subtracted
  singular kernel (`integrableOn_highOrderCauchyOp_integrand`), the `R^α` supremum bound
  (`norm_highOrderCauchyOp_le`, `exists_const_norm_highOrderCauchyOp_le`), and closed-disk
  continuity (`continuousOn_highOrderCauchyOp_closedBall`).
- **Theorem 3.4 (interior differentiability)**: total differentiability of `^{k+2} T f` on
  `ball 0 R` for `f ∈ C^{k+1+α}(D_R)` (`hasFDerivAt_highOrderCauchyOp_ball`) with Wirtinger
  derivatives `∂(^{k+2} T f) = ^{k+3} T f` and `∂̄(^{k+2} T f) = ∂^{k+1} f`
  (`wirtingerDerivOn_highOrderCauchyOp_ball`, `conjWirtingerDerivOn_highOrderCauchyOp_ball`).
- **Lemma 3.11**: inductive boundary-integral decomposition
  `^{k+2} T f = ^2 T(∂^k f) - ∑_{i=1}^k ∂^i S_b(∂^{k-i} f)` on `ball 0 R`
  (`highOrderCauchyOp_eq_sub_sum_conjCauchyBoundaryOp`).

## Source correspondence

- `main.tex` (`arXiv:2206.08314v1`), Section 3:
  Theorem 3.4 proof (lines 339–431), Lemma 3.9 (lines 433–446), and Lemma 3.11 (lines 452–464).
-/

public section

namespace Papers.arxiv_2206_08314

open MeasureTheory Complex Set Metric Filter
open scoped NNReal Real Topology ComplexConjugate

/-! ### 0. Auxiliary Radial Integrals and `IsDiskCkAlpha` Descent -/

section Aux

private theorem integral_ball_norm_sub_rpow_eq {s r : ℝ} (hs : 0 < 2 + s) (hr : 0 ≤ r) (z : ℂ) :
    ∫ ζ in ball z r, ‖ζ - z‖ ^ s = (2 * Real.pi / (2 + s)) * r ^ (2 + s) := by
  have hfin : (Module.finrank ℝ ℂ : ℝ) = 2 := by rw [Complex.finrank_real_complex]; norm_num
  have h := TauCeti.integral_norm_sub_rpow_ball (mu := (volume : Measure ℂ))
    (s := s) (by rw [hfin]; linarith) hr z
  have hrev : (∫ ζ in ball z r, ‖ζ - z‖ ^ s) = ∫ ζ in ball z r, ‖z - ζ‖ ^ s :=
    setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ by rw [norm_sub_rev]
  have hvol : volume.real (ball (0 : ℂ) 1) = Real.pi := by
    simp [Measure.real_def, Complex.volume_ball]
  rw [hrev, h, hfin, hvol]; ring

private theorem integrableOn_norm_sub_rpow_ball_symm {s r : ℝ} (hs : 0 < 2 + s) (z : ℂ) :
    IntegrableOn (fun ζ : ℂ ↦ ‖ζ - z‖ ^ s) (ball z r) := by
  have hfin : (Module.finrank ℝ ℂ : ℝ) = 2 := by rw [Complex.finrank_real_complex]; norm_num
  exact (TauCeti.integrableOn_norm_sub_rpow_ball (mu := (volume : Measure ℂ)) (s := s)
    (by rw [hfin]; linarith) z (R := r)).congr
    (Filter.Eventually.of_forall fun ζ ↦ by dsimp only; rw [norm_sub_rev])

private theorem integral_annulus_norm_sub_rpow_sub_three_le
    {α : ℝ≥0} (hα1 : α < 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (z : ℂ) :
    ∫ ζ in {ζ : ℂ | a ≤ ‖ζ - z‖ ∧ ‖ζ - z‖ ≤ b}, ‖ζ - z‖ ^ ((α : ℝ) - 3) ≤
      (2 * Real.pi / (1 - (α : ℝ))) * a ^ ((α : ℝ) - 1) := by
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα1
  have h1α : 0 < 1 - (α : ℝ) := sub_pos.mpr hα_lt
  let S : Set ℂ := {ζ : ℂ | a ≤ ‖ζ - z‖ ∧ ‖ζ - z‖ ≤ b}
  have hcont : ContinuousOn (fun ζ : ℂ ↦ ‖ζ - z‖ ^ ((α : ℝ) - 3)) S :=
    (continuous_id.sub continuous_const).norm.continuousOn.rpow continuousOn_const
      fun ζ hζ ↦ Or.inl (ha.trans_le hζ.1).ne'
  rw [TauCeti.integral_annulus_eq_integral_circleMap ha.le hab hcont]
  have hinner : ∀ r ∈ uIcc a b,
      r • (∫ θ in (-Real.pi)..Real.pi, ‖circleMap z r θ - z‖ ^ ((α : ℝ) - 3)) =
        (2 * Real.pi) * r ^ ((α : ℝ) - 2) := fun r hr ↦ by
    rw [uIcc_of_le hab] at hr
    have hr_pos : 0 < r := ha.trans_le hr.1
    have hnorm : ∀ θ : ℝ, ‖circleMap z r θ - z‖ = r := fun θ ↦ by
      simp [circleMap, Real.norm_of_nonneg hr_pos.le]
    simp_rw [hnorm]
    rw [intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    calc r * ((Real.pi - -Real.pi) * r ^ ((α : ℝ) - 3))
        = (2 * Real.pi) * (r ^ (1 : ℝ) * r ^ ((α : ℝ) - 3)) := by rw [Real.rpow_one]; ring
      _ = (2 * Real.pi) * r ^ ((α : ℝ) - 2) := by rw [← Real.rpow_add hr_pos]; ring_nf
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul]
  have h0not : (0 : ℝ) ∉ uIcc a b := by rw [uIcc_of_le hab]; intro h0; linarith [h0.1]
  rw [integral_rpow (Or.inr ⟨by linarith, h0not⟩),
    show ((α : ℝ) - 2) + 1 = (α : ℝ) - 1 by ring]
  have heq : (b ^ ((α : ℝ) - 1) - a ^ ((α : ℝ) - 1)) / ((α : ℝ) - 1) =
      (a ^ ((α : ℝ) - 1) - b ^ ((α : ℝ) - 1)) / (1 - (α : ℝ)) := by
    field_simp [(by linarith : (α : ℝ) - 1 ≠ 0), h1α.ne']; ring
  rw [heq]
  have hb_nonneg : 0 ≤ b ^ ((α : ℝ) - 1) := Real.rpow_nonneg (ha.le.trans hab) _
  calc 2 * Real.pi * ((a ^ ((α : ℝ) - 1) - b ^ ((α : ℝ) - 1)) / (1 - (α : ℝ)))
      ≤ 2 * Real.pi * (a ^ ((α : ℝ) - 1) / (1 - (α : ℝ))) := by gcongr; linarith
    _ = (2 * Real.pi / (1 - (α : ℝ))) * a ^ ((α : ℝ) - 1) := by ring

private theorem norm_segment_sub_le {c a b : ℂ} {r t : ℝ} (ha : ‖a - c‖ ≤ r) (hb : ‖b - c‖ ≤ r)
    (ht : t ∈ Icc (0 : ℝ) 1) : ‖a + (t : ℂ) * (b - a) - c‖ ≤ r := by
  rw [show a + (t : ℂ) * (b - a) - c = (1 - t) • (a - c) + t • (b - c) by
    simp only [Complex.real_smul]; push_cast; ring]
  calc ‖(1 - t) • (a - c) + t • (b - c)‖
      ≤ ‖(1 - t) • (a - c)‖ + ‖t • (b - c)‖ := norm_add_le _ _
    _ = (1 - t) * ‖a - c‖ + t * ‖b - c‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
          Real.norm_of_nonneg ht.1]
    _ ≤ (1 - t) * r + t * r := by nlinarith [ht.1, ht.2, ha, hb]
    _ = r := by ring

/-- If `f ∈ C^{k+α}(D_R)` and `i + j + m = k`, then `∂^i ∂̄^j f ∈ C^{m+α}(D_R)`. -/
theorem isDiskCkAlpha_wirtingerIter
    {α : ℝ≥0} {R : ℝ} (hR : 0 < R) {k i j m : ℕ} (hsum : i + j + m = k) {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha k α R f) :
    IsDiskCkAlpha m α R (wirtingerIter (closedBall (0 : ℂ) R) i j f) := by
  rcases isDiskCkAlpha_iff.mp hf with ⟨hcd, hhol⟩
  refine isDiskCkAlpha_iff.mpr ⟨?_, fun p q hpq ↦ ?_⟩
  · have h1 := contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := k) (i := i)
      (j := j) hcd (by omega)
    rwa [show k - (i + j) = m by omega] at h1
  · have hcomp := wirtingerIter_wirtingerIter hR (i₁ := p) (j₁ := q) (i₂ := i) (j₂ := j)
      (by rwa [show p + q + i + j = k by omega])
    exact (memHolder_domRestrict_congr hcomp).mpr (hhol (p + i) (q + j) (by omega))

/-- For `0 < R` and `α ≤ 1`, `C^{k+1+α}(D_R)` embeds into `C^{k+α}(D_R)`. -/
theorem isDiskCkAlpha_of_succ
    {α : ℝ≥0} (hα1 : α ≤ 1) {R : ℝ} (hR : 0 < R) {k : ℕ} {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha (k + 1) α R f) :
    IsDiskCkAlpha k α R f := by
  have hα_le : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  rcases isDiskCkAlpha_iff.mp hf with ⟨hcd, _⟩
  have hu := uniqueDiffOn_closedBall_zero hR
  refine isDiskCkAlpha_iff.mpr ⟨hcd.of_le (by norm_cast; omega), fun i j hij ↦ ?_⟩
  have hg_cd : ContDiffOn ℝ 1 (wirtingerIter (closedBall (0 : ℂ) R) i j f)
      (closedBall (0 : ℂ) R) := by
    have h1 := contDiffOn_wirtingerIter hu (m := k + 1) (i := i) (j := j) hcd (by omega)
    rwa [show k + 1 - (i + j) = 1 by omega] at h1
  have hfd_cont : ContinuousOn
      (fderivWithin ℝ (wirtingerIter (closedBall (0 : ℂ) R) i j f) (closedBall (0 : ℂ) R))
      (closedBall (0 : ℂ) R) := by
    have h := hg_cd
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderivWithin hu] at h
    simpa [Nat.cast_zero, contDiffOn_zero] using h.2.2
  obtain ⟨M₀, hM₀⟩ :=
    ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn hfd_cont.norm).bddAbove
  set M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hfd_bd : ∀ ζ ∈ closedBall (0 : ℂ) R,
      ‖fderivWithin ℝ (wirtingerIter (closedBall (0 : ℂ) R) i j f)
        (closedBall (0 : ℂ) R) ζ‖ ≤ M :=
    fun ζ hζ ↦ (hM₀ ⟨ζ, hζ, rfl⟩).trans (le_max_left _ _)
  let C : ℝ≥0 := ⟨M * (2 * R) ^ (1 - (α : ℝ)), mul_nonneg hM (Real.rpow_nonneg (by linarith) _)⟩
  have hhol : HolderOnWith C α (wirtingerIter (closedBall (0 : ℂ) R) i j f)
      (closedBall (0 : ℂ) R) := by
    refine HolderOnWith.of_dist_le fun z hz w hw ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hlip : ‖wirtingerIter (closedBall (0 : ℂ) R) i j f z -
        wirtingerIter (closedBall (0 : ℂ) R) i j f w‖ ≤ M * ‖z - w‖ := by
      simpa using (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_fderivWithin_le
        (hg_cd.differentiableOn one_ne_zero) hfd_bd hw hz
    have hzw_le : ‖z - w‖ ≤ 2 * R := by
      have hz' : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
      have hw' : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hw
      linarith [norm_sub_le z w]
    have hpow : ‖z - w‖ ≤ (2 * R) ^ (1 - (α : ℝ)) * ‖z - w‖ ^ (α : ℝ) := by
      by_cases h0 : z = w
      · subst h0; simp only [sub_self, norm_zero]
        exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg le_rfl _)
      · have hp : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
        calc ‖z - w‖ = ‖z - w‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ = ‖z - w‖ ^ (1 - (α : ℝ)) * ‖z - w‖ ^ (α : ℝ) := by
              rw [← Real.rpow_add hp, sub_add_cancel]
          _ ≤ (2 * R) ^ (1 - (α : ℝ)) * ‖z - w‖ ^ (α : ℝ) := by gcongr
    calc _ ≤ M * ‖z - w‖ := hlip
      _ ≤ M * ((2 * R) ^ (1 - (α : ℝ)) * ‖z - w‖ ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow hM
      _ = (C : ℝ) * ‖z - w‖ ^ (α : ℝ) := by
          change M * ((2 * R) ^ (1 - (α : ℝ)) * ‖z - w‖ ^ (α : ℝ)) =
            (M * (2 * R) ^ (1 - (α : ℝ))) * ‖z - w‖ ^ (α : ℝ)
          ring
  exact ⟨C, HolderWith.restrict_iff.mpr hhol⟩

end Aux

/-! ### 1. Integrability, Lemma 3.9, and Continuity of `^{k+2} T f` -/

section Lemma39AndContinuity

private theorem continuous_finset_sum_complex {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem continuousOn_finset_sum_complex {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ}
    {t : Set ℂ} (hg : ∀ i ∈ s, ContinuousOn (g i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, g i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem continuous_wirtingerTaylor_left (s : Set ℂ) (k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    Continuous (fun ζ : ℂ ↦ wirtingerTaylor s k f ζ z) := by
  simp_rw [wirtingerTaylor_apply]
  refine continuous_finset_sum_complex _ fun l _ ↦ continuous_finset_sum_complex _ fun i _ ↦ ?_
  exact (continuous_const.mul ((continuous_id.sub continuous_const).pow i)).mul
    ((Complex.conjCLE.continuous.comp (continuous_id.sub continuous_const)).pow (l - i))

private theorem continuousOn_wirtingerTaylor_right
    {R : ℝ} (hR : 0 < R) {k : ℕ} {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ k f (closedBall (0 : ℂ) R)) (ζ : ℂ) :
    ContinuousOn (fun z : ℂ ↦ wirtingerTaylor (closedBall (0 : ℂ) R) k f ζ z)
      (closedBall (0 : ℂ) R) := by
  simp_rw [wirtingerTaylor_apply]
  refine continuousOn_finset_sum_complex _ fun l hl ↦
    continuousOn_finset_sum_complex _ fun i hi ↦ ?_
  have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hwc : ContinuousOn (wirtingerIter (closedBall (0 : ℂ) R) i (l - i) f)
      (closedBall (0 : ℂ) R) :=
    (contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := k) (i := i) (j := l - i)
      hf (by omega)).continuousOn
  exact ((continuousOn_const.mul hwc).mul ((continuousOn_const.sub continuousOn_id).pow i)).mul
    ((Complex.conjCLE.continuous.continuousOn.comp (continuousOn_const.sub continuousOn_id)
      (mapsTo_univ _ _)).pow (l - i))

private theorem integrableOn_taylor_rem_div
    {α : ℝ≥0} {R : ℝ} (hR : 0 < R) {k m : ℕ} (hm : 1 ≤ m)
    (hs : 0 < 2 + ((k : ℝ) + (α : ℝ) - (m : ℝ)))
    {f : ℂ → ℂ} (hf : IsDiskCkAlpha k α R f) {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) R) :
    IntegrableOn
      (fun ζ : ℂ ↦ (f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) k f ζ u) / (ζ - u) ^ m)
      (ball (0 : ℂ) R) := by
  have hf_cont : ContinuousOn f (closedBall (0 : ℂ) R) := (isDiskCkAlpha_iff.mp hf).1.continuousOn
  set S : ℝ := ∑ i ∈ Finset.range (k + 1),
    holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ holderSeminorm_nonneg α R _
  have hsub : ball (0 : ℂ) R ⊆ ball u (2 * R) := fun ζ hζ ↦ by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖ζ‖ < R := by simpa [mem_ball, dist_zero_right] using hζ
    have h2 : ‖u‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hu
    linarith [norm_sub_le ζ u]
  have hdom : IntegrableOn
      (fun ζ : ℂ ↦ S * ‖ζ - u‖ ^ ((k : ℝ) + (α : ℝ) - (m : ℝ))) (ball (0 : ℂ) R) :=
    ((integrableOn_norm_sub_rpow_ball_symm hs u (r := 2 * R)).mono_set hsub).const_mul S
  refine hdom.mono' ?_ ?_
  · exact (((hf_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball).sub
      ((continuous_wirtingerTaylor_left _ k f u).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self)).div₀
      (((continuous_id.sub continuous_const).pow m).aestronglyMeasurable)
  · rw [ae_restrict_iff' measurableSet_ball]
    refine Filter.Eventually.of_forall fun ζ hζ ↦ ?_
    by_cases hζu : ζ = u
    · subst hζu
      simp only [sub_self, zero_pow (by omega : m ≠ 0), div_zero, norm_zero]
      exact mul_nonneg hS (Real.rpow_nonneg (le_refl (0 : ℝ)) _)
    · have hp : 0 < ‖ζ - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζu)
      rw [norm_div, norm_pow]
      calc ‖f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) k f ζ u‖ / ‖ζ - u‖ ^ m
          ≤ (S * ‖ζ - u‖ ^ ((k : ℝ) + (α : ℝ))) / ‖ζ - u‖ ^ m := by
            gcongr; exact wirtingerTaylor_remainder_le hR hf hu (ball_subset_closedBall hζ)
        _ = S * ‖ζ - u‖ ^ ((k : ℝ) + (α : ℝ) - (m : ℝ)) := by
            rw [← Real.rpow_natCast ‖ζ - u‖ m, mul_div_assoc, ← Real.rpow_sub hp]

private theorem norm_integral_taylor_rem_subset_ball_le
    {α : ℝ≥0} {R : ℝ} (hR : 0 < R) {k m : ℕ} (hm : 1 ≤ m)
    (hs : 0 < 2 + ((k : ℝ) + (α : ℝ) - (m : ℝ)))
    {f : ℂ → ℂ} (hf : IsDiskCkAlpha k α R f) {A : Set ℂ} (hA_meas : MeasurableSet A)
    (hA_subR : A ⊆ ball (0 : ℂ) R) {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) R)
    {r : ℝ} (hr : 0 ≤ r) (hA_subr : A ⊆ ball u r) {M : ℝ}
    (hM : (∑ i ∈ Finset.range (k + 1),
      holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f)) ≤ M) :
    ‖∫ ζ in A, (f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) k f ζ u) / (ζ - u) ^ m‖ ≤
      M * (2 * Real.pi / (2 + ((k : ℝ) + (α : ℝ) - (m : ℝ)))) *
        r ^ (2 + ((k : ℝ) + (α : ℝ) - (m : ℝ))) := by
  set d : ℝ := (k : ℝ) + (α : ℝ) - (m : ℝ)
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun i _ ↦ holderSeminorm_nonneg α R _).trans hM
  have hint_r : IntegrableOn (fun ζ : ℂ ↦ M * ‖ζ - u‖ ^ d) (ball u r) :=
    (integrableOn_norm_sub_rpow_ball_symm hs u (r := r)).const_mul M
  calc ‖∫ ζ in A, (f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) k f ζ u) / (ζ - u) ^ m‖
      ≤ ∫ ζ in A, ‖(f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) k f ζ u) / (ζ - u) ^ m‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ζ in A, M * ‖ζ - u‖ ^ d := by
        refine setIntegral_mono_on
          (((integrableOn_taylor_rem_div hR hm hs hf hu).mono_set hA_subR).norm)
          (hint_r.mono_set hA_subr) hA_meas fun ζ hζ ↦ ?_
        by_cases hζu : ζ = u
        · subst hζu
          simp only [sub_self, zero_pow (by omega : m ≠ 0), div_zero, norm_zero]
          exact mul_nonneg hM0 (Real.rpow_nonneg (le_refl (0 : ℝ)) _)
        · have hp : 0 < ‖ζ - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζu)
          rw [norm_div, norm_pow]
          calc ‖f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) k f ζ u‖ / ‖ζ - u‖ ^ m
              ≤ (M * ‖ζ - u‖ ^ ((k : ℝ) + (α : ℝ))) / ‖ζ - u‖ ^ m := by
                gcongr
                exact (wirtingerTaylor_remainder_le hR hf hu
                  (ball_subset_closedBall (hA_subR hζ))).trans
                  (mul_le_mul_of_nonneg_right hM (by positivity))
            _ = M * ‖ζ - u‖ ^ d := by
                rw [← Real.rpow_natCast ‖ζ - u‖ m, mul_div_assoc, ← Real.rpow_sub hp]
    _ ≤ ∫ ζ in ball u r, M * ‖ζ - u‖ ^ d :=
        setIntegral_mono_set hint_r
          (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hM0 (Real.rpow_nonneg (norm_nonneg _) _))
          hA_subr.eventuallySubset
    _ = M * (2 * Real.pi / (2 + d)) * r ^ (2 + d) := by
        rw [integral_const_mul, integral_ball_norm_sub_rpow_eq hs hr u]; ring

/-- Integrability of the singular integrand `(f ζ - P_k(ζ, z)) / (ζ - z)^{k+2}` on `ball 0 R`
for `f ∈ C^{k+α}(D_R)`, `0 < α`, `0 < R`, and `z ∈ closedBall 0 R`. -/
theorem integrableOn_highOrderCauchyOp_integrand
    {α : ℝ≥0} (hα : 0 < α) {R : ℝ} (hR : 0 < R) {k : ℕ} {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha k α R f) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    IntegrableOn
      (fun ζ : ℂ ↦ (f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) k f ζ z) / (ζ - z) ^ (k + 2))
      (ball (0 : ℂ) R) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  exact integrableOn_taylor_rem_div hR (by omega : 1 ≤ k + 2) (by push_cast; linarith) hf hz

/-- **Lemma 3.9 (`main.tex:433–437`, explicit constant)**: for `0 < α`, `0 < R`,
`f ∈ C^{k+α}(D_R)`, and `z ∈ closedBall 0 R`,
`‖^{k+2} T f(z)‖ ≤ (2 (k+1)! / α) (2 R)^α ∑_{i=0}^k H_α[∂^i ∂̄^{k-i} f]`. -/
theorem norm_highOrderCauchyOp_le
    {α : ℝ≥0} (hα : 0 < α) {R : ℝ} (hR : 0 < R) {k : ℕ} {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha k α R f) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖highOrderCauchyOp k R f z‖ ≤
      (2 * ((k + 1).factorial : ℝ) / (α : ℝ)) * (2 * R) ^ (α : ℝ) *
        ∑ i ∈ Finset.range (k + 1),
          holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hsub : ball (0 : ℂ) R ⊆ ball z (2 * R) := fun ζ hζ ↦ by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖ζ‖ < R := by simpa [mem_ball, dist_zero_right] using hζ
    have h2 : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
    linarith [norm_sub_le ζ z]
  have hbd := norm_integral_taylor_rem_subset_ball_le hR (m := k + 2) (by omega)
    (by push_cast; linarith) hf measurableSet_ball Subset.rfl hz (by linarith) hsub le_rfl
  rw [show 2 + ((k : ℝ) + (α : ℝ) - ((k + 2 : ℕ) : ℝ)) = (α : ℝ) by push_cast; ring] at hbd
  rw [highOrderCauchyOp_apply, norm_mul, norm_neg, norm_div, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc ((k + 1).factorial : ℝ) / Real.pi *
        ‖∫ ζ in ball (0 : ℂ) R,
          (f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) k f ζ z) / (ζ - z) ^ (k + 2)‖
      ≤ ((k + 1).factorial : ℝ) / Real.pi *
        ((∑ i ∈ Finset.range (k + 1),
            holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f)) *
          (2 * Real.pi / (α : ℝ)) * (2 * R) ^ (α : ℝ)) := by gcongr
    _ = (2 * ((k + 1).factorial : ℝ) / (α : ℝ)) * (2 * R) ^ (α : ℝ) *
        ∑ i ∈ Finset.range (k + 1),
          holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f) := by
        field_simp [hpi]

/-- **Lemma 3.9 (`main.tex:433–437`, existential `R`-independent constant)**: for `0 < α` and
`k : ℕ`, there exists `C > 0` independent of `R` and `f` such that for all `0 < R`,
`f ∈ C^{k+α}(D_R)`, and `z ∈ closedBall 0 R`,
`‖^{k+2} T f(z)‖ ≤ C R^α ∑_{i=0}^k H_α[∂^i ∂̄^{k-i} f]`. -/
theorem exists_const_norm_highOrderCauchyOp_le
    {α : ℝ≥0} (hα : 0 < α) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : ℂ → ℂ, IsDiskCkAlpha k α R f →
      ∀ z ∈ closedBall (0 : ℂ) R,
        ‖highOrderCauchyOp k R f z‖ ≤
          C * R ^ (α : ℝ) *
            ∑ i ∈ Finset.range (k + 1),
              holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  refine ⟨(2 * ((k + 1).factorial : ℝ) / (α : ℝ)) * 2 ^ (α : ℝ), by positivity,
    fun R hR f hf z hz ↦ ?_⟩
  have h := norm_highOrderCauchyOp_le hα hR hf hz
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le] at h
  linarith [h]

/-- For `0 < α`, `0 < R`, and `f ∈ C^{k+α}(D_R)`, `highOrderCauchyOp k R f` is continuous on
`closedBall 0 R`. -/
theorem continuousOn_highOrderCauchyOp_closedBall
    {α : ℝ≥0} (hα : 0 < α) {R : ℝ} (hR : 0 < R) {k : ℕ} {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha k α R f) :
    ContinuousOn (highOrderCauchyOp k R f) (closedBall (0 : ℂ) R) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hf_cd : ContDiffOn ℝ k f (closedBall (0 : ℂ) R) := (isDiskCkAlpha_iff.mp hf).1
  set H : ℝ := ∑ i ∈ Finset.range (k + 1),
    holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f)
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ ↦ holderSeminorm_nonneg α R _
  set c_fac : ℝ := ((k + 1).factorial : ℝ)
  have hcfac_pos : 0 < c_fac := Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  intro z hz
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  set K : ℝ := c_fac * (H + 1) * (2 / (α : ℝ)) * (2 ^ (α : ℝ) + 3 ^ (α : ℝ))
  have hK_pos : 0 < K := by positivity
  set δ : ℝ := (ε / (4 * K)) ^ ((α : ℝ)⁻¹)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδα : K * δ ^ (α : ℝ) = ε / 4 := by
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
    field_simp [hK_pos.ne']
  let A : Set ℂ := ball (0 : ℂ) R ∩ ball z (2 * δ)
  let B : Set ℂ := ball (0 : ℂ) R \ ball z (2 * δ)
  have hA_meas : MeasurableSet A := measurableSet_ball.inter measurableSet_ball
  have hB_meas : MeasurableSet B := measurableSet_ball.diff measurableSet_ball
  let K_int : ℂ → ℂ → ℂ := fun u ζ ↦
    (f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) k f ζ u) / (ζ - u) ^ (k + 2)
  have hB_lim : Tendsto (fun w : ℂ ↦ ∫ ζ in B, K_int w ζ)
      (𝓝[closedBall (0 : ℂ) R] z) (𝓝 (∫ ζ in B, K_int z ζ)) := by
    have hB_fin : volume B ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (H + 1) * (2 * R) ^ ((k : ℝ) + (α : ℝ)) / δ ^ (k + 2))
      ?_ ?_ (integrableOn_const hB_fin) ?_
    · filter_upwards [eventually_nhdsWithin_of_forall fun _ h ↦ h] with w hw
      exact ((integrableOn_highOrderCauchyOp_integrand hα hR hf hw).mono_set
        sdiff_subset).aestronglyMeasurable
    · filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)),
        self_mem_nhdsWithin] with w hw_b hw_cl
      rw [ae_restrict_iff' hB_meas]
      refine Filter.Eventually.of_forall fun ζ hζ ↦ ?_
      have hζw_ge : δ ≤ ‖ζ - w‖ := by
        have h1 : 2 * δ ≤ ‖ζ - z‖ := by simpa [B, mem_ball, dist_eq_norm] using hζ.2
        have h2 : ‖w - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw_b
        have htri := norm_add_le (ζ - w) (w - z)
        rw [show (ζ - w) + (w - z) = ζ - z by ring] at htri; linarith
      have hζw_le : ‖ζ - w‖ ≤ 2 * R := by
        have h1 : ‖ζ‖ < R := by simpa [B, mem_ball, dist_zero_right] using hζ.1
        have h2 : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hw_cl
        linarith [norm_sub_le ζ w]
      dsimp only [K_int]; rw [norm_div, norm_pow]
      calc ‖f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) k f ζ w‖ / ‖ζ - w‖ ^ (k + 2)
          ≤ (H * ‖ζ - w‖ ^ ((k : ℝ) + (α : ℝ))) / ‖ζ - w‖ ^ (k + 2) := by
            gcongr; exact wirtingerTaylor_remainder_le hR hf hw_cl (ball_subset_closedBall hζ.1)
        _ ≤ ((H + 1) * (2 * R) ^ ((k : ℝ) + (α : ℝ))) / δ ^ (k + 2) := by gcongr; linarith
    · rw [ae_restrict_iff' hB_meas]
      refine Filter.Eventually.of_forall fun ζ hζ ↦ ?_
      have hζz_ne : ζ - z ≠ 0 := norm_ne_zero_iff.mp (by
        have h1 : 2 * δ ≤ ‖ζ - z‖ := by simpa [B, mem_ball, dist_eq_norm] using hζ.2
        linarith)
      have hP := (continuousOn_wirtingerTaylor_right hR hf_cd ζ z hz).tendsto
      exact (tendsto_const_nhds.sub hP).div
        ((tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).pow (k + 2))
        (pow_ne_zero (k + 2) hζz_ne)
  have hB_ev := (Metric.tendsto_nhds.mp hB_lim) (Real.pi / c_fac * (ε / 2)) (by positivity)
  filter_upwards [hB_ev, nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)),
    self_mem_nhdsWithin] with w hBw hw_b hw_cl
  rw [dist_eq_norm, highOrderCauchyOp_apply, highOrderCauchyOp_apply, ← mul_sub,
    norm_mul, norm_neg, norm_div, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hsplit : ∀ {u : ℂ}, u ∈ closedBall (0 : ℂ) R →
      ∫ ζ in ball (0 : ℂ) R, K_int u ζ = (∫ ζ in A, K_int u ζ) + ∫ ζ in B, K_int u ζ :=
    fun hu ↦ by
      have hi := integrableOn_highOrderCauchyOp_integrand hα hR hf hu
      rw [(Set.inter_union_sdiff (ball (0 : ℂ) R) (ball z (2 * δ))).symm,
        setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right) hB_meas
          (hi.mono_set inter_subset_left) (hi.mono_set sdiff_subset)]
  have hA_sub_w : A ⊆ ball w (3 * δ) := fun ζ hζ ↦ by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖ζ - z‖ < 2 * δ := by simpa [A, mem_ball, dist_eq_norm] using hζ.2
    have h2 : ‖w - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw_b
    have htri := norm_add_le (ζ - z) (z - w)
    rw [show (ζ - z) + (z - w) = ζ - w by ring, norm_sub_rev z w] at htri; linarith
  have hexp : 2 + ((k : ℝ) + (α : ℝ) - ((k + 2 : ℕ) : ℝ)) = (α : ℝ) := by push_cast; ring
  have hAw : ‖∫ ζ in A, K_int w ζ‖ ≤ (H + 1) * (2 * Real.pi / (α : ℝ)) * (3 * δ) ^ (α : ℝ) := by
    have h := norm_integral_taylor_rem_subset_ball_le hR (m := k + 2) (by omega)
      (by linarith [hexp]) hf hA_meas inter_subset_left hw_cl (by positivity) hA_sub_w
      (by linarith : H ≤ H + 1)
    rwa [hexp] at h
  have hAz : ‖∫ ζ in A, K_int z ζ‖ ≤ (H + 1) * (2 * Real.pi / (α : ℝ)) * (2 * δ) ^ (α : ℝ) := by
    have h := norm_integral_taylor_rem_subset_ball_le hR (m := k + 2) (by omega)
      (by linarith [hexp]) hf hA_meas inter_subset_left hz (by positivity) inter_subset_right
      (by linarith : H ≤ H + 1)
    rwa [hexp] at h
  have hdiff_tri : ‖(∫ ζ in ball (0 : ℂ) R, K_int w ζ) - ∫ ζ in ball (0 : ℂ) R, K_int z ζ‖ ≤
      ‖∫ ζ in A, K_int w ζ‖ + ‖∫ ζ in A, K_int z ζ‖ +
        ‖(∫ ζ in B, K_int w ζ) - ∫ ζ in B, K_int z ζ‖ := by
    rw [hsplit hw_cl, hsplit hz,
      show (∫ ζ in A, K_int w ζ) + (∫ ζ in B, K_int w ζ) -
          ((∫ ζ in A, K_int z ζ) + ∫ ζ in B, K_int z ζ) =
        ((∫ ζ in A, K_int w ζ) - ∫ ζ in A, K_int z ζ) +
          ((∫ ζ in B, K_int w ζ) - ∫ ζ in B, K_int z ζ) by ring]
    linarith [norm_add_le ((∫ ζ in A, K_int w ζ) - ∫ ζ in A, K_int z ζ)
      ((∫ ζ in B, K_int w ζ) - ∫ ζ in B, K_int z ζ),
      norm_sub_le (∫ ζ in A, K_int w ζ) (∫ ζ in A, K_int z ζ)]
  have hB_lt : ‖(∫ ζ in B, K_int w ζ) - ∫ ζ in B, K_int z ζ‖ < Real.pi / c_fac * (ε / 2) := by
    simpa [dist_eq_norm] using hBw
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hA_sum : c_fac / Real.pi *
      ((H + 1) * (2 * Real.pi / (α : ℝ)) * (3 * δ) ^ (α : ℝ) +
       (H + 1) * (2 * Real.pi / (α : ℝ)) * (2 * δ) ^ (α : ℝ)) = ε / 4 := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hδ_pos.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hδ_pos.le, ← hδα]
    simp only [K]; field_simp [hpi, hα_pos.ne']; ring
  have hB_mul : c_fac / Real.pi * (Real.pi / c_fac * (ε / 2)) = ε / 2 := by
    field_simp [hpi, hcfac_pos.ne']
  have hsum_lt : ‖(∫ ζ in ball (0 : ℂ) R, K_int w ζ) - ∫ ζ in ball (0 : ℂ) R, K_int z ζ‖ <
      (H + 1) * (2 * Real.pi / (α : ℝ)) * (3 * δ) ^ (α : ℝ) +
      (H + 1) * (2 * Real.pi / (α : ℝ)) * (2 * δ) ^ (α : ℝ) + Real.pi / c_fac * (ε / 2) := by
    linarith
  calc c_fac / Real.pi *
        ‖(∫ ζ in ball (0 : ℂ) R, K_int w ζ) - ∫ ζ in ball (0 : ℂ) R, K_int z ζ‖
      < c_fac / Real.pi *
          ((H + 1) * (2 * Real.pi / (α : ℝ)) * (3 * δ) ^ (α : ℝ) +
           (H + 1) * (2 * Real.pi / (α : ℝ)) * (2 * δ) ^ (α : ℝ) +
           Real.pi / c_fac * (ε / 2)) :=
        mul_lt_mul_of_pos_left hsum_lt (div_pos hcfac_pos Real.pi_pos)
    _ = ε / 4 + ε / 2 := by rw [mul_add, hA_sum, hB_mul]
    _ < ε := by linarith

end Lemma39AndContinuity

/-! ### 2. Theorem 3.4: Interior Differentiability of `^{k+2} T f` -/

section Theorem34Interior

/-- Inner-disk evaluation (`main.tex:351–363`): splitting `f - P_k` into the homogeneous degree
`k + 1` Taylor terms and the remainder `f - P_{k+1}` on `ball c ρ ⊆ ball 0 R`. -/
private theorem inner_disk_highOrder_decomp
    {α : ℝ≥0} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) {c u : ℂ}
    (hsub : ball c ρ ⊆ ball (0 : ℂ) R) (hu : u ∈ ball c ρ)
    {k : ℕ} {f : ℂ → ℂ} (hf : IsDiskCkAlpha (k + 1) α R f) :
    -(((k + 1).factorial : ℂ) / (Real.pi : ℂ)) *
        ∫ ζ in ball c ρ,
          (f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) k f ζ u) / (ζ - u) ^ (k + 2) =
      wirtingerIter (closedBall (0 : ℂ) R) (k + 1) 0 f u * conj (u - c) +
        -(((k + 1).factorial : ℂ) / (Real.pi : ℂ)) *
          ∫ ζ in ball c ρ,
            (f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) (k + 1) f ζ u) / (ζ - u) ^ (k + 2) := by
  set D := closedBall (0 : ℂ) R
  have huD : u ∈ D := ball_subset_closedBall (hsub hu)
  let term : ℕ → ℂ → ℂ := fun i ζ ↦
    (((Nat.factorial i * Nat.factorial (k + 1 - i) : ℕ) : ℂ)⁻¹) *
      wirtingerIter D i (k + 1 - i) f u * (ζ - u) ^ i * (conj (ζ - u)) ^ (k + 1 - i) /
      (ζ - u) ^ (k + 2)
  have hterm_int : ∀ i ∈ Finset.range (k + 2), IntegrableOn (term i) (ball c ρ) := fun i hi ↦ by
    have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    set C₀ : ℝ := ‖(((Nat.factorial i * Nat.factorial (k + 1 - i) : ℕ) : ℂ)⁻¹) *
      wirtingerIter D i (k + 1 - i) f u‖
    have hker : IntegrableOn (fun ζ : ℂ ↦ C₀ * ‖(u - ζ)⁻¹‖) (ball c ρ) :=
      (((Complex.locallyIntegrable_sub_inv u).integrableOn_isCompact
        (isCompact_closedBall c ρ)).mono_set ball_subset_closedBall).norm.const_mul C₀
    refine hker.mono' ?_ (Filter.Eventually.of_forall fun ζ ↦ ?_)
    · have hc : Continuous (fun ζ : ℂ ↦
          (((Nat.factorial i * Nat.factorial (k + 1 - i) : ℕ) : ℂ)⁻¹) *
            wirtingerIter D i (k + 1 - i) f u * (ζ - u) ^ i *
            (conj (ζ - u)) ^ (k + 1 - i)) :=
        (continuous_const.mul ((continuous_id.sub continuous_const).pow i)).mul
          ((Complex.conjCLE.continuous.comp (continuous_id.sub continuous_const)).pow (k + 1 - i))
      exact (hc.aestronglyMeasurable.mono_measure Measure.restrict_le_self).div₀
        (((continuous_id.sub continuous_const).pow (k + 2)).aestronglyMeasurable)
    · dsimp only [term]
      by_cases hζu : ζ = u
      · subst hζu; simp
      · have hp : 0 < ‖ζ - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζu)
        rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_conj,
          norm_inv, norm_sub_rev u ζ]
        have hpow : ‖ζ - u‖ ^ i * ‖ζ - u‖ ^ (k + 1 - i) / ‖ζ - u‖ ^ (k + 2) = ‖ζ - u‖⁻¹ := by
          rw [← pow_add, show i + (k + 1 - i) = k + 1 by omega,
            show k + 2 = (k + 1) + 1 by omega, pow_succ ‖ζ - u‖ (k + 1), div_mul_eq_div_div,
            div_self (pow_ne_zero _ hp.ne'), one_div]
        exact le_of_eq <| calc
          C₀ * ‖ζ - u‖ ^ i * ‖ζ - u‖ ^ (k + 1 - i) / ‖ζ - u‖ ^ (k + 2)
              = C₀ * (‖ζ - u‖ ^ i * ‖ζ - u‖ ^ (k + 1 - i) / ‖ζ - u‖ ^ (k + 2)) := by ring
            _ = C₀ * ‖ζ - u‖⁻¹ := by rw [hpow]
  have hrem_int : IntegrableOn
      (fun ζ : ℂ ↦ (f ζ - wirtingerTaylor D (k + 1) f ζ u) / (ζ - u) ^ (k + 2)) (ball c ρ) :=
    (integrableOn_taylor_rem_div hR (k := k + 1) (m := k + 2) (by omega)
      (by push_cast; linarith [NNReal.coe_nonneg α]) hf huD).mono_set hsub
  have hsplit_pt : ∀ ζ : ℂ,
      (f ζ - wirtingerTaylor D k f ζ u) / (ζ - u) ^ (k + 2) =
        (∑ i ∈ Finset.range (k + 2), term i ζ) +
          (f ζ - wirtingerTaylor D (k + 1) f ζ u) / (ζ - u) ^ (k + 2) := fun ζ ↦ by
    rw [wirtingerTaylor_succ, sub_add_eq_sub_sub, sub_div, sub_div, Finset.sum_div]
    simp only [term]; ring
  have hint_sum : ∫ ζ in ball c ρ, (∑ i ∈ Finset.range (k + 2), term i ζ) =
      -(((k + 1).factorial : ℂ)⁻¹) * (Real.pi : ℂ) * wirtingerIter D (k + 1) 0 f u *
        conj (u - c) := by
    rw [integral_finsetSum _ hterm_int, Finset.sum_eq_single (k + 1)]
    · have hterm_top : ∀ ζ : ℂ,
          term (k + 1) ζ = (((k + 1).factorial : ℂ)⁻¹ * wirtingerIter D (k + 1) 0 f u) *
            ((conj (ζ - c)) ^ 0 / (ζ - u)) := fun ζ ↦ by
        simp only [term, Nat.sub_self, Nat.factorial_zero, mul_one, pow_zero]
        by_cases hζu : ζ = u
        · subst hζu; simp
        · have hne : ζ - u ≠ 0 := sub_ne_zero.mpr hζu
          rw [show k + 2 = (k + 1) + 1 by omega, pow_succ (ζ - u) (k + 1), div_mul_eq_div_div,
            mul_div_cancel_right₀ _ (pow_ne_zero _ hne)]
          ring
      simp_rw [hterm_top]
      rw [integral_const_mul, integral_conj_sub_pow_div_sub_ball hρ hu 0]
      simp only [zero_add, Nat.cast_one, div_one, pow_one]; ring
    · intro i hi hne
      have hik : i < k + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      have hterm_i : ∀ ζ : ℂ,
          term i ζ = ((((Nat.factorial i * Nat.factorial (k + 1 - i) : ℕ) : ℂ)⁻¹) *
            wirtingerIter D i (k + 1 - i) f u) *
            ((conj (ζ - u)) ^ (k + 1 - i) / (ζ - u) ^ (k + 1 - i + 1)) := fun ζ ↦ by
        simp only [term]
        by_cases hζu : ζ = u
        · subst hζu
          simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
            not_false_eq_true, zero_pow, div_zero, one_ne_zero, mul_zero]
        · have hzu : ζ - u ≠ 0 := sub_ne_zero.mpr hζu
          have hexp : (ζ - u) ^ (k + 2) = (ζ - u) ^ i * (ζ - u) ^ (k + 1 - i + 1) := by
            rw [← pow_add, show i + (k + 1 - i + 1) = k + 2 by omega]
          rw [hexp]; field_simp [hzu]
      simp_rw [hterm_i]
      rw [integral_const_mul,
        integral_conj_sub_pow_div_sub_pow_succ_ball hρ hu (by omega : 1 ≤ k + 1 - i), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  have hcongr : (∫ ζ in ball c ρ, (f ζ - wirtingerTaylor D k f ζ u) / (ζ - u) ^ (k + 2)) =
      (∫ ζ in ball c ρ, ∑ i ∈ Finset.range (k + 2), term i ζ) +
        ∫ ζ in ball c ρ, (f ζ - wirtingerTaylor D (k + 1) f ζ u) / (ζ - u) ^ (k + 2) := by
    simp_rw [hsplit_pt]
    exact integral_add (integrable_finsetSum _ hterm_int) hrem_int
  rw [hcongr, mul_add, hint_sum]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfac : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  congr 1; field_simp [hpi, hfac]

private theorem integrableOn_div_pow_sdiff
    {R ρ : ℝ} (hρ : 0 < ρ) {c u : ℂ} (hu : ‖u - c‖ ≤ ρ / 2)
    {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall (0 : ℂ) R)) (m : ℕ) :
    IntegrableOn (fun ζ : ℂ ↦ f ζ / (ζ - u) ^ m) (ball (0 : ℂ) R \ ball c ρ) := by
  let U : Set ℂ := ball (0 : ℂ) R \ ball c ρ
  have hU_meas : MeasurableSet U := measurableSet_ball.diff measurableSet_ball
  have hU_fin : volume U ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn hf.norm).bddAbove
  set M : ℝ := max M₀ 0
  refine (integrableOn_const (C := M / (ρ / 2) ^ m) hU_fin).mono' ?_ ?_
  · exact (((hf.mono (sdiff_subset.trans ball_subset_closedBall)).aestronglyMeasurable
      hU_meas).div₀ (((continuous_id.sub continuous_const).pow m).aestronglyMeasurable))
  · rw [ae_restrict_iff' hU_meas]
    refine Filter.Eventually.of_forall fun ζ hζ ↦ ?_
    have hζc : ρ ≤ ‖ζ - c‖ := not_lt.mp (by simpa [U, mem_ball, dist_eq_norm] using hζ.2)
    have hζu : ρ / 2 ≤ ‖ζ - u‖ := by
      have htri := norm_add_le (ζ - u) (u - c)
      rw [show (ζ - u) + (u - c) = ζ - c by ring] at htri; linarith
    rw [norm_div, norm_pow]
    exact div_le_div₀ (le_max_right _ _)
      ((hM₀ ⟨ζ, ball_subset_closedBall hζ.1, rfl⟩).trans (le_max_left _ _))
      (pow_pos (half_pos hρ) m) (pow_le_pow_left₀ (half_pos hρ).le hζu m)

private theorem continuousOn_integral_div_pow_sdiff
    {R ρ : ℝ} (hρ : 0 < ρ) {c a b : ℂ} (ha : ‖a - c‖ ≤ ρ / 2) (hb : ‖b - c‖ ≤ ρ / 2)
    {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall (0 : ℂ) R)) (m : ℕ) :
    ContinuousOn
      (fun t : ℝ ↦ ∫ ζ in ball (0 : ℂ) R \ ball c ρ, f ζ / (ζ - (a + (t : ℂ) * (b - a))) ^ m)
      (Icc (0 : ℝ) 1) := by
  let U : Set ℂ := ball (0 : ℂ) R \ ball c ρ
  have hU_meas : MeasurableSet U := measurableSet_ball.diff measurableSet_ball
  have hU_fin : volume U ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn hf.norm).bddAbove
  set M : ℝ := max M₀ 0
  have hsep : ∀ ζ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ρ / 2 ≤ ‖ζ - (a + (t : ℂ) * (b - a))‖ :=
    fun ζ hζ t ht ↦ by
      have hζc : ρ ≤ ‖ζ - c‖ := not_lt.mp (by simpa [U, mem_ball, dist_eq_norm] using hζ.2)
      have htri := norm_add_le (ζ - (a + (t : ℂ) * (b - a))) (a + (t : ℂ) * (b - a) - c)
      rw [show (ζ - (a + (t : ℂ) * (b - a))) + (a + (t : ℂ) * (b - a) - c) = ζ - c by ring]
        at htri
      linarith [norm_segment_sub_le ha hb ht]
  refine continuousOn_of_dominated (bound := fun _ ↦ M / (ρ / 2) ^ m) ?_ ?_
    (integrableOn_const hU_fin) ?_
  · intro t ht
    exact (integrableOn_div_pow_sdiff hρ (norm_segment_sub_le ha hb ht) hf m).aestronglyMeasurable
  · intro t ht
    rw [ae_restrict_iff' hU_meas]
    refine Filter.Eventually.of_forall fun ζ hζ ↦ ?_
    rw [norm_div, norm_pow]
    exact div_le_div₀ (le_max_right _ _)
      ((hM₀ ⟨ζ, ball_subset_closedBall hζ.1, rfl⟩).trans (le_max_left _ _))
      (pow_pos (half_pos hρ) m) (pow_le_pow_left₀ (half_pos hρ).le (hsep ζ hζ t ht) m)
  · rw [ae_restrict_iff' hU_meas]
    refine Filter.Eventually.of_forall fun ζ hζ ↦ continuousOn_const.div
      (((continuous_const.sub (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).pow m).continuousOn)
      fun t ht ↦ pow_ne_zero m (norm_ne_zero_iff.mp (by linarith [hsep ζ hζ t ht, half_pos hρ]))

/-- FTC + Fubini identity on `ball 0 R \ ball c ρ` for `f ζ / (ζ - b)^m - f ζ / (ζ - a)^m`. -/
private theorem integral_sdiff_div_pow_sub_eq
    {R ρ : ℝ} (hρ : 0 < ρ) {c a b : ℂ} (ha : ‖a - c‖ ≤ ρ / 2) (hb : ‖b - c‖ ≤ ρ / 2)
    {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall (0 : ℂ) R)) {m : ℕ} (hm : 1 ≤ m) :
    (∫ ζ in ball (0 : ℂ) R \ ball c ρ, f ζ / (ζ - b) ^ m) -
      (∫ ζ in ball (0 : ℂ) R \ ball c ρ, f ζ / (ζ - a) ^ m) =
      (m : ℂ) * (b - a) *
        ∫ t in (0 : ℝ)..1,
          ∫ ζ in ball (0 : ℂ) R \ ball c ρ,
            f ζ / (ζ - (a + (t : ℂ) * (b - a))) ^ (m + 1) := by
  let U : Set ℂ := ball (0 : ℂ) R \ ball c ρ
  have hU_meas : MeasurableSet U := measurableSet_ball.diff measurableSet_ball
  let γ : ℝ → ℂ := fun t ↦ a + (t : ℂ) * (b - a)
  have hsep : ∀ ζ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ρ / 2 ≤ ‖ζ - γ t‖ := fun ζ hζ t ht ↦ by
    have hζc : ρ ≤ ‖ζ - c‖ := not_lt.mp (by simpa [U, mem_ball, dist_eq_norm] using hζ.2)
    have htri := norm_add_le (ζ - γ t) (γ t - c)
    rw [show (ζ - γ t) + (γ t - c) = ζ - c by ring] at htri
    linarith [norm_segment_sub_le ha hb ht]
  have hftc : ∀ ζ ∈ U,
      f ζ / (ζ - b) ^ m - f ζ / (ζ - a) ^ m =
        (m : ℂ) * (b - a) * ∫ t in Ioc (0 : ℝ) 1, f ζ / (ζ - γ t) ^ (m + 1) := fun ζ hζ ↦ by
    have hne : ∀ t ∈ uIcc (0 : ℝ) 1, ζ - γ t ≠ 0 := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      exact norm_ne_zero_iff.mp (by linarith [hsep ζ hζ t ht, half_pos hρ])
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ ((ζ - γ s) ^ m)⁻¹)
          ((m : ℂ) * (b - a) / (ζ - γ t) ^ (m + 1)) t := fun t ht ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ ζ - γ s) (-(b - a)) t := by
        have h1 : HasDerivAt γ (b - a) t := by
          simpa [γ] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (b - a) |>.const_add a
        simpa using h1.const_sub ζ
      have hpow : HasDerivAt (fun s : ℝ ↦ (ζ - γ s) ^ m)
          ((m : ℂ) * (ζ - γ t) ^ (m - 1) * (-(b - a))) t := by
        simpa [mul_assoc] using hlin.fun_pow m
      refine (hpow.inv (pow_ne_zero m (hne t ht))).congr_deriv ?_
      have hpow2 : ((ζ - γ t) ^ m) ^ 2 = (ζ - γ t) ^ (m - 1) * (ζ - γ t) ^ (m + 1) := by
        rw [← pow_mul, ← pow_add, show m * 2 = m - 1 + (m + 1) by omega]
      rw [hpow2]; field_simp [hne t ht]
    have hcont : ContinuousOn (fun s : ℝ ↦ (m : ℂ) * (b - a) / (ζ - γ s) ^ (m + 1))
        (uIcc (0 : ℝ) 1) :=
      continuousOn_const.div
        (((continuous_const.sub (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).pow (m + 1)).continuousOn)
        fun t ht ↦ pow_ne_zero _ (hne t ht)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    simp only [γ, Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul,
      add_zero] at hint
    rw [intervalIntegral.integral_of_le zero_le_one] at hint
    have hpull : (∫ t in Ioc (0 : ℝ) 1, (m : ℂ) * (b - a) / (ζ - γ t) ^ (m + 1)) =
        (m : ℂ) * (b - a) * ∫ t in Ioc (0 : ℝ) 1, ((ζ - γ t) ^ (m + 1))⁻¹ := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [div_eq_mul_inv]
    rw [hpull] at hint
    calc f ζ / (ζ - b) ^ m - f ζ / (ζ - a) ^ m
        = f ζ * (((ζ - b) ^ m)⁻¹ - ((ζ - a) ^ m)⁻¹) := by simp only [div_eq_mul_inv]; ring
      _ = (m : ℂ) * (b - a) * (f ζ * ∫ t in Ioc (0 : ℝ) 1, ((ζ - γ t) ^ (m + 1))⁻¹) := by
          rw [← hint]; ring
      _ = (m : ℂ) * (b - a) * ∫ t in Ioc (0 : ℝ) 1, f ζ / (ζ - γ t) ^ (m + 1) := by
          rw [← integral_const_mul]
          congr 1
  have hprod_int : Integrable
      (Function.uncurry fun (ζ : ℂ) (t : ℝ) ↦ f ζ / (ζ - γ t) ^ (m + 1))
      ((volume.restrict U).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    have hfin : volume (U ×ˢ Ioc (0 : ℝ) 1) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top
        ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne (by simp [Real.volume_Ioc])
    obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn hf.norm).bddAbove
    set M : ℝ := max M₀ 0
    have hcont : ContinuousOn
        (Function.uncurry fun (ζ : ℂ) (t : ℝ) ↦ f ζ / (ζ - γ t) ^ (m + 1))
        (U ×ˢ Ioc (0 : ℝ) 1) := by
      refine (hf.comp continuous_fst.continuousOn
        fun (p : ℂ × ℝ) (hp : p ∈ U ×ˢ Ioc (0 : ℝ) 1) ↦ ball_subset_closedBall hp.1.1).div
        (((continuous_fst.sub (continuous_const.add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).pow
          (m + 1)).continuousOn)
        fun (p : ℂ × ℝ) (hp : p ∈ U ×ˢ Ioc (0 : ℝ) 1) ↦ pow_ne_zero _ (norm_ne_zero_iff.mp
          (by linarith [hsep p.1 hp.1 p.2 ⟨hp.2.1.le, hp.2.2⟩, half_pos hρ]))
    refine (integrableOn_const (C := M / (ρ / 2) ^ (m + 1)) hfin).mono'
      (hcont.aestronglyMeasurable (hU_meas.prod measurableSet_Ioc)) ?_
    rw [ae_restrict_iff' (hU_meas.prod measurableSet_Ioc)]
    refine Filter.Eventually.of_forall fun p hp ↦ ?_
    change ‖f p.1 / (p.1 - γ p.2) ^ (m + 1)‖ ≤ M / (ρ / 2) ^ (m + 1)
    rw [norm_div, norm_pow]
    exact div_le_div₀ (le_max_right _ _)
      ((hM₀ ⟨p.1, ball_subset_closedBall hp.1.1, rfl⟩).trans (le_max_left _ _))
      (pow_pos (half_pos hρ) (m + 1))
      (pow_le_pow_left₀ (half_pos hρ).le (hsep p.1 hp.1 p.2 ⟨hp.2.1.le, hp.2.2⟩) (m + 1))
  rw [← integral_sub (integrableOn_div_pow_sdiff hρ hb hf m)
      (integrableOn_div_pow_sdiff hρ ha hf m),
    setIntegral_congr_fun hU_meas hftc, integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one]
  congr 1
  exact MeasureTheory.integral_integral_swap hprod_int

private theorem integral_sdiff_drop_taylor
    {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) {c u : ℂ}
    (hsub : ball c ρ ⊆ ball (0 : ℂ) R) (hu : ‖u - c‖ ≤ ρ / 2)
    {k m : ℕ} (hm : k + 2 ≤ m) {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall (0 : ℂ) R)) :
    (∫ ζ in ball (0 : ℂ) R \ ball c ρ,
      (f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) k f ζ u) / (ζ - u) ^ m) =
      ∫ ζ in ball (0 : ℂ) R \ ball c ρ, f ζ / (ζ - u) ^ m := by
  have hu_in : u ∈ ball c ρ := by rw [mem_ball, dist_eq_norm]; linarith
  have hP0 := integral_wirtingerTaylor_div_pow_sdiff_ball (closedBall (0 : ℂ) R) k f
    hR hρ hsub hu_in hm
  have h1 := integrableOn_div_pow_sdiff hρ hu hf m
  have h2 := integrableOn_div_pow_sdiff (R := R) hρ hu
    (continuous_wirtingerTaylor_left (closedBall (0 : ℂ) R) k f u).continuousOn m
  have hsub_int := integral_sub h1 h2
  rw [hP0, sub_zero] at hsub_int
  rw [← hsub_int]
  exact setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun ζ _ ↦ by ring

/-- Bounding the outer-region difference `I_7(w)` (`main.tex:413–427`) for `w ∈ [z', z]`. -/
private theorem norm_outer_I7_le
    {α : ℝ≥0} (hα1 : α < 1) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ / 2 ≤ 2 * R)
    {c z w : ℂ} (hsub : ball c ρ ⊆ ball (0 : ℂ) R)
    (hz : ‖z - c‖ ≤ ρ / 2) (hw : ‖w - c‖ ≤ ρ / 2) (hwz : ‖w - z‖ ≤ ρ)
    {k : ℕ} {f : ℂ → ℂ} (hf : IsDiskCkAlpha (k + 1) α R f) :
    ‖(∫ ζ in ball (0 : ℂ) R \ ball c ρ, f ζ / (ζ - w) ^ (k + 3)) -
      (∫ ζ in ball (0 : ℂ) R \ ball c ρ, f ζ / (ζ - z) ^ (k + 3))‖ ≤
      ((k + 3 : ℕ) : ℝ) * (2 * Real.pi / (1 - (α : ℝ))) * 2 ^ (1 - (α : ℝ)) *
        (∑ i ∈ Finset.range (k + 2),
          holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k + 1 - i) f)) *
        ρ ^ (α : ℝ) := by
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hf_cont : ContinuousOn f (closedBall (0 : ℂ) R) := (isDiskCkAlpha_iff.mp hf).1.continuousOn
  let U : Set ℂ := ball (0 : ℂ) R \ ball c ρ
  have hU_meas : MeasurableSet U := measurableSet_ball.diff measurableSet_ball
  set S : ℝ := ∑ i ∈ Finset.range (k + 2),
    holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k + 1 - i) f)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ holderSeminorm_nonneg α R _
  rw [integral_sdiff_div_pow_sub_eq hρ hz hw hf_cont (by omega : 1 ≤ k + 3),
    norm_mul, norm_mul, Complex.norm_natCast]
  set M_in : ℝ := S * (2 * Real.pi / (1 - (α : ℝ))) * (ρ / 2) ^ ((α : ℝ) - 1)
  have hinner_bd : ∀ u ∈ Ioc (0 : ℝ) 1,
      ‖∫ ζ in U, f ζ / (ζ - (z + (u : ℂ) * (w - z))) ^ (k + 4)‖ ≤ M_in := by
    intro u hu
    set s : ℂ := z + (u : ℂ) * (w - z)
    have hs_c : ‖s - c‖ ≤ ρ / 2 := norm_segment_sub_le hz hw ⟨hu.1.le, hu.2⟩
    have hs_D : s ∈ closedBall (0 : ℂ) R :=
      ball_subset_closedBall (hsub (by rw [mem_ball, dist_eq_norm]; linarith))
    have hsub_eq := (integral_sdiff_drop_taylor hR hρ hsub hs_c (k := k + 1) (m := k + 4)
      (by omega) hf_cont).symm
    let Ann : Set ℂ := {ζ : ℂ | ρ / 2 ≤ ‖ζ - s‖ ∧ ‖ζ - s‖ ≤ 2 * R}
    have hU_ann : U ⊆ Ann := fun ζ hζ ↦ by
      have hζc : ρ ≤ ‖ζ - c‖ := not_lt.mp (by simpa [U, mem_ball, dist_eq_norm] using hζ.2)
      have htri := norm_add_le (ζ - s) (s - c)
      rw [show (ζ - s) + (s - c) = ζ - c by ring] at htri
      have hζR : ‖ζ‖ < R := by simpa [U, mem_ball, dist_zero_right] using hζ.1
      have hsR : ‖s‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hs_D
      exact ⟨by linarith, by linarith [norm_sub_le ζ s]⟩
    have hAnn_int : IntegrableOn (fun ζ : ℂ ↦ S * ‖ζ - s‖ ^ ((α : ℝ) - 3)) Ann := by
      have hAnn_meas : MeasurableSet Ann :=
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet.inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
      have hAnn_fin : volume Ann ≠ ⊤ :=
        ((measure_mono fun ζ (hζ : ζ ∈ Ann) ↦ by
          simpa [mem_closedBall, dist_eq_norm] using hζ.2).trans_lt measure_closedBall_lt_top).ne
      have hcont : ContinuousOn (fun ζ : ℂ ↦ S * ‖ζ - s‖ ^ ((α : ℝ) - 3)) Ann :=
        continuousOn_const.mul
          ((continuous_id.sub continuous_const).norm.continuousOn.rpow continuousOn_const
            fun ζ hζ ↦ Or.inl (lt_of_lt_of_le (half_pos hρ) hζ.1).ne')
      refine (integrableOn_const (C := S * (ρ / 2) ^ ((α : ℝ) - 3)) hAnn_fin).mono'
        (hcont.aestronglyMeasurable hAnn_meas) ?_
      rw [ae_restrict_iff' hAnn_meas]
      refine Filter.Eventually.of_forall fun ζ hζ ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg hS (Real.rpow_nonneg (norm_nonneg _) _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (half_pos hρ) hζ.1 (by linarith)) hS
    rw [show (∫ ζ in U, f ζ / (ζ - s) ^ (k + 4)) =
      ∫ ζ in U, (f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) (k + 1) f ζ s) /
        (ζ - s) ^ (k + 4) from hsub_eq]
    have hint_diff : IntegrableOn
        (fun ζ ↦ (f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) (k + 1) f ζ s) /
          (ζ - s) ^ (k + 4)) U :=
      ((integrableOn_div_pow_sdiff hρ hs_c hf_cont (k + 4)).sub
        (integrableOn_div_pow_sdiff hρ hs_c
          (continuous_wirtingerTaylor_left _ (k + 1) f s).continuousOn (k + 4))).congr
        (Filter.Eventually.of_forall fun ζ ↦ by dsimp; ring)
    calc ‖∫ ζ in U, (f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) (k + 1) f ζ s) /
            (ζ - s) ^ (k + 4)‖
        ≤ ∫ ζ in U, ‖(f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) (k + 1) f ζ s) /
            (ζ - s) ^ (k + 4)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ζ in U, S * ‖ζ - s‖ ^ ((α : ℝ) - 3) := by
          refine setIntegral_mono_on hint_diff.norm (hAnn_int.mono_set hU_ann) hU_meas fun ζ hζ ↦ ?_
          have hp : 0 < ‖ζ - s‖ := lt_of_lt_of_le (half_pos hρ) (hU_ann hζ).1
          rw [norm_div, norm_pow]
          calc ‖f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) (k + 1) f ζ s‖ / ‖ζ - s‖ ^ (k + 4)
              ≤ (S * ‖ζ - s‖ ^ (((k + 1 : ℕ) : ℝ) + (α : ℝ))) / ‖ζ - s‖ ^ (k + 4) := by
                gcongr; exact wirtingerTaylor_remainder_le hR hf hs_D (ball_subset_closedBall hζ.1)
            _ = S * ‖ζ - s‖ ^ ((α : ℝ) - 3) := by
                rw [← Real.rpow_natCast ‖ζ - s‖ (k + 4), mul_div_assoc, ← Real.rpow_sub hp]
                congr 2; push_cast; ring
      _ ≤ ∫ ζ in Ann, S * ‖ζ - s‖ ^ ((α : ℝ) - 3) :=
          setIntegral_mono_set hAnn_int
            (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hS (Real.rpow_nonneg (norm_nonneg _) _))
            hU_ann.eventuallySubset
      _ = S * ∫ ζ in Ann, ‖ζ - s‖ ^ ((α : ℝ) - 3) := integral_const_mul S _
      _ ≤ M_in := by
          dsimp only [M_in]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (integral_annulus_norm_sub_rpow_sub_three_le hα1 (half_pos hρ) hρR s) hS
  have hint_bd : ‖∫ u in (0 : ℝ)..1,
      ∫ ζ in U, f ζ / (ζ - (z + (u : ℂ) * (w - z))) ^ (k + 4)‖ ≤ M_in := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := (0 : ℝ)) (b := 1)
      zero_le_one (Filter.Eventually.of_forall hinner_bd) intervalIntegrable_const
  have hρ_pow : ρ * (ρ / 2) ^ ((α : ℝ) - 1) = 2 ^ (1 - (α : ℝ)) * ρ ^ (α : ℝ) := by
    rw [Real.div_rpow hρ.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -((α : ℝ) - 1) = 1 - (α : ℝ) by ring]
    calc ρ * (ρ ^ ((α : ℝ) - 1) * 2 ^ (1 - (α : ℝ)))
        = 2 ^ (1 - (α : ℝ)) * (ρ ^ (1 : ℝ) * ρ ^ ((α : ℝ) - 1)) := by rw [Real.rpow_one]; ring
      _ = 2 ^ (1 - (α : ℝ)) * ρ ^ (α : ℝ) := by
          rw [← Real.rpow_add hρ, show (1 : ℝ) + ((α : ℝ) - 1) = (α : ℝ) by ring]
  have hM_nn : 0 ≤ M_in := by
    dsimp only [M_in]
    exact mul_nonneg (mul_nonneg hS (div_nonneg (by positivity) (sub_pos.mpr hα_lt).le))
      (Real.rpow_nonneg (half_pos hρ).le _)
  calc ((k + 3 : ℕ) : ℝ) * ‖w - z‖ *
        ‖∫ u in (0 : ℝ)..1, ∫ ζ in U, f ζ / (ζ - (z + (u : ℂ) * (w - z))) ^ (k + 4)‖
      ≤ ((k + 3 : ℕ) : ℝ) * ρ * M_in := by gcongr
    _ = ((k + 3 : ℕ) : ℝ) * (2 * Real.pi / (1 - (α : ℝ))) * S *
          (ρ * (ρ / 2) ^ ((α : ℝ) - 1)) := by simp only [M_in]; ring
    _ = ((k + 3 : ℕ) : ℝ) * (2 * Real.pi / (1 - (α : ℝ))) * 2 ^ (1 - (α : ℝ)) * S *
        ρ ^ (α : ℝ) := by rw [hρ_pow]; ring

/-- **Theorem 3.4 (interior differentiability, `main.tex:339–431`)**: for `0 < α < 1`, `0 < R`,
`k : ℕ`, `f ∈ C^{k+1+α}(D_R)`, and `z ∈ ball 0 R`, `highOrderCauchyOp k R f` (`^{k+2} T f`)
is Fréchet differentiable at `z` with `∂`-derivative `highOrderCauchyOp (k + 1) R f z`
(`^{k+3} T f(z)`) and `∂̄`-derivative `wirtingerIter (closedBall 0 R) (k + 1) 0 f z`
(`∂^{k+1} f(z)`). -/
theorem hasFDerivAt_highOrderCauchyOp_ball
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {R : ℝ} (hR : 0 < R) (k : ℕ) {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha (k + 1) α R f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    HasFDerivAt (highOrderCauchyOp k R f)
      (ContinuousLinearMap.lsmul ℝ ℂ (highOrderCauchyOp (k + 1) R f z) +
        (ContinuousLinearMap.lsmul ℝ ℂ
          (wirtingerIter (closedBall (0 : ℂ) R) (k + 1) 0 f z)).comp
          Complex.conjCLE.toContinuousLinearMap) z := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα1
  set D := closedBall (0 : ℂ) R
  have hf_k : IsDiskCkAlpha k α R f := isDiskCkAlpha_of_succ hα1.le hR hf
  have hf_cont : ContinuousOn f D := (isDiskCkAlpha_iff.mp hf).1.continuousOn
  have hz_lt : ‖z‖ < R := by simpa [mem_ball, dist_zero_right] using hz
  have hzD : z ∈ D := ball_subset_closedBall hz
  set A : ℂ := highOrderCauchyOp (k + 1) R f z
  set B : ℂ := wirtingerIter D (k + 1) 0 f z
  let L : ℂ →L[ℝ] ℂ :=
    ContinuousLinearMap.lsmul ℝ ℂ A +
      (ContinuousLinearMap.lsmul ℝ ℂ B).comp Complex.conjCLE.toContinuousLinearMap
  have hL_apply : ∀ v : ℂ, L v = A * v + B * conj v := fun _ ↦ rfl
  set S : ℝ := ∑ i ∈ Finset.range (k + 2), holderSeminorm α R (wirtingerIter D i (k + 1 - i) f)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ holderSeminorm_nonneg α R _
  set C₁ : ℝ := 4 * ((k + 1).factorial : ℝ) / ((α : ℝ) + 1) * 2 ^ (1 + (α : ℝ)) + 1 / 2
  set C₂ : ℝ := ((k + 2).factorial : ℝ) *
    (((k + 3 : ℕ) : ℝ) * (2 / (1 - (α : ℝ))) * 2 ^ (1 - (α : ℝ)) +
      (2 / (α : ℝ)) * 2 ^ (α : ℝ))
  set C : ℝ := (C₁ + C₂) * S
  have hC_nn : 0 ≤ C := by
    have h1 : 0 ≤ C₁ := by positivity
    have h2 : 0 ≤ C₂ := by have : 0 < 1 - (α : ℝ) := sub_pos.mpr hα_lt; positivity
    exact mul_nonneg (add_nonneg h1 h2) hS
  set r₀ : ℝ := (R - ‖z‖) / 2
  have hr₀ : 0 < r₀ := half_pos (sub_pos.mpr hz_lt)
  have hbound : ∀ z' ∈ ball z r₀,
      ‖highOrderCauchyOp k R f z' - highOrderCauchyOp k R f z - L (z' - z)‖ ≤
        C * ‖z' - z‖ ^ (1 + (α : ℝ)) := by
    intro z' hz'
    by_cases hzz' : z' = z
    · subst hzz'
      simp only [sub_self, map_zero, norm_zero]
      exact mul_nonneg hC_nn (Real.rpow_nonneg (le_refl (0 : ℝ)) _)
    have hρ_lt : ‖z - z'‖ < (R - ‖z‖) / 2 := by
      rw [norm_sub_rev]; simpa [r₀, mem_ball, dist_eq_norm] using hz'
    set ρ : ℝ := ‖z - z'‖
    have hρ : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzz'))
    have hrev : ‖highOrderCauchyOp k R f z' - highOrderCauchyOp k R f z - L (z' - z)‖ =
        ‖highOrderCauchyOp k R f z - highOrderCauchyOp k R f z' - L (z - z')‖ := by
      rw [← norm_neg]; congr 1
      have hLn : L (z' - z) = -L (z - z') := by rw [← map_neg, neg_sub]
      rw [hLn]; ring
    rw [hrev, norm_sub_rev z' z]
    set c : ℂ := (z + z') / 2
    let δ : Set ℂ := ball c ρ
    let U : Set ℂ := ball (0 : ℂ) R \ δ
    have hδ_meas : MeasurableSet δ := measurableSet_ball
    have hU_meas : MeasurableSet U := measurableSet_ball.diff measurableSet_ball
    have hz_c : ‖z - c‖ = ρ / 2 := by
      rw [show z - c = (z - z') / 2 by simp [c]; ring, norm_div, Complex.norm_ofNat]
    have hz'_c : ‖z' - c‖ = ρ / 2 := by
      rw [show z' - c = -(z - z') / 2 by simp [c]; ring, norm_div, norm_neg, Complex.norm_ofNat]
    have hz_δ : z ∈ δ := by rw [mem_ball, dist_eq_norm, hz_c]; linarith
    have hz'_δ : z' ∈ δ := by rw [mem_ball, dist_eq_norm, hz'_c]; linarith
    have hδ_sub : δ ⊆ ball (0 : ℂ) R := fun ζ hζ ↦ by
      rw [mem_ball, dist_zero_right]
      have h1 : ‖ζ - c‖ < ρ := by simpa [δ, mem_ball, dist_eq_norm] using hζ
      have hc_le : ‖c‖ ≤ ‖z‖ + ρ / 2 := by
        have htri := norm_add_le z (c - z)
        rw [show z + (c - z) = c by ring, norm_sub_rev c z, hz_c] at htri; exact htri
      have htri := norm_add_le (ζ - c) c
      rw [show (ζ - c) + c = ζ by ring] at htri; linarith [hρ_lt]
    have hz'D : z' ∈ D := ball_subset_closedBall (hδ_sub hz'_δ)
    have hδ_sub_u : ∀ {u : ℂ}, ‖u - c‖ = ρ / 2 → δ ⊆ ball u (2 * ρ) := fun {u} hu ζ hζ ↦ by
      rw [mem_ball, dist_eq_norm]
      have h1 : ‖ζ - c‖ < ρ := by simpa [δ, mem_ball, dist_eq_norm] using hζ
      have htri := norm_add_le (ζ - c) (c - u)
      rw [show (ζ - c) + (c - u) = ζ - u by ring, norm_sub_rev c u, hu] at htri; linarith
    have hsplit_F : ∀ {u : ℂ}, u ∈ D →
        highOrderCauchyOp k R f u =
          (-(((k + 1).factorial : ℂ) / (Real.pi : ℂ)) *
            ∫ ζ in δ, (f ζ - wirtingerTaylor D k f ζ u) / (ζ - u) ^ (k + 2)) +
          (-(((k + 1).factorial : ℂ) / (Real.pi : ℂ)) *
            ∫ ζ in U, (f ζ - wirtingerTaylor D k f ζ u) / (ζ - u) ^ (k + 2)) := fun hu ↦ by
      have hi := integrableOn_highOrderCauchyOp_integrand hα hR hf_k hu
      rw [highOrderCauchyOp_apply, (Set.union_sdiff_cancel hδ_sub).symm,
        setIntegral_union disjoint_sdiff_self_right hU_meas
          (hi.mono_set hδ_sub) (hi.mono_set sdiff_subset), mul_add]
    set I_in : ℂ :=
      (-(((k + 1).factorial : ℂ) / (Real.pi : ℂ)) *
        ∫ ζ in δ, (f ζ - wirtingerTaylor D k f ζ z) / (ζ - z) ^ (k + 2)) -
      (-(((k + 1).factorial : ℂ) / (Real.pi : ℂ)) *
        ∫ ζ in δ, (f ζ - wirtingerTaylor D k f ζ z') / (ζ - z') ^ (k + 2)) -
      B * conj (z - z')
    set I_out : ℂ :=
      (-(((k + 1).factorial : ℂ) / (Real.pi : ℂ)) *
        ∫ ζ in U, (f ζ - wirtingerTaylor D k f ζ z) / (ζ - z) ^ (k + 2)) -
      (-(((k + 1).factorial : ℂ) / (Real.pi : ℂ)) *
        ∫ ζ in U, (f ζ - wirtingerTaylor D k f ζ z') / (ζ - z') ^ (k + 2)) -
      A * (z - z')
    have htotal : highOrderCauchyOp k R f z - highOrderCauchyOp k R f z' - L (z - z') =
        I_in + I_out := by
      rw [hsplit_F hzD, hsplit_F hz'D, hL_apply]; simp only [I_in, I_out]; ring
    have hI_in_bd : ‖I_in‖ ≤ C₁ * S * ρ ^ (1 + (α : ℝ)) := by
      have hd_z := inner_disk_highOrder_decomp hR hρ hδ_sub hz_δ hf
      have hd_z' := inner_disk_highOrder_decomp hR hρ hδ_sub hz'_δ hf
      set Rz : ℂ := -(((k + 1).factorial : ℂ) / (Real.pi : ℂ)) *
        ∫ ζ in δ, (f ζ - wirtingerTaylor D (k + 1) f ζ z) / (ζ - z) ^ (k + 2)
      set Rz' : ℂ := -(((k + 1).factorial : ℂ) / (Real.pi : ℂ)) *
        ∫ ζ in δ, (f ζ - wirtingerTaylor D (k + 1) f ζ z') / (ζ - z') ^ (k + 2)
      have hzc : conj (z - c) = (2 : ℂ)⁻¹ * conj (z - z') := by
        rw [show z - c = (2 : ℂ)⁻¹ * (z - z') by simp [c]; ring, map_mul, map_inv₀, map_ofNat]
      have hz'c : conj (z' - c) = -((2 : ℂ)⁻¹ * conj (z - z')) := by
        rw [show z' - c = -((2 : ℂ)⁻¹ * (z - z')) by simp [c]; ring,
          map_neg, map_mul, map_inv₀, map_ofNat]
      have hI_in_eq : I_in = (Rz - Rz') +
          (2 : ℂ)⁻¹ * (wirtingerIter D (k + 1) 0 f z' - B) * conj (z - z') := by
        dsimp only [I_in, Rz, Rz', B, δ, D]
        rw [hd_z, hd_z', hzc, hz'c]; ring
      have hR_bd : ∀ {u : ℂ}, u ∈ D → ‖u - c‖ = ρ / 2 →
          ‖-(((k + 1).factorial : ℂ) / (Real.pi : ℂ)) *
            ∫ ζ in δ, (f ζ - wirtingerTaylor D (k + 1) f ζ u) / (ζ - u) ^ (k + 2)‖ ≤
            (2 * ((k + 1).factorial : ℝ) / ((α : ℝ) + 1) * 2 ^ (1 + (α : ℝ))) * S *
              ρ ^ (1 + (α : ℝ)) := fun {u} huD hu_c ↦ by
        rw [norm_mul, norm_neg, norm_div, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        have hexp : 2 + (((k + 1 : ℕ) : ℝ) + (α : ℝ) - ((k + 2 : ℕ) : ℝ)) = 1 + (α : ℝ) := by
          push_cast; ring
        have h1 := norm_integral_taylor_rem_subset_ball_le hR (k := k + 1) (m := k + 2)
          (by omega) (by linarith [hexp]) hf hδ_meas hδ_sub huD (by linarith) (hδ_sub_u hu_c)
          le_rfl
        rw [hexp, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hρ.le] at h1
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        calc ((k + 1).factorial : ℝ) / Real.pi *
              ‖∫ ζ in δ, (f ζ - wirtingerTaylor D (k + 1) f ζ u) / (ζ - u) ^ (k + 2)‖
            ≤ ((k + 1).factorial : ℝ) / Real.pi *
                (S * (2 * Real.pi / (1 + (α : ℝ))) * (2 ^ (1 + (α : ℝ)) * ρ ^ (1 + (α : ℝ)))) := by
              gcongr
          _ = (2 * ((k + 1).factorial : ℝ) / ((α : ℝ) + 1) * 2 ^ (1 + (α : ℝ))) * S *
                ρ ^ (1 + (α : ℝ)) := by field_simp [hpi]; ring
      have hRz_bd := hR_bd hzD hz_c
      have hRz'_bd := hR_bd hz'D hz'_c
      have hB_hol : MemHolder α (D.domRestrict (wirtingerIter D (k + 1) 0 f)) :=
        (isDiskCkAlpha_iff.mp hf).2 (k + 1) 0 (by omega)
      have hH_le_S : holderSeminorm α R (wirtingerIter D (k + 1) 0 f) ≤ S := by
        simpa [Nat.sub_self] using Finset.single_le_sum (fun i _ ↦ holderSeminorm_nonneg α R
          (wirtingerIter D i (k + 1 - i) f)) (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))
      have hmid_bd : ‖(2 : ℂ)⁻¹ * (wirtingerIter D (k + 1) 0 f z' - B) * conj (z - z')‖ ≤
          (1 / 2) * S * ρ ^ (1 + (α : ℝ)) := by
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_conj]
        have h1 := norm_sub_le_holderSeminorm hB_hol hz'D hzD
        rw [norm_sub_rev z' z] at h1
        calc (2 : ℝ)⁻¹ * ‖wirtingerIter D (k + 1) 0 f z' - B‖ * ρ
            ≤ (2 : ℝ)⁻¹ * (S * ρ ^ (α : ℝ)) * ρ := by
              gcongr; exact h1.trans (mul_le_mul_of_nonneg_right hH_le_S (by positivity))
          _ = (1 / 2) * S * (ρ ^ (1 : ℝ) * ρ ^ (α : ℝ)) := by rw [Real.rpow_one]; ring
          _ = (1 / 2) * S * ρ ^ (1 + (α : ℝ)) := by rw [← Real.rpow_add hρ]
      rw [hI_in_eq]
      have hC1_eq : (2 * ((k + 1).factorial : ℝ) / ((α : ℝ) + 1) * 2 ^ (1 + (α : ℝ))) * S *
            ρ ^ (1 + (α : ℝ)) +
          (2 * ((k + 1).factorial : ℝ) / ((α : ℝ) + 1) * 2 ^ (1 + (α : ℝ))) * S *
            ρ ^ (1 + (α : ℝ)) +
          (1 / 2) * S * ρ ^ (1 + (α : ℝ)) = C₁ * S * ρ ^ (1 + (α : ℝ)) := by
        simp only [C₁]; ring
      linarith [norm_add_le (Rz - Rz')
        ((2 : ℂ)⁻¹ * (wirtingerIter D (k + 1) 0 f z' - B) * conj (z - z')),
        norm_sub_le Rz Rz', hRz_bd, hRz'_bd, hmid_bd, hC1_eq]
    have hI_out_bd : ‖I_out‖ ≤ C₂ * S * ρ ^ (1 + (α : ℝ)) := by
      have hJ4 : (∫ ζ in U, (f ζ - wirtingerTaylor D k f ζ z) / (ζ - z) ^ (k + 2)) -
          (∫ ζ in U, (f ζ - wirtingerTaylor D k f ζ z') / (ζ - z') ^ (k + 2)) =
          ((k + 2 : ℕ) : ℂ) * (z - z') *
            ∫ t in (0 : ℝ)..1,
              ∫ ζ in U, f ζ / (ζ - (z' + (t : ℂ) * (z - z'))) ^ (k + 3) := by
        rw [integral_sdiff_drop_taylor hR hρ hδ_sub hz_c.le (le_refl _) hf_cont,
          integral_sdiff_drop_taylor hR hρ hδ_sub hz'_c.le (le_refl _) hf_cont]
        exact integral_sdiff_div_pow_sub_eq hρ hz'_c.le hz_c.le hf_cont (by omega : 1 ≤ k + 2)
      set J_A : ℂ := ∫ ζ in ball (0 : ℂ) R,
        (f ζ - wirtingerTaylor D (k + 1) f ζ z) / (ζ - z) ^ (k + 3)
      have hI_out_eq : I_out =
          -(((k + 2).factorial : ℂ) / (Real.pi : ℂ)) * (z - z') *
            ∫ t in (0 : ℝ)..1,
              ((∫ ζ in U, f ζ / (ζ - (z' + (t : ℂ) * (z - z'))) ^ (k + 3)) - J_A) := by
        have hA_eq : A = -(((k + 2).factorial : ℂ) / (Real.pi : ℂ)) * J_A := by
          simp only [A, J_A, highOrderCauchyOp_apply]; rfl
        have hfac_succ : ((k + 1).factorial : ℂ) * ((k + 2 : ℕ) : ℂ) =
            ((k + 2).factorial : ℂ) := by
          rw [Nat.factorial_succ (k + 1), Nat.cast_mul]; ring
        have hint_t : IntervalIntegrable
            (fun t : ℝ ↦ ∫ ζ in U, f ζ / (ζ - (z' + (t : ℂ) * (z - z'))) ^ (k + 3)) volume 0 1 :=
          (continuousOn_integral_div_pow_sdiff hρ hz'_c.le hz_c.le hf_cont
            (k + 3)).intervalIntegrable_of_Icc zero_le_one
        rw [intervalIntegral.integral_sub hint_t intervalIntegrable_const]
        simp only [intervalIntegral.integral_const, sub_zero, one_smul]
        simp only [I_out]
        rw [← mul_sub, hJ4, hA_eq]
        calc -(((k + 1).factorial : ℂ) / (Real.pi : ℂ)) *
              (((k + 2 : ℕ) : ℂ) * (z - z') *
                ∫ t in (0 : ℝ)..1,
                  ∫ ζ in U, f ζ / (ζ - (z' + (t : ℂ) * (z - z'))) ^ (k + 3)) -
              -(((k + 2).factorial : ℂ) / (Real.pi : ℂ)) * J_A * (z - z')
            = -(((k + 1).factorial : ℂ) * ((k + 2 : ℕ) : ℂ) / (Real.pi : ℂ)) * (z - z') *
                (∫ t in (0 : ℝ)..1,
                  ∫ ζ in U, f ζ / (ζ - (z' + (t : ℂ) * (z - z'))) ^ (k + 3)) -
              -(((k + 2).factorial : ℂ) / (Real.pi : ℂ)) * (z - z') * J_A := by ring
          _ = _ := by rw [hfac_succ]; ring
      have hJA_split : J_A =
          (∫ ζ in U, f ζ / (ζ - z) ^ (k + 3)) +
            ∫ ζ in δ, (f ζ - wirtingerTaylor D (k + 1) f ζ z) / (ζ - z) ^ (k + 3) := by
        have hi := integrableOn_highOrderCauchyOp_integrand hα hR hf hzD
        simp only [J_A]
        rw [(Set.sdiff_union_of_subset hδ_sub).symm,
          setIntegral_union disjoint_sdiff_self_left hδ_meas
            (hi.mono_set sdiff_subset) (hi.mono_set hδ_sub),
          integral_sdiff_drop_taylor hR hρ hδ_sub hz_c.le (k := k + 1) (m := k + 3)
            (le_refl _) hf_cont]
      have hI8_bd : ‖∫ ζ in δ, (f ζ - wirtingerTaylor D (k + 1) f ζ z) / (ζ - z) ^ (k + 3)‖ ≤
          S * (2 * Real.pi / (α : ℝ)) * (2 * ρ) ^ (α : ℝ) := by
        have hexp : 2 + (((k + 1 : ℕ) : ℝ) + (α : ℝ) - ((k + 3 : ℕ) : ℝ)) = (α : ℝ) := by
          push_cast; ring
        have h := norm_integral_taylor_rem_subset_ball_le hR (k := k + 1) (m := k + 3)
          (by omega) (by linarith [hexp]) hf hδ_meas hδ_sub hzD (by linarith) (hδ_sub_u hz_c) le_rfl
        rwa [hexp] at h
      set M_out : ℝ :=
        (((k + 3 : ℕ) : ℝ) * (2 * Real.pi / (1 - (α : ℝ))) * 2 ^ (1 - (α : ℝ)) +
          (2 * Real.pi / (α : ℝ)) * 2 ^ (α : ℝ)) * S * ρ ^ (α : ℝ)
      have hpt_bd : ∀ t ∈ Ioc (0 : ℝ) 1,
          ‖(∫ ζ in U, f ζ / (ζ - (z' + (t : ℂ) * (z - z'))) ^ (k + 3)) - J_A‖ ≤ M_out := by
        intro t ht
        set w : ℂ := z' + (t : ℂ) * (z - z')
        have hw_c : ‖w - c‖ ≤ ρ / 2 := norm_segment_sub_le hz'_c.le hz_c.le ⟨ht.1.le, ht.2⟩
        have hwz : ‖w - z‖ ≤ ρ := by
          rw [show w - z = -(1 - t) • (z - z') by
            simp only [w, Complex.real_smul]; push_cast; ring,
            norm_smul, norm_neg, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
          nlinarith [ht.1, hρ.le]
        have hρR : ρ / 2 ≤ 2 * R := by linarith [hρ_lt, norm_nonneg z]
        have hI7 := norm_outer_I7_le hα1 hR hρ hρR hδ_sub hz_c.le hw_c hwz hf
        rw [hJA_split,
          show (∫ ζ in U, f ζ / (ζ - w) ^ (k + 3)) -
              ((∫ ζ in U, f ζ / (ζ - z) ^ (k + 3)) +
                ∫ ζ in δ, (f ζ - wirtingerTaylor D (k + 1) f ζ z) / (ζ - z) ^ (k + 3)) =
            ((∫ ζ in U, f ζ / (ζ - w) ^ (k + 3)) - (∫ ζ in U, f ζ / (ζ - z) ^ (k + 3))) -
              ∫ ζ in δ, (f ζ - wirtingerTaylor D (k + 1) f ζ z) / (ζ - z) ^ (k + 3) by ring]
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hρ.le] at hI8_bd
        linarith [norm_sub_le
          ((∫ ζ in U, f ζ / (ζ - w) ^ (k + 3)) - ∫ ζ in U, f ζ / (ζ - z) ^ (k + 3))
          (∫ ζ in δ, (f ζ - wirtingerTaylor D (k + 1) f ζ z) / (ζ - z) ^ (k + 3)),
          hI7, hI8_bd, show (((k + 3 : ℕ) : ℝ) * (2 * Real.pi / (1 - (α : ℝ))) *
            2 ^ (1 - (α : ℝ)) * S * ρ ^ (α : ℝ) +
            S * (2 * Real.pi / (α : ℝ)) * (2 ^ (α : ℝ) * ρ ^ (α : ℝ))) = M_out by
              simp only [M_out]; ring]
      have hint_out_bd : ‖∫ t in (0 : ℝ)..1,
          ((∫ ζ in U, f ζ / (ζ - (z' + (t : ℂ) * (z - z'))) ^ (k + 3)) - J_A)‖ ≤ M_out := by
        simpa using intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := (0 : ℝ))
          (b := 1) zero_le_one (Filter.Eventually.of_forall hpt_bd) intervalIntegrable_const
      rw [hI_out_eq, norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      calc ((k + 2).factorial : ℝ) / Real.pi * ρ *
            ‖∫ t in (0 : ℝ)..1,
              ((∫ ζ in U, f ζ / (ζ - (z' + (t : ℂ) * (z - z'))) ^ (k + 3)) - J_A)‖
          ≤ ((k + 2).factorial : ℝ) / Real.pi * ρ * M_out := by gcongr
        _ = C₂ * S * (ρ ^ (1 : ℝ) * ρ ^ (α : ℝ)) := by
            simp only [C₂, M_out, Real.rpow_one]; field_simp [hpi]
        _ = C₂ * S * ρ ^ (1 + (α : ℝ)) := by rw [← Real.rpow_add hρ]
    rw [htotal]
    calc ‖I_in + I_out‖ ≤ ‖I_in‖ + ‖I_out‖ := norm_add_le _ _
      _ ≤ C₁ * S * ρ ^ (1 + (α : ℝ)) + C₂ * S * ρ ^ (1 + (α : ℝ)) := add_le_add hI_in_bd hI_out_bd
      _ = C * ρ ^ (1 + (α : ℝ)) := by simp only [C]; ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hlim : Tendsto (fun h : ℂ ↦ C * ‖h‖ ^ (α : ℝ)) (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ (α : ℝ)) (𝓝 0) (𝓝 0) := by
      have ht := ((Real.continuous_rpow_const hα_pos.le).continuousAt (x := (0 : ℝ))).tendsto
      rwa [Real.zero_rpow hα_pos.ne'] at ht
    simpa using (h0.comp (by simpa using continuous_norm.tendsto (0 : ℂ))).const_mul C
  have hev1 : ∀ᶠ h : ℂ in 𝓝 0, C * ‖h‖ ^ (α : ℝ) < c :=
    (Metric.tendsto_nhds.mp hlim) c hc |>.mono fun h hh ↦ by
      have hnn : 0 ≤ C * ‖h‖ ^ (α : ℝ) := mul_nonneg hC_nn (Real.rpow_nonneg (norm_nonneg _) _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hh
  have hev2 : ∀ᶠ h : ℂ in 𝓝 0, z + h ∈ ball z r₀ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with h hh
    simpa [mem_ball, dist_eq_norm] using hh
  filter_upwards [hev1, hev2] with h hh_c hh_b
  have h1 := hbound (z + h) hh_b
  rw [add_sub_cancel_left] at h1
  by_cases h0 : h = 0
  · subst h0; simp
  · have hp : 0 < ‖h‖ := norm_pos_iff.mpr h0
    calc ‖highOrderCauchyOp k R f (z + h) - highOrderCauchyOp k R f z - L h‖
        ≤ C * ‖h‖ ^ (1 + (α : ℝ)) := h1
      _ = (C * ‖h‖ ^ (α : ℝ)) * ‖h‖ := by rw [Real.rpow_add hp, Real.rpow_one]; ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh_c.le hp.le

/-- **Theorem 3.4 (`∂`-derivative on `ball 0 R`)**: for `0 < α < 1`, `0 < R`, `f ∈ C^{k+1+α}(D_R)`,
and `z ∈ ball 0 R`, `∂(^{k+2} T f)(z) = ^{k+3} T f(z)`. -/
theorem wirtingerDerivOn_highOrderCauchyOp_ball
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {R : ℝ} (hR : 0 < R) (k : ℕ) {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha (k + 1) α R f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    wirtingerDerivOn (ball (0 : ℂ) R) (highOrderCauchyOp k R f) z =
      highOrderCauchyOp (k + 1) R f z := by
  have hfd := hasFDerivAt_highOrderCauchyOp_ball hα hα1 hR k hf hz
  rw [wirtingerDerivOn_apply, fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz), hfd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lsmul_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, mul_one, map_one,
    Complex.conj_I]
  linear_combination
    -((2 : ℂ)⁻¹ * (highOrderCauchyOp (k + 1) R f z -
      wirtingerIter (closedBall (0 : ℂ) R) (k + 1) 0 f z)) * Complex.I_sq

/-- **Theorem 3.4 (`∂̄`-derivative on `ball 0 R`)**: for `0 < α < 1`, `0 < R`, `f ∈ C^{k+1+α}(D_R)`,
and `z ∈ ball 0 R`, `∂̄(^{k+2} T f)(z) = ∂^{k+1} f(z)`. -/
theorem conjWirtingerDerivOn_highOrderCauchyOp_ball
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {R : ℝ} (hR : 0 < R) (k : ℕ) {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha (k + 1) α R f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    conjWirtingerDerivOn (ball (0 : ℂ) R) (highOrderCauchyOp k R f) z =
      wirtingerIter (closedBall (0 : ℂ) R) (k + 1) 0 f z := by
  have hfd := hasFDerivAt_highOrderCauchyOp_ball hα hα1 hR k hf hz
  rw [conjWirtingerDerivOn_apply, fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz), hfd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lsmul_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, mul_one, map_one,
    Complex.conj_I]
  linear_combination
    ((2 : ℂ)⁻¹ * (highOrderCauchyOp (k + 1) R f z -
      wirtingerIter (closedBall (0 : ℂ) R) (k + 1) 0 f z)) * Complex.I_sq

end Theorem34Interior

/-! ### 3. Lemma 3.11: Inductive Decomposition into `^2 T(∂^k f)` and Boundary Derivatives -/

section Lemma311

private theorem differentiableOn_iteratedDeriv_of_isOpen {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) : ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n h) U
  | 0 => by simpa [iteratedDeriv_zero] using hh
  | n + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_of_isOpen hU hh n).deriv hU

private theorem wirtingerDerivOn_eq_deriv_of_differentiableAt {U : Set ℂ} (hU : IsOpen U)
    {h : ℂ → ℂ} {z : ℂ} (hz : z ∈ U) (hh : DifferentiableAt ℂ h z) :
    wirtingerDerivOn U h z = deriv h z := by
  have hfd : HasFDerivAt h (ContinuousLinearMap.lsmul ℝ ℂ (deriv h z)) z := by
    convert hh.hasDerivAt.hasFDerivAt.restrictScalars ℝ using 1
    ext v; simp [mul_comm]
  rw [wirtingerDerivOn_apply, fderivWithin_of_mem_nhds (hU.mem_nhds hz), hfd.fderiv]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_one]
  linear_combination -((2 : ℂ)⁻¹ * deriv h z) * Complex.I_sq

private theorem wirtingerDerivOn_finset_sum {U : Set ℂ} (hU : IsOpen U) {ι : Type*}
    (s : Finset ι) {g : ι → ℂ → ℂ} {z : ℂ} (hz : z ∈ U)
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) z) :
    wirtingerDerivOn U (fun w ↦ ∑ i ∈ s, g i w) z = ∑ i ∈ s, wirtingerDerivOn U (g i) z := by
  have hfd : HasFDerivAt (fun w ↦ ∑ i ∈ s, g i w) (∑ i ∈ s, fderiv ℝ (g i) z) z :=
    HasFDerivAt.fun_sum fun i hi ↦ (hg i hi).hasFDerivAt
  rw [wirtingerDerivOn_apply, fderivWithin_of_mem_nhds (hU.mem_nhds hz), hfd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, wirtingerDerivOn_apply, fderivWithin_of_mem_nhds (hU.mem_nhds hz)]

private theorem wirtingerDerivOn_sub_of_isOpen {U : Set ℂ} (hU : IsOpen U) {g₁ g₂ : ℂ → ℂ}
    {z : ℂ} (hz : z ∈ U) (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ z) :
    wirtingerDerivOn U (fun w ↦ g₁ w - g₂ w) z =
      wirtingerDerivOn U g₁ z - wirtingerDerivOn U g₂ z := by
  have hfd := (hg₁.hasFDerivAt.fun_sub hg₂.hasFDerivAt).fderiv
  rw [wirtingerDerivOn_apply, wirtingerDerivOn_apply, wirtingerDerivOn_apply,
    fderivWithin_of_mem_nhds (hU.mem_nhds hz), fderivWithin_of_mem_nhds (hU.mem_nhds hz),
    fderivWithin_of_mem_nhds (hU.mem_nhds hz), hfd]
  simp only [sub_apply]; ring

/-- **Lemma 3.11 (`main.tex:452–455`)**: for `0 < α < 1`, `0 < R`, `k : ℕ`, `f ∈ C^{k+α}(D_R)`,
and `z ∈ ball 0 R`,
`^{k+2} T f(z) = ^2 T(∂^k f)(z) - ∑_{i=1}^k ∂^i S_b(∂^{k-i} f)(z)`. -/
theorem highOrderCauchyOp_eq_sub_sum_conjCauchyBoundaryOp
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {R : ℝ} (hR : 0 < R) (k : ℕ) {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha k α R f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    highOrderCauchyOp k R f z =
      highOrderCauchyOp 0 R (wirtingerIter (closedBall (0 : ℂ) R) k 0 f) z -
        ∑ i ∈ Finset.Icc 1 k,
          iteratedDeriv i
            (conjCauchyBoundaryOp R (wirtingerIter (closedBall (0 : ℂ) R) (k - i) 0 f)) z := by
  set D := closedBall (0 : ℂ) R
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hf_k : IsDiskCkAlpha k α R f := isDiskCkAlpha_of_succ hα1.le hR hf
    have hEq_ih : EqOn (highOrderCauchyOp k R f)
        (fun w ↦ highOrderCauchyOp 0 R (wirtingerIter D k 0 f) w -
          ∑ i ∈ Finset.Icc 1 k,
            iteratedDeriv i (conjCauchyBoundaryOp R (wirtingerIter D (k - i) 0 f)) w)
        (ball (0 : ℂ) R) := fun w hw ↦ ih hf_k hw
    have hgk : IsDiskCkAlpha 1 α R (wirtingerIter D k 0 f) :=
      isDiskCkAlpha_wirtingerIter hR (k := k + 1) (i := k) (j := 0) (m := 1) (by omega) hf
    have hgk1 : IsDiskCkAlpha 0 α R (wirtingerIter D (k + 1) 0 f) :=
      isDiskCkAlpha_wirtingerIter hR (k := k + 1) (i := k + 1) (j := 0) (m := 0) (by omega) hf
    have hT_reg := cauchyGreenOp_isDiskC1Alpha hα hα1 hR hgk1
    have hT_diff : DifferentiableAt ℝ (cauchyGreenOp R (wirtingerIter D (k + 1) 0 f)) z :=
      ((isDiskCkAlpha_iff.mp hT_reg.1).1.differentiableOn one_ne_zero).differentiableAt
        (closedBall_mem_nhds_of_mem hz)
    have hT_del : wirtingerDerivOn (ball (0 : ℂ) R)
        (cauchyGreenOp R (wirtingerIter D (k + 1) 0 f)) z =
        highOrderCauchyOp 0 R (wirtingerIter D (k + 1) 0 f) z := by
      rw [wirtingerDerivOn_eq_tauCeti_of_mem_nhds (isOpen_ball.mem_nhds hz),
        ← wirtingerDerivOn_eq_tauCeti_of_mem_nhds (closedBall_mem_nhds_of_mem hz)]
      exact hT_reg.2.2 z (ball_subset_closedBall hz)
    have hSb_holo : ∀ j : ℕ, j ≤ k →
        DifferentiableOn ℂ (conjCauchyBoundaryOp R (wirtingerIter D j 0 f)) (ball (0 : ℂ) R) := by
      intro j hj
      have hj_cont : ContinuousOn (wirtingerIter D j 0 f) (sphere (0 : ℂ) R) :=
        ((contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := k + 1) (i := j) (j := 0)
          (isDiskCkAlpha_iff.mp hf).1 (by omega)).continuousOn).mono sphere_subset_closedBall
      exact differentiableOn_conjCauchyBoundaryOp hR hj_cont
    have hSbk_diffC : DifferentiableAt ℂ (conjCauchyBoundaryOp R (wirtingerIter D k 0 f)) z :=
      (hSb_holo k le_rfl).differentiableAt (isOpen_ball.mem_nhds hz)
    have h0_eq : EqOn (highOrderCauchyOp 0 R (wirtingerIter D k 0 f))
        (fun w ↦ cauchyGreenOp R (wirtingerIter D (k + 1) 0 f) w -
          conjCauchyBoundaryOp R (wirtingerIter D k 0 f) w) (ball (0 : ℂ) R) := fun w hw ↦ by
      simpa [wirtingerIter_succ_left] using
        highOrderCauchyOp_zero_eq_sub_conjCauchyBoundaryOp hR hgk hw
    have h0_diff : DifferentiableAt ℝ (highOrderCauchyOp 0 R (wirtingerIter D k 0 f)) z :=
      (hT_diff.sub (hSbk_diffC.restrictScalars ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) R, isOpen_ball.mem_nhds hz, h0_eq⟩)
    have h0_del : wirtingerDerivOn (ball (0 : ℂ) R)
        (highOrderCauchyOp 0 R (wirtingerIter D k 0 f)) z =
        highOrderCauchyOp 0 R (wirtingerIter D (k + 1) 0 f) z -
          iteratedDeriv 1 (conjCauchyBoundaryOp R (wirtingerIter D k 0 f)) z := by
      rw [wirtingerDerivOn_congr h0_eq hz,
        wirtingerDerivOn_sub_of_isOpen isOpen_ball hz hT_diff (hSbk_diffC.restrictScalars ℝ),
        hT_del, wirtingerDerivOn_eq_deriv_of_differentiableAt isOpen_ball hz hSbk_diffC,
        iteratedDeriv_one]
    have hterm_diffC : ∀ i ∈ Finset.Icc 1 k, DifferentiableAt ℂ
        (iteratedDeriv i (conjCauchyBoundaryOp R (wirtingerIter D (k - i) 0 f))) z := fun i _ ↦
      (differentiableOn_iteratedDeriv_of_isOpen isOpen_ball
        (hSb_holo (k - i) (Nat.sub_le k i)) i).differentiableAt (isOpen_ball.mem_nhds hz)
    have hsum_diff : DifferentiableAt ℝ
        (fun w ↦ ∑ i ∈ Finset.Icc 1 k,
          iteratedDeriv i (conjCauchyBoundaryOp R (wirtingerIter D (k - i) 0 f)) w) z :=
      DifferentiableAt.fun_sum fun i hi ↦ (hterm_diffC i hi).restrictScalars ℝ
    have hsum_del : wirtingerDerivOn (ball (0 : ℂ) R)
        (fun w ↦ ∑ i ∈ Finset.Icc 1 k,
          iteratedDeriv i (conjCauchyBoundaryOp R (wirtingerIter D (k - i) 0 f)) w) z =
        ∑ i ∈ Finset.Icc 1 k,
          iteratedDeriv (i + 1) (conjCauchyBoundaryOp R (wirtingerIter D (k - i) 0 f)) z := by
      rw [wirtingerDerivOn_finset_sum isOpen_ball _ hz
        (fun i hi ↦ (hterm_diffC i hi).restrictScalars ℝ)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [wirtingerDerivOn_eq_deriv_of_differentiableAt isOpen_ball hz (hterm_diffC i hi),
        ← iteratedDeriv_succ]
    have hlhs := wirtingerDerivOn_highOrderCauchyOp_ball hα hα1 hR k hf hz
    rw [wirtingerDerivOn_congr hEq_ih hz,
      wirtingerDerivOn_sub_of_isOpen isOpen_ball hz h0_diff hsum_diff, h0_del, hsum_del] at hlhs
    rw [← hlhs]
    have hreindex : ∑ j ∈ Finset.Icc 1 (k + 1),
        iteratedDeriv j (conjCauchyBoundaryOp R (wirtingerIter D (k + 1 - j) 0 f)) z =
        iteratedDeriv 1 (conjCauchyBoundaryOp R (wirtingerIter D k 0 f)) z +
          ∑ i ∈ Finset.Icc 1 k,
            iteratedDeriv (i + 1) (conjCauchyBoundaryOp R (wirtingerIter D (k - i) 0 f)) z := by
      have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), show k + 1 - 1 = k by omega]
      congr 1
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro i hi; refine ⟨i + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hi ⊢; omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        rw [show j - 1 + 1 = j by omega, show k - (j - 1) = k + 1 - j by omega]
    rw [hreindex]; ring

end Lemma311

end Papers.arxiv_2206_08314
