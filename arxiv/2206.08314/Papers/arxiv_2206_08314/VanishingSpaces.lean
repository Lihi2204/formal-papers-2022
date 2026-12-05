module

public import Papers.arxiv_2206_08314.HolderSpaces

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.MetricSpace.Holder

/-!
# Vanishing-Order Estimates and `C_0^{k+α}` Banach Spaces (`arXiv:2206.08314v1`)

This module formalizes Lemmas 2.3–2.5 of Yifei Pan's paper *On local existence of solutions for
nonlinear systems of Cauchy-Riemann operator of any order in the plane* (`arXiv:2206.08314v1`):

- **Lemma 2.3**: The vanishing-order estimate `‖f‖ ≤ C R^k ‖f‖^{(k)}` for `f ∈ C_0^{k+α}(D_R)`
  with explicit `R`-independent constant `6^k / k!`.
- **Lemma 2.4**: The lower-order derivative estimate `‖f‖^{(l)} ≤ C R^{m-l} ‖f‖^{(m)}` for
  `l ≤ m` and `f ∈ C_0^{m+α}(D_R)`.
- **Lemma 2.5**: The Banach space `DiskCkAlphaZeroSpace k α R` (`C_0^{k+α}(D_R)` with norm
  `‖f‖^{(k)}`) and its product Banach space `Fin n → DiskCkAlphaZeroSpace m α R`.

All results are proved under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2206.08314v1`), Section 2 (lines 192–232).
-/

public section

namespace Papers.arxiv_2206_08314

open MeasureTheory Complex Set Metric Filter
open scoped NNReal Real Topology ComplexConjugate BoundedContinuousFunction

/-! ### 3. Vanishing-Order Estimate (Lemma 2.3) -/

section VanishingOrderSection

/-- Helper: radial average `G(z) = ∫_0^1 w(t) g(t z) dt` preserves continuity and `α`-Hölder
regularity on `closedBall 0 R`, with `‖G‖ ≤ (∫_0^1 w(t) dt) ‖g‖`. -/
private lemma diskHolderNorm_radialIntegral_le {α : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    {g : ℂ → ℂ} (hgc : ContinuousOn g (closedBall (0 : ℂ) R))
    (hg : MemHolder α ((closedBall (0 : ℂ) R).domRestrict g))
    {w : ℝ → ℝ} (hwc : ContinuousOn w (Icc (0 : ℝ) 1)) (hw : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) :
    let G : ℂ → ℂ := fun z ↦ ∫ t in (0 : ℝ)..1, w t • g ((t : ℂ) * z)
    ContinuousOn G (closedBall (0 : ℂ) R) ∧
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict G) ∧
      diskHolderNorm α R G ≤ (∫ t in (0 : ℝ)..1, w t) * diskHolderNorm α R g := by
  intro G
  set D := closedBall (0 : ℂ) R
  have hmaps : ∀ z ∈ D, MapsTo (fun t : ℝ ↦ (t : ℂ) * z) (Icc (0 : ℝ) 1) D := fun z hz t ht ↦ by
    simp only [D, mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans (mem_closedBall_zero_iff.mp hz)
  have hint_z : ∀ z ∈ D, IntervalIntegrable (fun t : ℝ ↦ w t • g ((t : ℂ) * z)) volume 0 1 :=
    fun z hz ↦ ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]
      exact hwc.smul (hgc.comp (Complex.ofRealCLM.continuous.continuousOn.mul continuousOn_const)
        (hmaps z hz)))
  have hW_nn : 0 ≤ ∫ t in (0 : ℝ)..1, w t :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ hw t ht
  have hcont : ContinuousOn G D := by
    have hunif := Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous hgc)
    rw [Metric.continuousOn_iff]
    intro z hz ε hε
    set W1 : ℝ := (∫ t in (0 : ℝ)..1, w t) + 1
    obtain ⟨δ, hδ, hδ_bd⟩ := hunif (ε / W1) (div_pos hε (by linarith))
    refine ⟨δ, hδ, fun z' hz' hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    rw [show G z' - G z = ∫ t in (0 : ℝ)..1, w t • (g ((t : ℂ) * z') - g ((t : ℂ) * z)) by
      simp_rw [smul_sub]; exact (intervalIntegral.integral_sub (hint_z z' hz') (hint_z z hz)).symm]
    have hle : ‖∫ t in (0 : ℝ)..1, w t • (g ((t : ℂ) * z') - g ((t : ℂ) * z))‖ ≤
        ∫ t in (0 : ℝ)..1, w t * (ε / W1) :=
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun t ht ↦ by
          have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
          rw [norm_smul, Real.norm_of_nonneg (hw t ht')]
          have hd : dist ((t : ℂ) * z') ((t : ℂ) * z) < δ := by
            rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht'.1]
            exact (mul_le_of_le_one_left (norm_nonneg _) ht'.2).trans_lt hdist
          exact mul_le_mul_of_nonneg_left
            (by simpa [dist_eq_norm] using (hδ_bd _ (hmaps z' hz' ht') _ (hmaps z hz ht') hd).le)
            (hw t ht'))
        (ContinuousOn.intervalIntegrable (μ := volume)
          (by rw [uIcc_of_le zero_le_one]; exact hwc.mul continuousOn_const))
    rw [intervalIntegral.integral_mul_const] at hle
    exact hle.trans_lt (by
      calc (∫ t in (0 : ℝ)..1, w t) * (ε / W1) < W1 * (ε / W1) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
        _ = ε := mul_div_cancel₀ ε (by linarith))
  set C : ℝ≥0 := NNReal.mk ((∫ t in (0 : ℝ)..1, w t) * holderSeminorm α R g)
    (mul_nonneg hW_nn (holderSeminorm_nonneg α R g))
  have hhw : HolderOnWith C α G D := HolderOnWith.of_dist_le fun z hz z' hz' ↦ by
    rw [dist_eq_norm, show G z - G z' =
        ∫ t in (0 : ℝ)..1, w t • (g ((t : ℂ) * z) - g ((t : ℂ) * z')) by
      simp_rw [smul_sub]; exact (intervalIntegral.integral_sub (hint_z z hz) (hint_z z' hz')).symm]
    have h1 : ‖∫ t in (0 : ℝ)..1, w t • (g ((t : ℂ) * z) - g ((t : ℂ) * z'))‖ ≤
        ∫ t in (0 : ℝ)..1, w t * (holderSeminorm α R g * ‖z - z'‖ ^ (α : ℝ)) :=
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun t ht ↦ by
          have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
          rw [norm_smul, Real.norm_of_nonneg (hw t ht')]
          have hstep : ‖(t : ℂ) * z - (t : ℂ) * z'‖ ^ (α : ℝ) ≤ ‖z - z'‖ ^ (α : ℝ) := by
            rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht'.1]
            exact Real.rpow_le_rpow (mul_nonneg ht'.1 (norm_nonneg _))
              (mul_le_of_le_one_left (norm_nonneg _) ht'.2) (NNReal.coe_nonneg α)
          exact mul_le_mul_of_nonneg_left
            ((norm_sub_le_holderSeminorm hg (hmaps z hz ht') (hmaps z' hz' ht')).trans
              (mul_le_mul_of_nonneg_left hstep (holderSeminorm_nonneg α R g))) (hw t ht'))
        (ContinuousOn.intervalIntegrable (μ := volume)
          (by rw [uIcc_of_le zero_le_one]; exact hwc.mul continuousOn_const))
    rw [intervalIntegral.integral_mul_const] at h1
    simpa only [C, NNReal.coe_mk, dist_eq_norm, mul_assoc] using h1
  have hsup : diskSupNorm R G ≤ (∫ t in (0 : ℝ)..1, w t) * diskSupNorm R g :=
    diskSupNorm_le hR fun z hz ↦ by
      have h1 : ‖∫ t in (0 : ℝ)..1, w t • g ((t : ℂ) * z)‖ ≤
          ∫ t in (0 : ℝ)..1, w t * diskSupNorm R g :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Filter.Eventually.of_forall fun t ht ↦ by
            have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
            rw [norm_smul, Real.norm_of_nonneg (hw t ht')]
            exact mul_le_mul_of_nonneg_left (norm_le_diskSupNorm hgc (hmaps z hz ht')) (hw t ht'))
          (ContinuousOn.intervalIntegrable (μ := volume)
            (by rw [uIcc_of_le zero_le_one]; exact hwc.mul continuousOn_const))
      rwa [intervalIntegral.integral_mul_const] at h1
  have hhol := holderSeminorm_le_of_holderOnWith hhw
  simp only [C, NNReal.coe_mk] at hhol
  refine ⟨hcont, (HolderWith.restrict_iff.mpr hhw).memHolder, ?_⟩
  rw [diskHolderNorm_def, diskHolderNorm_def, mul_add]
  have hpow : 0 ≤ (2 * R) ^ (α : ℝ) := Real.rpow_nonneg (by linarith) _
  nlinarith

private lemma wirtingerTaylor_zero_at_zero {s : Set ℂ} {n : ℕ} {f : ℂ → ℂ}
    (hf0 : ∀ i j : ℕ, i + j < n + 1 → wirtingerIter s i j f 0 = 0) (z : ℂ) :
    wirtingerTaylor s n f z 0 = 0 := by
  rw [wirtingerTaylor_apply]
  refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun i hi ↦ ?_
  have hln := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hil := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hf0 i (l - i) (by omega)]; simp

/-- Each `k`-th order Wirtinger derivative norm is bounded by `diskCkNorm k α R f`. -/
theorem diskHolderNorm_wirtingerIter_le_diskCkNorm {α : ℝ≥0} {R : ℝ} {k i : ℕ} (hi : i ≤ k)
    (f : ℂ → ℂ) :
    diskHolderNorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f) ≤
      diskCkNorm k α R f := by
  rw [diskCkNorm_def]
  exact Finset.le_sup'
    (fun j ↦ diskHolderNorm α R (wirtingerIter (closedBall (0 : ℂ) R) j (k - j) f))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Supremum vanishing-order bound `|f|_D ≤ (2^k / k!) R^k ‖f‖^{(k)}` (valid for all `α : ℝ≥0`,
used for completeness in Lemma 2.5). -/
theorem diskSupNorm_le_of_isDiskCkAlphaZero {α : ℝ≥0} {R : ℝ} (hR : 0 < R) {k : ℕ} {f : ℂ → ℂ}
    (hf : IsDiskCkAlphaZero k α R f) :
    diskSupNorm R f ≤ ((2 : ℝ) ^ k / (Nat.factorial k : ℝ)) * R ^ k * diskCkNorm k α R f := by
  rcases isDiskCkAlphaZero_iff.mp hf with ⟨hf_ck, hf_zero⟩
  rcases isDiskCkAlpha_iff.mp hf_ck with ⟨hcd, _⟩
  cases k with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, diskCkNorm_zero]
    exact diskSupNorm_le_diskHolderNorm hR.le f
  | succ n =>
    set D := closedBall (0 : ℂ) R
    have h0D : (0 : ℂ) ∈ D := mem_closedBall_self hR.le
    refine diskSupNorm_le hR.le fun z hz ↦ ?_
    have hfz := wirtingerTaylor_integral_remainder hR h0D hz hcd
    rw [wirtingerTaylor_zero_at_zero hf_zero, sub_zero] at hfz
    simp only [zero_add, sub_zero] at hfz
    rw [hfz]
    have hw_cont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ n / (Nat.factorial n : ℝ))
        (Icc (0 : ℝ) 1) := ((continuousOn_const.sub continuousOn_id).pow n).div_const _
    set B := (2 : ℝ) ^ (n + 1) * R ^ (n + 1) * diskCkNorm (n + 1) α R f
    have hbd : ‖∫ t in (0 : ℝ)..1, ((1 - t) ^ n / (Nat.factorial n : ℝ)) •
          ∑ i ∈ Finset.range (n + 2), (Nat.choose (n + 1) i : ℂ) *
            wirtingerIter D i (n + 1 - i) f ((t : ℂ) * z) * z ^ i *
            (conj z) ^ (n + 1 - i)‖ ≤
        ∫ t in (0 : ℝ)..1, ((1 - t) ^ n / (Nat.factorial n : ℝ)) * B :=
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun t ht ↦ by
          have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
          have hw : 0 ≤ (1 - t) ^ n / (Nat.factorial n : ℝ) :=
            div_nonneg (pow_nonneg (sub_nonneg.mpr ht'.2) n) (Nat.cast_nonneg _)
          rw [norm_smul, Real.norm_of_nonneg hw]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hw
          have htz : (t : ℂ) * z ∈ D := by
            simpa only [zero_add, sub_zero] using segment_mapsTo_closedBall h0D hz ht'
          have hsum_le : ∑ i ∈ Finset.range (n + 2), ‖(Nat.choose (n + 1) i : ℂ) *
                wirtingerIter D i (n + 1 - i) f ((t : ℂ) * z) * z ^ i * (conj z) ^ (n + 1 - i)‖ ≤
              ∑ i ∈ Finset.range (n + 2), (Nat.choose (n + 1) i : ℝ) *
                (diskCkNorm (n + 1) α R f * R ^ (n + 1)) := Finset.sum_le_sum fun i hi ↦ by
            have hil := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_conj]
            rw [mul_assoc, ← pow_add, show i + (n + 1 - i) = n + 1 by omega]
            have hc := (contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := n + 1)
              (i := i) (j := n + 1 - i) hcd (by omega)).continuousOn
            have hder := (norm_le_diskSupNorm hc htz).trans
              ((diskSupNorm_le_diskHolderNorm (α := α) hR.le _).trans
                (diskHolderNorm_wirtingerIter_le_diskCkNorm (α := α) hil f))
            have hpow := pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz) (n + 1)
            rw [mul_assoc (Nat.choose (n + 1) i : ℝ)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hder hpow (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans hder))
              (Nat.cast_nonneg _)
          refine hsum_le.trans (le_of_eq ?_)
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
          simp only [B]; ring)
        (ContinuousOn.intervalIntegrable (μ := volume)
          (by rw [uIcc_of_le zero_le_one]; exact hw_cont.mul continuousOn_const))
    refine hbd.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_mul_const, integral_one_sub_pow_div_factorial n]
    simp only [B]; ring

/-- **Lemma 2.3** (`main.tex:198-201`): Vanishing-order Hölder norm estimate on `D_R`:
`‖f‖ ≤ (6^k / k!) R^k ‖f‖^{(k)}` for `f ∈ C_0^{k+α}(D_R)`. -/
theorem diskHolderNorm_le_of_isDiskCkAlphaZero {α : ℝ≥0} {R : ℝ} (hR : 0 < R) (hα : (α : ℝ) ≤ 1)
    {k : ℕ} {f : ℂ → ℂ} (hf : IsDiskCkAlphaZero k α R f) :
    diskHolderNorm α R f ≤
      ((6 : ℝ) ^ k / (Nat.factorial k : ℝ)) * R ^ k * diskCkNorm k α R f := by
  rcases isDiskCkAlphaZero_iff.mp hf with ⟨hf_ck, hf_zero⟩
  rcases isDiskCkAlpha_iff.mp hf_ck with ⟨hcd, hhol⟩
  cases k with
  | zero => simp [diskCkNorm_zero]
  | succ n =>
    set D := closedBall (0 : ℂ) R
    have h0D : (0 : ℂ) ∈ D := mem_closedBall_self hR.le
    set w : ℝ → ℝ := fun t ↦ (1 - t) ^ n / (Nat.factorial n : ℝ)
    have hwc : ContinuousOn w (Icc (0 : ℝ) 1) :=
      ((continuousOn_const.sub continuousOn_id).pow n).div_const _
    have hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t := fun t ht ↦
      div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) n) (Nat.cast_nonneg _)
    set a : ℕ → ℂ → ℂ := fun i z ↦
      ∫ t in (0 : ℝ)..1, w t • wirtingerIter D i (n + 1 - i) f ((t : ℂ) * z)
    set term : ℕ → ℂ → ℂ := fun i ↦
      (Nat.choose (n + 1) i : ℂ) • (a i * fun z : ℂ ↦ z ^ i * conj z ^ (n + 1 - i))
    have hrepr : EqOn f (∑ i ∈ Finset.range (n + 2), term i) D := fun z hz ↦ by
      have hfz := wirtingerTaylor_integral_remainder hR h0D hz hcd
      rw [wirtingerTaylor_zero_at_zero hf_zero, sub_zero] at hfz
      simp only [zero_add, sub_zero] at hfz
      rw [hfz, Finset.sum_apply]
      have hmaps : MapsTo (fun t : ℝ ↦ (t : ℂ) * z) (Icc (0 : ℝ) 1) D := fun t ht ↦ by
        simpa only [zero_add, sub_zero] using segment_mapsTo_closedBall h0D hz ht
      have hseg_c : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * z) (Icc (0 : ℝ) 1) :=
        Complex.ofRealCLM.continuous.continuousOn.mul continuousOn_const
      have hsm : (fun t : ℝ ↦ w t • ∑ i ∈ Finset.range (n + 2), (Nat.choose (n + 1) i : ℂ) *
            wirtingerIter D i (n + 1 - i) f ((t : ℂ) * z) * z ^ i * (conj z) ^ (n + 1 - i)) =
          fun t : ℝ ↦ ∑ i ∈ Finset.range (n + 2), ((Nat.choose (n + 1) i : ℂ) *
            (z ^ i * (conj z) ^ (n + 1 - i))) *
            (w t • wirtingerIter D i (n + 1 - i) f ((t : ℂ) * z)) := by
        ext t; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [Complex.real_smul]; ring
      rw [hsm, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
        simp only [term, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, a]; ring
      · intro i hi
        have hil := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hc := (contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := n + 1)
          (i := i) (j := n + 1 - i) hcd (by omega)).continuousOn
        exact ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le zero_le_one]
          exact continuousOn_const.mul (hwc.smul (hc.comp hseg_c hmaps)))
    have ha_props : ∀ i ∈ Finset.range (n + 2), ContinuousOn (a i) D ∧
        MemHolder α (D.domRestrict (a i)) ∧
        diskHolderNorm α R (a i) ≤
          (1 / (Nat.factorial (n + 1) : ℝ)) * diskCkNorm (n + 1) α R f := fun i hi ↦ by
      have hil := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hc := (contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := n + 1)
        (i := i) (j := n + 1 - i) hcd (by omega)).continuousOn
      have hr := diskHolderNorm_radialIntegral_le hR.le hc (hhol i (n + 1 - i) (by omega)) hwc hw_nn
      refine ⟨hr.1, hr.2.1, hr.2.2.trans ?_⟩
      rw [integral_one_sub_pow_div_factorial n]
      exact mul_le_mul_of_nonneg_left (diskHolderNorm_wirtingerIter_le_diskCkNorm hil f)
        (by positivity)
    rw [diskHolderNorm_congr hrepr]
    have hsum_le := diskHolderNorm_sum_le hR.le (Finset.range (n + 2)) term
      (fun i hi ↦ ((ha_props i hi).1.mul
        ((continuousOn_id.pow i).mul ((Complex.continuous_conj.continuousOn).pow _))).const_smul
          _)
      (fun i hi ↦ (memHolder_mul_closedBall (ha_props i hi).1
        ((continuousOn_id.pow i).mul ((Complex.continuous_conj.continuousOn).pow _))
        (ha_props i hi).2.1 (memHolder_pow_mul_conj_pow hR.le hα i (n + 1 - i))).smul)
    have hterm_le : ∑ i ∈ Finset.range (n + 2), diskHolderNorm α R (term i) ≤
        ∑ i ∈ Finset.range (n + 2), (Nat.choose (n + 1) i : ℝ) *
          (((1 / (Nat.factorial (n + 1) : ℝ)) * diskCkNorm (n + 1) α R f) *
            (3 * R) ^ (n + 1)) := Finset.sum_le_sum fun i hi ↦ by
      have hil := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hmc : ContinuousOn (fun z : ℂ ↦ z ^ i * conj z ^ (n + 1 - i)) D :=
        (continuousOn_id.pow i).mul ((Complex.continuous_conj.continuousOn).pow _)
      have hmm := memHolder_pow_mul_conj_pow hR.le hα i (n + 1 - i)
      rw [diskHolderNorm_smul hR.le _ ((ha_props i hi).1.mul hmc)
        (memHolder_mul_closedBall (ha_props i hi).1 hmc (ha_props i hi).2.1 hmm),
        Complex.norm_natCast]
      have hmul := diskHolderNorm_mul_le hR.le (ha_props i hi).1 hmc (ha_props i hi).2.1 hmm
      have hmon := diskHolderNorm_pow_mul_conj_pow hR hα i (n + 1 - i)
      rw [show i + (n + 1 - i) = n + 1 by omega] at hmon
      exact mul_le_mul_of_nonneg_left (hmul.trans (mul_le_mul (ha_props i hi).2.2 hmon
        (diskHolderNorm_nonneg hR.le hmc) ((diskHolderNorm_nonneg hR.le (ha_props i hi).1).trans
          (ha_props i hi).2.2))) (Nat.cast_nonneg _)
    refine hsum_le.trans (hterm_le.trans (le_of_eq ?_))
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
      mul_pow, show (6 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n + 1) * (3 : ℝ) ^ (n + 1) by
        rw [← mul_pow]; norm_num]
    ring

/-- `R`-independent existential form of Lemma 2.3 (`main.tex:198-201`). -/
theorem exists_const_diskHolderNorm_le_of_isDiskCkAlphaZero (k : ℕ) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ f : ℂ → ℂ, IsDiskCkAlphaZero k α R f →
      diskHolderNorm α R f ≤ C * R ^ k * diskCkNorm k α R f :=
  ⟨(6 : ℝ) ^ k / (Nat.factorial k : ℝ),
    div_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k)),
    fun _ hR _ hf ↦ diskHolderNorm_le_of_isDiskCkAlphaZero hR hα hf⟩

end VanishingOrderSection

/-! ### 4. Lower-Order Derivative Estimate (Lemma 2.4) -/

section LowerOrderSection

/-- Taking a Wirtinger derivative `∂^i ∂̄^j` of order `i + j = l ≤ m` maps `C_0^{m+α}(D_R)` into
`C_0^{(m-l)+α}(D_R)`. -/
theorem isDiskCkAlphaZero_wirtingerIter {α : ℝ≥0} {R : ℝ} (hR : 0 < R) {m l i j : ℕ}
    (hij : i + j = l) (hlm : l ≤ m) {f : ℂ → ℂ} (hf : IsDiskCkAlphaZero m α R f) :
    IsDiskCkAlphaZero (m - l) α R (wirtingerIter (closedBall (0 : ℂ) R) i j f) := by
  rcases isDiskCkAlphaZero_iff.mp hf with ⟨hf_ck, hf_zero⟩
  rcases isDiskCkAlpha_iff.mp hf_ck with ⟨hcd, hhol⟩
  rw [isDiskCkAlphaZero_iff, isDiskCkAlpha_iff]
  refine ⟨⟨?_, fun p q hpq ↦ ?_⟩, fun p q hpq ↦ ?_⟩
  · simpa [hij] using contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := m)
      (i := i) (j := j) hcd (by omega)
  · have hcomp := wirtingerIter_wirtingerIter hR (i₁ := p) (j₁ := q) (i₂ := i) (j₂ := j)
      (hcd.of_le (by norm_cast; omega))
    exact (memHolder_domRestrict_congr hcomp).mpr (hhol (p + i) (q + j) (by omega))
  · have hcomp := wirtingerIter_wirtingerIter hR (i₁ := p) (j₁ := q) (i₂ := i) (j₂ := j)
      (hcd.of_le (by norm_cast; omega))
    rw [hcomp (mem_closedBall_self hR.le)]
    exact hf_zero (p + i) (q + j) (by omega)

/-- For `i + j = l ≤ m`, `‖∂^i ∂̄^j f‖^{(m-l)} ≤ ‖f‖^{(m)}`. -/
theorem diskCkNorm_wirtingerIter_le {α : ℝ≥0} {R : ℝ} (hR : 0 < R) {m l i j : ℕ}
    (hij : i + j = l) (hlm : l ≤ m) {f : ℂ → ℂ}
    (hcd : ContDiffOn ℝ m f (closedBall (0 : ℂ) R)) :
    diskCkNorm (m - l) α R (wirtingerIter (closedBall (0 : ℂ) R) i j f) ≤
      diskCkNorm m α R f := by
  rw [diskCkNorm_def]
  refine Finset.sup'_le _ _ fun p hp ↦ ?_
  have hp' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hcomp := wirtingerIter_wirtingerIter hR (i₁ := p) (j₁ := m - l - p) (i₂ := i) (j₂ := j)
    (hcd.of_le (by norm_cast; omega))
  rw [diskHolderNorm_congr hcomp, show m - l - p + j = m - (p + i) by omega]
  exact diskHolderNorm_wirtingerIter_le_diskCkNorm (by omega) f

/-- **Lemma 2.4** (`main.tex:216-219`): Lower-order derivative estimate on `D_R`:
`‖f‖^{(l)} ≤ (6^{m-l} / (m-l)!) R^{m-l} ‖f‖^{(m)}` for `l ≤ m` and `f ∈ C_0^{m+α}(D_R)`. -/
theorem diskCkNorm_le_of_isDiskCkAlphaZero {α : ℝ≥0} {R : ℝ} (hR : 0 < R) (hα : (α : ℝ) ≤ 1)
    {l m : ℕ} (hlm : l ≤ m) {f : ℂ → ℂ} (hf : IsDiskCkAlphaZero m α R f) :
    diskCkNorm l α R f ≤
      ((6 : ℝ) ^ (m - l) / (Nat.factorial (m - l) : ℝ)) * R ^ (m - l) * diskCkNorm m α R f := by
  rw [diskCkNorm_def]
  refine Finset.sup'_le _ _ fun i hi ↦ ?_
  have hil := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hwi := isDiskCkAlphaZero_wirtingerIter hR (i := i) (j := l - i) (by omega) hlm hf
  have h1 := diskHolderNorm_le_of_isDiskCkAlphaZero hR hα hwi
  have h2 := diskCkNorm_wirtingerIter_le (α := α) hR (i := i) (j := l - i) (by omega) hlm
    (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp hf).1).1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- `R`-independent existential form of Lemma 2.4 (`main.tex:216-219`). -/
theorem exists_const_diskCkNorm_le_of_isDiskCkAlphaZero {l m : ℕ} (hlm : l ≤ m) {α : ℝ≥0}
    (hα : (α : ℝ) ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ f : ℂ → ℂ, IsDiskCkAlphaZero m α R f →
      diskCkNorm l α R f ≤ C * R ^ (m - l) * diskCkNorm m α R f :=
  ⟨(6 : ℝ) ^ (m - l) / (Nat.factorial (m - l) : ℝ),
    div_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _)),
    fun _ hR _ hf ↦ diskCkNorm_le_of_isDiskCkAlphaZero hR hα hlm hf⟩

end LowerOrderSection

/-! ### 5. Banach Space `DiskCkAlphaZeroSpace` and Product Space (Lemma 2.5) -/

section BanachSpaceSection

/-- The Banach space `C_0^{k+α}(D_R)` of `C^{k+α}` functions on `D_R = closedBall (0 : ℂ) R`
whose Wirtinger derivatives of order `< k` vanish at `0`, extended by `0` outside `D_R`
(Section 2.2, Lemma 2.5). -/
structure DiskCkAlphaZeroSpace (k : ℕ) (α : ℝ≥0) (R : ℝ) where
  /-- Underlying complex-valued function on `ℂ`, vanishing outside `closedBall (0 : ℂ) R`. -/
  toFun : ℂ → ℂ
  /-- Regularity and origin-vanishing predicate `IsDiskCkAlphaZero k α R toFun`. -/
  mem : IsDiskCkAlphaZero k α R toFun
  /-- Canonical zero extension outside `closedBall (0 : ℂ) R` for extensionality. -/
  support_zero : ∀ z ∉ closedBall (0 : ℂ) R, toFun z = 0

private lemma subsingleton_closedBall_of_le_zero {R : ℝ} (hR : R ≤ 0) :
    Subsingleton (closedBall (0 : ℂ) R) := ⟨fun x y ↦ Subtype.ext <| by
  rw [norm_eq_zero.mp (le_antisymm ((mem_closedBall_zero_iff.mp x.2).trans hR) (norm_nonneg _)),
    norm_eq_zero.mp (le_antisymm ((mem_closedBall_zero_iff.mp y.2).trans hR) (norm_nonneg _))]⟩

private lemma memHolder_of_le_zero {α : ℝ≥0} {R : ℝ} (hR : R ≤ 0) (f : ℂ → ℂ) :
    MemHolder α ((closedBall (0 : ℂ) R).domRestrict f) :=
  have := subsingleton_closedBall_of_le_zero hR
  (show HolderWith 0 α ((closedBall (0 : ℂ) R).domRestrict f) from
    fun x y ↦ by rw [Subsingleton.elim x y]; simp).memHolder

private lemma holderSeminorm_eq_zero_of_le_zero {α : ℝ≥0} {R : ℝ} (hR : R ≤ 0) (f : ℂ → ℂ) :
    holderSeminorm α R f = 0 := by
  have := subsingleton_closedBall_of_le_zero hR
  rw [holderSeminorm_def, (memHolder_of_le_zero hR f).nnHolderNorm_eq_zero.mpr
    (fun x y ↦ by rw [Subsingleton.elim x y])]; rfl

private lemma fderivWithin_closedBall_of_le_zero {R : ℝ} (hR : R ≤ 0) (f : ℂ → ℂ) :
    fderivWithin ℝ f (closedBall (0 : ℂ) R) 0 = 0 := by
  have h0 : HasFDerivWithinAt f (0 : ℂ →L[ℝ] ℂ) (closedBall (0 : ℂ) R) 0 := by
    rcases lt_or_eq_of_le hR with hlt | rfl
    · rw [closedBall_eq_empty.mpr hlt, hasFDerivWithinAt_iff_isLittleO, nhdsWithin_empty]
      exact Asymptotics.isLittleO_iff.mpr fun c _ ↦ by simp
    · rw [closedBall_zero, hasFDerivWithinAt_iff_isLittleO, nhdsWithin_singleton]
      exact Asymptotics.isLittleO_iff.mpr fun c _ ↦ by simp
  simp [fderivWithin_def, h0]

private lemma wirtingerIter_of_le_zero_at_zero {R : ℝ} (hR : R ≤ 0) {i j : ℕ}
    (hij : 1 ≤ i + j) (f : ℂ → ℂ) :
    wirtingerIter (closedBall (0 : ℂ) R) i j f 0 = 0 := by
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      simp [wirtingerIter_zero_succ, conjWirtingerDerivOn_apply,
        fderivWithin_closedBall_of_le_zero hR]
  | succ i =>
    simp [wirtingerIter_succ_left, wirtingerDerivOn_apply,
      fderivWithin_closedBall_of_le_zero hR]

/-- The zero function satisfies `IsDiskCkAlphaZero k α R`. -/
theorem isDiskCkAlphaZero_zero (k : ℕ) (α : ℝ≥0) (R : ℝ) :
    IsDiskCkAlphaZero k α R 0 := by
  rw [isDiskCkAlphaZero_iff, isDiskCkAlpha_iff]
  refine ⟨⟨contDiffOn_const, fun i j _ ↦ ?_⟩, fun i j _ ↦ by simp⟩
  rw [wirtingerIter_zero]; exact memHolder_zero

/-- `IsDiskCkAlphaZero k α R` is closed under addition. -/
theorem isDiskCkAlphaZero_add {k : ℕ} {α : ℝ≥0} {R : ℝ} {f g : ℂ → ℂ}
    (hf : IsDiskCkAlphaZero k α R f) (hg : IsDiskCkAlphaZero k α R g) :
    IsDiskCkAlphaZero k α R (f + g) := by
  rcases isDiskCkAlphaZero_iff.mp hf with ⟨hf_ck, hf0⟩
  rcases isDiskCkAlpha_iff.mp hf_ck with ⟨hcd_f, hhol_f⟩
  rcases isDiskCkAlphaZero_iff.mp hg with ⟨hg_ck, hg0⟩
  rcases isDiskCkAlpha_iff.mp hg_ck with ⟨hcd_g, hhol_g⟩
  rw [isDiskCkAlphaZero_iff, isDiskCkAlpha_iff]
  refine ⟨⟨hcd_f.add hcd_g, fun i j hij ↦ ?_⟩, fun i j hij ↦ ?_⟩
  · by_cases hR : 0 < R
    · have heq := wirtingerIter_add (uniqueDiffOn_closedBall_zero hR) (i := i) (j := j)
        (hcd_f.of_le (by norm_cast; omega)) (hcd_g.of_le (by norm_cast; omega))
      exact (memHolder_domRestrict_congr heq).mpr ((hhol_f i j hij).add (hhol_g i j hij))
    · exact memHolder_of_le_zero (not_lt.mp hR) _
  · by_cases hR : 0 < R
    · have heq := wirtingerIter_add (uniqueDiffOn_closedBall_zero hR) (i := i) (j := j)
        (hcd_f.of_le (by norm_cast; omega)) (hcd_g.of_le (by norm_cast; omega))
      rw [heq (mem_closedBall_self hR.le), Pi.add_apply, hf0 i j hij, hg0 i j hij, add_zero]
    · by_cases h0 : i + j = 0
      · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
        simpa [wirtingerIter_zero_zero] using congrArg₂ (· + ·) (hf0 0 0 hij) (hg0 0 0 hij)
      · exact wirtingerIter_of_le_zero_at_zero (not_lt.mp hR) (by omega) _

/-- `IsDiskCkAlphaZero k α R` is closed under `ℂ`-scalar multiplication. -/
theorem isDiskCkAlphaZero_smul_complex {k : ℕ} {α : ℝ≥0} {R : ℝ} (c : ℂ) {f : ℂ → ℂ}
    (hf : IsDiskCkAlphaZero k α R f) : IsDiskCkAlphaZero k α R (c • f) := by
  rcases isDiskCkAlphaZero_iff.mp hf with ⟨hf_ck, hf0⟩
  rcases isDiskCkAlpha_iff.mp hf_ck with ⟨hcd_f, hhol_f⟩
  rw [isDiskCkAlphaZero_iff, isDiskCkAlpha_iff]
  refine ⟨⟨contDiffOn_const.mul hcd_f, fun i j hij ↦ ?_⟩, fun i j hij ↦ ?_⟩
  · by_cases hR : 0 < R
    · have heq := wirtingerIter_smul_complex (uniqueDiffOn_closedBall_zero hR) c (i := i) (j := j)
        (hcd_f.of_le (by norm_cast; omega))
      exact (memHolder_domRestrict_congr heq).mpr (hhol_f i j hij).smul
    · exact memHolder_of_le_zero (not_lt.mp hR) _
  · by_cases hR : 0 < R
    · have heq := wirtingerIter_smul_complex (uniqueDiffOn_closedBall_zero hR) c (i := i) (j := j)
        (hcd_f.of_le (by norm_cast; omega))
      rw [heq (mem_closedBall_self hR.le), Pi.smul_apply, hf0 i j hij, smul_zero]
    · by_cases h0 : i + j = 0
      · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
        simpa [wirtingerIter_zero_zero] using congrArg (c • ·) (hf0 0 0 hij)
      · exact wirtingerIter_of_le_zero_at_zero (not_lt.mp hR) (by omega) _

namespace DiskCkAlphaZeroSpace

variable {k : ℕ} {α : ℝ≥0} {R : ℝ}

instance : CoeFun (DiskCkAlphaZeroSpace k α R) (fun _ ↦ ℂ → ℂ) := ⟨fun f ↦ f.toFun⟩

/-- Extensionality for `DiskCkAlphaZeroSpace`. -/
@[ext] theorem ext {f g : DiskCkAlphaZeroSpace k α R} (h : ∀ z, f z = g z) : f = g := by
  cases f; cases g; congr 1; exact funext h

/-- `toFun` is injective. -/
theorem toFun_injective :
    Function.Injective (toFun : DiskCkAlphaZeroSpace k α R → ℂ → ℂ) :=
  fun _ _ h ↦ ext fun z ↦ congr_fun h z

/-- Construct a `DiskCkAlphaZeroSpace` element from `f : ℂ → ℂ` satisfying
`IsDiskCkAlphaZero k α R f`, truncating to `0` outside `closedBall 0 R`. -/
noncomputable def ofFun (f : ℂ → ℂ) (hf : IsDiskCkAlphaZero k α R f) :
    DiskCkAlphaZeroSpace k α R where
  toFun := (closedBall (0 : ℂ) R).indicator f
  mem := by
    set D := closedBall (0 : ℂ) R
    set g : ℂ → ℂ := D.indicator f
    have heq : EqOn g f D := fun z hz ↦ Set.indicator_of_mem hz f
    rcases isDiskCkAlphaZero_iff.mp hf with ⟨hf_ck, hf0⟩
    rcases isDiskCkAlpha_iff.mp hf_ck with ⟨hcd, hhol⟩
    rw [isDiskCkAlphaZero_iff, isDiskCkAlpha_iff]
    refine ⟨⟨hcd.congr heq, fun i j hij ↦ ?_⟩, fun i j hij ↦ ?_⟩
    · exact (memHolder_domRestrict_congr (wirtingerIter_congr heq)).mpr (hhol i j hij)
    · by_cases h0D : (0 : ℂ) ∈ D
      · rw [wirtingerIter_congr heq h0D]; exact hf0 i j hij
      · have hR : R ≤ 0 := by
          by_contra hlt; push Not at hlt; exact h0D (mem_closedBall_self hlt.le)
        by_cases h0 : i + j = 0
        · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
          rw [wirtingerIter_zero_zero]; exact Set.indicator_of_notMem h0D f
        · exact wirtingerIter_of_le_zero_at_zero hR (by omega) g
  support_zero _ hz := Set.indicator_of_notMem hz f

/-- Pointwise evaluation of `DiskCkAlphaZeroSpace.ofFun`. -/
@[simp] theorem ofFun_apply (f : ℂ → ℂ) (hf : IsDiskCkAlphaZero k α R f) (z : ℂ) :
    ofFun f hf z = (closedBall (0 : ℂ) R).indicator f z := by rfl

/-- On `closedBall 0 R`, `DiskCkAlphaZeroSpace.ofFun f hf` agrees with `f`. -/
theorem ofFun_apply_of_mem (f : ℂ → ℂ) (hf : IsDiskCkAlphaZero k α R f) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) R) : ofFun f hf z = f z :=
  Set.indicator_of_mem hz f

noncomputable instance : Zero (DiskCkAlphaZeroSpace k α R) :=
  ⟨⟨0, isDiskCkAlphaZero_zero k α R, fun _ _ ↦ rfl⟩⟩

noncomputable instance : Add (DiskCkAlphaZeroSpace k α R) :=
  ⟨fun f g ↦ ⟨f.toFun + g.toFun, isDiskCkAlphaZero_add f.mem g.mem,
    fun z hz ↦ by simp [f.support_zero z hz, g.support_zero z hz]⟩⟩

noncomputable instance : SMul ℂ (DiskCkAlphaZeroSpace k α R) :=
  ⟨fun c f ↦ ⟨c • f.toFun, isDiskCkAlphaZero_smul_complex c f.mem,
    fun z hz ↦ by simp [f.support_zero z hz]⟩⟩

noncomputable instance : Neg (DiskCkAlphaZeroSpace k α R) := ⟨fun f ↦ (-1 : ℂ) • f⟩
noncomputable instance : Sub (DiskCkAlphaZeroSpace k α R) := ⟨fun f g ↦ f + -g⟩
noncomputable instance : SMul ℝ (DiskCkAlphaZeroSpace k α R) := ⟨fun c f ↦ (c : ℂ) • f⟩
noncomputable instance : SMul ℕ (DiskCkAlphaZeroSpace k α R) := ⟨fun n f ↦ (n : ℂ) • f⟩
noncomputable instance : SMul ℤ (DiskCkAlphaZeroSpace k α R) := ⟨fun n f ↦ (n : ℂ) • f⟩

/-- `toFun` commutes with addition. -/
theorem toFun_add (f g : DiskCkAlphaZeroSpace k α R) : (f + g).toFun = f.toFun + g.toFun := rfl
/-- `toFun` commutes with `ℂ`-scalar multiplication. -/
theorem toFun_smul_complex (c : ℂ) (f : DiskCkAlphaZeroSpace k α R) :
    (c • f).toFun = c • f.toFun := rfl

/-- Pointwise evaluation of `0` in `DiskCkAlphaZeroSpace`. -/
@[simp] theorem zero_apply (z : ℂ) : (0 : DiskCkAlphaZeroSpace k α R) z = 0 := rfl
/-- Pointwise evaluation of `f + g` in `DiskCkAlphaZeroSpace`. -/
@[simp] theorem add_apply (f g : DiskCkAlphaZeroSpace k α R) (z : ℂ) :
    (f + g) z = f z + g z := rfl
/-- Pointwise evaluation of `ℂ`-scalar multiplication in `DiskCkAlphaZeroSpace`. -/
@[simp] theorem smul_complex_apply (c : ℂ) (f : DiskCkAlphaZeroSpace k α R) (z : ℂ) :
    (c • f) z = c * f z := rfl
/-- Pointwise evaluation of `ℝ`-scalar multiplication in `DiskCkAlphaZeroSpace`. -/
@[simp] theorem smul_real_apply (c : ℝ) (f : DiskCkAlphaZeroSpace k α R) (z : ℂ) :
    (c • f) z = (c : ℂ) * f z := rfl
/-- Pointwise evaluation of `-f` in `DiskCkAlphaZeroSpace`. -/
@[simp] theorem neg_apply (f : DiskCkAlphaZeroSpace k α R) (z : ℂ) : (-f) z = -f z := by
  change ((-1 : ℂ) • f) z = -f z; simp
/-- Pointwise evaluation of `f - g` in `DiskCkAlphaZeroSpace`. -/
@[simp] theorem sub_apply (f g : DiskCkAlphaZeroSpace k α R) (z : ℂ) :
    (f - g) z = f z - g z := by
  change (f + -g) z = f z - g z; simp [sub_eq_add_neg]

/-- `toFun` commutes with `ℕ`-scalar multiplication. -/
theorem toFun_nsmul (n : ℕ) (f : DiskCkAlphaZeroSpace k α R) :
    (n • f).toFun = n • f.toFun := by ext z; change (n : ℂ) * f z = n • f z; simp
/-- `toFun` commutes with `ℤ`-scalar multiplication. -/
theorem toFun_zsmul (n : ℤ) (f : DiskCkAlphaZeroSpace k α R) :
    (n • f).toFun = n • f.toFun := by ext z; change (n : ℂ) * f z = n • f z; simp
/-- `toFun` commutes with negation. -/
theorem toFun_neg (f : DiskCkAlphaZeroSpace k α R) : (-f).toFun = -f.toFun := by
  ext z; exact neg_apply f z
/-- `toFun` commutes with subtraction. -/
theorem toFun_sub (f g : DiskCkAlphaZeroSpace k α R) :
    (f - g).toFun = f.toFun - g.toFun := by ext z; exact sub_apply f g z
/-- `toFun` commutes with `ℝ`-scalar multiplication. -/
theorem toFun_smul_real (c : ℝ) (f : DiskCkAlphaZeroSpace k α R) :
    (c • f).toFun = c • f.toFun := by ext z; exact smul_real_apply c f z

noncomputable instance : AddCommGroup (DiskCkAlphaZeroSpace k α R) :=
  toFun_injective.addCommGroup toFun rfl (fun _ _ ↦ rfl) toFun_neg toFun_sub
    (fun f n ↦ toFun_nsmul n f) (fun f n ↦ toFun_zsmul n f)

noncomputable instance : Module ℝ (DiskCkAlphaZeroSpace k α R) :=
  toFun_injective.module ℝ
    { toFun := toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } toFun_smul_real

noncomputable instance : Module ℂ (DiskCkAlphaZeroSpace k α R) :=
  toFun_injective.module ℂ
    { toFun := toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

noncomputable instance : IsScalarTower ℝ ℂ (DiskCkAlphaZeroSpace k α R) where
  smul_assoc r c f := ext fun z ↦ by simp [Complex.real_smul, mul_assoc]

/-- The `C_0^{k+α}(D_R)` norm `‖f‖ = ‖f‖^{(k)}` on `DiskCkAlphaZeroSpace k α R`. -/
noncomputable instance instNorm : Norm (DiskCkAlphaZeroSpace k α R) where
  norm f := diskCkNorm k α R f.toFun

/-- Defining formula for the norm on `DiskCkAlphaZeroSpace k α R`. -/
theorem norm_def (f : DiskCkAlphaZeroSpace k α R) : ‖f‖ = diskCkNorm k α R f.toFun := rfl

private lemma diskHolderNorm_eq_zero_of_lt_zero {R : ℝ} (hR : R < 0) (f : ℂ → ℂ) :
    diskHolderNorm α R f = 0 := by
  have hsup : diskSupNorm R f = 0 := by simp [diskSupNorm_def, closedBall_eq_empty.mpr hR]
  rw [diskHolderNorm_def, hsup, holderSeminorm_eq_zero_of_le_zero hR.le]; simp

private lemma diskCkNorm_eq_zero_of_lt_zero {R : ℝ} (hR : R < 0) (f : ℂ → ℂ) :
    diskCkNorm k α R f = 0 := by
  rw [diskCkNorm_def]
  exact Finset.sup'_eq_of_forall _ _ fun _ _ ↦ diskHolderNorm_eq_zero_of_lt_zero hR _

private lemma diskHolderNorm_eq_norm_zero_of_eq_zero (f : ℂ → ℂ) :
    diskHolderNorm α 0 f = ‖f 0‖ := by
  have hsup : diskSupNorm 0 f = ‖f 0‖ := by simp [diskSupNorm_def]
  rw [diskHolderNorm_def, hsup, holderSeminorm_eq_zero_of_le_zero le_rfl]; simp

private lemma diskCkNorm_succ_eq_zero_of_eq_zero (n : ℕ) (f : ℂ → ℂ) :
    diskCkNorm (n + 1) α 0 f = 0 := by
  rw [diskCkNorm_def]
  refine Finset.sup'_eq_of_forall _ _ fun i hi ↦ ?_
  have hil := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [diskHolderNorm_eq_norm_zero_of_eq_zero,
    wirtingerIter_of_le_zero_at_zero le_rfl (by omega), norm_zero]

/-- Nonnegativity of `diskCkNorm` on functions satisfying `IsDiskCkAlphaZero`. -/
theorem diskCkNorm_nonneg_of_mem {k : ℕ} {α : ℝ≥0} {R : ℝ} {f : ℂ → ℂ}
    (hf : IsDiskCkAlphaZero k α R f) : 0 ≤ diskCkNorm k α R f := by
  rcases lt_trichotomy R 0 with hR | rfl | hR
  · rw [diskCkNorm_eq_zero_of_lt_zero hR]
  · rw [diskCkNorm_def]
    exact Finset.le_sup'_of_le
      (fun i ↦ diskHolderNorm α 0 (wirtingerIter (closedBall 0 0) i (k - i) f))
      (Finset.mem_range.mpr (Nat.zero_lt_succ k)) (by
        rw [diskHolderNorm_eq_norm_zero_of_eq_zero]; exact norm_nonneg _)
  · rw [diskCkNorm_def]
    have hcd := (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp hf).1).1
    have hc := (contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := k)
      (i := 0) (j := k) hcd (by omega)).continuousOn
    exact Finset.le_sup'_of_le _ (Finset.mem_range.mpr (Nat.zero_lt_succ k))
      (diskHolderNorm_nonneg hR.le (by simpa using hc))

/-- `ℂ`-scalar homogeneity of the norm on `DiskCkAlphaZeroSpace k α R`. -/
theorem norm_smul_complex (c : ℂ) (f : DiskCkAlphaZeroSpace k α R) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  simp only [norm_def]
  rcases lt_trichotomy R 0 with hR | rfl | hR
  · rw [diskCkNorm_eq_zero_of_lt_zero hR, diskCkNorm_eq_zero_of_lt_zero hR, mul_zero]
  · cases k with
    | zero => simp [diskCkNorm_zero, diskHolderNorm_eq_norm_zero_of_eq_zero]
    | succ n =>
      rw [diskCkNorm_succ_eq_zero_of_eq_zero, diskCkNorm_succ_eq_zero_of_eq_zero, mul_zero]
  · have hcd := (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp f.mem).1).1
    have hhol := (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp f.mem).1).2
    rw [diskCkNorm_def, diskCkNorm_def]
    have hcongr : ∀ i ∈ Finset.range (k + 1),
        diskHolderNorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) (c • f).toFun) =
        ‖c‖ * diskHolderNorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f.toFun) := by
      intro i hi
      have hil := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have heq := wirtingerIter_smul_complex (uniqueDiffOn_closedBall_zero hR) c
        (i := i) (j := k - i) (hcd.of_le (by norm_cast; omega))
      have hc := (contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := k)
        (i := i) (j := k - i) hcd (by omega)).continuousOn
      rw [toFun_smul_complex, diskHolderNorm_congr heq,
        diskHolderNorm_smul hR.le c hc (hhol i (k - i) (by omega))]
    refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) ?_
    · rw [hcongr i hi]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun j ↦ diskHolderNorm α R
          (wirtingerIter (closedBall (0 : ℂ) R) j (k - j) f.toFun)) hi) (norm_nonneg c)
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup'
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
        (fun j ↦ diskHolderNorm α R (wirtingerIter (closedBall (0 : ℂ) R) j (k - j) f.toFun))
      rw [hmax, ← hcongr i hi]
      exact Finset.le_sup' (f := fun j ↦ diskHolderNorm α R
        (wirtingerIter (closedBall (0 : ℂ) R) j (k - j) (c • f).toFun)) hi

/-- `ℝ`-scalar homogeneity of the norm on `DiskCkAlphaZeroSpace k α R`. -/
theorem norm_smul_real (c : ℝ) (f : DiskCkAlphaZeroSpace k α R) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  rw [show c • f = (c : ℂ) • f from rfl, norm_smul_complex, Complex.norm_real]

/-- `DiskCkAlphaZeroSpace k α R` is a normed additive commutative group. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (DiskCkAlphaZeroSpace k α R) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun f ↦ diskCkNorm_nonneg_of_mem f.mem
      norm_smul := norm_smul_real
      norm_triangle := fun f g ↦ by
        simp only [norm_def]
        rcases lt_trichotomy R 0 with hR | rfl | hR
        · rw [diskCkNorm_eq_zero_of_lt_zero hR, diskCkNorm_eq_zero_of_lt_zero hR,
            diskCkNorm_eq_zero_of_lt_zero hR, add_zero]
        · cases k with
          | zero => simp [diskCkNorm_zero, diskHolderNorm_eq_norm_zero_of_eq_zero, norm_add_le]
          | succ n =>
            rw [diskCkNorm_succ_eq_zero_of_eq_zero, diskCkNorm_succ_eq_zero_of_eq_zero,
              diskCkNorm_succ_eq_zero_of_eq_zero, add_zero]
        · have hcd_f := (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp f.mem).1).1
          have hhol_f := (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp f.mem).1).2
          have hcd_g := (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp g.mem).1).1
          have hhol_g := (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp g.mem).1).2
          rw [diskCkNorm_def]
          refine Finset.sup'_le _ _ fun i hi ↦ ?_
          have hil := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have heq := wirtingerIter_add (uniqueDiffOn_closedBall_zero hR) (i := i) (j := k - i)
            (hcd_f.of_le (by norm_cast; omega)) (hcd_g.of_le (by norm_cast; omega))
          have hcf := (contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := k)
            (i := i) (j := k - i) hcd_f (by omega)).continuousOn
          have hcg := (contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := k)
            (i := i) (j := k - i) hcd_g (by omega)).continuousOn
          rw [toFun_add, diskHolderNorm_congr heq]
          exact (diskHolderNorm_add_le hR.le hcf hcg (hhol_f i (k - i) (by omega))
            (hhol_g i (k - i) (by omega))).trans
            (add_le_add (diskHolderNorm_wirtingerIter_le_diskCkNorm hil f.toFun)
              (diskHolderNorm_wirtingerIter_le_diskCkNorm hil g.toFun))
      norm_eq_zero_iff := fun f ↦ ⟨fun hf ↦ by
          rw [norm_def] at hf
          refine ext fun z ↦ ?_
          by_cases hz : z ∈ closedBall (0 : ℂ) R
          · rcases lt_trichotomy R 0 with hR | rfl | hR
            · exact (by simp [closedBall_eq_empty.mpr hR] at hz : False).elim
            · rw [mem_closedBall_zero_iff, norm_le_zero_iff] at hz; subst hz
              cases k with
              | zero =>
                simpa [diskCkNorm_zero, diskHolderNorm_eq_norm_zero_of_eq_zero] using hf
              | succ n =>
                simpa [wirtingerIter_zero_zero] using
                  (isDiskCkAlphaZero_iff.mp f.mem).2 0 0 (Nat.zero_lt_succ n)
            · have hsup0 : diskSupNorm R f.toFun ≤ 0 :=
                (diskSupNorm_le_of_isDiskCkAlphaZero hR f.mem).trans (by rw [hf, mul_zero])
              have hc := (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp f.mem).1).1.continuousOn
              exact norm_le_zero_iff.mp ((norm_le_diskSupNorm hc hz).trans hsup0)
          · exact f.support_zero z hz,
        by rintro rfl; rw [norm_def, show (0 : DiskCkAlphaZeroSpace k α R).toFun = 0 from rfl,
             diskCkNorm_def]
           exact Finset.sup'_eq_of_forall _ _ fun i _ ↦ by simp⟩ }

noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (DiskCkAlphaZeroSpace k α R) :=
  { toModule := inferInstance, norm_smul_le := fun c f ↦ (norm_smul_complex c f).le }

noncomputable instance instNormedSpaceReal : NormedSpace ℝ (DiskCkAlphaZeroSpace k α R) :=
  { toModule := inferInstance, norm_smul_le := fun c f ↦ (norm_smul_real c f).le }

/-- `‖ofFun f hf‖ = diskCkNorm k α R f`. -/
theorem norm_ofFun_eq (f : ℂ → ℂ) (hf : IsDiskCkAlphaZero k α R f) :
    ‖ofFun f hf‖ = diskCkNorm k α R f := by
  simp only [norm_def, diskCkNorm_def]
  refine Finset.sup'_congr _ rfl fun i _ ↦ ?_
  have heq : EqOn (ofFun f hf).toFun f (closedBall (0 : ℂ) R) := fun z hz ↦
    ofFun_apply_of_mem f hf hz
  exact diskHolderNorm_congr (wirtingerIter_congr heq)

private noncomputable def conjWirtCLM : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ (ContinuousLinearMap.mul ℝ ℂ b).comp Complex.conjCLE.toContinuousLinearMap
      map_add' := fun b₁ b₂ ↦ by ext v; simp
      map_smul' := fun r b ↦ by ext v; simp [Complex.real_smul, mul_assoc] }
    1 fun b ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun v ↦ ?_
      simp

private lemma wirtFDeriv_apply (a b v : ℂ) :
    (ContinuousLinearMap.mul ℝ ℂ a + conjWirtCLM b) v = v * a + conj v * b := by
  simp [conjWirtCLM, mul_comm v a, mul_comm (conj v) b]

private lemma norm_wirtFDeriv_sub_le (a₁ b₁ a₂ b₂ : ℂ) :
    ‖(ContinuousLinearMap.mul ℝ ℂ a₁ + conjWirtCLM b₁) -
      (ContinuousLinearMap.mul ℝ ℂ a₂ + conjWirtCLM b₂)‖ ≤ ‖a₁ - a₂‖ + ‖b₁ - b₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    fun v ↦ ?_
  simp only [_root_.sub_apply, wirtFDeriv_apply]
  rw [show (v * a₁ + conj v * b₁) - (v * a₂ + conj v * b₂) =
      v * (a₁ - a₂) + conj v * (b₁ - b₂) by ring]
  calc ‖v * (a₁ - a₂) + conj v * (b₁ - b₂)‖
      ≤ ‖v * (a₁ - a₂)‖ + ‖conj v * (b₁ - b₂)‖ := norm_add_le _ _
    _ = (‖a₁ - a₂‖ + ‖b₁ - b₂‖) * ‖v‖ := by
        simp only [norm_mul, Complex.norm_conj]; ring

/-- **Lemma 2.5** (`main.tex:226-231`): `C_0^{k+α}(D_R)` is a complete normed space
(Banach space) for `0 < R`. -/
theorem completeSpace_of_pos {k : ℕ} {α : ℝ≥0} {R : ℝ} (hR : 0 < R) :
    CompleteSpace (DiskCkAlphaZeroSpace k α R) := by
  classical
  set D := closedBall (0 : ℂ) R
  set B := ball (0 : ℂ) R
  have huD := uniqueDiffOn_closedBall_zero hR
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcd_u : ∀ n, ContDiffOn ℝ k (u n).toFun D :=
    fun n ↦ (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp (u n).mem).1).1
  have hhol_u : ∀ n i j, i + j = k →
      MemHolder α (D.domRestrict (wirtingerIter D i j (u n).toFun)) :=
    fun n i j hij ↦ (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp (u n).mem).1).2 i j hij
  have hu_diff : ∀ m n i j, i + j ≤ k →
      EqOn (wirtingerIter D i j (u m).toFun - wirtingerIter D i j (u n).toFun)
        (wirtingerIter D i j (u m - u n).toFun) D := fun m n i j hij z hz ↦ by
    have heq := wirtingerIter_add huD (i := i) (j := j)
      ((hcd_u m).of_le (by exact_mod_cast hij))
      (((hcd_u n).const_smul (-1 : ℂ)).of_le (by exact_mod_cast hij))
    have hneg := wirtingerIter_smul_complex huD (-1 : ℂ) (i := i) (j := j)
      ((hcd_u n).of_le (by exact_mod_cast hij))
    have hsub : (u m - u n).toFun = (u m).toFun + fun w ↦ (-1 : ℂ) • (u n).toFun w := by
      ext w; simp [sub_eq_add_neg]
    rw [hsub, heq hz, Pi.add_apply,
      show wirtingerIter D i j (fun w ↦ (-1 : ℂ) • (u n).toFun w) z =
        wirtingerIter D i j ((-1 : ℂ) • (u n).toFun) z from rfl,
      hneg hz, Pi.smul_apply, smul_eq_mul, neg_one_mul]
    rfl
  have htop_lim : ∀ i j, (hij : i + j = k) → ∃ L : DiskHolderSpace α R,
      Tendsto (fun n ↦ DiskHolderSpace.ofFun (wirtingerIter D i j (u n).toFun)
        ((contDiffOn_wirtingerIter huD (m := k) (i := i) (j := j) (hcd_u n)
          hij.le).continuousOn) (hhol_u n i j hij)) atTop (𝓝 L) := by
    intro i j hij
    set seq : ℕ → DiskHolderSpace α R := fun n ↦ DiskHolderSpace.ofFun
      (wirtingerIter D i j (u n).toFun) ((contDiffOn_wirtingerIter huD (m := k) (i := i)
        (j := j) (hcd_u n) hij.le).continuousOn) (hhol_u n i j hij)
    have hcs : CauchySeq seq := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdist : dist (seq m) (seq n) ≤ ‖u m - u n‖ := by
        rw [dist_eq_norm, show seq m - seq n = DiskHolderSpace.ofFun
            (wirtingerIter D i j (u m).toFun - wirtingerIter D i j (u n).toFun)
            (((contDiffOn_wirtingerIter huD (m := k) (i := i) (j := j) (hcd_u m)
              hij.le).continuousOn).sub
              ((contDiffOn_wirtingerIter huD (m := k) (i := i) (j := j) (hcd_u n)
              hij.le).continuousOn))
            (by
              rw [show D.domRestrict (wirtingerIter D i j (u m).toFun -
                  wirtingerIter D i j (u n).toFun) =
                  D.domRestrict (wirtingerIter D i j (u m).toFun) +
                  (-1 : ℂ) • D.domRestrict (wirtingerIter D i j (u n).toFun) from by
                    ext x; simp [sub_eq_add_neg]]
              exact (hhol_u m i j hij).add (hhol_u n i j hij).smul)
            from DiskHolderSpace.ext fun x ↦ by simp [seq],
          DiskHolderSpace.norm_ofFun_eq hR.le, diskHolderNorm_congr (hu_diff m n i j hij.le),
          show j = k - i by omega]
        exact diskHolderNorm_wirtingerIter_le_diskCkNorm (by omega : i ≤ k) (u m - u n).toFun
      exact hdist.trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
    exact cauchySeq_tendsto_of_complete hcs
  choose L_top hL_top using htop_lim
  have hlow_lim : ∀ i j, (hij : i + j ≤ k) → ∃ g : D →ᵇ ℂ,
      Tendsto (fun n ↦ BoundedContinuousFunction.mkOfCompact
        ⟨D.domRestrict (wirtingerIter D i j (u n).toFun),
          (contDiffOn_wirtingerIter huD (m := k) (i := i) (j := j) (hcd_u n)
            hij).continuousOn.domRestrict⟩) atTop (𝓝 g) := by
    intro i j hij
    set seq : ℕ → (D →ᵇ ℂ) := fun n ↦ BoundedContinuousFunction.mkOfCompact
      ⟨D.domRestrict (wirtingerIter D i j (u n).toFun),
        (contDiffOn_wirtingerIter huD (m := k) (i := i) (j := j) (hcd_u n)
          hij).continuousOn.domRestrict⟩
    have hcs : CauchySeq seq := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      set l := i + j; set C := ((2 : ℝ) ^ (k - l) / (Nat.factorial (k - l) : ℝ)) * R ^ (k - l)
      have hC : 0 < C := by positivity
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / C) (div_pos hε hC)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hbd : dist (seq m) (seq n) ≤ C * ‖u m - u n‖ := by
        rw [dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
        intro ⟨z, hz⟩
        have hc' := (contDiffOn_wirtingerIter huD (m := k) (i := i) (j := j)
          ((isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp (u m - u n).mem).1).1)
          hij).continuousOn
        have h1 := norm_le_diskSupNorm hc' hz
        rw [← hu_diff m n i j hij hz] at h1
        have h2 := diskSupNorm_le_of_isDiskCkAlphaZero hR
          (isDiskCkAlphaZero_wirtingerIter hR (i := i) (j := j) rfl hij (u m - u n).mem)
        have h3 := diskCkNorm_wirtingerIter_le (α := α) hR (i := i) (j := j) rfl hij
          (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp (u m - u n).mem).1).1
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      exact hbd.trans_lt (by
        calc C * ‖u m - u n‖ < C * (ε / C) := mul_lt_mul_of_pos_left (by
              simpa [dist_eq_norm] using hN m hm n hn) hC
          _ = ε := mul_div_cancel₀ ε hC.ne')
    exact cauchySeq_tendsto_of_complete hcs
  choose g_bcf hg_bcf using hlow_lim
  let g : ℕ → ℕ → ℂ → ℂ := fun i j z ↦
    if hz : z ∈ D then
      if hij : i + j = k then L_top i j hij ⟨z, hz⟩
      else if hle : i + j ≤ k then g_bcf i j hle ⟨z, hz⟩ else 0
    else 0
  have hg_cont : ∀ i j, i + j ≤ k → ContinuousOn (g i j) D := fun i j hij ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    by_cases heq : i + j = k
    · exact (L_top i j heq).toHolder.continuous.congr fun ⟨z, hz⟩ ↦ by
        have hzD : z ∈ D := hz
        simp only [Set.domRestrict_apply, g, hzD, heq, ↓reduceDIte]
    · exact (g_bcf i j hij).continuous.congr fun ⟨z, hz⟩ ↦ by
        have hzD : z ∈ D := hz
        simp only [Set.domRestrict_apply, g, hzD, heq, hij, ↓reduceDIte]
  have hg_unif : ∀ i j, (hij : i + j ≤ k) →
      TendstoUniformlyOn (fun n ↦ wirtingerIter D i j (u n).toFun) (g i j) atTop D := by
    intro i j hij
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    by_cases heq : i + j = k
    · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hL_top i j heq) ε hε
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
      simp only [g, hz, heq, ↓reduceDIte]
      have hc_u : ContinuousOn (wirtingerIter D i j (u n).toFun) D :=
        (contDiffOn_wirtingerIter huD (m := k) (i := i) (j := j) (hcd_u n) heq.le).continuousOn
      have h1 := ((DiskHolderSpace.ofFun (wirtingerIter D i j (u n).toFun) hc_u
          (hhol_u n i j heq) -
          L_top i j heq).toHolder.toBoundedContinuousFunction.norm_coe_le_norm ⟨z, hz⟩)
      have h2 : ‖(DiskHolderSpace.ofFun (wirtingerIter D i j (u n).toFun) hc_u
          (hhol_u n i j heq) - L_top i j heq).toHolder.toBoundedContinuousFunction‖ ≤
          ‖DiskHolderSpace.ofFun (wirtingerIter D i j (u n).toFun) hc_u
            (hhol_u n i j heq) - L_top i j heq‖ := by
        rw [DiskHolderSpace.norm_def]
        exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (by linarith) _)
          (NNReal.coe_nonneg _))
      rw [dist_comm, dist_eq_norm]
      have hpt : wirtingerIter D i j (u n).toFun z - L_top i j heq ⟨z, hz⟩ =
          (DiskHolderSpace.ofFun (wirtingerIter D i j (u n).toFun) hc_u
            (hhol_u n i j heq) - L_top i j heq).toHolder.toBoundedContinuousFunction ⟨z, hz⟩ := by
        simp [TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
      rw [hpt]
      exact (h1.trans h2).trans_lt (by simpa [dist_eq_norm] using hN n hn)
    · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hg_bcf i j hij) ε hε
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
      simp only [g, hz, heq, hij, ↓reduceDIte]
      have h1 := (g_bcf i j hij - BoundedContinuousFunction.mkOfCompact
        ⟨D.domRestrict (wirtingerIter D i j (u n).toFun),
          (contDiffOn_wirtingerIter huD (m := k) (i := i) (j := j) (hcd_u n)
            hij).continuousOn.domRestrict⟩).norm_coe_le_norm ⟨z, hz⟩
      rw [dist_eq_norm]
      exact h1.trans_lt (by simpa [dist_eq_norm, norm_sub_rev] using hN n hn)
  have hg_reg : ∀ r : ℕ, r ≤ k → ∀ i j, i + j + r ≤ k →
      ContDiffOn ℝ r (g i j) D ∧
      ∀ p q, p + q ≤ r → EqOn (wirtingerIter D p q (g i j)) (g (i + p) (j + q)) D := by
    intro r
    induction r with
    | zero =>
      intro hr i j hij
      refine ⟨contDiffOn_zero.mpr (hg_cont i j (by omega)), fun p q hpq z _ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      simp [wirtingerIter_zero_zero]
    | succ r ih =>
      intro hr i j hij
      obtain ⟨hcd1, heq1⟩ := ih (by omega) (i + 1) j (by omega)
      obtain ⟨hcd2, heq2⟩ := ih (by omega) i (j + 1) (by omega)
      set G : ℂ → (ℂ →L[ℝ] ℂ) := fun z ↦
        ContinuousLinearMap.mul ℝ ℂ (g (i + 1) j z) + conjWirtCLM (g i (j + 1) z)
      have hB_fderiv : ∀ z ∈ B, HasFDerivAt (g i j) (G z) z := by
        intro z hz
        refine hasFDerivAt_of_tendstoUniformlyOn (𝕜 := ℝ) (l := atTop)
          (f := fun n ↦ wirtingerIter D i j (u n).toFun)
          (f' := fun n w ↦ ContinuousLinearMap.mul ℝ ℂ (wirtingerIter D (i + 1) j (u n).toFun w) +
            conjWirtCLM (wirtingerIter D i (j + 1) (u n).toFun w))
          isOpen_ball ?_ ?_ ?_ hz
        · rw [Metric.tendstoUniformlyOn_iff]
          intro ε hε
          have hu1 := Metric.tendstoUniformlyOn_iff.mp (hg_unif (i + 1) j (by omega))
            (ε / 2) (half_pos hε)
          have hu2 := Metric.tendstoUniformlyOn_iff.mp (hg_unif i (j + 1) (by omega))
            (ε / 2) (half_pos hε)
          filter_upwards [hu1, hu2] with n hn1 hn2 w hw
          have hwD : w ∈ D := ball_subset_closedBall hw
          rw [dist_eq_norm]
          calc ‖G w - (ContinuousLinearMap.mul ℝ ℂ (wirtingerIter D (i + 1) j (u n).toFun w) +
                conjWirtCLM (wirtingerIter D i (j + 1) (u n).toFun w))‖
              ≤ ‖g (i + 1) j w - wirtingerIter D (i + 1) j (u n).toFun w‖ +
                ‖g i (j + 1) w - wirtingerIter D i (j + 1) (u n).toFun w‖ :=
                norm_wirtFDeriv_sub_le _ _ _ _
            _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hn1 w hwD)
                (by simpa [dist_eq_norm] using hn2 w hwD)
            _ = ε := add_halves ε
        · intro n w hw
          have hdiff : DifferentiableAt ℝ (wirtingerIter D i j (u n).toFun) w :=
            ((differentiableOn_wirtingerIter_of_succ huD (hcd_u n) (by omega)) w
              (ball_subset_closedBall hw)).differentiableAt (closedBall_mem_nhds_of_mem hw)
          have hfd_eq : fderiv ℝ (wirtingerIter D i j (u n).toFun) w =
              ContinuousLinearMap.mul ℝ ℂ (wirtingerIter D (i + 1) j (u n).toFun w) +
              conjWirtCLM (wirtingerIter D i (j + 1) (u n).toFun w) := by
            ext v
            rw [← fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hw),
              fderivWithin_apply_eq_wirtinger, wirtFDeriv_apply,
              ← wirtingerIter_succ_left,
              conjWirtingerDerivOn_wirtingerIter_eq hR ((hcd_u n).of_le (by norm_cast; omega))
                (ball_subset_closedBall hw)]
          rw [← hfd_eq]; exact hdiff.hasFDerivAt
        · intro w hw
          exact (hg_unif i j (by omega)).tendsto_at (ball_subset_closedBall hw)
      have hD_fderiv : ∀ x ∈ D, HasFDerivWithinAt (g i j) (G x) D x := fun x hx ↦ by
        have hxcl : x ∈ closure B := by rwa [closure_ball (0 : ℂ) hR.ne']
        have hres := hasFDerivWithinAt_closure_of_tendsto_fderiv
          (fun w hw ↦ (hB_fderiv w hw).differentiableAt.differentiableWithinAt)
          (convex_ball (0 : ℂ) R) isOpen_ball
          (fun y hy ↦ by
            rw [closure_ball (0 : ℂ) hR.ne'] at hy
            exact ((hg_cont i j (by omega)) y hy).mono ball_subset_closedBall)
          (by
            have hGc : ContinuousOn G D :=
              ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp_continuousOn hcd1.continuousOn).add
                (conjWirtCLM.continuous.comp_continuousOn hcd2.continuousOn)
            exact ((hGc x hx).mono_left (nhdsWithin_mono x ball_subset_closedBall)).congr'
              (eventually_nhdsWithin_of_forall fun w hw ↦ (hB_fderiv w hw).fderiv.symm))
        rwa [closure_ball (0 : ℂ) hR.ne'] at hres
      have hfd_G : EqOn (fderivWithin ℝ (g i j) D) G D :=
        fun x hx ↦ (hD_fderiv x hx).fderivWithin (huD x hx)
      have hcd_G : ContDiffOn ℝ r G D :=
        ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn hcd1).add
          (conjWirtCLM.contDiff.comp_contDiffOn hcd2)
      have hcd_r1 : ContDiffOn ℝ (r + 1 : ℕ) (g i j) D := by
        rw [show ((r + 1 : ℕ) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 by norm_cast]
        exact contDiffOn_succ_of_fderivWithin
          (fun x hx ↦ (hD_fderiv x hx).differentiableWithinAt)
          (fun h ↦ by simp at h) (hcd_G.congr fun x hx ↦ hfd_G hx)
      have hw1 : EqOn (wirtingerDerivOn D (g i j)) (g (i + 1) j) D := fun x hx ↦ by
        rw [wirtingerDerivOn_apply, hfd_G hx, wirtFDeriv_apply, wirtFDeriv_apply]
        simp only [map_one, one_mul, Complex.conj_I, neg_mul]
        linear_combination (2 : ℂ)⁻¹ * (g i (j + 1) x - g (i + 1) j x) * Complex.I_sq
      have hc1 : EqOn (conjWirtingerDerivOn D (g i j)) (g i (j + 1)) D := fun x hx ↦ by
        rw [conjWirtingerDerivOn_apply, hfd_G hx, wirtFDeriv_apply, wirtFDeriv_apply]
        simp only [map_one, one_mul, Complex.conj_I, neg_mul]
        linear_combination (2 : ℂ)⁻¹ * (g (i + 1) j x - g i (j + 1) x) * Complex.I_sq
      refine ⟨hcd_r1, fun p q hpq ↦ ?_⟩
      cases p with
      | zero =>
        cases q with
        | zero => intro z _; simp [wirtingerIter_zero_zero]
        | succ q =>
          have hcomp := wirtingerIter_wirtingerIter hR (i₁ := 0) (j₁ := q) (i₂ := 0) (j₂ := 1)
            (hcd_r1.of_le (by exact_mod_cast (show 0 + q + 0 + 1 ≤ r + 1 by omega)))
          intro z hz
          rw [show (0 : ℕ) + 0 = 0 from rfl] at hcomp
          rw [← hcomp hz, wirtingerIter_zero_one,
            wirtingerIter_congr hc1 hz, heq2 0 q (by omega) hz, add_zero, add_assoc,
            Nat.add_comm 1 q]
      | succ p =>
        have hcomp := wirtingerIter_wirtingerIter hR (i₁ := p) (j₁ := q) (i₂ := 1) (j₂ := 0)
          (hcd_r1.of_le (by exact_mod_cast (show p + q + 1 + 0 ≤ r + 1 by omega)))
        intro z hz
        rw [show q + 0 = q from rfl] at hcomp
        rw [← hcomp hz, wirtingerIter_one_zero,
          wirtingerIter_congr hw1 hz, heq1 p q (by omega) hz, add_assoc, Nat.add_comm 1 p]
  obtain ⟨hcd_0, heq_0⟩ := hg_reg k le_rfl 0 0 (by omega)
  have hmem_G : IsDiskCkAlphaZero k α R (g 0 0) := by
    rw [isDiskCkAlphaZero_iff, isDiskCkAlpha_iff]
    refine ⟨⟨by simpa using hcd_0, fun i j hij ↦ ?_⟩, fun i j hij ↦ ?_⟩
    · refine (memHolder_domRestrict_congr (heq_0 i j hij.le)).mpr ?_
      have hg_hol : MemHolder α (D.domRestrict (g i j)) := by
        have hL : D.domRestrict (g i j) =
            (L_top i j hij).toHolder.toBoundedContinuousFunction := by
          ext ⟨z, hz⟩
          rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
          simp [g, hz, hij]
        rw [hL]; exact (L_top i j hij).toHolder.memHolder
      simpa using hg_hol
    · rw [heq_0 i j hij.le (mem_closedBall_self hR.le), zero_add, zero_add]
      have hpt := (hg_unif i j hij.le).tendsto_at (mem_closedBall_self hR.le)
      have h0n : ∀ n, wirtingerIter D i j (u n).toFun 0 = 0 :=
        fun n ↦ (isDiskCkAlphaZero_iff.mp (u n).mem).2 i j hij
      simp only [h0n] at hpt
      exact (tendsto_nhds_unique tendsto_const_nhds hpt).symm
  have hsupp_G : ∀ z ∉ closedBall (0 : ℂ) R, g 0 0 z = 0 := fun z hz ↦
    dite_eq_right_iff.mpr fun h ↦ (hz h).elim
  refine ⟨⟨g 0 0, hmem_G, hsupp_G⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hconv_i : ∀ i : Fin (k + 1), ∀ᶠ n in atTop,
      diskHolderNorm α R
        (wirtingerIter D i.1 (k - i.1) (u n - ⟨g 0 0, hmem_G, hsupp_G⟩).toFun) < ε := by
    intro ⟨i, hi⟩
    have hil : i ≤ k := Nat.lt_succ_iff.mp hi
    have hik : i + (k - i) = k := by omega
    have hL := Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp (hL_top i (k - i) hik) ε hε)
    filter_upwards [hL] with n hn
    have hdiff : EqOn (wirtingerIter D i (k - i) (u n - ⟨g 0 0, hmem_G, hsupp_G⟩).toFun)
        (wirtingerIter D i (k - i) (u n).toFun - g i (k - i)) D := fun z hz ↦ by
      have heq := wirtingerIter_add huD (i := i) (j := k - i)
        ((hcd_u n).of_le (by exact_mod_cast hik.le))
        ((hcd_0.const_smul (-1 : ℂ)).of_le (by exact_mod_cast hik.le))
      have hneg := wirtingerIter_smul_complex huD (-1 : ℂ) (i := i) (j := k - i)
        (hcd_0.of_le (by exact_mod_cast hik.le))
      have hsub : (u n - ⟨g 0 0, hmem_G, hsupp_G⟩).toFun =
          (u n).toFun + fun w ↦ (-1 : ℂ) • g 0 0 w := by
        ext w; simp [sub_eq_add_neg]
      rw [hsub, heq hz, Pi.add_apply,
        show wirtingerIter D i (k - i) (fun w ↦ (-1 : ℂ) • g 0 0 w) z =
          wirtingerIter D i (k - i) ((-1 : ℂ) • g 0 0) z from rfl,
        hneg hz, Pi.smul_apply, smul_eq_mul, neg_one_mul,
        heq_0 i (k - i) hik.le hz, zero_add, zero_add, Pi.sub_apply, sub_eq_add_neg]
    rw [diskHolderNorm_congr hdiff]
    have hdiff_c : ContinuousOn (wirtingerIter D i (k - i) (u n).toFun - g i (k - i)) D :=
      ((contDiffOn_wirtingerIter huD (m := k) (i := i) (j := k - i) (hcd_u n)
        (by omega)).continuousOn).sub (hg_cont i (k - i) hik.le)
    have hdiff_h :
        MemHolder α (D.domRestrict (wirtingerIter D i (k - i) (u n).toFun - g i (k - i))) := by
      rw [show D.domRestrict (wirtingerIter D i (k - i) (u n).toFun - g i (k - i)) =
          D.domRestrict (wirtingerIter D i (k - i) (u n).toFun) +
            (-1 : ℂ) • D.domRestrict (g i (k - i)) from by ext x; simp [sub_eq_add_neg]]
      have hg_m : MemHolder α (D.domRestrict (g i (k - i))) := by
        rw [show D.domRestrict (g i (k - i)) =
            (L_top i (k - i) hik).toHolder.toBoundedContinuousFunction from by
            ext ⟨x, hx⟩
            have hxD : x ∈ D := hx
            rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
            simp only [Set.domRestrict_apply, g, hxD, hik, ↓reduceDIte]]
        exact (L_top i (k - i) hik).toHolder.memHolder
      exact (hhol_u n i (k - i) hik).add hg_m.smul
    have h1 : DiskHolderSpace.ofFun (wirtingerIter D i (k - i) (u n).toFun - g i (k - i))
        hdiff_c hdiff_h =
        DiskHolderSpace.ofFun (wirtingerIter D i (k - i) (u n).toFun)
          ((contDiffOn_wirtingerIter huD (m := k) (i := i) (j := k - i) (hcd_u n)
            hik.le).continuousOn) (hhol_u n i (k - i) hik) -
          L_top i (k - i) hik :=
      DiskHolderSpace.ext fun ⟨x, hx⟩ ↦ by
        have hxD : x ∈ D := hx
        simp only [DiskHolderSpace.ofFun_apply, Pi.sub_apply, DiskHolderSpace.sub_apply,
          g, hxD, hik, ↓reduceDIte]
    rw [← DiskHolderSpace.norm_ofFun_eq hR.le _ hdiff_c hdiff_h, h1]
    simpa [dist_eq_norm] using hn
  have hall : ∀ᶠ n in atTop, ∀ i : Fin (k + 1),
      diskHolderNorm α R
        (wirtingerIter D i.1 (k - i.1) (u n - ⟨g 0 0, hmem_G, hsupp_G⟩).toFun) < ε :=
    Filter.eventually_all.mpr hconv_i
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_def, diskCkNorm_def]
  exact (Finset.sup'_lt_iff _).mpr fun i hi ↦ hN n hn ⟨i, Finset.mem_range.mp hi⟩

/-- `DiskCkAlphaZeroSpace k α R` is a complete normed space (Banach space) for every
`k`, `α`, and `R` (Lemma 2.5). -/
instance instCompleteSpace : CompleteSpace (DiskCkAlphaZeroSpace k α R) := by
  rcases lt_trichotomy R 0 with hR | rfl | hR
  · refine Metric.complete_of_cauchySeq_tendsto fun u _ ↦ ⟨0, Metric.tendsto_atTop.mpr fun ε hε ↦
      ⟨0, fun n _ ↦ ?_⟩⟩
    have h0 : u n = 0 := ext fun z ↦ (u n).support_zero z (by simp [closedBall_eq_empty.mpr hR])
    simpa [h0]
  · cases k with
    | zero =>
      refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
      have hcu : CauchySeq (fun n ↦ (u n).toFun 0) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        simpa [dist_eq_norm, norm_def, diskCkNorm_zero,
          diskHolderNorm_eq_norm_zero_of_eq_zero] using hN m hm n hn
      obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcu
      set g : ℂ → ℂ := fun z ↦ if z = 0 then c else 0
      have hg_mem : IsDiskCkAlphaZero 0 α 0 g := by
        rw [isDiskCkAlphaZero_iff, isDiskCkAlpha_iff]
        refine ⟨⟨contDiffOn_zero.mpr (by rw [closedBall_zero]; exact continuousOn_singleton g 0),
          fun i j hij ↦ ?_⟩, fun _ _ hij ↦ by omega⟩
        exact memHolder_of_le_zero le_rfl _
      refine ⟨⟨g, hg_mem, fun z hz ↦ ite_eq_right_iff.mpr fun h ↦
          (hz (by simp [closedBall_zero, h])).elim⟩,
        Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      simpa [dist_eq_norm, norm_def, diskCkNorm_zero,
        diskHolderNorm_eq_norm_zero_of_eq_zero, g] using hN n hn
    | succ n =>
      refine Metric.complete_of_cauchySeq_tendsto fun u _ ↦ ⟨0, Metric.tendsto_atTop.mpr fun ε hε ↦
        ⟨0, fun m _ ↦ ?_⟩⟩
      have h0 : u m = 0 := ext fun z ↦ by
        by_cases hz : z = 0
        · subst hz
          simpa [wirtingerIter_zero_zero] using
            (isDiskCkAlphaZero_iff.mp (u m).mem).2 0 0 (Nat.zero_lt_succ n)
        · exact (u m).support_zero z (by simpa [closedBall_zero] using hz)
      simpa [h0]
  · exact completeSpace_of_pos hR

end DiskCkAlphaZeroSpace

/-- Product norm characterization on `B(R) = [C_0^{m+α}(D_R)]^n` (`main.tex:160, 226-231`):
`‖f‖ = max_{i < n} ‖f i‖` (in `ℝ≥0` supremum form via `Pi.norm_def`). -/
theorem pi_diskCkAlphaZeroSpace_norm_eq {n m : ℕ} {α : ℝ≥0} {R : ℝ}
    (f : Fin n → DiskCkAlphaZeroSpace m α R) :
    ‖f‖ = ↑(Finset.univ.sup fun i : Fin n ↦ ‖f i‖₊) :=
  Pi.norm_def f

/-- Characterization of norm bounds in the product Banach space
`Fin n → DiskCkAlphaZeroSpace m α R`. -/
theorem pi_diskCkAlphaZeroSpace_norm_le_iff {n m : ℕ} {α : ℝ≥0} {R : ℝ}
    {f : Fin n → DiskCkAlphaZeroSpace m α R} {r : ℝ} (hr : 0 ≤ r) :
    ‖f‖ ≤ r ↔ ∀ i : Fin n, ‖f i‖ ≤ r :=
  pi_norm_le_iff_of_nonneg hr

end BanachSpaceSection

end Papers.arxiv_2206_08314
