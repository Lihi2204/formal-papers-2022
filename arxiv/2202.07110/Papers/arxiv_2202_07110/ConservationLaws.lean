module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Duruk Mutlubas, Igor Leite Freire,
   "The Cauchy problem and continuation of periodic solutions for a generalized Camassa-Holm
   equation", arXiv:2202.07110, https://arxiv.org/abs/2202.07110, DOI:
   https://doi.org/10.1080/00036811.2022.2057304. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07110.Equivalences

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conservation Laws and Divergence Identity Repair for arXiv:2202.07110

This module proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Conservation of $\mathcal{H}_1(t) = \int_{\mathbb{S}} u(t,x)\,dx$ `(3.0.4)` whenever
   $p = 1$ or $b = p c$, for both `IsNonlocalSolutionOn` ($s > 3/2$) and `IsStrongSolutionOn`.
2. The sharp $H^0(\mathbb{S})$ momentum divergence identity `momentum_divergence_eq` for
   $p = 1$ or $b = p c$, a genuine-carrier counterexample showing that the literal formula at
   `template.tex:322` omits $b$ in the $u^{p+1}$ coefficient, and momentum conservation `(3.0.6)`.
3. Conservation of $\mathcal{H}_2(t) = \frac{1}{2}\int_{\mathbb{S}} (u^2 + u_x^2)\,dx$ `(3.0.5)`
   when $b = (p + 1)c$ and $1 \le p$.
4. The $u$-sign half of Theorem 3.2 (`thm3.2`): conservation of the $L^1(\mathbb{S})$-norm for
   non-negative, non-positive, and non-sign-changing solutions when $p = 1$ or $b = p c$.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_07110

open Filter MeasureTheory Metric Set Topology
open UnitAddTorus
open scoped ContDiff InnerProductSpace Interval Real

/-! ### 1. Conservation of `conservedH1` (`(3.0.4)`) -/

section ConservedH1

private def integralFracEvalCLM {σ : ℝ} (hσ : 1 / 2 < σ) :
    RealFracSobolev (Fin 1) σ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ∫ x in (0 : ℝ)..1, fracEval σ w x
      map_add' := fun u v ↦ by
        simp_rw [fracEval_add hσ]
        exact intervalIntegral.integral_add ((continuous_fracEval hσ u).intervalIntegrable 0 1)
          ((continuous_fracEval hσ v).intervalIntegrable 0 1)
      map_smul' := fun c u ↦ by
        simp_rw [fracEval_smul, intervalIntegral.integral_const_mul, smul_eq_mul,
          RingHom.id_apply] }
    (Real.sqrt (∑' n : Fin 1 → ℤ, torusBracketSq n ^ (-σ)))
    fun w ↦ by
      have hle : ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |fracEval σ w x| ≤ Real.sqrt (∑' n : Fin 1 → ℤ, torusBracketSq n ^ (-σ)) * ‖w‖ :=
        fun x _ ↦ by
          simpa only [fracEval_apply] using norm_realSobolevRep_le (by simpa using hσ) w _
      calc |∫ x in (0 : ℝ)..1, fracEval σ w x|
          ≤ ∫ x in (0 : ℝ)..1, |fracEval σ w x| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1,
              Real.sqrt (∑' n : Fin 1 → ℤ, torusBracketSq n ^ (-σ)) * ‖w‖ :=
            intervalIntegral.integral_mono_on zero_le_one
              ((continuous_fracEval hσ w).abs.intervalIntegrable 0 1) intervalIntegrable_const hle
        _ = Real.sqrt (∑' n : Fin 1 → ℤ, torusBracketSq n ^ (-σ)) * ‖w‖ := by simp

private lemma eq_of_hasDerivWithinAt_zero_on_convex {J : Set ℝ} (hJ : Convex ℝ J)
    {f : ℝ → ℝ} (hf : ∀ t ∈ J, HasDerivWithinAt f 0 J t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) : f t = f t₀ := by
  have hle : ‖f t - f t₀‖ ≤ 0 * ‖t - t₀‖ :=
    hJ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun τ hτ ↦ (hf τ hτ).hasFDerivWithinAt) (fun _ _ ↦ by simp) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle; exact hle

private lemma nonlocalRemainder_eq_zero_of_param {b c : ℝ} {p : ℕ}
    (hp : p = 1 ∨ b = (p : ℝ) * c) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) (x : ℝ) : nonlocalRemainder b c p hs u x = 0 := by
  rcases hp with rfl | hbc
  · rw [nonlocalRemainder_apply]; simp
  · exact nonlocalRemainder_eq_zero_of_isH2 ((isH2_iff b c p).mpr hbc) hs u x

/-- Time derivative of $\mathcal{H}_1(u(t))$ `(3.0.4)` vanishes along any nonlocal solution
(`s > 3/2`) when $p = 1$ or $b = p c$. -/
theorem hasDerivWithinAt_conservedH1_zero_of_isNonlocalSolutionOn {b c : ℝ} {p : ℕ}
    {s : ℝ} {hs : 3 / 2 < s} {J : Set ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs J u) (hp : p = 1 ∨ b = (p : ℝ) * c)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun τ ↦ conservedH1 (by linarith : 1 / 2 < s) (u τ)) 0 J t := by
  rw [isNonlocalSolutionOn_iff] at hu
  rcases hu with ⟨_, ut, _, hut_deriv, hpde⟩
  have hσ : 1 / 2 < s - 1 := by linarith
  let L := integralFracEvalCLM hσ
  have hfactor : (fun τ ↦ conservedH1 (by linarith : 1 / 2 < s) (u τ)) =
      fun τ ↦ L (RealFracSobolev.toLower (by linarith : s - 1 ≤ s) (u τ)) := by
    ext τ; rw [conservedH1_def]
    exact intervalIntegral.integral_congr fun x _ ↦ (fracEval_toLower _ (u τ) x).symm
  have hderiv : HasDerivWithinAt
      (fun τ ↦ L (RealFracSobolev.toLower (by linarith : s - 1 ≤ s) (u τ))) (L (ut t)) J t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t (hut_deriv t ht)
  have hzero : L (ut t) = 0 := by
    let F : ℝ → ℝ := fun x ↦ -((c / ((p : ℝ) + 1)) * (fracEval s (u t) x) ^ (p + 1) +
      nonlocalInvDensity b c p hs (u t) x)
    have hF_per : Function.Periodic F 1 := fun x ↦ by
      dsimp only [F]
      rw [periodic_fracEval s (u t) x, periodic_nonlocalInvDensity b c p hs (u t) x]
    have hF_deriv : ∀ x : ℝ, HasDerivAt F (fracEval (s - 1) (ut t) x) x := fun x ↦ by
      have hp1_nz : ((p : ℝ) + 1) ≠ 0 := by positivity
      have hpow : HasDerivAt (fun y ↦ (fracEval s (u t) y) ^ (p + 1))
          (((p : ℝ) + 1) * (fracEval s (u t) x) ^ p *
            fracEval (s - 1) (fracDeriv hs (u t)) x) x := by
        refine ((hasDerivAt_fracEval hs (u t) x).pow (p + 1)).congr_deriv ?_
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hinv : HasDerivAt (nonlocalInvDensity b c p hs (u t))
          (nonlocalFlux b c p hs (u t) x) x := by
        rw [show nonlocalInvDensity b c p hs (u t) =
              Fourier.unitHelmholtzConv (nonlocalDensity b c p hs (u t)) from
            funext (nonlocalInvDensity_apply b c p hs (u t)), nonlocalFlux_apply]
        exact Fourier.hasDerivAt_unitHelmholtzConv
          ((continuous_nonlocalDensity b c p hs (u t)).intervalIntegrable 0 1) x
      refine ((hpow.const_mul (c / ((p : ℝ) + 1))).add hinv).neg.congr_deriv ?_
      have h_eq := hpde t ht x
      rw [nonlocalRemainder_eq_zero_of_param hp hs (u t) x, sub_zero] at h_eq
      have hcancel : (c / ((p : ℝ) + 1)) * (((p : ℝ) + 1) * (fracEval s (u t) x) ^ p *
          fracEval (s - 1) (fracDeriv hs (u t)) x) =
          c * (fracEval s (u t) x) ^ p * fracEval (s - 1) (fracDeriv hs (u t)) x := by
        field_simp [hp1_nz]
      rw [hcancel]; linarith
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hF_deriv x) ((continuous_fracEval hσ (ut t)).intervalIntegrable 0 1)
    change ∫ x in (0 : ℝ)..1, fracEval (s - 1) (ut t) x = 0
    rw [hint, show (1 : ℝ) = 0 + 1 by norm_num, hF_per 0, sub_self]
  simpa only [hzero, ← hfactor] using hderiv

/-- Conservation of $\mathcal{H}_1(t) = \int_{\mathbb{S}} u(t,x)\,dx$ `(3.0.4)` on a convex
time interval $J$ for `IsNonlocalSolutionOn` ($s > 3/2$) when $p = 1$ or $b = p c$. -/
theorem conservedH1_eq_of_isNonlocalSolutionOn {b c : ℝ} {p : ℕ} {s : ℝ} {hs : 3 / 2 < s}
    {J : Set ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs J u) (hJ : Convex ℝ J)
    (hp : p = 1 ∨ b = (p : ℝ) * c) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    conservedH1 (by linarith : 1 / 2 < s) (u t) =
      conservedH1 (by linarith : 1 / 2 < s) (u t₀) :=
  eq_of_hasDerivWithinAt_zero_on_convex hJ
    (fun _ hτ ↦ hasDerivWithinAt_conservedH1_zero_of_isNonlocalSolutionOn hu hp hτ) ht₀ ht

/-- Relation between `conservedH1` on `u.toRealFracSobolev` and the `evalLift` integral. -/
theorem conservedH1_toRealFracSobolev (u : PeriodicSobolev 1 1 3) :
    conservedH1 (by norm_num : (1 / 2 : ℝ) < (3 : ℕ)) u.toRealFracSobolev =
      ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x := by
  rw [conservedH1_def]
  exact intervalIntegral.integral_congr fun x _ ↦
    fracEval_toRealFracSobolev (by omega : 1 ≤ 3) u x

/-- Conservation of $\int_{\mathbb{S}} u(t,x)\,dx$ `(3.0.4)` for strong solutions
`IsStrongSolutionOn` on a convex time interval $J$ when $p = 1$ or $b = p c$. -/
theorem conservedH1_eq_of_isStrongSolutionOn {b c : ℝ} {p : ℕ} {J : Set ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p J u)
    (hJ : Convex ℝ J) (hp : p = 1 ∨ b = (p : ℝ) * c) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x =
      ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t₀) x := by
  rw [← conservedH1_toRealFracSobolev (u t), ← conservedH1_toRealFracSobolev (u t₀)]
  exact conservedH1_eq_of_isNonlocalSolutionOn
    ((isStrongSolutionOn_iff_isNonlocalSolutionOn b c p J u).mp hu) hJ hp ht₀ ht

end ConservedH1

/-! ### 2. Momentum Divergence Identity (`template.tex:322`) and Conservation `(3.0.6)` -/

section MomentumConservation

private lemma mulPow_toLower_one {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) (n : ℕ) :
    PeriodicSobolev.mulPow (by omega : 1 ≤ 1) (PeriodicSobolev.toLower hm u) n =
      PeriodicSobolev.toLower hm (PeriodicSobolev.mulPow hm u n) := by
  apply PeriodicSobolev.evalLift_injective (by omega : 1 ≤ 1); ext x
  simp only [PeriodicSobolev.evalLift_mulPow, PeriodicSobolev.evalLift_toLower]

private lemma mul_const_one {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) :
    PeriodicSobolev.mul hm (PeriodicSobolev.const m 1) u = u := by
  apply PeriodicSobolev.evalLift_injective hm; ext x
  rw [PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_const, one_mul]

private lemma zeroOrderMulCont_const_mul (c : ℝ) (a : ℝ → ℝ) (ha : Continuous a)
    (hper : Function.Periodic a 1) (v : PeriodicSobolev 1 1 0) :
    c • zeroOrderMulCont a ha hper v =
      zeroOrderMulCont (fun x ↦ c * a x) (continuous_const.mul ha)
        (fun x ↦ by dsimp only; rw [hper x]) v := by
  apply PeriodicSobolev.ext; apply Lp.ext
  refine (ae_periodicBoxMeasure_iff one_pos).mpr ?_
  let hper_mul : Function.Periodic (fun x ↦ c * a x) 1 := fun x ↦ by dsimp only; rw [hper x]
  have hsm := (ae_periodicBoxMeasure_iff one_pos).mp
    (Lp.coeFn_smul c (zeroOrderMulCont a ha hper v).val)
  filter_upwards [zeroOrderMulCont_ae_eq a ha hper v,
    zeroOrderMulCont_ae_eq (fun x ↦ c * a x) (continuous_const.mul ha) hper_mul v, hsm]
    with z hv hcv hs
  rw [PeriodicSobolev.val_smul, hs, Pi.smul_apply, smul_eq_mul, hv, hcv]
  have hz0 : z = fun _ : Fin 1 ↦ ((Quotient.out (z 0) : ℝ) : UnitAddCircle) := by
    ext i; rw [Subsingleton.elim i 0]; exact (QuotientAddGroup.out_eq' (z 0)).symm
  conv_lhs => rw [hz0, Fourier.unitCircleLift_coe hper]
  conv_rhs => rw [hz0, Fourier.unitCircleLift_coe hper_mul]
  ring

private lemma derivL_mulPow_convTerm (p : ℕ) (u : PeriodicSobolev 1 1 3) :
    PeriodicSobolev.derivL 0
        (PeriodicSobolev.mulPow (by omega : 1 ≤ 1)
          (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u) (p + 1)) =
      ((p : ℝ) + 1) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p u) := by
  let u₂ : PeriodicSobolev 1 1 2 := PeriodicSobolev.toLower (by omega : 2 ≤ 3) u
  have hpow : PeriodicSobolev.mulPow (by omega : 1 ≤ 1)
      (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u) (p + 1) =
      PeriodicSobolev.toLower (by omega : 1 ≤ 2)
        (PeriodicSobolev.mulPow (by omega : 1 ≤ 2) u₂ (p + 1)) := by
    rw [← mulPow_toLower_one (by omega : 1 ≤ 2) u₂ (p + 1)]
    dsimp only [u₂]; rw [PeriodicSobolev.toLower_toLower]
  have hdu2 : PeriodicSobolev.derivL 1 u₂ =
      PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) :=
    (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) u).symm
  rw [hpow, ← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1),
    PeriodicSobolev.derivL_mulPow (by omega : 1 ≤ 1) u₂ p, map_smul,
    mulPow_toLower_one (by omega : 1 ≤ 2) u₂ p, hdu2,
    PeriodicSobolev.mul_toLower, PeriodicSobolev.toLower_toLower, convTerm_def]
  push_cast; rfl

/-- Sharp $H^0(\mathbb{S})$ divergence identity for $\partial_t m$ when $p = 1$ or $b = p c$,
repairing the typo at `template.tex:322` (which has $c / (p + 1)$ instead of $(b + c) / (p + 1)$
in the $u^{p+1}$ term). -/
theorem momentum_divergence_eq (b c : ℝ) {p : ℕ} (hp : 1 ≤ p)
    (hp_cond : p = 1 ∨ b = (p : ℝ) * c) (u : PeriodicSobolev 1 1 3) :
    let u₁ := PeriodicSobolev.toLower (by omega : 1 ≤ 3) u;
    let vx₁ := PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u);
    let vxx := PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u);
    -(b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p u) +
        b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p u) + dispTerm c p u =
      -PeriodicSobolev.derivL 0
        (((b + c) / ((p : ℝ) + 1)) • PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ (p + 1) +
          (((p : ℝ) * c - b) / 2) • PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vx₁ -
          c • PeriodicSobolev.mul (by omega : 1 ≤ 1)
            (PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ p) vxx) := by
  dsimp only
  let u₂ : PeriodicSobolev 1 1 2 := PeriodicSobolev.toLower (by omega : 2 ≤ 3) u
  let u₁ : PeriodicSobolev 1 1 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 3) u
  let vx : PeriodicSobolev 1 1 2 := PeriodicSobolev.derivL 2 u
  let vx₁ : PeriodicSobolev 1 1 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 2) vx
  let vxx : PeriodicSobolev 1 1 1 := PeriodicSobolev.derivL 1 vx
  let vxxx : PeriodicSobolev 1 1 0 := PeriodicSobolev.derivL 0 vxx
  have hp1_nz : ((p : ℝ) + 1) ≠ 0 := by positivity
  have hu2_1 : PeriodicSobolev.toLower (by omega : 1 ≤ 2) u₂ = u₁ := by
    dsimp only [u₁, u₂]; rw [PeriodicSobolev.toLower_toLower]
  have hdu2 : PeriodicSobolev.derivL 1 u₂ = vx₁ :=
    (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) u).symm
  have ht1 : PeriodicSobolev.derivL 0
      (((b + c) / ((p : ℝ) + 1)) • PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ (p + 1)) =
      (b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p u) := by
    rw [map_smul, derivL_mulPow_convTerm p u, smul_smul, div_mul_cancel₀ _ hp1_nz]
  have ht2 : PeriodicSobolev.derivL 0
      ((((p : ℝ) * c - b) / 2) • PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vx₁) =
      ((p : ℝ) * c - b) • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vxx) := by
    have hmul : PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vx₁ =
        PeriodicSobolev.toLower (by omega : 1 ≤ 2)
          (PeriodicSobolev.mul (by omega : 1 ≤ 2) vx vx) :=
      PeriodicSobolev.mul_toLower (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) vx vx
    rw [map_smul, hmul, ← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1),
      PeriodicSobolev.derivL_mul (by omega : 1 ≤ 1) vx vx,
      PeriodicSobolev.mul_comm (by omega : 1 ≤ 1) vxx vx₁, ← two_smul ℝ, map_smul,
      smul_smul, div_mul_cancel₀ _ two_ne_zero]
  have ht3 : PeriodicSobolev.derivL 0
      (c • PeriodicSobolev.mul (by omega : 1 ≤ 1)
        (PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ p) vxx) =
      (c * (p : ℝ)) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p u) +
        dispTerm c p u := by
    let A : PeriodicSobolev 1 1 2 := PeriodicSobolev.mulPow (by omega : 1 ≤ 2) u₂ p
    have hA_low : PeriodicSobolev.toLower (by omega : 1 ≤ 2) A =
        PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ p := by
      dsimp only [A]; rw [← mulPow_toLower_one (by omega : 1 ≤ 2) u₂ p, hu2_1]
    have hp_sub : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
    have hdA : PeriodicSobolev.derivL 1 A =
        (p : ℝ) • PeriodicSobolev.mul (by omega : 1 ≤ 1)
          (PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ (p - 1)) vx₁ := by
      have hA_eq : A = PeriodicSobolev.mulPow (by omega : 1 ≤ 2) u₂ ((p - 1) + 1) := by
        dsimp only [A]; conv_lhs => rw [hp_sub]
      rw [hA_eq, PeriodicSobolev.derivL_mulPow (by omega : 1 ≤ 1) u₂ (p - 1),
        hu2_1, hdu2, ← hp_sub]
    have hdisp_eq : c • zeroOrderMulCont (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) A)
        (PeriodicSobolev.continuous_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _) vxxx =
        dispTerm c p u := by
      rw [zeroOrderMulCont_const_mul, dispTerm_def]
      refine zeroOrderMulCont_congr _ _ _ _ (fun x ↦ ?_) vxxx
      dsimp only [A, u₂]; rw [PeriodicSobolev.evalLift_mulPow, PeriodicSobolev.evalLift_toLower]
    rw [map_smul, ← hA_low, derivL_mul_eq_zeroOrderMulCont A vxx,
      zeroOrderMulCont_evalLift_toLower (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)
        (PeriodicSobolev.derivL 1 A) vxx,
      PeriodicSobolev.toLower_refl, PeriodicSobolev.toLower_refl, hdA,
      PeriodicSobolev.smul_mul, ← quadTerm_def, map_smul]
    refine (smul_add c ((p : ℝ) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p u))
      _).trans ?_
    rw [smul_smul, hdisp_eq]
  rw [map_sub, map_add, ht1, ht2, ht3, neg_sub, sub_add_eq_sub_sub]
  have hneg_bc : (-(b + c)) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p u) =
      -((b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p u)) :=
    neg_smul (b + c) (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p u))
  rcases hp_cond with rfl | hbc
  · have hq1 : quadTerm 1 u = PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vxx := by
      rw [quadTerm_def, Nat.sub_self, PeriodicSobolev.mulPow_zero, mul_const_one]
    rw [hq1]; simp only [Nat.cast_one, mul_one, one_mul]
    let Q := PeriodicSobolev.toLower (by omega : 0 ≤ 1)
      (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vxx)
    have hcoeff : -((c - b) • Q) + c • Q = b • Q := by
      rw [← neg_smul (c - b) Q, ← add_smul, show -(c - b) + c = b by ring]
    rw [hneg_bc, ← hcoeff]; abel
  · rw [hbc, sub_self, mul_comm c (p : ℝ)]
    have hz0 : (0 : ℝ) • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vxx) = 0 :=
      zero_smul ℝ (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vxx))
    have hneg_pc : (-((p : ℝ) * c + c)) •
        PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p u) =
        -(((p : ℝ) * c + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p u)) :=
      neg_smul ((p : ℝ) * c + c) (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p u))
    rw [hz0, sub_zero, hneg_pc]; abel

/-- **Case-1 Counterexample (`template.tex:322`)**: at $b = 1, c = 1, p = 1$ (which satisfies
`StandingParams`, `IsH1`, and `IsH2`), the literal divergence identity at `template.tex:322`
with $c / (p + 1)$ instead of $(b + c) / (p + 1)$ fails on the smooth periodic function
$u(x) = 2 + \cos(2\pi x)$. -/
theorem template_322_div_identity_counterexample :
    ∃ (b c : ℝ) (p : ℕ) (u : PeriodicSobolev 1 1 3),
      StandingParams b c p ∧ IsH1 b c p ∧ IsH2 b c p ∧
        let u₁ := PeriodicSobolev.toLower (by omega : 1 ≤ 3) u;
        let vx₁ := PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u);
        let vxx := PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u);
        -(b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p u) +
            b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p u) + dispTerm c p u ≠
          -PeriodicSobolev.derivL 0
            ((c / ((p : ℝ) + 1)) • PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ (p + 1) +
              (((p : ℝ) * c - b) / 2) • PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vx₁ -
              c • PeriodicSobolev.mul (by omega : 1 ≤ 1)
                (PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ p) vxx) := by
  let f : ℝ → ℝ := fun x ↦ 2 + Real.cos (2 * Real.pi * x)
  have hper : Function.Periodic f 1 := fun x ↦ by
    dsimp only [f]
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hcd : ContDiff ℝ 3 f :=
    contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  let u : PeriodicSobolev 1 1 3 := PeriodicSobolev.ofContDiff hper hcd
  refine ⟨1, 1, 1, u, (standingParams_iff _ _ _).mpr ⟨zero_le_one, zero_lt_one, le_rfl⟩,
    (isH1_iff _ _ _).mpr ⟨rfl, zero_le_one, by norm_num⟩, by rw [isH2_iff]; norm_num, ?_⟩
  dsimp only; intro heq
  have hgood := momentum_divergence_eq 1 1 (le_rfl : 1 ≤ 1) (Or.inl rfl) u
  dsimp only at hgood; rw [hgood] at heq
  let u₁ := PeriodicSobolev.toLower (by omega : 1 ≤ 3) u
  let vx₁ := PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u)
  let vxx := PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u)
  let P := PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ (1 + 1)
  let halfSq := (1 / (((1 : ℕ) : ℝ) + 1)) • P
  let V := ((((1 : ℕ) : ℝ) * 1 - 1) / 2) • PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vx₁
  let W := (1 : ℝ) • PeriodicSobolev.mul (by omega : 1 ≤ 1)
    (PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ 1) vxx
  have hsplit : ((1 + 1 : ℝ) / (((1 : ℕ) : ℝ) + 1)) • P + V - W = halfSq + (halfSq + V - W) := by
    rw [show (1 + 1 : ℝ) / (((1 : ℕ) : ℝ) + 1) =
        1 / (((1 : ℕ) : ℝ) + 1) + 1 / (((1 : ℕ) : ℝ) + 1) by norm_num]
    rw [add_smul (1 / (((1 : ℕ) : ℝ) + 1)) (1 / (((1 : ℕ) : ℝ) + 1)) P, add_assoc, add_sub_assoc]
  have hheq : -PeriodicSobolev.derivL 0 (halfSq + (halfSq + V - W)) =
      -PeriodicSobolev.derivL 0 (halfSq + V - W) := by
    rw [← hsplit]; exact heq
  rw [map_add, neg_add, add_eq_right] at hheq
  have hconv_zero : convTerm 1 u = 0 := by
    have hc : PeriodicSobolev.derivL 0 halfSq =
        PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 u) := by
      have hc_eq : (1 / (((1 : ℕ) : ℝ) + 1)) * (((1 : ℕ) : ℝ) + 1) = 1 := by norm_num
      dsimp only [halfSq, P, u₁]
      rw [map_smul, derivL_mulPow_convTerm 1 u, smul_smul, hc_eq, one_smul]
    have h1 : PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 u) = 0 := by
      have hneg := congrArg Neg.neg hheq
      rw [neg_neg, neg_zero] at hneg; rw [← hc, hneg]
    apply PeriodicSobolev.ext
    simpa only [PeriodicSobolev.val_toLower, PeriodicSobolev.val_zero] using
      congrArg PeriodicSobolev.val h1
  have hev0 : PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (convTerm 1 u) (1 / 8) = 0 := by
    rw [hconv_zero, PeriodicSobolev.evalLift_zero]
  have hev_prod : PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (convTerm 1 u) (1 / 8) =
      f (1 / 8) * deriv f (1 / 8) := by
    have hu_eq : PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u = f :=
      funext (PeriodicSobolev.evalLift_ofContDiff (by omega : 1 ≤ 3) hper hcd)
    rw [convTerm_def, PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_mulPow, pow_one,
      PeriodicSobolev.evalLift_toLower, ← PeriodicSobolev.deriv_evalLift (by omega : 1 ≤ 2) u,
      hu_eq]
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) (1 / 8) := by
    simpa using (hasDerivAt_id (1 / 8 : ℝ)).const_mul (2 * Real.pi)
  have hderiv_f : deriv f (1 / 8) = -(2 * Real.pi) * Real.sin (Real.pi / 4) := by
    have h1 : HasDerivAt f (-(2 * Real.pi) * Real.sin (Real.pi / 4)) (1 / 8) := by
      refine (hlin.cos.const_add 2).congr_deriv ?_
      rw [show 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 by ring]; ring
    exact h1.deriv
  have hsin_pos : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hf_pos : 0 < f (1 / 8) := by
    dsimp only [f]; linarith [Real.neg_one_le_cos (2 * Real.pi * (1 / 8))]
  have hdf_neg : deriv f (1 / 8) < 0 := by
    rw [hderiv_f]; exact mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hsin_pos
  linarith [mul_neg_of_pos_of_neg hf_pos hdf_neg]

/-- **Conservation of momentum `(3.0.6)`**: for any strong solution of `(1.0.1)` on a convex
time interval $J$ with $p = 1$ or $b = p c$, $\int_{\mathbb{S}} m(t,x)\,dx =
\int_{\mathbb{S}} m(t_0,x)\,dx$. -/
theorem integral_evalLift_momentum_eq_of_isStrongSolutionOn {b c : ℝ} {p : ℕ} {J : Set ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p J u)
    (hJ : Convex ℝ J) (hp : p = 1 ∨ b = (p : ℝ) * c) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t)) x =
      ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t₀)) x := by
  rw [integral_evalLift_momentum, integral_evalLift_momentum]
  exact conservedH1_eq_of_isStrongSolutionOn hu hJ hp ht₀ ht

end MomentumConservation

/-! ### 3. Conservation of `conservedH2` (`(3.0.5)`) When `b = (p + 1) * c` -/

section ConservedH2

private lemma integral_pow_succ_mul_deriv_eq_zero (n : ℕ) (f : ℝ → ℝ)
    (hper : Function.Periodic f 1) (hcd : ContDiff ℝ 1 f) :
    ∫ x in (0 : ℝ)..1, f x ^ (n + 1) * deriv f x = 0 := by
  let F : ℝ → ℝ := fun x ↦ (1 / ((n : ℝ) + 2)) * f x ^ (n + 2)
  have hF_per : Function.Periodic F 1 := fun x ↦ by dsimp only [F]; rw [hper x]
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (f x ^ (n + 1) * deriv f x) x := fun x ↦ by
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hd : HasDerivAt (fun t ↦ f t ^ (n + 2))
        (((n : ℝ) + 2) * f x ^ (n + 1) * deriv f x) x := by
      refine ((hcd.differentiable one_ne_zero x).hasDerivAt.pow (n + 2)).congr_deriv ?_
      rw [show n + 2 - 1 = n + 1 by omega]; push_cast; ring
    refine (hd.const_mul (1 / ((n : ℝ) + 2))).congr_deriv ?_
    field_simp [hn2]
  have hint_cont : Continuous (fun x ↦ f x ^ (n + 1) * deriv f x) :=
    (hcd.continuous.pow (n + 1)).mul (hcd.continuous_deriv le_rfl)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x)
      (hint_cont.intervalIntegrable 0 1),
    show (1 : ℝ) = 0 + 1 by norm_num, hF_per 0, sub_self]

/-- Time derivative of $\mathcal{H}_2(u(t)) = \frac{1}{2}\int_{\mathbb{S}} (u^2 + u_x^2)\,dx$
`(3.0.5)` vanishes along any strong solution of `(1.0.1)` when $1 \le p$ and $b = (p + 1)c$. -/
theorem hasDerivWithinAt_conservedH2_zero_of_isStrongSolutionOn {b c : ℝ} {p : ℕ} (hp : 1 ≤ p)
    {J : Set ℝ} {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p J u)
    (hb : b = ((p : ℝ) + 1) * c) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt
      (fun τ ↦ conservedH2 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u τ))) 0 J t := by
  rw [isStrongSolutionOn_iff] at hu
  rcases hu with ⟨_, ut, _, hut_deriv, hpde⟩
  let v : ℝ → PeriodicSobolev 1 1 1 := fun τ ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u τ)
  let vt : PeriodicSobolev 1 1 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 2) (ut t)
  have hv_deriv : HasDerivWithinAt v vt J t := by
    rw [show v = fun τ ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 2)
        (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u τ)) from
      funext fun τ ↦ (PeriodicSobolev.toLower_toLower (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
        (u τ)).symm]
    exact (PeriodicSobolev.toLower (by omega : 1 ≤ 2)).hasFDerivAt.comp_hasDerivWithinAt t
      (hut_deriv t ht)
  have hnorm_deriv : HasDerivWithinAt (fun τ ↦ conservedH2 (v τ)) ⟪v t, vt⟫_ℝ J t := by
    rw [show (fun τ ↦ conservedH2 (v τ)) = fun τ ↦ (1 / 2 : ℝ) * ‖v τ‖ ^ 2 from
      funext fun τ ↦ conservedH2_def (v τ)]
    exact (hv_deriv.norm_sq.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hinner_zero : ⟪v t, vt⟫_ℝ = 0 := by
    let g : PeriodicSobolev 1 1 0 := PeriodicSobolev.helmholtzL 0 (ut t)
    have hvt_eq : vt = PeriodicSobolev.toLower (by omega : 1 ≤ 2)
        (PeriodicSobolev.helmholtzInvL 0 g) := by
      dsimp only [vt, g]; rw [PeriodicSobolev.helmholtzInvL_helmholtzL]
    rw [hvt_eq, PeriodicSobolev.inner_helmholtzInvL_one_eq_toL2]
    have hg_eq : g = -(b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p (u t)) +
        b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p (u t)) +
        dispTerm c p (u t) := by
      have hpde_t : g + (b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p (u t)) =
          b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p (u t)) +
            dispTerm c p (u t) := hpde t ht
      have hneg := neg_smul (b + c)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p (u t)))
      rw [eq_sub_iff_add_eq.mpr hpde_t, sub_eq_add_neg, ← hneg]; abel
    rw [hg_eq, map_add, map_add, map_smul, map_smul, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right]
    let U : ℝ → ℝ := PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t)
    let Ux : ℝ → ℝ := PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u t))
    let Uxx : ℝ → ℝ := PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
      (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 (u t)))
    have hterm1 : ⟪PeriodicSobolev.toL2 (v t),
        PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p (u t)))⟫_ℝ =
        0 := by
      dsimp only [v]
      rw [PeriodicSobolev.toL2_toLower, PeriodicSobolev.toL2_toLower,
        PeriodicSobolev.inner_toL2_eq_integral_evalLift (by omega : 1 ≤ 3) (by omega : 1 ≤ 2)]
      have hint_eq : (fun x ↦ U x *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (convTerm p (u t)) x) =
          fun x ↦ U x ^ (p + 1) * deriv U x := by
        ext x; dsimp only [U]
        rw [convTerm_def, PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_mulPow,
          PeriodicSobolev.evalLift_toLower,
          ← PeriodicSobolev.deriv_evalLift (by omega : 1 ≤ 2) (u t) x, pow_succ']
        ring
      rw [hint_eq]
      exact integral_pow_succ_mul_deriv_eq_zero p U (PeriodicSobolev.periodic_evalLift _ _)
        ((PeriodicSobolev.contDiff_evalLift (by omega : 1 ≤ 3) (u t)).of_le (by norm_num))
    have hterm2 : ⟪PeriodicSobolev.toL2 (v t),
        PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p (u t)))⟫_ℝ =
        ∫ x in (0 : ℝ)..1, U x ^ p * Ux x * Uxx x := by
      dsimp only [v]
      rw [PeriodicSobolev.toL2_toLower, PeriodicSobolev.toL2_toLower,
        PeriodicSobolev.inner_toL2_eq_integral_evalLift (by omega : 1 ≤ 3) (by omega : 1 ≤ 1)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_; dsimp only [U, Ux, Uxx]
      rw [quadTerm_def, PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_mul,
        PeriodicSobolev.evalLift_mulPow, PeriodicSobolev.evalLift_toLower,
        PeriodicSobolev.evalLift_toLower]
      rw [show U x * (U x ^ (p - 1) * Ux x * Uxx x) = (U x ^ (p - 1) * U x) * Ux x * Uxx x by
          ring, ← pow_succ, Nat.sub_add_cancel hp]
    have hterm3 : ⟪PeriodicSobolev.toL2 (v t), PeriodicSobolev.toL2 (dispTerm c p (u t))⟫_ℝ =
        -(c * ((p : ℝ) + 1)) * ∫ x in (0 : ℝ)..1, U x ^ p * Ux x * Uxx x := by
      let vxx : PeriodicSobolev 1 1 1 := PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 (u t))
      let w₁ : PeriodicSobolev 1 1 1 :=
        c • PeriodicSobolev.mulPow (by omega : 1 ≤ 1) (v t) (p + 1)
      let a : ℝ → ℝ := fun x ↦ c * U x ^ p
      have ha_cont : Continuous a := continuous_const.mul
        ((PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 3) (u t)).pow p)
      have ha_per : Function.Periodic a 1 := fun x ↦ by
        dsimp only [a, U]; rw [PeriodicSobolev.periodic_evalLift]
      have hmul_w : zeroOrderMulCont a ha_cont ha_per
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (v t)) =
          PeriodicSobolev.toLower (by omega : 0 ≤ 1) w₁ := by
        have ha_eq : zeroOrderMulCont a ha_cont ha_per
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (v t)) =
            zeroOrderMulCont
              (PeriodicSobolev.evalLift (by omega : 1 ≤ 3)
                (c • PeriodicSobolev.mulPow (by omega : 1 ≤ 3) (u t) p))
              (PeriodicSobolev.continuous_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _)
              (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (v t)) := by
          refine zeroOrderMulCont_congr _ _ _ _ (fun x ↦ ?_) _
          dsimp only [a, U]; rw [PeriodicSobolev.evalLift_smul, PeriodicSobolev.evalLift_mulPow]
        rw [ha_eq, zeroOrderMulCont_evalLift_toLower (by omega : 1 ≤ 3) (by omega : 1 ≤ 1)]
        congr 1; apply PeriodicSobolev.evalLift_injective (by omega : 1 ≤ 1)
        ext x; dsimp only [w₁, v]
        simp only [PeriodicSobolev.evalLift_toLower, PeriodicSobolev.evalLift_mul,
          PeriodicSobolev.evalLift_smul, PeriodicSobolev.evalLift_mulPow, pow_succ]
        ring
      have hdw : PeriodicSobolev.derivL 0 w₁ =
          (c * ((p : ℝ) + 1)) •
            PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p (u t)) := by
        dsimp only [w₁, v]; rw [map_smul, derivL_mulPow_convTerm p (u t), smul_smul]
      have hdisp_congr : dispTerm c p (u t) =
          zeroOrderMulCont a ha_cont ha_per (PeriodicSobolev.derivL 0 vxx) := by
        rw [dispTerm_def]
      rw [real_inner_comm, hdisp_congr,
        show PeriodicSobolev.toL2 (v t) =
          PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (v t)) from
          (PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1) (v t)).symm,
        inner_toL2_zeroOrderMulCont_symm, hmul_w, PeriodicSobolev.toL2_toLower,
        PeriodicSobolev.inner_toL2_derivL_eq vxx w₁, hdw, map_smul, inner_smul_right,
        PeriodicSobolev.toL2_toLower,
        PeriodicSobolev.inner_toL2_eq_integral_evalLift (by omega : 1 ≤ 1) (by omega : 1 ≤ 2)]
      have hint_eq : ∫ x in (0 : ℝ)..1,
          PeriodicSobolev.evalLift (by omega : 1 ≤ 1) vxx x *
            PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (convTerm p (u t)) x =
          ∫ x in (0 : ℝ)..1, U x ^ p * Ux x * Uxx x := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_; dsimp only [vxx, U, Ux, Uxx]
        rw [convTerm_def, PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_mulPow,
          PeriodicSobolev.evalLift_toLower]; ring
      rw [hint_eq]; ring
    rw [hterm1, hterm2, hterm3, mul_zero, zero_add, hb]; ring
  rw [← hinner_zero]; exact hnorm_deriv

/-- **Conservation of $\mathcal{H}_2(t)$ `(3.0.5)`**: for any strong solution of `(1.0.1)` on a
convex time interval $J$ with $1 \le p$ and $b = (p + 1)c$,
$\mathcal{H}_2(u(t)) = \mathcal{H}_2(u(t_0))$. -/
theorem conservedH2_eq_of_isStrongSolutionOn {b c : ℝ} {p : ℕ} (hp : 1 ≤ p) {J : Set ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p J u)
    (hJ : Convex ℝ J) (hb : b = ((p : ℝ) + 1) * c) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    conservedH2 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u t)) =
      conservedH2 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u t₀)) :=
  eq_of_hasDerivWithinAt_zero_on_convex hJ
    (fun _ hτ ↦ hasDerivWithinAt_conservedH2_zero_of_isStrongSolutionOn hp hu hb hτ) ht₀ ht

end ConservedH2

/-! ### 4. Theorem 3.2 (`thm3.2`, $u$-sign half, `template.tex:335`) -/

section L1NormConservation

private lemma integral_abs_fracEval_eq_of_nonneg {s : ℝ} (hs : 1 / 2 < s)
    (w : RealFracSobolev (Fin 1) s) (hnn : ∀ x : ℝ, 0 ≤ fracEval s w x) :
    ∫ x in (0 : ℝ)..1, |fracEval s w x| = conservedH1 hs w := by
  rw [conservedH1_def]; exact intervalIntegral.integral_congr fun x _ ↦ abs_of_nonneg (hnn x)

private lemma integral_abs_fracEval_eq_of_nonpos {s : ℝ} (hs : 1 / 2 < s)
    (w : RealFracSobolev (Fin 1) s) (hnp : ∀ x : ℝ, fracEval s w x ≤ 0) :
    ∫ x in (0 : ℝ)..1, |fracEval s w x| = -conservedH1 hs w := by
  rw [conservedH1_def, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun x _ ↦ abs_of_nonpos (hnp x)

private lemma conservedH1_nonpos_of_nonpos {s : ℝ} (hs : 1 / 2 < s)
    (w : RealFracSobolev (Fin 1) s) (hnp : ∀ x : ℝ, fracEval s w x ≤ 0) :
    conservedH1 hs w ≤ 0 := by
  rw [conservedH1_def, ← neg_nonneg, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ neg_nonneg.mpr (hnp x)

/-- Conservation of the $L^1(\mathbb{S})$-norm for non-negative nonlocal solutions ($s > 3/2$)
when $p = 1$ or $b = p c$. -/
theorem l1_norm_eq_of_nonneg_isNonlocalSolutionOn {b c : ℝ} {p : ℕ} {s : ℝ}
    {hs : 3 / 2 < s} {J : Set ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs J u) (hJ : Convex ℝ J)
    (hp : p = 1 ∨ b = (p : ℝ) * c) (hnn : ∀ τ ∈ J, ∀ x : ℝ, 0 ≤ fracEval s (u τ) x)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    ∫ x in (0 : ℝ)..1, |fracEval s (u t) x| = ∫ x in (0 : ℝ)..1, |fracEval s (u t₀) x| := by
  have hs1 : 1 / 2 < s := by linarith
  rw [integral_abs_fracEval_eq_of_nonneg hs1 (u t) (hnn t ht),
    integral_abs_fracEval_eq_of_nonneg hs1 (u t₀) (hnn t₀ ht₀),
    conservedH1_eq_of_isNonlocalSolutionOn hu hJ hp ht₀ ht]

/-- Conservation of the $L^1(\mathbb{S})$-norm for non-positive nonlocal solutions ($s > 3/2$)
when $p = 1$ or $b = p c$. -/
theorem l1_norm_eq_of_nonpos_isNonlocalSolutionOn {b c : ℝ} {p : ℕ} {s : ℝ}
    {hs : 3 / 2 < s} {J : Set ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs J u) (hJ : Convex ℝ J)
    (hp : p = 1 ∨ b = (p : ℝ) * c) (hnp : ∀ τ ∈ J, ∀ x : ℝ, fracEval s (u τ) x ≤ 0)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    ∫ x in (0 : ℝ)..1, |fracEval s (u t) x| = ∫ x in (0 : ℝ)..1, |fracEval s (u t₀) x| := by
  have hs1 : 1 / 2 < s := by linarith
  rw [integral_abs_fracEval_eq_of_nonpos hs1 (u t) (hnp t ht),
    integral_abs_fracEval_eq_of_nonpos hs1 (u t₀) (hnp t₀ ht₀),
    conservedH1_eq_of_isNonlocalSolutionOn hu hJ hp ht₀ ht]

/-- Conservation of the $L^1(\mathbb{S})$-norm for non-sign-changing nonlocal solutions
($s > 3/2$) on a convex interval $J$ when $p = 1$ or $b = p c$. -/
theorem l1_norm_eq_of_nonSignChanging_isNonlocalSolutionOn {b c : ℝ} {p : ℕ} {s : ℝ}
    {hs : 3 / 2 < s} {J : Set ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs J u) (hJ : Convex ℝ J)
    (hp : p = 1 ∨ b = (p : ℝ) * c)
    (hsign : ∀ τ ∈ J, NonSignChanging (fracEval s (u τ)))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    ∫ x in (0 : ℝ)..1, |fracEval s (u t) x| = ∫ x in (0 : ℝ)..1, |fracEval s (u t₀) x| := by
  have hs1 : 1 / 2 < s := by linarith
  have hcons := conservedH1_eq_of_isNonlocalSolutionOn hu hJ hp ht₀ ht
  rcases (nonSignChanging_iff _).mp (hsign t ht) with ht_nn | ht_np <;>
    rcases (nonSignChanging_iff _).mp (hsign t₀ ht₀) with ht0_nn | ht0_np
  · rw [integral_abs_fracEval_eq_of_nonneg hs1 _ ht_nn,
      integral_abs_fracEval_eq_of_nonneg hs1 _ ht0_nn, hcons]
  · rw [integral_abs_fracEval_eq_of_nonneg hs1 _ ht_nn,
      integral_abs_fracEval_eq_of_nonpos hs1 _ ht0_np]
    have h0 : 0 ≤ conservedH1 hs1 (u t) := by
      rw [conservedH1_def]; exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ ht_nn x
    linarith [conservedH1_nonpos_of_nonpos hs1 (u t₀) ht0_np]
  · rw [integral_abs_fracEval_eq_of_nonpos hs1 _ ht_np,
      integral_abs_fracEval_eq_of_nonneg hs1 _ ht0_nn]
    have h1 : 0 ≤ conservedH1 hs1 (u t₀) := by
      rw [conservedH1_def]; exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ ht0_nn x
    linarith [conservedH1_nonpos_of_nonpos hs1 (u t) ht_np]
  · rw [integral_abs_fracEval_eq_of_nonpos hs1 _ ht_np,
      integral_abs_fracEval_eq_of_nonpos hs1 _ ht0_np, hcons]

/-- Conservation of the $L^1(\mathbb{S})$-norm for non-sign-changing strong solutions on a
convex interval $J$ when $p = 1$ or $b = p c$. -/
theorem l1_norm_eq_of_nonSignChanging_isStrongSolutionOn {b c : ℝ} {p : ℕ} {J : Set ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p J u)
    (hJ : Convex ℝ J) (hp : p = 1 ∨ b = (p : ℝ) * c)
    (hsign : ∀ τ ∈ J, NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u τ)))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    ∫ x in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x| =
      ∫ x in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t₀) x| := by
  have hsign' : ∀ τ ∈ J, NonSignChanging (fracEval ((3 : ℕ) : ℝ) (u τ).toRealFracSobolev) :=
    fun τ hτ ↦ by
      rw [show fracEval ((3 : ℕ) : ℝ) (u τ).toRealFracSobolev =
          PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u τ) from
        funext (fracEval_toRealFracSobolev (by omega : 1 ≤ 3) (u τ))]
      exact hsign τ hτ
  simpa only [fracEval_toRealFracSobolev (by omega : 1 ≤ 3)] using
    l1_norm_eq_of_nonSignChanging_isNonlocalSolutionOn
      ((isStrongSolutionOn_iff_isNonlocalSolutionOn b c p J u).mp hu) hJ hp hsign' ht₀ ht

/-- **Theorem 3.2 (`thm3.2`, $u$-sign half, `template.tex:335`)**: if $p = 1$ or $b = p c$ and
a strong solution $u \in C^0([0,T), H^3(\mathbb{S})) \cap C^1([0,T), H^2(\mathbb{S}))$ is
non-sign-changing on $[0, T)$, then $\|u(t,\cdot)\|_{L^1(\mathbb{S})} =
\|u(0,\cdot)\|_{L^1(\mathbb{S})}$ for all $t \in [0, T)$. -/
theorem thm3_2_of_u_nonSignChanging {b c : ℝ} {p : ℕ} {T : ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsStrongSolutionOn b c p (Set.Ico 0 T) u)
    (hp : p = 1 ∨ b = (p : ℝ) * c)
    (hsign : ∀ τ ∈ Set.Ico 0 T,
      NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u τ)))
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    ∫ x in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x| =
      ∫ x in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) x| :=
  l1_norm_eq_of_nonSignChanging_isStrongSolutionOn hu (convex_Ico 0 T) hp hsign
    ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht

end L1NormConservation

end Papers.arxiv_2202_07110
