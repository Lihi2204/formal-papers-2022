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

import PaperLib.Analysis.TorusSobolev.FriedrichsCommutator
import PaperLib.Analysis.TorusSobolev.SpectralMollifier
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2202_07110.PeriodicConvolution
import TauCeti.Analysis.ODE.Gronwall

/-!
# $H^3$ Energy Identities `(4.0.1)`–`(4.0.4)` and Exponential Bounds for arXiv:2202.07110

This module proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Integrated energy identities `(4.0.1)`–`(4.0.4)` (`hasDerivWithinAt_conservedH1_half_*`,
   `hasDerivWithinAt_ux_h1_sq_*`, `hasDerivWithinAt_norm_sq_h3_*`, `hasDerivWithinAt_uxx_h1_sq_*`,
   and `hasDerivWithinAt_functionalI_*`) along strong solutions of the $0$-equation `(2.2.1)`
   (`b = 0, p = 1`) via spectral mollification and the Friedrichs commutator theorem.
2. Exponential $H^3(\mathbb{S})$ and $I(u(t))$ Grönwall estimates (`norm_h3_le_exp_of_deriv_bdd`,
   `functionalI_le_exp_of_deriv_bdd`) under a uniform bound on $\|u_x(t, \cdot)\|_{L^\infty}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_07110

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff InnerProductSpace Interval Real

/-! ### 1. Top-Order Energy Pairings and Algebraic Identities -/

section TopOrderHelpers

/-- Integral $\int_{\mathbb{S}} u_x(x) u_{xx}(x)^2\,dx$ appearing in `(4.0.2)`–`(4.0.4)`. -/
def sqIntegrand (w : PeriodicSobolev 1 1 3) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) x *
      PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
        (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w)) x ^ 2

theorem sqIntegrand_def (w : PeriodicSobolev 1 1 3) :
    sqIntegrand w =
      ∫ x in (0 : ℝ)..1,
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) x *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
            (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w)) x ^ 2 := by rfl

/-- Top-order $L^2$ pairing $\langle u_{xxx}, u_x u_{xxx}\rangle_{L^2(\mathbb{S})}$. -/
def topInner (w : PeriodicSobolev 1 1 3) : ℝ :=
  ⟪PeriodicSobolev.toL2
      (PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w))),
    PeriodicSobolev.toL2 (zeroOrderMulCont
      (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w))
      (PeriodicSobolev.continuous_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _)
      (PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w))))⟫_ℝ

theorem topInner_def (w : PeriodicSobolev 1 1 3) :
    topInner w =
      ⟪PeriodicSobolev.toL2
          (PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w))),
        PeriodicSobolev.toL2 (zeroOrderMulCont
          (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w))
          (PeriodicSobolev.continuous_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _)
          (PeriodicSobolev.derivL 0
            (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w))))⟫_ℝ := by rfl

private lemma inner_zero_order (u v : PeriodicSobolev 1 1 0) :
    ⟪u, v⟫_ℝ = ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ := by
  rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply]
  refine (PeriodicSobolev.hasSum_inner u v).unique ?_
  simpa only [pow_zero, mul_one] using hasSum_inner_periodicBoxMeasure one_pos u.val v.val

private lemma norm_toL2_eq (w : PeriodicSobolev 1 1 0) : ‖PeriodicSobolev.toL2 w‖ = ‖w‖ := by
  have hsq : ‖PeriodicSobolev.toL2 w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_zero_order, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (PeriodicSobolev.toL2 w), norm_nonneg w]

private lemma torus_pt_out (z : UnitAddTorus (Fin 1)) :
    z = fun _ : Fin 1 ↦ ((Quotient.out (z 0) : ℝ) : UnitAddCircle) := by
  ext i; rw [Subsingleton.elim i 0]; exact (QuotientAddGroup.out_eq' (z 0)).symm

private lemma zeroOrderMulCont_const_mul (c : ℝ) (a : ℝ → ℝ) (ha : Continuous a)
    (hper : Function.Periodic a 1) (v : PeriodicSobolev 1 1 0) :
    c • zeroOrderMulCont a ha hper v =
      zeroOrderMulCont (fun x ↦ c * a x) (continuous_const.mul ha)
        (fun x ↦ by dsimp only; rw [hper x]) v := by
  apply PeriodicSobolev.ext; apply Lp.ext; refine (ae_periodicBoxMeasure_iff one_pos).mpr ?_
  have ha' : Continuous (fun x ↦ c * a x) := continuous_const.mul ha
  have hp : Function.Periodic (fun x ↦ c * a x) 1 := fun x ↦ by dsimp only; rw [hper x]
  have hsm := (ae_periodicBoxMeasure_iff one_pos).mp
    (Lp.coeFn_smul c (zeroOrderMulCont a ha hper v).val)
  filter_upwards [zeroOrderMulCont_ae_eq a ha hper v,
    zeroOrderMulCont_ae_eq (fun x ↦ c * a x) ha' hp v, hsm] with z hv hcv hs
  rw [PeriodicSobolev.val_smul, hs, Pi.smul_apply, smul_eq_mul, hv]
  have hcv' : ((zeroOrderMulCont (fun x ↦ c * a x) (continuous_const.mul ha)
      (fun x ↦ by dsimp only; rw [hper x]) v).val z) =
      Fourier.unitCircleLift hp z * v.val z := hcv
  rw [hcv', torus_pt_out z, Fourier.unitCircleLift_coe hper, Fourier.unitCircleLift_coe hp]
  ring

private lemma zeroOrderMulCont_sub_left (a₁ a₂ : ℝ → ℝ) (h₁ : Continuous a₁)
    (h₂ : Continuous a₂) (p₁ : Function.Periodic a₁ 1) (p₂ : Function.Periodic a₂ 1)
    (v : PeriodicSobolev 1 1 0) :
    zeroOrderMulCont a₁ h₁ p₁ v - zeroOrderMulCont a₂ h₂ p₂ v =
      zeroOrderMulCont (fun x ↦ a₁ x - a₂ x) (h₁.sub h₂)
        (fun x ↦ by dsimp only; rw [p₁ x, p₂ x]) v := by
  apply PeriodicSobolev.ext; apply Lp.ext; refine (ae_periodicBoxMeasure_iff one_pos).mpr ?_
  have hs_c : Continuous (fun x ↦ a₁ x - a₂ x) := h₁.sub h₂
  have ps : Function.Periodic (fun x ↦ a₁ x - a₂ x) 1 := fun x ↦ by dsimp only; rw [p₁ x, p₂ x]
  have hsub := (ae_periodicBoxMeasure_iff one_pos).mp
    (Lp.coeFn_sub (zeroOrderMulCont a₁ h₁ p₁ v).val (zeroOrderMulCont a₂ h₂ p₂ v).val)
  filter_upwards [zeroOrderMulCont_ae_eq a₁ h₁ p₁ v, zeroOrderMulCont_ae_eq a₂ h₂ p₂ v,
    zeroOrderMulCont_ae_eq (fun x ↦ a₁ x - a₂ x) hs_c ps v, hsub] with z h1 h2 hs hs'
  rw [PeriodicSobolev.val_sub, hs', Pi.sub_apply, h1, h2]
  have hs'' : ((zeroOrderMulCont (fun x ↦ a₁ x - a₂ x) (h₁.sub h₂)
      (fun x ↦ by dsimp only; rw [p₁ x, p₂ x]) v).val z) =
      Fourier.unitCircleLift ps z * v.val z := hs
  rw [hs'', torus_pt_out z, Fourier.unitCircleLift_coe p₁,
    Fourier.unitCircleLift_coe p₂, Fourier.unitCircleLift_coe ps]
  ring

private lemma norm_toL2_zeroOrderMulCont_le {a : ℝ → ℝ} (ha : Continuous a)
    (hper : Function.Periodic a 1) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x : ℝ, |a x| ≤ M)
    (v : PeriodicSobolev 1 1 0) :
    ‖PeriodicSobolev.toL2 (zeroOrderMulCont a ha hper v)‖ ≤ M * ‖PeriodicSobolev.toL2 v‖ := by
  have hsq : ‖PeriodicSobolev.toL2 (zeroOrderMulCont a ha hper v)‖ ^ 2 ≤
      (M * ‖PeriodicSobolev.toL2 v‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, mul_pow, ← real_inner_self_eq_norm_sq]
    simp only [PeriodicSobolev.toL2_apply, L2.inner_def,
      integral_periodicBoxMeasure_real zero_le_one, one_pow, one_mul,
      RCLike.inner_apply, conj_trivial]
    have hmem (q : PeriodicSobolev 1 1 0) : Integrable (fun z ↦ q.val z * q.val z) volume := by
      have h := (Lp.memLp q.val).integrable_sq
      simp only [periodicBoxMeasure_def, one_pow, ENNReal.ofReal_one, one_smul] at h
      exact h.congr (Eventually.of_forall fun z ↦ sq _)
    have hlhs : (fun z : UnitAddTorus (Fin 1) ↦
        (zeroOrderMulCont a ha hper v).val z * (zeroOrderMulCont a ha hper v).val z) =ᵐ[volume]
        fun z ↦ (Fourier.unitCircleLift hper z * v.val z) ^ 2 := by
      filter_upwards [zeroOrderMulCont_ae_eq a ha hper v] with z hz; rw [hz]; ring
    rw [integral_congr_ae hlhs, ← integral_const_mul]
    refine integral_mono ((hmem _).congr hlhs) ((hmem v).const_mul (M ^ 2)) fun z ↦ ?_
    have hlift : |Fourier.unitCircleLift hper z| ≤ M := by
      conv_lhs => rw [torus_pt_out z, Fourier.unitCircleLift_coe]
      exact hbdd (Quotient.out (z 0))
    rw [mul_pow, ← sq (v.val z)]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlift 2) (sq_nonneg _)
  nlinarith [norm_nonneg (PeriodicSobolev.toL2 (zeroOrderMulCont a ha hper v)),
    mul_nonneg hM (norm_nonneg (PeriodicSobolev.toL2 v))]

private lemma continuousOn_inner_zeroOrderMulCont {J : Set ℝ}
    {a : ℝ → PeriodicSobolev 1 1 2} (ha : ContinuousOn a J)
    {w : ℝ → PeriodicSobolev 1 1 0} (hw : ContinuousOn w J) :
    ContinuousOn (fun τ ↦ ⟪PeriodicSobolev.toL2 (w τ),
      PeriodicSobolev.toL2 (zeroOrderMulCont
        (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (a τ))
        (PeriodicSobolev.continuous_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _)
        (w τ))⟫_ℝ) J := by
  let Z := fun τ ↦ PeriodicSobolev.toL2 (zeroOrderMulCont
    (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (a τ))
    (PeriodicSobolev.continuous_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _) (w τ))
  have hZ : ContinuousOn Z J := fun τ₀ hτ₀ ↦ by
    change Tendsto Z (𝓝[J] τ₀) (𝓝 (Z τ₀))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨C₂, hC₂_pos, hC₂⟩ := PeriodicSobolev.exists_norm_evalLift_le (by omega : 1 ≤ 2)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_) (by
      simpa only [mul_zero, zero_mul, add_zero] using
        (((tendsto_iff_norm_sub_tendsto_zero.mp (ha τ₀ hτ₀)).const_mul C₂).mul
          (hw τ₀ hτ₀).norm).add
          ((tendsto_iff_norm_sub_tendsto_zero.mp (hw τ₀ hτ₀)).const_mul (C₂ * ‖a τ₀‖)))
    have hsubL := zeroOrderMulCont_sub_left _ _
      (PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 2) (a τ))
      (PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 2) (a τ₀))
      (PeriodicSobolev.periodic_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _) (w τ)
    have hcongr := (zeroOrderMulCont_congr
      (PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 2) (a τ - a τ₀))
      (PeriodicSobolev.periodic_evalLift _ _)
      ((PeriodicSobolev.continuous_evalLift _ _).sub (PeriodicSobolev.continuous_evalLift _ _))
      (fun x ↦ by
        dsimp only [Pi.sub_apply]
        rw [PeriodicSobolev.periodic_evalLift _ (a τ) x,
          PeriodicSobolev.periodic_evalLift _ (a τ₀) x])
      (fun x ↦ PeriodicSobolev.evalLift_sub _ _ _ x) (w τ)).trans hsubL.symm
    have hsubR := zeroOrderMulCont_sub _ (PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 2)
      (a τ₀)) (PeriodicSobolev.periodic_evalLift _ _) (w τ) (w τ₀)
    have hsplit : Z τ - Z τ₀ = PeriodicSobolev.toL2 (zeroOrderMulCont
          (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (a τ - a τ₀))
          (PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 2) _)
          (PeriodicSobolev.periodic_evalLift _ _) (w τ)) +
        PeriodicSobolev.toL2 (zeroOrderMulCont _
          (PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 2) (a τ₀))
          (PeriodicSobolev.periodic_evalLift _ _) (w τ - w τ₀)) := by
      dsimp only [Z]; rw [← map_add, hcongr, hsubR, sub_add_sub_cancel, ← map_sub]
    have ht1 : ‖PeriodicSobolev.toL2 (zeroOrderMulCont
        (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (a τ - a τ₀))
        (PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 2) _)
        (PeriodicSobolev.periodic_evalLift _ _) (w τ))‖ ≤ (C₂ * ‖a τ - a τ₀‖) * ‖w τ‖ := by
      rw [← norm_toL2_eq (w τ)]
      exact norm_toL2_zeroOrderMulCont_le _ _ (mul_nonneg hC₂_pos.le (norm_nonneg _))
        (fun x ↦ hC₂ _ x) _
    have ht2 : ‖PeriodicSobolev.toL2 (zeroOrderMulCont _
        (PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 2) (a τ₀))
        (PeriodicSobolev.periodic_evalLift _ _) (w τ - w τ₀))‖ ≤
        (C₂ * ‖a τ₀‖) * ‖w τ - w τ₀‖ := by
      rw [← norm_toL2_eq (w τ - w τ₀)]
      exact norm_toL2_zeroOrderMulCont_le _ _ (mul_nonneg hC₂_pos.le (norm_nonneg _))
        (fun x ↦ hC₂ (a τ₀) x) _
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
  exact ((PeriodicSobolev.toL2).continuous.comp_continuousOn hw).inner hZ

/-- Continuity of `sqIntegrand ∘ u` along any continuous curve `u : ℝ → H³(𝕊)` on `J`. -/
theorem continuousOn_sqIntegrand_of_continuousOn {J : Set ℝ} {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : ContinuousOn u J) : ContinuousOn (fun τ ↦ sqIntegrand (u τ)) J := by
  have hvx : ContinuousOn (fun τ ↦ PeriodicSobolev.derivL 2 (u τ)) J :=
    (PeriodicSobolev.derivL 2).continuous.comp_continuousOn hu
  have hvxx : ContinuousOn (fun τ ↦ PeriodicSobolev.toLower (by omega : 0 ≤ 1)
      (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 (u τ)))) J :=
    ((PeriodicSobolev.toLower (by omega : 0 ≤ 1)).comp ((PeriodicSobolev.derivL 1).comp
      (PeriodicSobolev.derivL 2))).continuous.comp_continuousOn hu
  refine (continuousOn_inner_zeroOrderMulCont hvx hvxx).congr fun τ _ ↦ ?_
  dsimp only; rw [sqIntegrand_def, real_inner_comm,
    inner_toL2_zeroOrderMulCont_evalLift (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

/-- Continuity of `topInner ∘ u` along any continuous curve `u : ℝ → H³(𝕊)` on `J`. -/
theorem continuousOn_topInner_of_continuousOn {J : Set ℝ} {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : ContinuousOn u J) : ContinuousOn (fun τ ↦ topInner (u τ)) J := by
  have hvx : ContinuousOn (fun τ ↦ PeriodicSobolev.derivL 2 (u τ)) J :=
    (PeriodicSobolev.derivL 2).continuous.comp_continuousOn hu
  have hvxxx : ContinuousOn (fun τ ↦ PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1
      (PeriodicSobolev.derivL 2 (u τ)))) J :=
    ((PeriodicSobolev.derivL 0).comp ((PeriodicSobolev.derivL 1).comp
      (PeriodicSobolev.derivL 2))).continuous.comp_continuousOn hu
  simpa only [topInner_def] using continuousOn_inner_zeroOrderMulCont hvx hvxxx

private lemma norm_sq_h3_h1_decomp (u : PeriodicSobolev 1 1 3) :
    ‖u‖ ^ 2 =
      ‖PeriodicSobolev.toLower (by omega : 1 ≤ 3) u‖ ^ 2 +
        2 * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u)‖ ^ 2 +
        ‖PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u)‖ ^ 2 := by
  have h3 := PeriodicSobolev.norm_sq_succ 2 u
  have h2u := PeriodicSobolev.norm_sq_succ 1 (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u)
  have h2d := PeriodicSobolev.norm_sq_succ 1 (PeriodicSobolev.derivL 2 u)
  rw [PeriodicSobolev.toLower_toLower,
    (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) u).symm] at h2u
  linarith

private lemma dispTerm_one_eq (c : ℝ) (w : PeriodicSobolev 1 1 3) :
    dispTerm c 1 w = zeroOrderMulCont
      (PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
        (c • PeriodicSobolev.toLower (by omega : 2 ≤ 3) w))
      (PeriodicSobolev.continuous_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _)
      (PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w))) := by
  rw [dispTerm_def]; refine zeroOrderMulCont_congr _ _ _ _ (fun x ↦ ?_) _
  rw [PeriodicSobolev.evalLift_smul, PeriodicSobolev.evalLift_toLower, pow_one]

private lemma integral_u_ux_uxx_eq (u : PeriodicSobolev 1 1 3) :
    ∫ x in (0 : ℝ)..1,
        PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) x *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
            (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u)) x =
      -(1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1,
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) x ^ 3 := by
  let U := PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u
  let Ux := PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u)
  let Uxx := PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
    (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u))
  have h0 := periodic_integral_deriv_eq_zero (fun x ↦ by
      rw [PeriodicSobolev.periodic_evalLift _ u x, PeriodicSobolev.periodic_evalLift _ _ x])
    (((PeriodicSobolev.contDiff_evalLift (by omega : 1 ≤ 3) u).of_le (by norm_num)).mul
      ((PeriodicSobolev.contDiff_evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u)).pow 2))
  rw [show deriv (fun x ↦ U x * Ux x ^ 2) = fun x ↦ Ux x ^ 3 + 2 * (U x * Ux x * Uxx x) by
      ext x; exact (((PeriodicSobolev.hasDerivAt_evalLift (by omega : 1 ≤ 2) u x).mul
        ((PeriodicSobolev.hasDerivAt_evalLift (by omega : 1 ≤ 1)
          (PeriodicSobolev.derivL 2 u) x).pow 2)).congr_deriv (by
        dsimp only [U, Ux, Uxx]; simp only [Pi.pow_apply]; ring)).deriv,
    intervalIntegral.integral_add (f := fun x ↦ Ux x ^ 3)
      (g := fun x ↦ 2 * (U x * Ux x * Uxx x))
      (((PeriodicSobolev.continuous_evalLift _ _).pow 3).intervalIntegrable 0 1)
      ((((PeriodicSobolev.continuous_evalLift _ u).mul
        (PeriodicSobolev.continuous_evalLift _ _)).mul
        (PeriodicSobolev.continuous_evalLift _ _)).intervalIntegrable 0 1 |>.const_mul 2),
    intervalIntegral.integral_const_mul (f := fun x ↦ U x * Ux x * Uxx x)] at h0
  linarith

private lemma inner_vxx_convTerm_eq (w : PeriodicSobolev 1 1 3) :
    ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w))),
      PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 w))⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1,
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) x ^ 3 := by
  let vxx := PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w)
  rw [PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1) vxx,
    PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 2) (convTerm 1 w),
    PeriodicSobolev.inner_toL2_eq_integral_evalLift (by omega : 1 ≤ 1) (by omega : 1 ≤ 2),
    show ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 1) vxx x *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (convTerm 1 w) x =
        ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 3) w x *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) x *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 1) vxx x from
      intervalIntegral.integral_congr fun x _ ↦ by
        rw [convTerm_def, PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_mulPow,
          PeriodicSobolev.evalLift_toLower, pow_one]; ring]
  exact integral_u_ux_uxx_eq w

private lemma integral_ux_sq_uxxx_eq (u : PeriodicSobolev 1 1 3) :
    let vx₁ := PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u);
    let vxx := PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u);
    ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) vx₁),
        PeriodicSobolev.toL2 (zeroOrderMulCont
          (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u))
          (PeriodicSobolev.continuous_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _)
          (PeriodicSobolev.derivL 0 vxx))⟫_ℝ = -2 * sqIntegrand u := by
  dsimp only
  let vx := PeriodicSobolev.derivL 2 u; let vx₁ := PeriodicSobolev.toLower (by omega : 1 ≤ 2) vx
  let vxx := PeriodicSobolev.derivL 1 vx
  have hmul : zeroOrderMulCont (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) vx)
      (PeriodicSobolev.continuous_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 1) vx₁) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vx₁) := by
    rw [zeroOrderMulCont_evalLift_toLower (by omega : 1 ≤ 2) (by omega : 1 ≤ 1),
      PeriodicSobolev.toLower_refl]
  have hdmul : PeriodicSobolev.derivL 0 (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vx₁) =
      (2 : ℝ) • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vxx) := by
    rw [show PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vx₁ =
        PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.mul (by omega : 1 ≤ 2) vx vx)
        from PeriodicSobolev.mul_toLower (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) vx vx,
      ← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1),
      PeriodicSobolev.derivL_mul (by omega : 1 ≤ 1) vx vx,
      PeriodicSobolev.mul_comm (by omega : 1 ≤ 1) vxx vx₁, ← two_smul ℝ, map_smul]
  rw [real_inner_comm, inner_toL2_zeroOrderMulCont_symm, hmul, PeriodicSobolev.toL2_toLower,
    PeriodicSobolev.inner_toL2_derivL_eq vxx (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vx₁),
    hdmul, map_smul, inner_smul_right, PeriodicSobolev.toL2_toLower,
    PeriodicSobolev.inner_toL2_eq_integral_evalLift (by omega : 1 ≤ 1) (by omega : 1 ≤ 1),
    show ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 1) vxx x *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
          (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vxx) x = sqIntegrand u by
      rw [sqIntegrand_def]; exact intervalIntegral.integral_congr fun x _ ↦ by
        rw [PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_toLower]; ring]
  ring

private lemma inner_u_g_eq (c : ℝ) (w : PeriodicSobolev 1 1 3) (g : PeriodicSobolev 1 1 0)
    (hg : g = dispTerm c 1 w - c • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 w)) :
    ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 3) w),
        PeriodicSobolev.toL2 g⟫_ℝ =
      c * ∫ x in (0 : ℝ)..1,
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) x ^ 3 := by
  let v₁ := PeriodicSobolev.toLower (by omega : 1 ≤ 3) w
  rw [← PeriodicSobolev.toLower_toLower (by omega : 0 ≤ 1) (by omega : 1 ≤ 3) w, hg, map_sub,
    map_smul, inner_sub_right, inner_smul_right]
  have hconv0 : ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v₁),
      PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 w))⟫_ℝ = 0 := by
    rw [PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1) v₁,
      PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 2) (convTerm 1 w),
      PeriodicSobolev.inner_toL2_eq_integral_evalLift (by omega : 1 ≤ 1) (by omega : 1 ≤ 2)]
    let U := PeriodicSobolev.evalLift (by omega : 1 ≤ 3) w
    rw [show (fun x ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) v₁ x *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (convTerm 1 w) x) =
        deriv (fun x ↦ (1 / 3 : ℝ) * U x ^ 3) from funext fun x ↦
      ((((PeriodicSobolev.hasDerivAt_evalLift (by omega : 1 ≤ 2) w x).pow 3).const_mul
        (1 / 3 : ℝ)).congr_deriv (by
        dsimp only [v₁, U]; rw [convTerm_def, PeriodicSobolev.evalLift_mul,
          PeriodicSobolev.evalLift_mulPow, pow_one, PeriodicSobolev.evalLift_toLower,
          PeriodicSobolev.evalLift_toLower]; ring)).deriv.symm]
    exact periodic_integral_deriv_eq_zero
      (fun x ↦ by dsimp only [U]; rw [PeriodicSobolev.periodic_evalLift _ w x])
      (contDiff_const.mul
        (((PeriodicSobolev.contDiff_evalLift (by omega : 1 ≤ 3) w).of_le (by norm_num)).pow 3))
  have hdisp : ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v₁),
      PeriodicSobolev.toL2 (dispTerm c 1 w)⟫_ℝ =
      c * ∫ x in (0 : ℝ)..1,
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) x ^ 3 := by
    let vxx := PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w)
    let w₁ := c • PeriodicSobolev.mulPow (by omega : 1 ≤ 1) v₁ 2
    have hmul_w : zeroOrderMulCont (PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
        (c • PeriodicSobolev.toLower (by omega : 2 ≤ 3) w))
        (PeriodicSobolev.continuous_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v₁) =
        PeriodicSobolev.toLower (by omega : 0 ≤ 1) w₁ := by
      rw [zeroOrderMulCont_evalLift_toLower (by omega : 1 ≤ 2) (by omega : 1 ≤ 1)]
      congr 1; apply PeriodicSobolev.evalLift_injective (by omega : 1 ≤ 1); ext x
      simp only [w₁, v₁, PeriodicSobolev.evalLift_toLower, PeriodicSobolev.evalLift_mul,
        PeriodicSobolev.evalLift_smul, PeriodicSobolev.evalLift_mulPow, pow_two]; ring
    have hdw : PeriodicSobolev.derivL 0 w₁ =
        (2 * c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 w) := by
      have hto : PeriodicSobolev.mulPow (by omega : 1 ≤ 1) v₁ 2 =
          PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.mulPow (by omega : 1 ≤ 2)
            (PeriodicSobolev.toLower (by omega : 2 ≤ 3) w) 2) := by
        apply PeriodicSobolev.evalLift_injective (by omega : 1 ≤ 1); ext x
        simp only [v₁, PeriodicSobolev.evalLift_mulPow, PeriodicSobolev.evalLift_toLower]
      dsimp only [w₁]; rw [map_smul, hto, ← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1),
        PeriodicSobolev.derivL_mulPow (by omega : 1 ≤ 1) _ 1, map_smul, smul_smul,
        ← PeriodicSobolev.toLower_toLower (by omega : 0 ≤ 1) (by omega : 1 ≤ 2) (convTerm 1 w)]
      congr 1
      · norm_num; ring
      · congr 1; apply PeriodicSobolev.evalLift_injective (by omega : 1 ≤ 1); ext x
        have hdl := congrArg (fun q ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) q x)
          (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) w)
        simp only [PeriodicSobolev.evalLift_toLower] at hdl
        simp only [convTerm_def, PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_mulPow,
          PeriodicSobolev.evalLift_toLower, pow_one, hdl]
    rw [dispTerm_one_eq c w, real_inner_comm, inner_toL2_zeroOrderMulCont_symm, hmul_w,
      PeriodicSobolev.toL2_toLower, PeriodicSobolev.inner_toL2_derivL_eq vxx w₁, hdw, map_smul,
      inner_smul_right, ← PeriodicSobolev.toLower_toLower (by omega : 0 ≤ 1) (by omega : 1 ≤ 2),
      ← PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1) vxx, PeriodicSobolev.toLower_toLower,
      inner_vxx_convTerm_eq w]; ring
  rw [hconv0, hdisp, mul_zero, sub_zero]

private lemma inner_uxx_g_eq (c : ℝ) (w : PeriodicSobolev 1 1 3) (g : PeriodicSobolev 1 1 0)
    (hg : g = dispTerm c 1 w - c • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 w)) :
    -⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
          (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w))),
        PeriodicSobolev.toL2 g⟫_ℝ =
      (-(c / 2) * ∫ x in (0 : ℝ)..1,
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) x ^ 3) +
        (c / 2) * sqIntegrand w := by
  let vxx := PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w)
  let A := c • PeriodicSobolev.toLower (by omega : 2 ≤ 3) w
  let J₀ := ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) vxx),
    PeriodicSobolev.toL2 (dispTerm c 1 w)⟫_ℝ
  have hleib := congrArg (fun z : PeriodicSobolev 1 1 0 ↦
      ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) vxx),
        PeriodicSobolev.toL2 z⟫_ℝ) (derivL_mul_eq_zeroOrderMulCont A vxx)
  have hlhs : ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) vxx),
      PeriodicSobolev.toL2 (PeriodicSobolev.derivL 0 (PeriodicSobolev.mul (by omega : 1 ≤ 1)
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) A) vxx))⟫_ℝ = -J₀ := by
    have hz := zeroOrderMulCont_evalLift_toLower (by omega : 1 ≤ 2) (by omega : 1 ≤ 1) A vxx
    rw [PeriodicSobolev.toLower_refl] at hz
    rw [real_inner_comm, PeriodicSobolev.toL2_toLower, PeriodicSobolev.inner_toL2_derivL_eq
        (PeriodicSobolev.mul (by omega : 1 ≤ 1) (PeriodicSobolev.toLower (by omega : 1 ≤ 2) A)
          vxx) vxx,
      ← PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1) (PeriodicSobolev.mul (by omega : 1 ≤ 1)
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) A) vxx),
      ← hz, inner_toL2_zeroOrderMulCont_symm, ← dispTerm_one_eq c w]
  have hrhs1 : ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) vxx),
      PeriodicSobolev.toL2 (zeroOrderMulCont
        (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A))
        (PeriodicSobolev.continuous_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) vxx))⟫_ℝ = c * sqIntegrand w := by
    rw [real_inner_comm,
      inner_toL2_zeroOrderMulCont_evalLift (by omega : 1 ≤ 1) (by omega : 1 ≤ 1), sqIntegrand_def]
    refine (intervalIntegral.integral_congr fun x _ ↦ ?_).trans
      (intervalIntegral.integral_const_mul _ _)
    simp only [A, map_smul, ← PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) w,
      PeriodicSobolev.evalLift_smul, PeriodicSobolev.evalLift_toLower]; ring
  rw [map_add, inner_add_right, hlhs, hrhs1, ← dispTerm_one_eq c w] at hleib
  have hdisp : J₀ = -(c / 2) * sqIntegrand w := by
    change -J₀ = c * sqIntegrand w + J₀ at hleib; linarith
  rw [hg, map_sub, map_smul, inner_sub_right, inner_smul_right, inner_vxx_convTerm_eq w]
  change -(J₀ - c * _) = _; rw [hdisp]; ring

end TopOrderHelpers

/-! ### 2. Integrated `(4.0.1)` and `(4.0.2)` -/

section Energy401And402

/-- Integrated `(4.0.1)` (`template.tex:409`): time derivative of
$\frac{1}{2}\|u(t)\|_{H^1(\mathbb{S})}^2$ along any strong solution of `(2.2.1)`. -/
theorem hasDerivWithinAt_conservedH1_half_of_isZeroEqSolutionOn {c : ℝ} {J : Set ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsZeroEqSolutionOn c J u) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt
      (fun τ ↦ (1 / 2 : ℝ) * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u τ)‖ ^ 2)
      (c * ∫ x in (0 : ℝ)..1,
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u t)) x ^ 3)
      J t := by
  rcases (isZeroEqSolutionOn_iff c J u).mp hu with ⟨_, ut, _, hut_deriv, hpde⟩
  let v := fun τ ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u τ)
  let vt := PeriodicSobolev.toLower (by omega : 1 ≤ 2) (ut t)
  have hv_deriv : HasDerivWithinAt v vt J t := by
    rw [show v = fun τ ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 2)
        (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u τ)) from funext fun τ ↦
      (PeriodicSobolev.toLower_toLower (by omega : 1 ≤ 2) (by omega : 2 ≤ 3) (u τ)).symm]
    exact (PeriodicSobolev.toLower (by omega : 1 ≤ 2)).hasFDerivAt.comp_hasDerivWithinAt t
      (hut_deriv t ht)
  have hnorm := (hv_deriv.norm_sq.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hinner : ⟪v t, vt⟫_ℝ = c * ∫ x in (0 : ℝ)..1,
      PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u t)) x ^ 3 := by
    let g := PeriodicSobolev.helmholtzL 0 (ut t)
    have hvt_eq : vt = PeriodicSobolev.toLower (by omega : 1 ≤ 2)
        (PeriodicSobolev.helmholtzInvL 0 g) := by
      dsimp only [vt, g]; rw [PeriodicSobolev.helmholtzInvL_helmholtzL]
    rw [hvt_eq, PeriodicSobolev.inner_helmholtzInvL_one_eq_toL2,
      ← PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1) (v t), PeriodicSobolev.toLower_toLower]
    exact inner_u_g_eq c (u t) g (eq_sub_of_add_eq (hpde t ht))
  rwa [hinner] at hnorm

/-- Integrated `(4.0.2)` (`template.tex:413`): time derivative of
$\frac{1}{2}\|u_x(t)\|_{H^1(\mathbb{S})}^2$ along any strong solution of `(2.2.1)`. -/
theorem hasDerivWithinAt_ux_h1_sq_of_isZeroEqSolutionOn {c : ℝ} {J : Set ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsZeroEqSolutionOn c J u) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt
      (fun τ ↦ (1 / 2 : ℝ) *
        ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u τ))‖ ^ 2)
      ((-(c / 2) * ∫ x in (0 : ℝ)..1,
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u t)) x ^ 3) +
        (c / 2) * ∫ x in (0 : ℝ)..1,
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u t)) x *
            PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
              (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 (u t))) x ^ 2) J t := by
  rcases (isZeroEqSolutionOn_iff c J u).mp hu with ⟨_, ut, _, hut_deriv, hpde⟩
  let vx := fun τ ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u τ))
  let w := PeriodicSobolev.derivL 1 (ut t)
  have hvx_deriv : HasDerivWithinAt vx w J t := by
    rw [show vx = fun τ ↦ PeriodicSobolev.derivL 1
        (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u τ)) from funext fun τ ↦
      PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) (u τ)]
    exact (PeriodicSobolev.derivL 1).hasFDerivAt.comp_hasDerivWithinAt t (hut_deriv t ht)
  have hnorm := (hvx_deriv.norm_sq.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  let vxx := PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 (u t))
  let g := PeriodicSobolev.helmholtzL 0 (ut t)
  have hinner_g : ⟪vx t, w⟫_ℝ = -⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower
      (by omega : 0 ≤ 1) vxx), PeriodicSobolev.toL2 g⟫_ℝ := by
    have hd0 : PeriodicSobolev.derivL 0 (vx t) = PeriodicSobolev.toLower (by omega : 0 ≤ 1) vxx :=
      (PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1) (PeriodicSobolev.derivL 2 (u t))).symm
    have hw0 : PeriodicSobolev.toLower (by omega : 0 ≤ 1) w =
        PeriodicSobolev.derivL 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (ut t)) :=
      PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1) (ut t)
    have ht1 : ⟪PeriodicSobolev.toLower (by omega : 0 ≤ 1) (vx t),
        PeriodicSobolev.toLower (by omega : 0 ≤ 1) w⟫_ℝ =
        -⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) vxx),
          PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (ut t))⟫_ℝ := by
      have hid := PeriodicSobolev.inner_toL2_derivL_eq (vx t)
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (ut t))
      rw [hd0, PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1) vxx,
        PeriodicSobolev.toL2_toLower (by omega : 1 ≤ 2) (ut t)] at hid
      rw [inner_zero_order, hw0, PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1) (vx t),
        PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1) vxx,
        PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 2) (ut t)]; linarith [hid]
    have ht2 : ⟪PeriodicSobolev.derivL 0 (vx t), PeriodicSobolev.derivL 0 w⟫_ℝ =
        ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) vxx),
          PeriodicSobolev.toL2 (PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (ut t)))⟫_ℝ :=
      by rw [inner_zero_order, hd0]
    rw [PeriodicSobolev.inner_succ 0 (vx t) w, ht1, ht2,
      show g = PeriodicSobolev.toLower (by omega : 0 ≤ 2) (ut t) -
          PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (ut t)) from
        PeriodicSobolev.helmholtzL_eq_sub_derivL_comp 0 (ut t), map_sub, inner_sub_right]; ring
  have hres := inner_uxx_g_eq c (u t) g (eq_sub_of_add_eq (hpde t ht))
  rw [sqIntegrand_def] at hres; rwa [hinner_g, hres] at hnorm

end Energy401And402

/-! ### 3. Friedrichs Mollification of $\|u\|_{H^3}^2$ and Identities `(4.0.3)`–`(4.0.4)` -/

section MollifiedH3

private lemma intervalIntegral_mul_sq_le {u v : ℝ → ℝ}
    (hu : IntervalIntegrable (fun z ↦ u z ^ 2) volume 0 1)
    (hv : IntervalIntegrable (fun z ↦ v z ^ 2) volume 0 1)
    (huv : IntervalIntegrable (fun z ↦ u z * v z) volume 0 1) :
    (∫ z in (0 : ℝ)..1, u z * v z) ^ 2 ≤
      (∫ z in (0 : ℝ)..1, u z ^ 2) * ∫ z in (0 : ℝ)..1, v z ^ 2 := by
  let U2 := ∫ z in (0 : ℝ)..1, u z ^ 2
  let V2 := ∫ z in (0 : ℝ)..1, v z ^ 2
  let UV := ∫ z in (0 : ℝ)..1, u z * v z
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * U2 - 2 * t * UV + V2 := by
    have hi := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
      (f := fun z ↦ (t * u z - v z) ^ 2) fun _ _ ↦ sq_nonneg _
    rw [show (fun z ↦ (t * u z - v z) ^ 2) = fun z ↦ t ^ 2 * u z ^ 2 - 2 * t * (u z * v z) +
        v z ^ 2 from funext fun _ ↦ by ring,
      intervalIntegral.integral_add ((hu.const_mul _).sub (huv.const_mul _)) hv,
      intervalIntegral.integral_sub (hu.const_mul _) (huv.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
    exact hi
  have hU2_nn : 0 ≤ U2 :=
    intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hU2_nn with h0 | hpos
  · have hUV : UV = 0 := by_contra fun hne ↦ by
      have hbad := hquad ((V2 + 1) / (2 * UV))
      have hmul : 2 * ((V2 + 1) / (2 * UV)) * UV = V2 + 1 := by field_simp [hne]
      nlinarith [h0]
    change UV ^ 2 ≤ U2 * V2; rw [hUV, ← h0]; simp
  · have hbad := hquad (UV / U2)
    rw [show (UV / U2) ^ 2 * U2 - 2 * (UV / U2) * UV + V2 = V2 - UV ^ 2 / U2 by
      field_simp [hpos.ne']; ring] at hbad
    change UV ^ 2 ≤ U2 * V2
    nlinarith [mul_le_mul_of_nonneg_left hbad hpos.le,
      (by field_simp [hpos.ne'] : U2 * (V2 - UV ^ 2 / U2) = U2 * V2 - UV ^ 2)]

private lemma tendsto_of_sq_le {l : Filter ℝ} {g h : ℝ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hg : Tendsto g l (𝓝 0)) (hle : ∀ x, h x ^ 2 ≤ C * g x) : Tendsto h l (𝓝 0) := by
  have hrt : Tendsto (fun x ↦ Real.sqrt (h x ^ 2)) l (𝓝 (Real.sqrt 0)) :=
    (squeeze_zero (fun _ ↦ sq_nonneg _) hle (by simpa only [mul_zero] using hg.const_mul C)).sqrt
  simp_rw [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hrt
  exact (tendsto_zero_iff_abs_tendsto_zero h).mpr hrt

private def liftMap : ℝ → UnitAddTorus (Fin 1) := fun x _ ↦ (x : UnitAddCircle)

private lemma measurePreserving_liftMap (t : ℝ) :
    MeasurePreserving liftMap (volume.restrict (Ioc t (t + 1)))
      (volume : Measure (UnitAddTorus (Fin 1))) :=
  (volume_preserving_funUnique (Fin 1) UnitAddCircle).symm.comp
    (UnitAddCircle.measurePreserving_mk t)

private lemma liftMap_ae_eq_of_ae {f g : UnitAddTorus (Fin 1) → ℝ} (h : f =ᵐ[volume] g) :
    (fun x : ℝ ↦ f (liftMap x)) =ᵐ[volume] (fun x : ℝ ↦ g (liftMap x)) := by
  rw [Filter.EventuallyEq, ae_iff]
  have hS : {x : ℝ | ¬ f (liftMap x) = g (liftMap x)} =
      ⋃ n : ℤ, ({x : ℝ | ¬ f (liftMap x) = g (liftMap x)} ∩ Ioc (n : ℝ) ((n : ℝ) + 1)) := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun hx ↦ ⟨Int.ceil x - 1, hx, by have := Int.ceil_lt_add_one x; push_cast; linarith,
      by have := Int.le_ceil x; push_cast; linarith⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hS]; refine measure_iUnion_null fun n ↦ ?_
  simpa [Measure.restrict_apply'] using
    ae_iff.mp ((measurePreserving_liftMap (n : ℝ)).quasiMeasurePreserving.ae_eq_comp h)

private lemma intervalIntegrable_periodicLift_sq (w : Lp ℝ 2 (periodicBoxMeasure 1 1))
    (a b : ℝ) : IntervalIntegrable (fun x ↦ periodicLift w x ^ 2) volume a b := by
  let w₀ := periodicL2ToVolCLE 1 one_pos w
  have hmp := measurePreserving_liftMap 0; rw [zero_add] at hmp
  have h01 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (hmp.integrable_comp_of_integrable (by
      simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp w₀).integrable_sq))
  have hae : (fun x ↦ w₀ (liftMap x) ^ 2) =ᵐ[volume] fun x ↦ periodicLift w x ^ 2 := by
    filter_upwards [liftMap_ae_eq_of_ae (coeFn_periodicL2ToVolCLE one_pos w)] with x hx
    rw [periodicLift_apply]; exact congrArg (· ^ 2) hx
  have hper : Function.Periodic (fun x ↦ periodicLift w x ^ 2) 1 := fun x ↦ by
    dsimp only; rw [periodic_periodicLift w x]
  exact hper.intervalIntegrable₀ one_ne_zero (h01.congr_ae (ae_restrict_of_ae hae)) a b

private lemma locallyIntegrable_periodicLift_sq (w : Lp ℝ 2 (periodicBoxMeasure 1 1)) :
    LocallyIntegrable (fun x ↦ periodicLift w x ^ 2) volume := fun x ↦
  ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : x - 1 ≤ x + 1)).1
      (intervalIntegrable_periodicLift_sq w (x - 1) (x + 1))).mono_set Ioo_subset_Ioc_self⟩

private def negMulFn (c : ℝ) (w : PeriodicSobolev 1 1 3) (x : ℝ) : ℝ :=
  -(c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) w x)

private lemma contDiff_negMulFn (c : ℝ) (w : PeriodicSobolev 1 1 3) :
    ContDiff ℝ 1 (negMulFn c w) :=
  (contDiff_const.mul ((PeriodicSobolev.contDiff_evalLift _ w).of_le (by norm_num))).neg

private lemma periodic_negMulFn (c : ℝ) (w : PeriodicSobolev 1 1 3) :
    Function.Periodic (negMulFn c w) 1 := fun x ↦ by
  dsimp only [negMulFn]; rw [PeriodicSobolev.periodic_evalLift _ w x]

private lemma deriv_negMulFn (c : ℝ) (w : PeriodicSobolev 1 1 3) (x : ℝ) :
    deriv (negMulFn c w) x =
      -(c * PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) x) :=
  ((PeriodicSobolev.hasDerivAt_evalLift (by omega : 1 ≤ 2) w x).const_mul c).neg.deriv

private def mulNegLift (c : ℝ) (w : PeriodicSobolev 1 1 3) : PeriodicSobolev 1 1 0 :=
  zeroOrderMulCont (negMulFn c w) (contDiff_negMulFn c w).continuous (periodic_negMulFn c w)
    (PeriodicSobolev.derivL 0 (momentum w))

private lemma periodicLift_mulNegLift_ae (c : ℝ) (w : PeriodicSobolev 1 1 3) :
    periodicLift (mulNegLift c w).val =ᵐ[volume] fun y ↦
      negMulFn c w y * periodicLift (PeriodicSobolev.derivL 0 (momentum w)).val y := by
  filter_upwards [liftMap_ae_eq_of_ae (zeroOrderMulCont_ae_eq (negMulFn c w)
    (contDiff_negMulFn c w).continuous (periodic_negMulFn c w)
    (PeriodicSobolev.derivL 0 (momentum w)))] with y hy
  dsimp only [mulNegLift]
  rw [show liftMap y = fun _ : Fin 1 ↦ (y : UnitAddCircle) from rfl] at hy
  rw [periodicLift_apply, periodicLift_apply, hy,
    Fourier.unitCircleLift_coe (periodic_negMulFn c w)]

private lemma disp_sub_conv_eq_mulNegLift (c : ℝ) (w : PeriodicSobolev 1 1 3) :
    dispTerm c 1 w - c • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 w) =
      mulNegLift c w := by
  have hmt := momentum_terms_eq 0 c le_rfl w
  simp only [zero_add, zero_smul, add_zero, sub_zero] at hmt
  let a₀ : ℝ → ℝ := fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) w x
  have ha₀_c : Continuous a₀ := continuous_const.mul (PeriodicSobolev.continuous_evalLift _ _)
  have ha₀_p : Function.Periodic a₀ 1 := fun x ↦ by
    dsimp only [a₀]; rw [PeriodicSobolev.periodic_evalLift _ w x]
  have hg₀ : zeroOrderMulCont a₀ ha₀_c ha₀_p (PeriodicSobolev.derivL 0 (momentum w)) =
      c • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 w) - dispTerm c 1 w :=
    (zeroOrderMulCont_congr ha₀_c ha₀_p _ _
      (fun x ↦ by dsimp only [a₀]; rw [pow_one]) _).trans hmt
  have hneg : (-1 : ℝ) •
      zeroOrderMulCont a₀ ha₀_c ha₀_p (PeriodicSobolev.derivL 0 (momentum w)) =
      mulNegLift c w :=
    (zeroOrderMulCont_const_mul (-1) a₀ ha₀_c ha₀_p _).trans
      (zeroOrderMulCont_congr _ _ (contDiff_negMulFn c w).continuous (periodic_negMulFn c w)
        (fun x ↦ by dsimp only [a₀, negMulFn]; ring) _)
  rw [← hneg, hg₀, neg_one_smul]; abel

private lemma zeroEq_mollify_termB_eq (c : ℝ) (w : PeriodicSobolev 1 1 3) {ε : ℝ} (hε : 0 < ε) :
    let a := negMulFn c w;
    let da := fun x ↦ -(c * PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
      (PeriodicSobolev.derivL 2 w) x);
    let f := periodicLift (PeriodicSobolev.derivL 0 (momentum w)).val;
    let f_ε := realPeriodicMollify ε f;
    let rem_ε := fun x ↦ realPeriodicMollifyDeriv ε (fun y ↦ a y * f y) x -
      a x * realPeriodicMollifyDeriv ε f x - da x * f_ε x;
    ⟪PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 1 1 (momentum w)),
        PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 0 1 (mulNegLift c w))⟫_ℝ =
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, da x * f_ε x ^ 2) +
        ∫ x in (0 : ℝ)..1, f_ε x * rem_ε x := by
  intro a da f f_ε rem_ε
  let mx := PeriodicSobolev.derivL 0 (momentum w)
  have hda_c : Continuous da :=
    (continuous_const.mul (PeriodicSobolev.continuous_evalLift _ _)).neg
  let N_ε := PeriodicSobolev.mollifyL ε 0 2 mx
  let G_ε := PeriodicSobolev.mollifyL ε 0 2 (mulNegLift c w)
  have hN : PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 1 1 (momentum w)) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 2) N_ε := by
    dsimp only [N_ε, mx]
    rw [PeriodicSobolev.derivL_mollifyL ε 0 0 (momentum w), PeriodicSobolev.toLower_mollifyL]
  have hG : PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 0 1 (mulNegLift c w)) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 1) (PeriodicSobolev.derivL 1 G_ε) := by
    dsimp only [G_ε]; rw [← PeriodicSobolev.toLower_mollifyL ε 0 (by omega : 1 ≤ 2),
      ← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1)]
  have hinner_int :
      ⟪PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 1 1 (momentum w)),
          PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 0 1 (mulNegLift c w))⟫_ℝ =
        ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 2) N_ε x *
          deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) G_ε) x := by
    rw [inner_zero_order, hN, hG, PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 2) N_ε,
      PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1) (PeriodicSobolev.derivL 1 G_ε),
      PeriodicSobolev.inner_toL2_eq_integral_evalLift (by omega : 1 ≤ 2) (by omega : 1 ≤ 1)]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [PeriodicSobolev.deriv_evalLift (by omega : 1 ≤ 1) G_ε x]
  have hN_eval (x : ℝ) : PeriodicSobolev.evalLift (by omega : 1 ≤ 2) N_ε x = f_ε x := by
    dsimp only [N_ε, f_ε, f]; rw [PeriodicSobolev.evalLift_apply]
    exact PeriodicSobolev.realSobolevRep_toRealFracSobolev_mollifyL hε 0 (by omega : 1 ≤ 2) mx x
  have hG_eval : PeriodicSobolev.evalLift (by omega : 1 ≤ 2) G_ε =
      realPeriodicMollify ε (periodicLift (mulNegLift c w).val) := funext fun x ↦ by
    dsimp only [G_ε]; rw [PeriodicSobolev.evalLift_apply]
    exact PeriodicSobolev.realSobolevRep_toRealFracSobolev_mollifyL hε 0 (by omega : 1 ≤ 2) _ x
  have hg_ae := periodicLift_mulNegLift_ae c w
  have hdG_eval (x : ℝ) : deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) G_ε) x =
      realPeriodicMollifyDeriv ε (fun y ↦ a y * f y) x := by
    rw [hG_eval, deriv_realPeriodicMollify ε (locallyIntegrable_periodicLift _) x,
      realPeriodicMollifyDeriv_congr_ae ε hg_ae x]
  have hf_loc := locallyIntegrable_periodicLift mx.val
  have hf_ε_cd : ContDiff ℝ 1 f_ε :=
    (contDiff_realPeriodicMollify ε hf_loc).of_le (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hdf_ε := deriv_realPeriodicMollify ε hf_loc
  have hc1 : IntervalIntegrable
      (fun x ↦ f_ε x * (a x * realPeriodicMollifyDeriv ε f x)) volume 0 1 :=
    (hf_ε_cd.continuous.mul ((contDiff_negMulFn c w).continuous.mul
      (continuous_realPeriodicMollifyDeriv ε hf_loc))).intervalIntegrable 0 1
  have hc2 : IntervalIntegrable (fun x ↦ da x * f_ε x ^ 2) volume 0 1 :=
    (hda_c.mul (hf_ε_cd.continuous.pow 2)).intervalIntegrable 0 1
  have hibp : ∫ x in (0 : ℝ)..1, f_ε x * (a x * realPeriodicMollifyDeriv ε f x) =
      -(1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, da x * f_ε x ^ 2 := by
    have h1 := periodic_integral_mul_deriv_eq_neg
      ((periodic_negMulFn c w).mul (periodic_realPeriodicMollify ε (periodic_periodicLift _)))
      (periodic_realPeriodicMollify ε (periodic_periodicLift _))
      ((contDiff_negMulFn c w).mul hf_ε_cd) hf_ε_cd
    have hder (x : ℝ) : deriv (a * f_ε) x = da x * f_ε x + a x * deriv f_ε x :=
      ((((contDiff_negMulFn c w).differentiable one_ne_zero x).hasDerivAt.mul
        (hf_ε_cd.differentiable one_ne_zero x).hasDerivAt).congr_deriv
        (by rw [deriv_negMulFn])).deriv
    have hL : ∫ x in (0 : ℝ)..1, (a * f_ε) x * deriv f_ε x =
        ∫ x in (0 : ℝ)..1, f_ε x * (a x * realPeriodicMollifyDeriv ε f x) :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp only [Pi.mul_apply]; rw [hdf_ε x]; ring
    have hR : ∫ x in (0 : ℝ)..1, deriv (a * f_ε) x * f_ε x =
        (∫ x in (0 : ℝ)..1, da x * f_ε x ^ 2) +
          ∫ x in (0 : ℝ)..1, f_ε x * (a x * realPeriodicMollifyDeriv ε f x) := by
      rw [← intervalIntegral.integral_add hc2 hc1]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [hder x, hdf_ε x]; ring
    rw [hL, hR] at h1; linarith
  have haf := (locallyIntegrable_periodicLift (mulNegLift c w).val).congr hg_ae
  have hc3 : IntervalIntegrable (fun x ↦ f_ε x * rem_ε x) volume 0 1 :=
    (hf_ε_cd.continuous.mul (((continuous_realPeriodicMollifyDeriv ε haf).sub
      ((contDiff_negMulFn c w).continuous.mul (continuous_realPeriodicMollifyDeriv ε hf_loc))).sub
      (hda_c.mul hf_ε_cd.continuous))).intervalIntegrable 0 1
  have hsplit_int : ∫ x in (0 : ℝ)..1, f_ε x * realPeriodicMollifyDeriv ε (fun y ↦ a y * f y) x =
      ((∫ x in (0 : ℝ)..1, f_ε x * (a x * realPeriodicMollifyDeriv ε f x)) +
        ∫ x in (0 : ℝ)..1, da x * f_ε x ^ 2) + ∫ x in (0 : ℝ)..1, f_ε x * rem_ε x := by
    rw [← intervalIntegral.integral_add hc1 hc2,
      ← intervalIntegral.integral_add (hc1.add hc2) hc3]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [rem_ε]; ring
  rw [hinner_int]; simp_rw [hN_eval, hdG_eval]; rw [hsplit_int, hibp]; ring

private lemma zeroEq_mollify_termB_bound (c : ℝ) (w : PeriodicSobolev 1 1 3)
    {Mu L C_comm ε : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (hw : ‖w‖ ≤ Mu)
    (hda_bd : ∀ y : ℝ,
      |-(c * PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) y)| ≤ L)
    (hComm : ∀ {a f : ℝ → ℝ} {L₀ : ℝ}, ContDiff ℝ 1 a → 0 ≤ L₀ → (∀ y, |deriv a y| ≤ L₀) →
      Function.Periodic f 1 → LocallyIntegrable f volume →
      LocallyIntegrable (fun x ↦ f x ^ 2) volume → ∀ ε₀ : ℝ,
      ∫ x in (0 : ℝ)..1, (realPeriodicMollifyDeriv ε₀ (fun y ↦ a y * f y) x -
        a x * realPeriodicMollifyDeriv ε₀ f x) ^ 2 ≤
          (C_comm * L₀) ^ 2 * ∫ x in (0 : ℝ)..1, f x ^ 2) :
    |⟪PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 1 1 (momentum w)),
        PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 0 1 (mulNegLift c w))⟫_ℝ| ≤
      (1 / 2 : ℝ) * L * Mu ^ 2 + ((1 / 2 + L) + (1 / 2 : ℝ) * (C_comm * L) ^ 2) * Mu ^ 2 := by
  let mx := PeriodicSobolev.derivL 0 (momentum w); let a := negMulFn c w
  let da := fun x ↦ -(c * PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
    (PeriodicSobolev.derivL 2 w) x)
  let f := periodicLift mx.val; let f_ε := realPeriodicMollify ε f
  let comm_ε := fun x ↦
    realPeriodicMollifyDeriv ε (fun y ↦ a y * f y) x - a x * realPeriodicMollifyDeriv ε f x
  let rem_ε := fun x ↦ comm_ε x - da x * f_ε x
  have hmx_le : ‖mx‖ ≤ Mu := (PeriodicSobolev.norm_derivL_le 0 (momentum w)).trans
    ((by rw [momentum_def]; exact PeriodicSobolev.norm_helmholtzL 1 w : ‖momentum w‖ = ‖w‖) ▸ hw)
  have hf2_le : ∫ x in (0 : ℝ)..1, f x ^ 2 ≤ Mu ^ 2 := by
    dsimp only [f]; rw [intervalIntegral_sq_periodicLift]
    exact pow_le_pow_left₀ (norm_nonneg _) ((PeriodicSobolev.norm_val_le mx).trans hmx_le) 2
  have hf_loc := locallyIntegrable_periodicLift mx.val
  have hf2_loc := locallyIntegrable_periodicLift_sq mx.val
  have hf_ε_sq : ∫ x in (0 : ℝ)..1, f_ε x ^ 2 ≤ Mu ^ 2 :=
    (intervalIntegral_sq_realPeriodicMollify_le (periodic_periodicLift mx.val)
      hf_loc hf2_loc ε).trans hf2_le
  have hda_c : Continuous da :=
    (continuous_const.mul (PeriodicSobolev.continuous_evalLift _ _)).neg
  have hf_ε_c : Continuous f_ε := (contDiff_realPeriodicMollify ε hf_loc).continuous
  have hf_ε2_c : Continuous fun x ↦ f_ε x ^ 2 := hf_ε_c.pow 2
  have hpart1 : |(1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, da x * f_ε x ^ 2| ≤
      (1 / 2 : ℝ) * L * Mu ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hm1 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hda_c.mul hf_ε2_c).abs.intervalIntegrable 0 1)
      ((hf_ε2_c.const_mul L).intervalIntegrable 0 1) fun x _ ↦ by
        dsimp only [Pi.mul_apply]; rw [abs_mul, abs_of_nonneg (sq_nonneg (f_ε x))]
        exact mul_le_mul_of_nonneg_right (hda_bd x) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hm1
    exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      (hm1.trans (mul_le_mul_of_nonneg_left hf_ε_sq hL))
  have hcomm_c : Continuous comm_ε := (continuous_realPeriodicMollifyDeriv ε
    ((locallyIntegrable_periodicLift (mulNegLift c w).val).congr
      (periodicLift_mulNegLift_ae c w))).sub
    ((contDiff_negMulFn c w).continuous.mul (continuous_realPeriodicMollifyDeriv ε hf_loc))
  have hcomm2_c : Continuous fun x ↦ comm_ε x ^ 2 := hcomm_c.pow 2
  have hcomm_sq : ∫ x in (0 : ℝ)..1, comm_ε x ^ 2 ≤ (C_comm * L) ^ 2 * Mu ^ 2 :=
    (hComm (contDiff_negMulFn c w) hL (fun y ↦ by rw [deriv_negMulFn]; exact hda_bd y)
      (periodic_periodicLift mx.val) hf_loc hf2_loc ε).trans
      (mul_le_mul_of_nonneg_left hf2_le (sq_nonneg _))
  have hpart2 : |∫ x in (0 : ℝ)..1, f_ε x * rem_ε x| ≤
      ((1 / 2 + L) + (1 / 2 : ℝ) * (C_comm * L) ^ 2) * Mu ^ 2 := by
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
        |f_ε x * rem_ε x| ≤ (1 / 2 + L) * f_ε x ^ 2 + (1 / 2 : ℝ) * comm_ε x ^ 2 := fun x _ ↦ by
      have h1 : |f_ε x * comm_ε x| ≤ (1 / 2 : ℝ) * (f_ε x ^ 2 + comm_ε x ^ 2) := by
        rw [abs_mul, ← sq_abs (f_ε x), ← sq_abs (comm_ε x)]
        nlinarith [sq_nonneg (|f_ε x| - |comm_ε x|)]
      have h2 : |da x| * f_ε x ^ 2 ≤ L * f_ε x ^ 2 :=
        mul_le_mul_of_nonneg_right (hda_bd x) (sq_nonneg _)
      calc |f_ε x * rem_ε x|
          = |f_ε x * comm_ε x - da x * f_ε x ^ 2| := by dsimp only [rem_ε]; congr 1; ring
        _ ≤ |f_ε x * comm_ε x| + |da x| * f_ε x ^ 2 :=
            (abs_sub _ _).trans_eq (by rw [abs_mul (da x), abs_of_nonneg (sq_nonneg (f_ε x))])
        _ ≤ (1 / 2 + L) * f_ε x ^ 2 + (1 / 2 : ℝ) * comm_ε x ^ 2 := by linarith
    have hm2 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hf_ε_c.mul (hcomm_c.sub (hda_c.mul hf_ε_c))).abs.intervalIntegrable 0 1)
      (((hf_ε2_c.const_mul (1 / 2 + L)).add
        (hcomm2_c.const_mul (1 / 2 : ℝ))).intervalIntegrable 0 1) hpt
    dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at hm2
    rw [intervalIntegral.integral_add ((hf_ε2_c.const_mul _).intervalIntegrable 0 1)
      ((hcomm2_c.const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm2
    exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      (hm2.trans ((add_le_add (mul_le_mul_of_nonneg_left hf_ε_sq (by positivity))
        (mul_le_mul_of_nonneg_left hcomm_sq (by positivity))).trans_eq (by ring)))
  rw [zeroEq_mollify_termB_eq c w hε]; exact (abs_add_le _ _).trans (add_le_add hpart1 hpart2)

private lemma zeroEq_mollify_termB_tendsto (c : ℝ) (w : PeriodicSobolev 1 1 3) :
    Tendsto (fun ε ↦ ⟪PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 1 1 (momentum w)),
        PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 0 1 (mulNegLift c w))⟫_ℝ)
      (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1,
        -(c * PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) x) *
          periodicLift (PeriodicSobolev.derivL 0 (momentum w)).val x ^ 2)) := by
  let mx := PeriodicSobolev.derivL 0 (momentum w); let a := negMulFn c w
  let da := fun x ↦ -(c * PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
    (PeriodicSobolev.derivL 2 w) x)
  let f := periodicLift mx.val
  have hda_c : Continuous da :=
    (continuous_const.mul (PeriodicSobolev.continuous_evalLift _ _)).neg
  have hf_loc := locallyIntegrable_periodicLift mx.val
  have hf2_loc := locallyIntegrable_periodicLift_sq mx.val
  have hf_int_eq : ∫ x in (0 : ℝ)..1, f x ^ 2 = ‖mx.val‖ ^ 2 := intervalIntegral_sq_periodicLift _
  obtain ⟨L_da, _, hL_da⟩ : ∃ L₀ > 0, ∀ x : ℝ, |da x| ≤ L₀ := by
    obtain ⟨C₂, _, hC₂⟩ := PeriodicSobolev.exists_norm_evalLift_le (by omega : 1 ≤ 2)
    refine ⟨|c| * (C₂ * ‖PeriodicSobolev.derivL 2 w‖) + 1, by positivity, fun x ↦ ?_⟩
    dsimp only [da]; rw [abs_neg, abs_mul]
    linarith [mul_le_mul_of_nonneg_left (hC₂ (PeriodicSobolev.derivL 2 w) x) (abs_nonneg c)]
  have hrem_lim : Tendsto (fun ε ↦ ∫ x in (0 : ℝ)..1, realPeriodicMollify ε f x *
      (realPeriodicMollifyDeriv ε (fun y ↦ a y * f y) x - a x * realPeriodicMollifyDeriv ε f x -
        da x * realPeriodicMollify ε f x)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_sq_le (sq_nonneg ‖mx.val‖) (by
      simpa only [funext (deriv_negMulFn c w)] using
        tendsto_realPeriodicMollifyDeriv_mul_periodicLift_L2 (contDiff_negMulFn c w)
          (periodic_negMulFn c w) mx.val) fun ε ↦ ?_
    have haf := (locallyIntegrable_periodicLift (mulNegLift c w).val).congr
      (periodicLift_mulNegLift_ae c w)
    have hf_ε_c := (contDiff_realPeriodicMollify ε hf_loc).continuous
    have hr_ε_c := ((continuous_realPeriodicMollifyDeriv ε haf).sub
      ((contDiff_negMulFn c w).continuous.mul (continuous_realPeriodicMollifyDeriv ε hf_loc))).sub
      (hda_c.mul hf_ε_c)
    exact (intervalIntegral_mul_sq_le ((hf_ε_c.pow 2).intervalIntegrable 0 1)
      ((hr_ε_c.pow 2).intervalIntegrable 0 1) ((hf_ε_c.mul hr_ε_c).intervalIntegrable 0 1)).trans
      (mul_le_mul_of_nonneg_right ((intervalIntegral_sq_realPeriodicMollify_le
        (periodic_periodicLift mx.val) hf_loc hf2_loc ε).trans_eq hf_int_eq)
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _))
  have hda_f_lim : Tendsto (fun ε ↦ ∫ x in (0 : ℝ)..1, da x * realPeriodicMollify ε f x ^ 2)
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..1, da x * f x ^ 2)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine tendsto_of_sq_le (by positivity : 0 ≤ 4 * L_da ^ 2 * ‖mx.val‖ ^ 2)
      (tendsto_realPeriodicMollify_periodicLift_L2 mx.val) fun ε ↦ ?_
    let f_ε := realPeriodicMollify ε f
    have hf_ε_c : Continuous f_ε := (contDiff_realPeriodicMollify ε hf_loc).continuous
    have hf_ε2 : IntervalIntegrable (fun x ↦ f_ε x ^ 2) volume 0 1 :=
      (hf_ε_c.pow 2).intervalIntegrable 0 1
    have hi_f2 := intervalIntegrable_periodicLift_sq mx.val 0 1
    have hi_d1 := hf_ε2.continuousOn_mul hda_c.continuousOn
    have hi_d2 := hi_f2.continuousOn_mul hda_c.continuousOn
    have hi_ff :=
      (intervalIntegrable_periodicLift mx.val 0 1).continuousOn_mul hf_ε_c.continuousOn
    have hi_u2 : IntervalIntegrable (fun x ↦ (f_ε x - f x) ^ 2) volume 0 1 :=
      ((hf_ε2.sub (hi_ff.const_mul 2)).add hi_f2).congr_ae
        (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    have hi_v2 : IntervalIntegrable (fun x ↦ (da x * (f_ε x + f x)) ^ 2) volume 0 1 :=
      (((hf_ε2.add (hi_ff.const_mul 2)).add hi_f2).continuousOn_mul
        (hda_c.pow 2).continuousOn).congr_ae
        (Eventually.of_forall fun _ ↦ by dsimp only; simp only [Pi.pow_apply]; ring)
    have hcs := intervalIntegral_mul_sq_le hi_u2 hi_v2 ((hi_d1.sub hi_d2).congr_ae
      (Eventually.of_forall fun _ ↦ by dsimp only; ring))
    have hv_bd : ∫ x in (0 : ℝ)..1, (da x * (f_ε x + f x)) ^ 2 ≤ 4 * L_da ^ 2 * ‖mx.val‖ ^ 2 := by
      have h1 := (intervalIntegral_sq_realPeriodicMollify_le (periodic_periodicLift mx.val) hf_loc
        hf2_loc ε).trans_eq hf_int_eq
      have hm := intervalIntegral.integral_mono_on zero_le_one hi_v2
        (((hf_ε2.const_mul 2).add (hi_f2.const_mul 2)).const_mul (L_da ^ 2)) fun x _ ↦ by
          have hda2 : da x ^ 2 ≤ L_da ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (da x)) (hL_da x) 2
          rw [mul_pow]
          exact mul_le_mul hda2 (by nlinarith [sq_nonneg (f_ε x - f x)]) (sq_nonneg _) (sq_nonneg _)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hf_ε2.const_mul 2)
        (hi_f2.const_mul 2), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hm
      nlinarith [sq_nonneg L_da, h1, hf_int_eq]
    rw [show (∫ x in (0 : ℝ)..1, da x * f_ε x ^ 2) - ∫ x in (0 : ℝ)..1, da x * f x ^ 2 =
        ∫ x in (0 : ℝ)..1, (f_ε x - f x) * (da x * (f_ε x + f x)) by
      rw [← intervalIntegral.integral_sub hi_d1 hi_d2]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring]
    exact (hcs.trans (mul_le_mul_of_nonneg_left hv_bd (intervalIntegral.integral_nonneg
      (μ := volume) zero_le_one fun _ _ ↦ sq_nonneg _))).trans_eq (mul_comm _ _)
  refine Tendsto.congr'
    (eventually_mem_nhdsWithin.mono fun ε hε ↦ (zeroEq_mollify_termB_eq c w hε).symm) ?_
  simpa only [add_zero] using (hda_f_lim.const_mul (1 / 2 : ℝ)).add hrem_lim

private lemma zeroEq_termB_limit_eq (c : ℝ) (w : PeriodicSobolev 1 1 3) :
    (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1,
        -(c * PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) x) *
          periodicLift (PeriodicSobolev.derivL 0 (momentum w)).val x ^ 2 =
      -(c / 2) * (∫ x in (0 : ℝ)..1,
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) x ^ 3) -
        2 * c * sqIntegrand w - (c / 2) * topInner w := by
  let vx := PeriodicSobolev.derivL 2 w
  let vxxx := PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 vx)
  let mx := PeriodicSobolev.derivL 0 (momentum w)
  let vx₁ := PeriodicSobolev.toLower (by omega : 1 ≤ 2) vx
  let A := PeriodicSobolev.toLower (by omega : 0 ≤ 1) vx₁
  let Z := zeroOrderMulCont (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) vx)
    (PeriodicSobolev.continuous_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _)
  have hmx_eq : mx = A - vxxx := by
    dsimp only [mx, A, vx₁, vxxx, vx]
    rw [momentum_def, PeriodicSobolev.helmholtzL_eq_sub_derivL_comp 1 w, map_sub,
      ← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 2) w,
      PeriodicSobolev.toLower_toLower (by omega : 0 ≤ 1) (by omega : 1 ≤ 2)]
  have hda_c : Continuous (fun x ↦ -(c * PeriodicSobolev.evalLift (by omega : 1 ≤ 2) vx x)) :=
    (continuous_const.mul (PeriodicSobolev.continuous_evalLift _ _)).neg
  have hda_p : Function.Periodic
      (fun x ↦ -(c * PeriodicSobolev.evalLift (by omega : 1 ≤ 2) vx x)) 1 :=
    fun x ↦ by dsimp only; rw [PeriodicSobolev.periodic_evalLift _ vx x]
  have hint_id : ∫ x in (0 : ℝ)..1, -(c * PeriodicSobolev.evalLift (by omega : 1 ≤ 2) vx x) *
      periodicLift mx.val x ^ 2 =
      -c * ⟪PeriodicSobolev.toL2 mx, PeriodicSobolev.toL2 (Z mx)⟫_ℝ := by
    have hinner_lift : ⟪PeriodicSobolev.toL2 mx, PeriodicSobolev.toL2
        (zeroOrderMulCont (fun x ↦ -(c * PeriodicSobolev.evalLift (by omega : 1 ≤ 2) vx x))
          hda_c hda_p mx)⟫_ℝ =
        ∫ x in (0 : ℝ)..1, -(c * PeriodicSobolev.evalLift (by omega : 1 ≤ 2) vx x) *
          periodicLift mx.val x ^ 2 := by
      simp only [PeriodicSobolev.toL2_apply, L2.inner_def,
        integral_periodicBoxMeasure_real zero_le_one, one_pow, one_mul,
        RCLike.inner_apply, conj_trivial]
      have hae : (fun z : UnitAddTorus (Fin 1) ↦ (zeroOrderMulCont _ hda_c hda_p mx).val z *
          mx.val z) =ᵐ[volume] fun z ↦ Fourier.unitCircleLift hda_p z * mx.val z ^ 2 := by
        filter_upwards [zeroOrderMulCont_ae_eq _ hda_c hda_p mx] with z hz; rw [hz]; ring
      rw [integral_congr_ae hae, integral_unitAddTorus_finOne]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        rw [Fourier.unitCircleLift_coe, periodicLift_apply]
    have hmul_c : zeroOrderMulCont
        (fun x ↦ -(c * PeriodicSobolev.evalLift (by omega : 1 ≤ 2) vx x)) hda_c hda_p mx =
        (-c) • Z mx :=
      (zeroOrderMulCont_const_mul _ _ _ _ _).symm ▸
        zeroOrderMulCont_congr _ _ _ _ (fun x ↦ by ring) _
    rw [← hinner_lift, hmul_c, map_smul, inner_smul_right]
  have hsymm : ⟪PeriodicSobolev.toL2 vxxx, PeriodicSobolev.toL2 (Z A)⟫_ℝ =
      ⟪PeriodicSobolev.toL2 A, PeriodicSobolev.toL2 (Z vxxx)⟫_ℝ := by
    rw [← inner_toL2_zeroOrderMulCont_symm, real_inner_comm]
  have hZA : ⟪PeriodicSobolev.toL2 A, PeriodicSobolev.toL2 (Z A)⟫_ℝ =
      ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 2) vx x ^ 3 := by
    rw [real_inner_comm,
      inner_toL2_zeroOrderMulCont_evalLift (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) _ _ _ vx₁ vx₁]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [vx₁]; rw [PeriodicSobolev.evalLift_toLower]; ring
  have hZ_sub : Z (A - vxxx) = Z A - Z vxxx := zeroOrderMulCont_sub _ _ _ A vxxx
  rw [hint_id, hmx_eq, hZ_sub, map_sub, map_sub, inner_sub_left, inner_sub_right,
    inner_sub_right, hsymm, hZA, integral_ux_sq_uxxx_eq w, ← topInner_def w]; ring

private lemma norm_sq_h3_sub_eq_integral {c : ℝ} {J : Set ℝ} {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsZeroEqSolutionOn c J u) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J) :
    ‖u b‖ ^ 2 - ‖u a‖ ^ 2 =
      ∫ τ in a..b, (-3 * c * sqIntegrand (u τ) - c * topInner (u τ)) := by
  rw [isZeroEqSolutionOn_iff] at hu
  rcases hu with ⟨hu_cont, ut, hut_cont, hut_deriv, hpde⟩
  let m := fun τ ↦ momentum (u τ); let g := fun τ ↦ PeriodicSobolev.helmholtzL 0 (ut τ)
  let M := fun ε τ ↦ PeriodicSobolev.mollifyL ε 1 1 (m τ)
  let F := fun ε τ ↦ 2 * ⟪M ε τ, PeriodicSobolev.mollifyL ε 0 1 (g τ)⟫_ℝ
  have hm_eq : m = fun τ ↦ PeriodicSobolev.helmholtzL 1 (u τ) :=
    funext fun τ ↦ momentum_def (u τ)
  have hm_cont : ContinuousOn m (Icc a b) := by
    rw [hm_eq]
    exact (PeriodicSobolev.helmholtzL 1).continuous.comp_continuousOn (hu_cont.mono hsub)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (PeriodicSobolev.helmholtzL 0).continuous.comp_continuousOn (hut_cont.mono hsub)
  have hM_cont (ε : ℝ) : ContinuousOn (M ε) (Icc a b) :=
    (PeriodicSobolev.mollifyL ε 1 1).continuous.comp_continuousOn hm_cont
  have hF_cont (ε : ℝ) : ContinuousOn (F ε) (Icc a b) := continuousOn_const.mul
    ((hM_cont ε).inner ((PeriodicSobolev.mollifyL ε 0 1).continuous.comp_continuousOn hg_cont))
  have hM_deriv (ε τ : ℝ) (hτ : τ ∈ Icc a b) :
      HasDerivWithinAt (M ε) (PeriodicSobolev.mollifyL ε 0 1 (g τ)) (Icc a b) τ := by
    let L := (PeriodicSobolev.mollifyL ε 0 1).comp (PeriodicSobolev.helmholtzL 0)
    have hfac : M ε = fun s ↦ L (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u s)) := funext
      fun s ↦ by
        dsimp only [L, M, m]; rw [ContinuousLinearMap.comp_apply, momentum_def,
          ← PeriodicSobolev.mollifyL_toLower ε 1 (by omega : 0 ≤ 1), toLower_helmholtzL]
    rw [hfac]; exact L.hasFDerivAt.comp_hasDerivWithinAt τ ((hut_deriv τ (hsub hτ)).mono hsub)
  have hint_eq (ε : ℝ) : ∫ τ in a..b, F ε τ = ‖M ε b‖ ^ 2 - ‖M ε a‖ ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab ((hM_cont ε).norm.pow 2)
      (fun τ hτ ↦ ((hM_deriv ε τ (Ioo_subset_Icc_self hτ)).norm_sq).hasDerivAt
        (Icc_mem_nhds hτ.1 hτ.2)) ((hF_cont ε).intervalIntegrable_of_Icc (μ := volume) hab)
  have hm_norm (τ : ℝ) : ‖m τ‖ = ‖u τ‖ := by
    dsimp only [m]; rw [momentum_def]; exact PeriodicSobolev.norm_helmholtzL 1 (u τ)
  have hlhs_lim : Tendsto (fun ε ↦ ‖M ε b‖ ^ 2 - ‖M ε a‖ ^ 2) (𝓝[>] 0)
      (𝓝 (‖u b‖ ^ 2 - ‖u a‖ ^ 2)) := by
    rw [← hm_norm b, ← hm_norm a]
    exact ((PeriodicSobolev.tendsto_mollifyL 1 (m b)).norm.pow 2).sub
      ((PeriodicSobolev.tendsto_mollifyL 1 (m a)).norm.pow 2)
  have hg_eq (τ : ℝ) (hτ : τ ∈ Icc a b) : g τ = mulNegLift c (u τ) := by
    rw [← disp_sub_conv_eq_mulNegLift c (u τ)]; exact eq_sub_of_add_eq (hpde τ (hsub hτ))
  let G_lim : ℝ → ℝ := fun τ ↦ -3 * c * sqIntegrand (u τ) - c * topInner (u τ)
  have hsplit_inner (ε τ : ℝ) : ⟪M ε τ, PeriodicSobolev.mollifyL ε 0 1 (g τ)⟫_ℝ =
      ⟪PeriodicSobolev.mollifyL ε 0 0 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (m τ)),
        PeriodicSobolev.mollifyL ε 0 0 (g τ)⟫_ℝ +
      ⟪PeriodicSobolev.derivL 0 (M ε τ),
        PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 0 1 (g τ))⟫_ℝ := by
    rw [PeriodicSobolev.inner_succ 0]; dsimp only [M]
    rw [PeriodicSobolev.toLower_mollifyL ε 1, PeriodicSobolev.toLower_mollifyL ε 0,
      PeriodicSobolev.mollifyL_toLower ε 0]
  obtain ⟨τmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩
    (hu_cont.mono hsub).norm
  obtain ⟨τg, _, hgmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hg_cont.norm
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := PeriodicSobolev.exists_norm_evalLift_le (by omega : 1 ≤ 2)
  obtain ⟨C_comm, _, hComm⟩ := exists_const_commutator_L2_le
  let Mu : ℝ := ‖u τmax‖; let Mg : ℝ := ‖g τg‖; let L : ℝ := |c| * (C₂ * Mu)
  let B : ℝ := 2 * (Mu * Mg + ((1 / 2 : ℝ) * L * Mu ^ 2 +
    ((1 / 2 + L) + (1 / 2 : ℝ) * (C_comm * L) ^ 2) * Mu ^ 2))
  have hF_bd {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : τ ∈ Icc a b) : |F ε τ| ≤ B := by
    have hA : |⟪PeriodicSobolev.mollifyL ε 0 0 (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
          (m τ)), PeriodicSobolev.mollifyL ε 0 0 (g τ)⟫_ℝ| ≤ Mu * Mg :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul ((PeriodicSobolev.norm_mollifyL_le le_rfl
        ε _).trans ((PeriodicSobolev.norm_toLower_le _ _).trans ((hm_norm τ).le.trans
        (hmax hτ)))) ((PeriodicSobolev.norm_mollifyL_le le_rfl ε _).trans (hgmax hτ))
        (norm_nonneg _) (norm_nonneg _))
    have hB : |⟪PeriodicSobolev.derivL 0 (M ε τ),
        PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 0 1 (g τ))⟫_ℝ| ≤
        (1 / 2 : ℝ) * L * Mu ^ 2 + ((1 / 2 + L) + (1 / 2 : ℝ) * (C_comm * L) ^ 2) * Mu ^ 2 := by
      rw [hg_eq τ hτ]
      refine zeroEq_mollify_termB_bound c (u τ) hε (by positivity) (hmax hτ) (fun y ↦ ?_) hComm
      dsimp only [L]; rw [abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hC₂ _ y).trans (mul_le_mul_of_nonneg_left
        ((PeriodicSobolev.norm_derivL_le 2 (u τ)).trans (hmax hτ)) hC₂_pos.le)) (abs_nonneg c)
    dsimp only [F, B]; rw [hsplit_inner, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    linarith [(abs_add_le _ _).trans (add_le_add hA hB)]
  have hF_lim {τ : ℝ} (hτ : τ ∈ Icc a b) : Tendsto (fun ε ↦ F ε τ) (𝓝[>] 0) (𝓝 (G_lim τ)) := by
    let vxx := PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 (u τ))
    have hA_lim : Tendsto (fun ε ↦
        ⟪PeriodicSobolev.mollifyL ε 0 0 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (m τ)),
          PeriodicSobolev.mollifyL ε 0 0 (g τ)⟫_ℝ) (𝓝[>] 0)
        (𝓝 ((c / 2) * (∫ x in (0 : ℝ)..1,
            PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u τ)) x ^ 3) +
          (c / 2) * sqIntegrand (u τ))) := by
      have hm_eq : PeriodicSobolev.toLower (by omega : 0 ≤ 1) (m τ) =
          PeriodicSobolev.toLower (by omega : 0 ≤ 3) (u τ) -
            PeriodicSobolev.toLower (by omega : 0 ≤ 1) vxx := by
        dsimp only [m, vxx]; rw [momentum_def,
          PeriodicSobolev.helmholtzL_eq_sub_derivL_comp 1 (u τ), map_sub,
          PeriodicSobolev.toLower_toLower]
      have h_eq : ⟪PeriodicSobolev.toLower (by omega : 0 ≤ 1) (m τ), g τ⟫_ℝ =
          (c / 2) * (∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
            (PeriodicSobolev.derivL 2 (u τ)) x ^ 3) + (c / 2) * sqIntegrand (u τ) := by
        rw [inner_zero_order, hm_eq, map_sub, inner_sub_left]
        have hp := eq_sub_of_add_eq (hpde τ (hsub hτ))
        linarith [inner_u_g_eq c (u τ) (g τ) hp, inner_uxx_g_eq c (u τ) (g τ) hp]
      rw [← h_eq]; exact (PeriodicSobolev.tendsto_mollifyL 0 _).inner
        (PeriodicSobolev.tendsto_mollifyL 0 _)
    have hB_lim := zeroEq_mollify_termB_tendsto c (u τ)
    rw [zeroEq_termB_limit_eq c (u τ), ← hg_eq τ hτ] at hB_lim
    have hF_eq : (fun ε ↦ F ε τ) = fun ε ↦ 2 *
        (⟪PeriodicSobolev.mollifyL ε 0 0 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (m τ)),
            PeriodicSobolev.mollifyL ε 0 0 (g τ)⟫_ℝ +
          ⟪PeriodicSobolev.derivL 0 (M ε τ),
            PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 0 1 (g τ))⟫_ℝ) :=
      funext fun ε ↦ by dsimp only [F]; rw [hsplit_inner]
    rw [hF_eq]
    convert (hA_lim.add hB_lim).const_mul 2 using 2; dsimp only [G_lim]; ring
  exact tendsto_nhds_unique (hlhs_lim.congr (fun ε ↦ (hint_eq ε).symm))
    (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (fun _ ↦ B)
      (Eventually.of_forall fun ε ↦ ((hF_cont ε).mono
        (uIoc_of_le hab ▸ Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
      (eventually_mem_nhdsWithin.mono fun ε hε ↦ Eventually.of_forall fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact hF_bd (mem_Ioi.mp hε) (Ioc_subset_Icc_self (uIoc_of_le hab ▸ hτ)))
      intervalIntegrable_const (Eventually.of_forall fun τ hτ ↦
        hF_lim (Ioc_subset_Icc_self (uIoc_of_le hab ▸ hτ))))

/-- Time derivative of $\|u(t)\|_{H^3(\mathbb{S})}^2$ along any strong solution of `(2.2.1)` on
a convex time interval `J`. -/
theorem hasDerivWithinAt_norm_sq_h3_of_isZeroEqSolutionOn {c : ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsZeroEqSolutionOn c J u) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun τ ↦ ‖u τ‖ ^ 2)
      (-3 * c * sqIntegrand (u t) - c * topInner (u t)) J t := by
  let G : ℝ → ℝ := fun τ ↦ -3 * c * sqIntegrand (u τ) - c * topInner (u τ)
  have hu_c : ContinuousOn u J := ((isZeroEqSolutionOn_iff c J u).mp hu).1
  have hG_c : ContinuousOn G J :=
    ((continuousOn_sqIntegrand_of_continuousOn hu_c).const_mul (-3 * c)).sub
      ((continuousOn_topInner_of_continuousOn hu_c).const_mul c)
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨δ, hδ, hGδ⟩ := Metric.continuousWithinAt_iff.mp (hG_c t ht) ε hε
  filter_upwards [inter_mem_nhdsWithin J (Metric.ball_mem_nhds t hδ)] with τ ⟨hτJ, hτb⟩
  rw [mem_ball, Real.dist_eq] at hτb; rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have hint_bd {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) (hsub : Icc s₀ s₁ ⊆ J)
      (hbd : ∀ s ∈ Icc s₀ s₁, |G s - G t| ≤ ε) : |∫ s in s₀..s₁, (G s - G t)| ≤ ε * (s₁ - s₀) :=
    (intervalIntegral.abs_integral_le_integral_abs hs).trans
      ((intervalIntegral.integral_mono_on hs (((hG_c.mono hsub).sub
        continuousOn_const).abs.intervalIntegrable_of_Icc (μ := volume) hs)
        intervalIntegrable_const hbd).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]))
  rcases le_total t τ with hle | hle
  · have hsub := hJ.ordConnected.out ht hτJ
    rw [show ‖u τ‖ ^ 2 - ‖u t‖ ^ 2 - (τ - t) * G t = ∫ s in t..τ, (G s - G t) by
      rw [norm_sq_h3_sub_eq_integral hu hle hsub, intervalIntegral.integral_sub
        ((hG_c.mono hsub).intervalIntegrable_of_Icc (μ := volume) hle) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul], abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hτb
    exact hint_bd hle hsub fun s hs ↦ (hGδ (hsub hs) (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2])).le
  · have hsub := hJ.ordConnected.out hτJ ht
    have hdiff := norm_sq_h3_sub_eq_integral hu hle hsub
    rw [show ‖u τ‖ ^ 2 - ‖u t‖ ^ 2 - (τ - t) * G t = -∫ s in τ..t, (G s - G t) by
      rw [intervalIntegral.integral_sub ((hG_c.mono hsub).intervalIntegrable_of_Icc
        (μ := volume) hle) intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      linarith, abs_neg, abs_of_nonpos (sub_nonpos.mpr hle), show -(τ - t) = t - τ by ring]
    rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hτb
    exact hint_bd hle hsub fun s hs ↦ (hGδ (hsub hs) (by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]; linarith [hs.1])).le

/-- Integrated `(4.0.3)` (`template.tex:418`): time derivative of
$\frac{1}{2}\|u_{xx}(t)\|_{H^1(\mathbb{S})}^2$ along any strong solution of `(2.2.1)`. -/
theorem hasDerivWithinAt_uxx_h1_sq_of_isZeroEqSolutionOn {c : ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsZeroEqSolutionOn c J u) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt
      (fun τ ↦ (1 / 2 : ℝ) * ‖PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 (u τ))‖ ^ 2)
      (-(5 * c / 2) * sqIntegrand (u t) - (c / 2) * topInner (u t)) J t := by
  have h1 := hasDerivWithinAt_conservedH1_half_of_isZeroEqSolutionOn hu ht
  have h2 := (hasDerivWithinAt_ux_h1_sq_of_isZeroEqSolutionOn hu ht).const_mul (2 : ℝ)
  have h3 := (hasDerivWithinAt_norm_sq_h3_of_isZeroEqSolutionOn hJ hu ht).const_mul (1 / 2 : ℝ)
  rw [show (fun τ ↦ (1 / 2 : ℝ) * ‖PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 (u τ))‖ ^ 2)
      = fun τ ↦ (1 / 2 : ℝ) * ‖u τ‖ ^ 2 -
        (1 / 2 : ℝ) * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u τ)‖ ^ 2 - 2 * ((1 / 2 : ℝ) *
        ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u τ))‖ ^ 2) from
      funext fun τ ↦ by rw [norm_sq_h3_h1_decomp (u τ)]; ring]
  convert (h3.sub h1).sub h2 using 1; rw [sqIntegrand_def]; ring

/-- Integrated `(4.0.4)` (`template.tex:429`): time derivative of the remarkable functional
$I(u(t))$ along any strong solution of `(2.2.1)`. -/
theorem hasDerivWithinAt_functionalI_of_isZeroEqSolutionOn {c : ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsZeroEqSolutionOn c J u) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun τ ↦ functionalI (u τ))
      (-2 * c * sqIntegrand (u t) - (c / 2) * topInner (u t)) J t := by
  have h1 := (hasDerivWithinAt_conservedH1_half_of_isZeroEqSolutionOn hu ht).const_mul (1 / 2 : ℝ)
  have h2 := hasDerivWithinAt_ux_h1_sq_of_isZeroEqSolutionOn hu ht
  have h3 := hasDerivWithinAt_uxx_h1_sq_of_isZeroEqSolutionOn hJ hu ht
  rw [show (fun τ ↦ functionalI (u τ)) = fun τ ↦
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u τ)‖ ^ 2) +
        (1 / 2 : ℝ) *
          ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u τ))‖ ^ 2 +
        (1 / 2 : ℝ) * ‖PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 (u τ))‖ ^ 2 from
      funext fun τ ↦ by rw [functionalI_def]; ring]
  convert (h1.add h2).add h3 using 1; rw [sqIntegrand_def]; ring

end MollifiedH3

/-! ### 4. Exponential $H^3$ and $I(u)$ Grönwall Bounds -/

section GronwallBounds

private lemma abs_sqIntegrand_le (w : PeriodicSobolev 1 1 3) {K : ℝ} (_hK : 0 ≤ K)
    (hbdd : ∀ x : ℝ,
      |PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) x| ≤ K) :
    |sqIntegrand w| ≤ K *
      ‖PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w))‖ ^ 2 := by
  let vxx := PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w)
  have hint_eq : ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 1) vxx x ^ 2 =
      ‖PeriodicSobolev.toLower (by omega : 0 ≤ 1) vxx‖ ^ 2 := by
    rw [PeriodicSobolev.norm_zero_order, ← real_inner_self_eq_norm_sq,
      PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1) vxx,
      PeriodicSobolev.inner_toL2_eq_integral_evalLift (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [sqIntegrand_def, ← hint_eq, ← intervalIntegral.integral_const_mul]
  have hv2 : Continuous fun x ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) vxx x ^ 2 :=
    (PeriodicSobolev.continuous_evalLift _ _).pow 2
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one
      (((PeriodicSobolev.continuous_evalLift _ _).mul hv2).abs.intervalIntegrable 0 1)
      ((hv2.const_mul K).intervalIntegrable 0 1) fun x _ ↦ ?_)
  rw [abs_mul, abs_sq]; exact mul_le_mul_of_nonneg_right (hbdd x) (sq_nonneg _)

private lemma abs_topInner_le (w : PeriodicSobolev 1 1 3) {K : ℝ} (hK : 0 ≤ K)
    (hbdd : ∀ x : ℝ,
      |PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) x| ≤ K) :
    |topInner w| ≤ K *
      ‖PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w))‖ ^ 2 := by
  let vxxx := PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w))
  let Z := zeroOrderMulCont
    (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w))
    (PeriodicSobolev.continuous_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _) vxxx
  rw [topInner_def]
  calc |⟪PeriodicSobolev.toL2 vxxx, PeriodicSobolev.toL2 Z⟫_ℝ|
      ≤ ‖PeriodicSobolev.toL2 vxxx‖ * ‖PeriodicSobolev.toL2 Z‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖PeriodicSobolev.toL2 vxxx‖ * (K * ‖PeriodicSobolev.toL2 vxxx‖) :=
        mul_le_mul_of_nonneg_left (norm_toL2_zeroOrderMulCont_le _ _ hK hbdd vxxx) (norm_nonneg _)
    _ = K * ‖vxxx‖ ^ 2 := by rw [norm_toL2_eq]; ring

private lemma sub_top_derivs_le_norm_sq (w : PeriodicSobolev 1 1 3) :
    3 * ‖PeriodicSobolev.toLower (by omega : 0 ≤ 1)
          (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w))‖ ^ 2 +
        ‖PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w))‖ ^ 2 ≤
      ‖w‖ ^ 2 := by
  have h0 := norm_sq_h3_h1_decomp w
  have h1 := PeriodicSobolev.norm_sq_succ 0
    (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w))
  have h2 := PeriodicSobolev.norm_sq_succ 0
    (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w))
  rw [← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1) (PeriodicSobolev.derivL 2 w)] at h1
  nlinarith [sq_nonneg ‖PeriodicSobolev.toLower (by omega : 1 ≤ 3) w‖,
    sq_nonneg ‖PeriodicSobolev.toLower (by omega : 0 ≤ 1)
      (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w))‖]

private lemma exp_bound_of_hasDerivWithinAt_le {T r : ℝ} (hr : 0 ≤ r) {φ g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ico 0 T))
    (hder : ∀ τ ∈ Ico 0 T, HasDerivWithinAt φ (g τ) (Ico 0 T) τ)
    (hle : ∀ τ ∈ Ico 0 T, g τ ≤ r * φ τ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    φ t ≤ Real.exp (r * t) * φ 0 := by
  have hφ_cont : ContinuousOn φ (Icc 0 t) := fun τ hτ ↦
    (hder τ (Icc_subset_Ico_right ht.2 hτ)).continuousWithinAt.mono (Icc_subset_Ico_right ht.2)
  have hgr : ∀ s ∈ Icc 0 t, φ s ≤ φ 0 + r * ∫ τ in (0 : ℝ)..s, φ τ := fun s hs ↦ by
    have hsub : Icc (0 : ℝ) s ⊆ Ico (0 : ℝ) T := Icc_subset_Ico_right (hs.2.trans_lt ht.2)
    have hi_g := (hg_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs.1
    have hdiff := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hφ_cont.mono (Icc_subset_Icc_right hs.2))
      (fun τ hτ ↦ (hder τ (hsub (Ioo_subset_Icc_self hτ))).hasDerivAt
        (Ico_mem_nhds hτ.1 (lt_trans hτ.2 (hs.2.trans_lt ht.2)))) hi_g
    have hint := intervalIntegral.integral_mono_on hs.1 hi_g
      (((hφ_cont.mono (Icc_subset_Icc_right hs.2)).const_mul r).intervalIntegrable_of_Icc
        (μ := volume) hs.1) fun τ hτ ↦ hle τ (hsub hτ)
    rw [intervalIntegral.integral_const_mul] at hint; linarith
  simpa only [sub_zero, mul_comm (φ 0)] using
    TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hr hgr t ⟨ht.1, le_rfl⟩

/-- Exponential $H^3(\mathbb{S})$ bound under a uniform bound on $\|u_x\|_{L^\infty}$:
$\|u(t)\|_{H^3(\mathbb{S})} \le e^{c (K/2) t} \|u_0\|_{H^3(\mathbb{S})}$. -/
theorem norm_h3_le_exp_of_deriv_bdd {c T K : ℝ} (hc : 0 < c) {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsZeroEqSolutionOn c (Ico 0 T) u) (hK : 0 ≤ K)
    (hbdd : ∀ τ ∈ Ico 0 T, ∀ x : ℝ,
      |PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u τ)) x| ≤ K) :
    ∀ t ∈ Ico 0 T, ‖u t‖ ≤ Real.exp (c * (K / 2) * t) * ‖u 0‖ := fun t ht ↦ by
  have hu_c := ((isZeroEqSolutionOn_iff c (Ico 0 T) u).mp hu).1
  have hsq : ‖u t‖ ^ 2 ≤ Real.exp (c * K * t) * ‖u 0‖ ^ 2 := by
    refine exp_bound_of_hasDerivWithinAt_le (mul_nonneg hc.le hK)
      (((continuousOn_sqIntegrand_of_continuousOn hu_c).const_mul (-3 * c)).sub
        ((continuousOn_topInner_of_continuousOn hu_c).const_mul c))
      (fun τ hτ ↦ hasDerivWithinAt_norm_sq_h3_of_isZeroEqSolutionOn (convex_Ico 0 T) hu hτ)
      (fun τ hτ ↦ ?_) ht
    rcases abs_le.mp (abs_sqIntegrand_le (u τ) hK (hbdd τ hτ)) with ⟨_, _⟩
    rcases abs_le.mp (abs_topInner_le (u τ) hK (hbdd τ hτ)) with ⟨_, _⟩
    dsimp only [Pi.sub_apply]
    nlinarith [hc.le, mul_le_mul_of_nonneg_left (sub_top_derivs_le_norm_sq (u τ))
      (mul_nonneg hc.le hK)]
  rw [show Real.exp (c * K * t) = (Real.exp (c * (K / 2) * t)) ^ 2 by
    rw [sq, ← Real.exp_add]; congr 1; ring, ← mul_pow] at hsq
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt

/-- Exponential bound on `functionalI (u t)` under a uniform bound on $\|u_x\|_{L^\infty}$:
$I(u(t)) \le e^{2 c K t} I(u_0)$. -/
theorem functionalI_le_exp_of_deriv_bdd {c T K : ℝ} (hc : 0 < c) {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsZeroEqSolutionOn c (Ico 0 T) u) (hK : 0 ≤ K)
    (hbdd : ∀ τ ∈ Ico 0 T, ∀ x : ℝ,
      |PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u τ)) x| ≤ K) :
    ∀ t ∈ Ico 0 T, functionalI (u t) ≤ Real.exp (2 * c * K * t) * functionalI (u 0) :=
  fun t ht ↦ by
  have hu_c := ((isZeroEqSolutionOn_iff c (Ico 0 T) u).mp hu).1
  refine exp_bound_of_hasDerivWithinAt_le (by positivity)
    (((continuousOn_sqIntegrand_of_continuousOn hu_c).const_mul (-2 * c)).sub
      ((continuousOn_topInner_of_continuousOn hu_c).const_mul (c / 2)))
    (fun τ hτ ↦ hasDerivWithinAt_functionalI_of_isZeroEqSolutionOn (convex_Ico 0 T) hu hτ)
    (fun τ hτ ↦ ?_) ht
  let vxx₁ := PeriodicSobolev.toLower (by omega : 0 ≤ 1)
    (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 (u τ)))
  let vxxx := PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 (u τ)))
  have h1d := PeriodicSobolev.norm_sq_succ 0
    (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u τ)))
  have h1dd := PeriodicSobolev.norm_sq_succ 0
    (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 (u τ)))
  rw [← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1) (PeriodicSobolev.derivL 2 (u τ))] at h1d
  have hsub_d : ‖vxx₁‖ ^ 2 + (1 / 2 : ℝ) * ‖vxxx‖ ^ 2 ≤ functionalI (u τ) := by
    rw [functionalI_def]
    nlinarith [sq_nonneg ‖PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u τ)‖,
      sq_nonneg ‖PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u τ)))‖]
  rcases abs_le.mp (abs_sqIntegrand_le (u τ) hK (hbdd τ hτ)) with ⟨_, _⟩
  rcases abs_le.mp (abs_topInner_le (u τ) hK (hbdd τ hτ)) with ⟨_, _⟩
  dsimp only [Pi.sub_apply]
  nlinarith [hc.le, mul_nonneg hK (sq_nonneg ‖vxxx‖),
    mul_le_mul_of_nonneg_left hsub_d (by positivity : 0 ≤ 2 * c * K)]

end GronwallBounds

end Papers.arxiv_2202_07110
