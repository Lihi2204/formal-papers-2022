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

public import PaperLib.Analysis.TorusSobolev.OneDimCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.Monomial

/-!
# Core Definitions, Solution Concepts, and PDE Equivalences for arXiv:2202.07110

This module sets up the canonical Sobolev carriers, differential/Helmholtz operators,
parameter predicates, strong `(1.0.1)` / `(2.2.1)` / momentum `(3.0.1)` / nonlocal `(6.0.5)`
solution predicates, energy functionals `(3.0.5)` and `(4.0.4)`, and exact equivalence
theorems connecting strong $H^3$ solutions to the momentum transport equation and the nonlocal
formulation on `UnitAddTorus`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_07110

open Filter MeasureTheory Metric Set Topology
open UnitAddTorus
open scoped ContDiff InnerProductSpace Interval Real

/-! ### 1. Standing Parameter Conditions and Sign Predicates -/

section Parameters

/-- Standing parameters from Section 1 (`template.tex:121`): `0 ≤ b`, `0 < c`, `1 ≤ p`. -/
def StandingParams (b c : ℝ) (p : ℕ) : Prop :=
  0 ≤ b ∧ 0 < c ∧ 1 ≤ p

/-- The generalized $0$-Holm–Staley / $b = 0, p = 1$ regime `(2.2.1)`. -/
def IsZeroEqParams (b c : ℝ) (p : ℕ) : Prop :=
  p = 1 ∧ b = 0 ∧ 0 < c

/-- Hypothesis **H1** from Section 6 (`template.tex:527`): $p = 1$ and $b \in [0, 3c]$. -/
def IsH1 (b c : ℝ) (p : ℕ) : Prop :=
  p = 1 ∧ 0 ≤ b ∧ b ≤ 3 * c

/-- Hypothesis **H2** from Section 6 (`template.tex:528`): $b = p c$. -/
def IsH2 (b c : ℝ) (p : ℕ) : Prop :=
  b = (p : ℝ) * c

/-- Non-sign-changing predicate: globally non-negative or globally non-positive on `ℝ`. -/
def NonSignChanging (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ f x) ∨ (∀ x : ℝ, f x ≤ 0)

theorem StandingParams.nonneg_b {b c : ℝ} {p : ℕ} (h : StandingParams b c p) : 0 ≤ b := h.1
theorem StandingParams.pos_c {b c : ℝ} {p : ℕ} (h : StandingParams b c p) : 0 < c := h.2.1
theorem StandingParams.one_le_p {b c : ℝ} {p : ℕ} (h : StandingParams b c p) : 1 ≤ p := h.2.2

theorem IsZeroEqParams.toStandingParams {b c : ℝ} {p : ℕ} (h : IsZeroEqParams b c p) :
    StandingParams b c p :=
  ⟨h.2.1.ge, h.2.2, h.1.ge⟩

theorem standingParams_iff (b c : ℝ) (p : ℕ) :
    StandingParams b c p ↔ 0 ≤ b ∧ 0 < c ∧ 1 ≤ p := by rfl

theorem isZeroEqParams_iff (b c : ℝ) (p : ℕ) :
    IsZeroEqParams b c p ↔ p = 1 ∧ b = 0 ∧ 0 < c := by rfl

theorem isH1_iff (b c : ℝ) (p : ℕ) :
    IsH1 b c p ↔ p = 1 ∧ 0 ≤ b ∧ b ≤ 3 * c := by rfl

theorem isH2_iff (b c : ℝ) (p : ℕ) :
    IsH2 b c p ↔ b = (p : ℝ) * c := by rfl

theorem nonSignChanging_iff (f : ℝ → ℝ) :
    NonSignChanging f ↔ (∀ x : ℝ, 0 ≤ f x) ∨ (∀ x : ℝ, f x ≤ 0) := by rfl

end Parameters

/-! ### 2. Fractional Circle Lifts and Spatial Derivatives (`s > 3 / 2`) -/

section FractionalLift

/-- Canonical continuous `1`-periodic representative on `ℝ` of `u : RealFracSobolev (Fin 1) s`. -/
def fracEval (s : ℝ) (u : RealFracSobolev (Fin 1) s) (x : ℝ) : ℝ :=
  realSobolevRep u.val (fun _ : Fin 1 ↦ (x : UnitAddCircle))

/-- Definitional unfolding of `fracEval`. -/
theorem fracEval_def (s : ℝ) (u : RealFracSobolev (Fin 1) s) :
    fracEval s u = fun x : ℝ ↦ realSobolevRep u.val (fun _ : Fin 1 ↦ (x : UnitAddCircle)) := by
  rfl

/-- Pointwise evaluation formula for `fracEval`. -/
theorem fracEval_apply (s : ℝ) (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    fracEval s u x = realSobolevRep u.val (fun _ : Fin 1 ↦ (x : UnitAddCircle)) := by
  rfl

private lemma unitAddCircle_add_one (x : ℝ) :
    ((x + 1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  simp

/-- `fracEval s u` is `1`-periodic on `ℝ`. -/
theorem periodic_fracEval (s : ℝ) (u : RealFracSobolev (Fin 1) s) :
    Function.Periodic (fracEval s u) 1 := fun x ↦ by
  simp only [fracEval_apply, unitAddCircle_add_one]

/-- `fracEval s u` is continuous whenever `1 / 2 < s`. -/
theorem continuous_fracEval {s : ℝ} (hs : 1 / 2 < s) (u : RealFracSobolev (Fin 1) s) :
    Continuous (fracEval s u) := by
  have hs' : (Fintype.card (Fin 1) : ℝ) / 2 < s := by simpa using hs
  have hc := continuous_realSobolevRep hs' u.mem
  refine hc.comp (continuous_pi fun _ ↦ Continuous.comp (continuous_quotient_mk') continuous_id)

/-- `fracEval s u` is `C^1` whenever `3 / 2 < s`. -/
theorem contDiff_one_fracEval {s : ℝ} (hs : 3 / 2 < s) (u : RealFracSobolev (Fin 1) s) :
    ContDiff ℝ 1 (fracEval s u) := by
  have hs' : (1 : ℕ) + (Fintype.card (Fin 1) : ℝ) / 2 < s := by
    simp only [Nat.cast_one, Fintype.card_fin]; linarith
  have hrep := contDiff_realSobolevRep_lift hs' u.mem
  have hlin : ContDiff ℝ 1 (fun x : ℝ ↦ (fun _ : Fin 1 ↦ x)) :=
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ).contDiff.of_le le_top
  exact hrep.comp hlin

/-- `fracEval s 0 = 0`. -/
@[simp]
theorem fracEval_zero (s : ℝ) (x : ℝ) :
    fracEval s (0 : RealFracSobolev (Fin 1) s) x = 0 := by
  rw [fracEval_apply, RealFracSobolev.val_zero]
  simpa only [zero_smul, MulZeroClass.zero_mul] using
    realSobolevRep_smul (0 : ℝ) (0 : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))))
      (fun _ : Fin 1 ↦ (x : UnitAddCircle))

/-- Additivity of `fracEval` for `1 / 2 < s`. -/
theorem fracEval_add {s : ℝ} (hs : 1 / 2 < s) (u v : RealFracSobolev (Fin 1) s) (x : ℝ) :
    fracEval s (u + v) x = fracEval s u x + fracEval s v x := by
  have hs' : (Fintype.card (Fin 1) : ℝ) / 2 < s := by simpa using hs
  rw [fracEval_apply, RealFracSobolev.val_add]
  exact realSobolevRep_add hs' hs' u.mem v.mem _

/-- Scalar homogeneity of `fracEval`. -/
theorem fracEval_smul (s c : ℝ) (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    fracEval s (c • u) x = c * fracEval s u x := by
  rw [fracEval_apply, RealFracSobolev.val_smul]
  exact realSobolevRep_smul c u.val _

/-- Negation formula for `fracEval`. -/
theorem fracEval_neg (s : ℝ) (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    fracEval s (-u) x = -fracEval s u x := by
  rw [← neg_one_smul ℝ u, fracEval_smul]; ring

/-- Subtraction formula for `fracEval` for `1 / 2 < s`. -/
theorem fracEval_sub {s : ℝ} (hs : 1 / 2 < s) (u v : RealFracSobolev (Fin 1) s) (x : ℝ) :
    fracEval s (u - v) x = fracEval s u x - fracEval s v x := by
  rw [sub_eq_add_neg, fracEval_add hs, fracEval_neg]; ring

/-- `fracEval` commutes with `RealFracSobolev.toLower`. -/
@[simp]
theorem fracEval_toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : RealFracSobolev (Fin 1) s₂) (x : ℝ) :
    fracEval s₁ (RealFracSobolev.toLower h u) x = fracEval s₂ u x := by
  simp only [fracEval_apply, RealFracSobolev.val_toLower]

/-- `fracEval` on `PeriodicSobolev.toRealFracSobolev` agrees with `PeriodicSobolev.evalLift`. -/
theorem fracEval_toRealFracSobolev {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) (x : ℝ) :
    fracEval (m : ℝ) u.toRealFracSobolev x = PeriodicSobolev.evalLift hm u x := by
  rw [fracEval_apply, PeriodicSobolev.evalLift_apply]

/-- Injectivity of `fracEval s` when `1 / 2 < s`. -/
theorem fracEval_injective {s : ℝ} (hs : 1 / 2 < s) :
    Function.Injective (fracEval s) := by
  intro u v huv
  have hs' : (Fintype.card (Fin 1) : ℝ) / 2 < s := by simpa using hs
  apply RealFracSobolev.toContinuousMapCLM_injective hs'
  ext z
  have hz : z = fun _ : Fin 1 ↦ ((Quotient.out (z 0) : ℝ) : UnitAddCircle) := by
    ext i; rw [Subsingleton.elim i 0]; exact (QuotientAddGroup.out_eq' (z 0)).symm
  rw [RealFracSobolev.toContinuousMapCLM_apply, RealFracSobolev.toContinuousMapCLM_apply, hz]
  exact congrFun huv (Quotient.out (z 0))

/-- Spectral spatial derivative on `RealFracSobolev (Fin 1) s` (`3 / 2 < s`), mapping into
`RealFracSobolev (Fin 1) (s - 1)`. -/
def fracDeriv {s : ℝ} (hs : 3 / 2 < s) :
    RealFracSobolev (Fin 1) s →L[ℝ] RealFracSobolev (Fin 1) (s - 1) :=
  (RealFracSobolev.derivL (by linarith : 0 ≤ s - 1)).comp
    (RealFracSobolev.toLower (by linarith : (s - 1) + 1 ≤ s))

/-- `HasDerivAt` for `fracEval s u` with derivative `fracEval (s - 1) (fracDeriv hs u)`. -/
theorem hasDerivAt_fracEval {s : ℝ} (hs : 3 / 2 < s) (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    HasDerivAt (fracEval s u) (fracEval (s - 1) (fracDeriv hs u) x) x := by
  have hs1 : 1 / 2 < s - 1 := by linarith
  let u' : RealFracSobolev (Fin 1) ((s - 1) + 1) :=
    RealFracSobolev.toLower (by linarith : (s - 1) + 1 ≤ s) u
  have hfun : fracEval s u = fun t : ℝ ↦ realSobolevRep u'.val (fun _ ↦ (t : UnitAddCircle)) := by
    ext t; simp only [fracEval_apply, u', RealFracSobolev.val_toLower]
  rw [hfun]
  simpa only [fracEval_apply, fracDeriv, ContinuousLinearMap.comp_apply, u'] using
    RealFracSobolev.hasDerivAt_realSobolevRep hs1 u' x

/-- Pointwise derivative identity for `fracEval s u`. -/
theorem deriv_fracEval {s : ℝ} (hs : 3 / 2 < s) (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    deriv (fracEval s u) x = fracEval (s - 1) (fracDeriv hs u) x :=
  (hasDerivAt_fracEval hs u x).deriv

/-- `fracDeriv` commutes with `PeriodicSobolev.toRealFracSobolev` at integer orders `m + 1`. -/
theorem fracDeriv_toRealFracSobolev {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 (m + 1)) :
    fracDeriv
        (by
          have hm' : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
          push_cast; linarith : (3 / 2 : ℝ) < ((m + 1 : ℕ) : ℝ))
        u.toRealFracSobolev =
      RealFracSobolev.toLower (by push_cast; linarith : ((m + 1 : ℕ) : ℝ) - 1 ≤ (m : ℝ))
        (PeriodicSobolev.derivL m u).toRealFracSobolev := by
  apply RealFracSobolev.eq_of_mFourierCoeff_eq
  intro k
  conv_lhs =>
    rw [fracDeriv, ContinuousLinearMap.comp_apply, RealFracSobolev.mFourierCoeff_derivL,
      RealFracSobolev.val_toFracSobolev, RealFracSobolev.val_toLower,
      ← RealFracSobolev.val_toFracSobolev]
  conv_rhs =>
    rw [RealFracSobolev.val_toFracSobolev, RealFracSobolev.val_toLower,
      ← RealFracSobolev.val_toFracSobolev, PeriodicSobolev.toRealFracSobolev_derivL,
      RealFracSobolev.mFourierCoeff_derivL, RealFracSobolev.val_toFracSobolev,
      RealFracSobolev.val_toLower, ← RealFracSobolev.val_toFracSobolev]

end FractionalLift

/-! ### 3. Zero-Order Continuous Periodic Multipliers on $H^0_{\mathrm{per}}([0, 1])$ -/

section ZeroOrderMultiplier

private lemma bounded_unitCircleLift {a : ℝ → ℝ} (ha : Continuous a)
    (hper : Function.Periodic a 1) :
    ∃ M : ℝ, ∀ z : UnitAddTorus (Fin 1), ‖Fourier.unitCircleLift hper z‖ ≤ M := by
  have hc := (Fourier.continuous_unitCircleLift ha hper).norm
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  refine ⟨M, fun z ↦ hM ⟨z, Set.mem_univ z, rfl⟩⟩

private lemma memLp_mul_unitCircleLift {a : ℝ → ℝ} (ha : Continuous a)
    (hper : Function.Periodic a 1) (v : Lp ℝ 2 (periodicBoxMeasure 1 1)) :
    MemLp (fun z ↦ Fourier.unitCircleLift hper z * v z) 2 (periodicBoxMeasure 1 1) := by
  obtain ⟨M, hM⟩ := bounded_unitCircleLift ha hper
  have hm := (Fourier.continuous_unitCircleLift ha hper).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable v)
  refine ((Lp.memLp v).const_mul (max M 0)).mono hm ?_
  filter_upwards with z
  calc ‖Fourier.unitCircleLift hper z * v z‖
      = ‖Fourier.unitCircleLift hper z‖ * ‖v z‖ := norm_mul _ _
    _ ≤ max M 0 * ‖v z‖ :=
        mul_le_mul_of_nonneg_right ((hM z).trans (le_max_left M 0)) (norm_nonneg _)
    _ = ‖max M 0 * v z‖ := by
        rw [norm_mul, Real.norm_of_nonneg (le_max_right M 0)]

/-- Pointwise multiplication of `v : PeriodicSobolev 1 1 0` by a continuous `1`-periodic
function `a : ℝ → ℝ`, returning an element of `PeriodicSobolev 1 1 0`. -/
def zeroOrderMulCont (a : ℝ → ℝ) (ha : Continuous a) (hper : Function.Periodic a 1)
    (v : PeriodicSobolev 1 1 0) : PeriodicSobolev 1 1 0 :=
  ⟨(memLp_mul_unitCircleLift ha hper v.val).toLp _, memPeriodicSobolev_zero_order one_pos _⟩

/-- Almost-everywhere evaluation of `(zeroOrderMulCont a ha hper v).val` under `volume`. -/
theorem zeroOrderMulCont_ae_eq (a : ℝ → ℝ) (ha : Continuous a) (hper : Function.Periodic a 1)
    (v : PeriodicSobolev 1 1 0) :
    ((zeroOrderMulCont a ha hper v).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      fun z ↦ Fourier.unitCircleLift hper z * v.val z := by
  dsimp only [zeroOrderMulCont]
  exact (ae_periodicBoxMeasure_iff one_pos).mp
    (MemLp.coeFn_toLp (memLp_mul_unitCircleLift ha hper v.val))

/-- Extensionality with respect to the multiplier `a`. -/
theorem zeroOrderMulCont_congr {a₁ a₂ : ℝ → ℝ} (ha₁ : Continuous a₁) (hp₁ : Function.Periodic a₁ 1)
    (ha₂ : Continuous a₂) (hp₂ : Function.Periodic a₂ 1) (h : ∀ x : ℝ, a₁ x = a₂ x)
    (v : PeriodicSobolev 1 1 0) :
    zeroOrderMulCont a₁ ha₁ hp₁ v = zeroOrderMulCont a₂ ha₂ hp₂ v := by
  apply PeriodicSobolev.ext
  apply Lp.ext
  refine (ae_periodicBoxMeasure_iff one_pos).mpr ?_
  refine (zeroOrderMulCont_ae_eq a₁ ha₁ hp₁ v).trans ?_
  refine Filter.EventuallyEq.trans ?_ (zeroOrderMulCont_ae_eq a₂ ha₂ hp₂ v).symm
  filter_upwards with z
  have hz : z = fun _ : Fin 1 ↦ ((Quotient.out (z 0) : ℝ) : UnitAddCircle) := by
    ext i; rw [Subsingleton.elim i 0]; exact (QuotientAddGroup.out_eq' (z 0)).symm
  rw [hz, Fourier.unitCircleLift_coe, Fourier.unitCircleLift_coe, h]

/-- Zero multiplicand gives zero. -/
@[simp]
theorem zeroOrderMulCont_zero (a : ℝ → ℝ) (ha : Continuous a) (hper : Function.Periodic a 1) :
    zeroOrderMulCont a ha hper 0 = 0 := by
  apply PeriodicSobolev.ext; apply Lp.ext
  refine (ae_periodicBoxMeasure_iff one_pos).mpr ?_
  filter_upwards [zeroOrderMulCont_ae_eq a ha hper 0,
    (ae_periodicBoxMeasure_iff one_pos).mp
      (Lp.coeFn_zero ℝ 2 (periodicBoxMeasure 1 1))] with z hz h0
  rw [PeriodicSobolev.val_zero] at hz ⊢
  rw [hz, h0, Pi.zero_apply, mul_zero]

/-- Additivity in the `PeriodicSobolev 1 1 0` argument. -/
theorem zeroOrderMulCont_add (a : ℝ → ℝ) (ha : Continuous a) (hper : Function.Periodic a 1)
    (v w : PeriodicSobolev 1 1 0) :
    zeroOrderMulCont a ha hper (v + w) =
      zeroOrderMulCont a ha hper v + zeroOrderMulCont a ha hper w := by
  apply PeriodicSobolev.ext; apply Lp.ext
  refine (ae_periodicBoxMeasure_iff one_pos).mpr ?_
  have hadd := (ae_periodicBoxMeasure_iff one_pos).mp (Lp.coeFn_add v.val w.val)
  have hadd2 := (ae_periodicBoxMeasure_iff one_pos).mp
    (Lp.coeFn_add (zeroOrderMulCont a ha hper v).val (zeroOrderMulCont a ha hper w).val)
  filter_upwards [zeroOrderMulCont_ae_eq a ha hper (v + w),
    zeroOrderMulCont_ae_eq a ha hper v, zeroOrderMulCont_ae_eq a ha hper w,
    hadd, hadd2] with z hvw hv hw hva h2
  rw [PeriodicSobolev.val_add] at hvw ⊢
  rw [hvw, h2]
  simp only [Pi.add_apply] at hva ⊢
  rw [hva, hv, hw]; ring

/-- Scalar homogeneity in `v`. -/
theorem zeroOrderMulCont_smul (a : ℝ → ℝ) (ha : Continuous a) (hper : Function.Periodic a 1)
    (c : ℝ) (v : PeriodicSobolev 1 1 0) :
    zeroOrderMulCont a ha hper (c • v) = c • zeroOrderMulCont a ha hper v := by
  apply PeriodicSobolev.ext; apply Lp.ext
  refine (ae_periodicBoxMeasure_iff one_pos).mpr ?_
  have hs1 := (ae_periodicBoxMeasure_iff one_pos).mp (Lp.coeFn_smul c v.val)
  have hs2 := (ae_periodicBoxMeasure_iff one_pos).mp
    (Lp.coeFn_smul c (zeroOrderMulCont a ha hper v).val)
  filter_upwards [zeroOrderMulCont_ae_eq a ha hper (c • v),
    zeroOrderMulCont_ae_eq a ha hper v, hs1, hs2] with z hcv hv h1 h2
  rw [PeriodicSobolev.val_smul] at hcv ⊢
  rw [hcv, h2]
  simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
  rw [h1, hv]; ring

/-- Negation in the `PeriodicSobolev 1 1 0` argument of `zeroOrderMulCont`. -/
theorem zeroOrderMulCont_neg (a : ℝ → ℝ) (ha : Continuous a) (hper : Function.Periodic a 1)
    (v : PeriodicSobolev 1 1 0) :
    zeroOrderMulCont a ha hper (-v) = -zeroOrderMulCont a ha hper v := by
  rw [← neg_one_smul ℝ v, zeroOrderMulCont_smul, neg_one_smul]

/-- Subtraction in the `PeriodicSobolev 1 1 0` argument of `zeroOrderMulCont`. -/
theorem zeroOrderMulCont_sub (a : ℝ → ℝ) (ha : Continuous a) (hper : Function.Periodic a 1)
    (v w : PeriodicSobolev 1 1 0) :
    zeroOrderMulCont a ha hper (v - w) =
      zeroOrderMulCont a ha hper v - zeroOrderMulCont a ha hper w := by
  rw [sub_eq_add_neg, zeroOrderMulCont_add, zeroOrderMulCont_neg, sub_eq_add_neg]

/-- Compatibility of `zeroOrderMulCont` with `PeriodicSobolev.mul` when `a = evalLift hm₁ A`
and `v = toLower (Nat.zero_le m₂) w` (`1 ≤ m₁`, `1 ≤ m₂`). -/
theorem zeroOrderMulCont_evalLift_toLower {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (A : PeriodicSobolev 1 1 m₁) (w : PeriodicSobolev 1 1 m₂) :
    zeroOrderMulCont (PeriodicSobolev.evalLift hm₁ A) (PeriodicSobolev.continuous_evalLift hm₁ A)
        (PeriodicSobolev.periodic_evalLift hm₁ A) (PeriodicSobolev.toLower (Nat.zero_le m₂) w) =
      PeriodicSobolev.toLower (Nat.zero_le 1)
        (PeriodicSobolev.mul (le_rfl : 1 ≤ 1)
          (PeriodicSobolev.toLower hm₁ A) (PeriodicSobolev.toLower hm₂ w)) := by
  apply PeriodicSobolev.ext; apply Lp.ext
  refine (ae_periodicBoxMeasure_iff one_pos).mpr ?_
  have haeA := PeriodicSobolev.evalLift_ae_eq hm₁ A
  have haeW := PeriodicSobolev.evalLift_ae_eq hm₂ w
  have hm1 : 1 ≤ (1 : ℕ) := le_rfl
  have haeM := PeriodicSobolev.evalLift_ae_eq hm1
    (PeriodicSobolev.mul hm1 (PeriodicSobolev.toLower hm₁ A) (PeriodicSobolev.toLower hm₂ w))
  have haeZ := zeroOrderMulCont_ae_eq (PeriodicSobolev.evalLift hm₁ A)
    (PeriodicSobolev.continuous_evalLift hm₁ A) (PeriodicSobolev.periodic_evalLift hm₁ A)
    (PeriodicSobolev.toLower (Nat.zero_le m₂) w)
  filter_upwards [haeZ, haeA, haeW, haeM] with z hz hA hW hM
  have hz0 : z = fun _ : Fin 1 ↦ ((Quotient.out (z 0) : ℝ) : UnitAddCircle) := by
    ext i; rw [Subsingleton.elim i 0]; exact (QuotientAddGroup.out_eq' (z 0)).symm
  have hz_lift : Fourier.unitCircleLift (PeriodicSobolev.periodic_evalLift hm₁ A) z =
      PeriodicSobolev.evalLift hm₁ A (Quotient.out (z 0)) := by
    conv_lhs => rw [hz0, Fourier.unitCircleLift_coe]
  rw [PeriodicSobolev.val_toLower] at hz ⊢
  rw [hz, ← hW, hz_lift, ← hM, PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_toLower,
    PeriodicSobolev.evalLift_toLower]

private lemma integral_unitAddTorus_finOne_eq (g : UnitAddTorus (Fin 1) → ℝ) :
    ∫ z : UnitAddTorus (Fin 1), g z = ∫ x in (0 : ℝ)..1, g (fun _ ↦ (x : UnitAddCircle)) := by
  have h1 : ∫ z : UnitAddTorus (Fin 1), g z = ∫ b : UnitAddCircle, g (fun _ ↦ b) :=
    ((volume_preserving_funUnique (Fin 1) UnitAddCircle).symm.integral_comp' g).symm
  rw [h1, ← UnitAddCircle.intervalIntegral_preimage 0 (fun b : UnitAddCircle ↦ g (fun _ ↦ b)),
    zero_add]

/-- Self-adjointness of `zeroOrderMulCont` in $L^2(\mathbb{S})$. -/
theorem inner_toL2_zeroOrderMulCont_symm (a : ℝ → ℝ) (ha : Continuous a)
    (hper : Function.Periodic a 1) (v w : PeriodicSobolev 1 1 0) :
    ⟪PeriodicSobolev.toL2 (zeroOrderMulCont a ha hper v), PeriodicSobolev.toL2 w⟫_ℝ =
      ⟪PeriodicSobolev.toL2 v, PeriodicSobolev.toL2 (zeroOrderMulCont a ha hper w)⟫_ℝ := by
  simp only [PeriodicSobolev.toL2_apply, L2.inner_def,
    integral_periodicBoxMeasure_real zero_le_one, one_pow, one_mul,
    RCLike.inner_apply, conj_trivial]
  refine integral_congr_ae ?_
  filter_upwards [zeroOrderMulCont_ae_eq a ha hper v,
    zeroOrderMulCont_ae_eq a ha hper w] with z hv hw
  rw [hv, hw]; ring

/-- Pairing `zeroOrderMulCont a ha hper (toLower (Nat.zero_le m₁) u)` against
`toLower (Nat.zero_le m₂) v` reduces to the interval integral of `a * u * v`. -/
theorem inner_toL2_zeroOrderMulCont_evalLift {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (a : ℝ → ℝ) (ha : Continuous a) (hper : Function.Periodic a 1)
    (u : PeriodicSobolev 1 1 m₁) (v : PeriodicSobolev 1 1 m₂) :
    ⟪PeriodicSobolev.toL2
        (zeroOrderMulCont a ha hper (PeriodicSobolev.toLower (Nat.zero_le m₁) u)),
        PeriodicSobolev.toL2 (PeriodicSobolev.toLower (Nat.zero_le m₂) v)⟫_ℝ =
      ∫ x in (0 : ℝ)..1,
        a x * PeriodicSobolev.evalLift hm₁ u x * PeriodicSobolev.evalLift hm₂ v x := by
  simp only [PeriodicSobolev.toL2_apply, L2.inner_def,
    integral_periodicBoxMeasure_real zero_le_one, one_pow, one_mul,
    RCLike.inner_apply, conj_trivial]
  have hae : (fun z : UnitAddTorus (Fin 1) ↦
      (PeriodicSobolev.toLower (Nat.zero_le m₂) v).val z *
        (zeroOrderMulCont a ha hper (PeriodicSobolev.toLower (Nat.zero_le m₁) u)).val z) =ᵐ[volume]
      fun z : UnitAddTorus (Fin 1) ↦
        Fourier.unitCircleLift
          ((hper.mul (PeriodicSobolev.periodic_evalLift hm₁ u)).mul
            (PeriodicSobolev.periodic_evalLift hm₂ v)) z := by
    filter_upwards [zeroOrderMulCont_ae_eq a ha hper (PeriodicSobolev.toLower (Nat.zero_le m₁) u),
      PeriodicSobolev.evalLift_ae_eq hm₁ u,
      PeriodicSobolev.evalLift_ae_eq hm₂ v] with z hz hu hv
    have hz0 : z = fun _ : Fin 1 ↦ ((Quotient.out (z 0) : ℝ) : UnitAddCircle) := by
      ext i; rw [Subsingleton.elim i 0]; exact (QuotientAddGroup.out_eq' (z 0)).symm
    have hz_lift : Fourier.unitCircleLift hper z = a (Quotient.out (z 0)) := by
      conv_lhs => rw [hz0, Fourier.unitCircleLift_coe]
    have hz_prod : Fourier.unitCircleLift
        ((hper.mul (PeriodicSobolev.periodic_evalLift hm₁ u)).mul
          (PeriodicSobolev.periodic_evalLift hm₂ v)) z =
        a (Quotient.out (z 0)) * PeriodicSobolev.evalLift hm₁ u (Quotient.out (z 0)) *
          PeriodicSobolev.evalLift hm₂ v (Quotient.out (z 0)) := by
      conv_lhs => rw [hz0, Fourier.unitCircleLift_coe]
      rfl
    rw [PeriodicSobolev.val_toLower, hz, PeriodicSobolev.val_toLower, ← hu, ← hv,
      hz_lift, hz_prod]
    ring
  rw [integral_congr_ae hae, integral_unitAddTorus_finOne_eq]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [Fourier.unitCircleLift_coe]; rfl

private lemma mFourier_neg_coe_finOne_parts (k : Fin 1 → ℤ) (x : ℝ) :
    (mFourier (-k) (fun _ : Fin 1 ↦ (x : UnitAddCircle))).re =
      Real.cos (2 * Real.pi * (k 0 : ℝ) * x) ∧
    (mFourier (-k) (fun _ : Fin 1 ↦ (x : UnitAddCircle))).im =
      -Real.sin (2 * Real.pi * (k 0 : ℝ) * x) := by
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
  have harg : (2 * Real.pi * Complex.I * ∑ i : Fin 1, (((-k) i : ℤ) : ℂ) * (x : ℂ)) =
      ((-(2 * Real.pi * (k 0 : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.neg_apply,
      Int.cast_neg]
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [Real.cos_neg, Real.sin_neg]
  exact ⟨by ring, by ring⟩

private lemma eq_of_inner_toL2_toLower_eq (p q : PeriodicSobolev 1 1 0)
    (h : ∀ ψ : PeriodicSobolev 1 1 2,
      ⟪PeriodicSobolev.toL2 p,
        PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) ψ)⟫_ℝ =
      ⟪PeriodicSobolev.toL2 q,
        PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) ψ)⟫_ℝ) :
    p = q := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · let f : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * (k 0 : ℝ) * x)
    have hper : Function.Periodic f 1 := fun x ↦ by
      dsimp only [f]
      rw [show 2 * Real.pi * (k 0 : ℝ) * (x + 1) =
          2 * Real.pi * (k 0 : ℝ) * x + (k 0 : ℤ) * (2 * Real.pi) by ring]
      exact Real.cos_add_int_mul_two_pi _ (k 0)
    have hcd : ContDiff ℝ 2 f :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    let ψ : PeriodicSobolev 1 1 2 := PeriodicSobolev.ofContDiff hper hcd
    have hae : ψ.val =ᵐ[volume] fun z : UnitAddTorus (Fin 1) ↦ (mFourier (-k) z).re := by
      filter_upwards [PeriodicSobolev.evalLift_ae_eq (by omega : 1 ≤ 2) ψ] with z hz
      have hz0 : z = fun _ : Fin 1 ↦ ((Quotient.out (z 0) : ℝ) : UnitAddCircle) := by
        ext i; rw [Subsingleton.elim i 0]; exact (QuotientAddGroup.out_eq' (z 0)).symm
      rw [← hz, PeriodicSobolev.evalLift_ofContDiff]
      conv_rhs => rw [hz0]
      exact (mFourier_neg_coe_finOne_parts k (Quotient.out (z 0))).1.symm
    have hpair (r : PeriodicSobolev 1 1 0) :
        ⟪PeriodicSobolev.toL2 r,
          PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) ψ)⟫_ℝ =
          torusCosCoeff r.val k := by
      simp only [PeriodicSobolev.toL2_apply, L2.inner_def,
        integral_periodicBoxMeasure_real zero_le_one, one_pow, one_mul,
        RCLike.inner_apply, conj_trivial, PeriodicSobolev.val_toLower, torusCosCoeff_def,
        smul_eq_mul]
      refine integral_congr_ae ?_
      filter_upwards [hae] with z hzv
      rw [hzv]
    rw [← hpair p, ← hpair q]
    exact h ψ
  · let f : ℝ → ℝ := fun x ↦ -Real.sin (2 * Real.pi * (k 0 : ℝ) * x)
    have hper : Function.Periodic f 1 := fun x ↦ by
      dsimp only [f]
      rw [show 2 * Real.pi * (k 0 : ℝ) * (x + 1) =
          2 * Real.pi * (k 0 : ℝ) * x + (k 0 : ℤ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi]
    have hcd : ContDiff ℝ 2 f :=
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg
    let ψ : PeriodicSobolev 1 1 2 := PeriodicSobolev.ofContDiff hper hcd
    have hae : ψ.val =ᵐ[volume] fun z : UnitAddTorus (Fin 1) ↦ (mFourier (-k) z).im := by
      filter_upwards [PeriodicSobolev.evalLift_ae_eq (by omega : 1 ≤ 2) ψ] with z hz
      have hz0 : z = fun _ : Fin 1 ↦ ((Quotient.out (z 0) : ℝ) : UnitAddCircle) := by
        ext i; rw [Subsingleton.elim i 0]; exact (QuotientAddGroup.out_eq' (z 0)).symm
      rw [← hz, PeriodicSobolev.evalLift_ofContDiff]
      conv_rhs => rw [hz0]
      exact (mFourier_neg_coe_finOne_parts k (Quotient.out (z 0))).2.symm
    have hpair (r : PeriodicSobolev 1 1 0) :
        ⟪PeriodicSobolev.toL2 r,
          PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) ψ)⟫_ℝ =
          torusSinCoeff r.val k := by
      simp only [PeriodicSobolev.toL2_apply, L2.inner_def,
        integral_periodicBoxMeasure_real zero_le_one, one_pow, one_mul,
        RCLike.inner_apply, conj_trivial, PeriodicSobolev.val_toLower, torusSinCoeff_def,
        smul_eq_mul]
      refine integral_congr_ae ?_
      filter_upwards [hae] with z hzv
      rw [hzv]
    rw [← hpair p, ← hpair q]
    exact h ψ

/-- Distributional/strong $H^0$ Leibniz rule: for $A \in H^2(\mathbb{S})$ and
$v \in H^1(\mathbb{S})$, $\partial_x(A v) = (\partial_x A) v + A (\partial_x v)$ in
$H^0(\mathbb{S})$. -/
theorem derivL_mul_eq_zeroOrderMulCont (A : PeriodicSobolev 1 1 2) (v : PeriodicSobolev 1 1 1) :
    PeriodicSobolev.derivL 0
        (PeriodicSobolev.mul (by omega : 1 ≤ 1)
          (PeriodicSobolev.toLower (by omega : 1 ≤ 2) A) v) =
      zeroOrderMulCont
          (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A))
          (PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A))
          (PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A))
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) +
        zeroOrderMulCont
          (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) A)
          (PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 2) A)
          (PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 2) A)
          (PeriodicSobolev.derivL 0 v) := by
  refine eq_of_inner_toL2_toLower_eq _ _ fun ψ ↦ ?_
  let ψ₁ : PeriodicSobolev 1 1 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 2) ψ
  have htoL2_ψ : PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) ψ) =
      PeriodicSobolev.toL2 ψ₁ := by
    rw [PeriodicSobolev.toL2_toLower, PeriodicSobolev.toL2_toLower]
  have hL :
      ⟪PeriodicSobolev.toL2
          (PeriodicSobolev.derivL 0
            (PeriodicSobolev.mul (by omega : 1 ≤ 1)
              (PeriodicSobolev.toLower (by omega : 1 ≤ 2) A) v)),
        PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) ψ)⟫_ℝ =
        -∫ x in (0 : ℝ)..1,
          (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) A x *
            PeriodicSobolev.evalLift (by omega : 1 ≤ 1) v x) *
            PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 ψ) x := by
    rw [htoL2_ψ, PeriodicSobolev.inner_toL2_derivL_eq
        (PeriodicSobolev.mul (by omega : 1 ≤ 1) (PeriodicSobolev.toLower (by omega : 1 ≤ 2) A) v)
        ψ₁]
    have hd : PeriodicSobolev.toL2 (PeriodicSobolev.derivL 0 ψ₁) =
        PeriodicSobolev.toL2 (PeriodicSobolev.derivL 1 ψ) := by
      rw [show PeriodicSobolev.derivL 0 ψ₁ =
          PeriodicSobolev.toLower (by omega : 0 ≤ 1) (PeriodicSobolev.derivL 1 ψ) from
        (PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1) ψ).symm,
        PeriodicSobolev.toL2_toLower]
    rw [hd, PeriodicSobolev.inner_toL2_eq_integral_evalLift (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_toLower]
  have hR1 :
      ⟪PeriodicSobolev.toL2
          (zeroOrderMulCont
            (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A))
            (PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A))
            (PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A))
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v)),
        PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) ψ)⟫_ℝ =
        ∫ x in (0 : ℝ)..1,
          PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A) x *
            PeriodicSobolev.evalLift (by omega : 1 ≤ 1) v x *
            PeriodicSobolev.evalLift (by omega : 1 ≤ 2) ψ x :=
    inner_toL2_zeroOrderMulCont_evalLift (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) _ _ _ v ψ
  have hR2 :
      ⟪PeriodicSobolev.toL2
          (zeroOrderMulCont
            (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) A)
            (PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 2) A)
            (PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 2) A)
            (PeriodicSobolev.derivL 0 v)),
        PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) ψ)⟫_ℝ =
        -∫ x in (0 : ℝ)..1,
          PeriodicSobolev.evalLift (by omega : 1 ≤ 1) v x *
            (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A) x *
              PeriodicSobolev.evalLift (by omega : 1 ≤ 2) ψ x +
             PeriodicSobolev.evalLift (by omega : 1 ≤ 2) A x *
              PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 ψ) x) := by
    rw [inner_toL2_zeroOrderMulCont_symm,
      zeroOrderMulCont_evalLift_toLower (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) A ψ,
      PeriodicSobolev.toL2_toLower, PeriodicSobolev.mul_toLower,
      PeriodicSobolev.inner_toL2_derivL_eq v
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2)
          (PeriodicSobolev.mul (by omega : 1 ≤ 2) A ψ)),
      show PeriodicSobolev.toL2
          (PeriodicSobolev.derivL 0
            (PeriodicSobolev.toLower (by omega : 1 ≤ 2)
              (PeriodicSobolev.mul (by omega : 1 ≤ 2) A ψ))) =
        PeriodicSobolev.toL2
          (PeriodicSobolev.derivL 1 (PeriodicSobolev.mul (by omega : 1 ≤ 2) A ψ)) from by
        rw [← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1)
          (PeriodicSobolev.mul (by omega : 1 ≤ 2) A ψ), PeriodicSobolev.toL2_toLower],
      PeriodicSobolev.derivL_mul (by omega : 1 ≤ 1) A ψ,
      PeriodicSobolev.inner_toL2_eq_integral_evalLift (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [PeriodicSobolev.evalLift_add, PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_mul,
      PeriodicSobolev.evalLift_toLower, PeriodicSobolev.evalLift_toLower]
  rw [map_add, inner_add_left, hL, hR1, hR2]
  have hc1 : Continuous fun x : ℝ ↦
      PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A) x *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 1) v x *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2) ψ x :=
    ((PeriodicSobolev.continuous_evalLift _ _).mul
      (PeriodicSobolev.continuous_evalLift _ _)).mul
      (PeriodicSobolev.continuous_evalLift _ _)
  have hc2 : Continuous fun x : ℝ ↦
      PeriodicSobolev.evalLift (by omega : 1 ≤ 1) v x *
        (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A) x *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) ψ x +
         PeriodicSobolev.evalLift (by omega : 1 ≤ 2) A x *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 ψ) x) :=
    (PeriodicSobolev.continuous_evalLift _ _).mul
      (((PeriodicSobolev.continuous_evalLift _ _).mul
        (PeriodicSobolev.continuous_evalLift _ _)).add
        ((PeriodicSobolev.continuous_evalLift _ _).mul
          (PeriodicSobolev.continuous_evalLift _ _)))
  rw [← sub_eq_add_neg, ← intervalIntegral.integral_sub
      (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

end ZeroOrderMultiplier

/-! ### 4. Momentum, Conserved Energies, Functional $I(u)$, and Nonlocal Operators -/

section FunctionalsAndNonlocal

/-- Momentum $m = (1 - \partial_x^2) u = \Lambda^2 u \in H^1(\mathbb{S})$ for
$u \in H^3(\mathbb{S})$ (`template.tex:154,244`). -/
def momentum (u : PeriodicSobolev 1 1 3) : PeriodicSobolev 1 1 1 :=
  PeriodicSobolev.helmholtzL 1 u

/-- Definitional unfolding of `momentum`. -/
theorem momentum_def (u : PeriodicSobolev 1 1 3) :
    momentum u = PeriodicSobolev.helmholtzL 1 u := by
  rfl

/-- Pointwise evaluation `evalLift 1 (momentum u) x = u(x) - u''(x)`. -/
theorem evalLift_momentum (u : PeriodicSobolev 1 1 3) (x : ℝ) :
    PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum u) x =
      PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x -
        deriv (deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u)) x :=
  PeriodicSobolev.evalLift_helmholtzL (by omega : 1 ≤ 1) u x

/-- Spatial integral of the momentum equals the spatial integral of $u$
(`∫ u'' dx = 0`, `template.tex:362`). -/
theorem integral_evalLift_momentum (u : PeriodicSobolev 1 1 3) :
    ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum u) x =
      ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x := by
  have h1 : PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum u) =
      fun x ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x -
        PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
          (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u)) x := by
    ext x
    rw [momentum_def, PeriodicSobolev.helmholtzL_eq_sub_derivL_comp,
      PeriodicSobolev.evalLift_sub, PeriodicSobolev.evalLift_toLower]
  rw [h1, intervalIntegral.integral_sub
      ((PeriodicSobolev.continuous_evalLift _ u).intervalIntegrable 0 1)
      ((PeriodicSobolev.continuous_evalLift _ _).intervalIntegrable 0 1),
    PeriodicSobolev.integral_evalLift_derivL_eq_zero (by omega : 1 ≤ 1)
      (PeriodicSobolev.derivL 2 u),
    sub_zero]

/-- Conserved functional $\mathcal{H}_1(u) = \int_{\mathbb{S}} u\,dx$ `(3.0.4)`. -/
def conservedH1 {s : ℝ} (_hs : 1 / 2 < s) (u : RealFracSobolev (Fin 1) s) : ℝ :=
  ∫ x in (0 : ℝ)..1, fracEval s u x

theorem conservedH1_def {s : ℝ} (hs : 1 / 2 < s) (u : RealFracSobolev (Fin 1) s) :
    conservedH1 hs u = ∫ x in (0 : ℝ)..1, fracEval s u x := by rfl

/-- Conserved functional $\mathcal{H}_2(u) = \frac{1}{2}\int_{\mathbb{S}}(u^2 + u_x^2)\,dx$
`(3.0.5)` expressed via the squared $H^1(\mathbb{S})$ norm. -/
def conservedH2 (u : PeriodicSobolev 1 1 1) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2

theorem conservedH2_def (u : PeriodicSobolev 1 1 1) :
    conservedH2 u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by rfl

/-- Remarkable functional $I(u)$ `(4.0.4)` (`template.tex:425`) for $u \in H^3(\mathbb{S})$:
$$I(u) = \int_{\mathbb{S}}\left(\frac{u^2+u_x^2}{4} + \frac{u_x^2+u_{xx}^2}{2} +
\frac{u_{xx}^2+u_{xxx}^2}{2}\right)dx.$$ -/
def functionalI (u : PeriodicSobolev 1 1 3) : ℝ :=
  (1 / 4 : ℝ) * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 3) u‖ ^ 2 +
    (1 / 2 : ℝ) * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u)‖ ^ 2 +
    (1 / 2 : ℝ) * ‖PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u)‖ ^ 2

theorem functionalI_def (u : PeriodicSobolev 1 1 3) :
    functionalI u =
      (1 / 4 : ℝ) * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 3) u‖ ^ 2 +
        (1 / 2 : ℝ) *
          ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u)‖ ^ 2 := by rfl

/-- Nonlocal density $f_t(x) = \frac{3pc - b}{2} u^{p-1} u_x^2 + \frac{b}{p+1} u^{p+1}$
`(6.0.1)` (`template.tex:512`) for $u \in H^s(\mathbb{S})$, $s > 3/2$. -/
def nonlocalDensity (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) (x : ℝ) : ℝ :=
  ((3 * (p : ℝ) * c - b) / 2) * (fracEval s u x) ^ (p - 1) *
      (fracEval (s - 1) (fracDeriv hs u) x) ^ 2 +
    (b / ((p : ℝ) + 1)) * (fracEval s u x) ^ (p + 1)

theorem nonlocalDensity_apply (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    nonlocalDensity b c p hs u x =
      ((3 * (p : ℝ) * c - b) / 2) * (fracEval s u x) ^ (p - 1) *
          (fracEval (s - 1) (fracDeriv hs u) x) ^ 2 +
        (b / ((p : ℝ) + 1)) * (fracEval s u x) ^ (p + 1) := by rfl

/-- Inverse Helmholtz applied to the nonlocal density: $\Lambda^{-2} f_t(x)$. -/
def nonlocalInvDensity (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) (x : ℝ) : ℝ :=
  Fourier.unitHelmholtzConv (nonlocalDensity b c p hs u) x

theorem nonlocalInvDensity_apply (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    nonlocalInvDensity b c p hs u x =
      Fourier.unitHelmholtzConv (nonlocalDensity b c p hs u) x := by rfl

/-- Nonlocal flux $F_t(x) = \partial_x \Lambda^{-2} f_t(x)$ `(6.0.2)` (`template.tex:516`). -/
def nonlocalFlux (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) (x : ℝ) : ℝ :=
  Fourier.unitHelmholtzDerivConv (nonlocalDensity b c p hs u) x

theorem nonlocalFlux_apply (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    nonlocalFlux b c p hs u x =
      Fourier.unitHelmholtzDerivConv (nonlocalDensity b c p hs u) x := by rfl

/-- Second nonlocal term $\frac{(p-1)(b - pc)}{2}\Lambda^{-2}(u^{p-2} u_x^3)$ in `(6.0.5)`
(`template.tex:579`), vanishing identically when $p = 1$ or $b = pc$. -/
def nonlocalRemainder (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) (x : ℝ) : ℝ :=
  if p ≤ 1 then 0
  else (((p : ℝ) - 1) * (b - (p : ℝ) * c) / 2) *
    Fourier.unitHelmholtzConv
      (fun y ↦ (fracEval s u y) ^ (p - 2) * (fracEval (s - 1) (fracDeriv hs u) y) ^ 3) x

theorem nonlocalRemainder_apply (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    nonlocalRemainder b c p hs u x =
      if p ≤ 1 then 0
      else (((p : ℝ) - 1) * (b - (p : ℝ) * c) / 2) *
        Fourier.unitHelmholtzConv
          (fun y ↦ (fracEval s u y) ^ (p - 2) * (fracEval (s - 1) (fracDeriv hs u) y) ^ 3) x := by
  rfl

theorem continuous_nonlocalDensity (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) : Continuous (nonlocalDensity b c p hs u) := by
  have hc0 : Continuous (fracEval s u) := continuous_fracEval (by linarith : 1 / 2 < s) u
  have hc1 : Continuous (fracEval (s - 1) (fracDeriv hs u)) :=
    continuous_fracEval (by linarith : 1 / 2 < s - 1) (fracDeriv hs u)
  exact ((continuous_const.mul (hc0.pow _)).mul (hc1.pow 2)).add
    (continuous_const.mul (hc0.pow _))

theorem periodic_nonlocalDensity (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) : Function.Periodic (nonlocalDensity b c p hs u) 1 := by
  intro x
  simp only [nonlocalDensity, periodic_fracEval s u x, periodic_fracEval (s - 1) (fracDeriv hs u) x]

theorem periodic_nonlocalFlux (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) : Function.Periodic (nonlocalFlux b c p hs u) 1 :=
  Fourier.periodic_unitHelmholtzDerivConv _

theorem periodic_nonlocalInvDensity (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) : Function.Periodic (nonlocalInvDensity b c p hs u) 1 :=
  Fourier.periodic_unitHelmholtzConv _

theorem hasDerivAt_nonlocalFlux (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    HasDerivAt (nonlocalFlux b c p hs u)
      (nonlocalInvDensity b c p hs u x - nonlocalDensity b c p hs u x) x :=
  Fourier.hasDerivAt_unitHelmholtzDerivConv
    (continuous_nonlocalDensity b c p hs u) (periodic_nonlocalDensity b c p hs u) x

theorem deriv_nonlocalFlux (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    deriv (nonlocalFlux b c p hs u) x =
      nonlocalInvDensity b c p hs u x - nonlocalDensity b c p hs u x :=
  (hasDerivAt_nonlocalFlux b c p hs u x).deriv

theorem nonlocalDensity_eq_of_isH1 {b c : ℝ} {p : ℕ} (h1 : IsH1 b c p) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    nonlocalDensity b c p hs u x =
      ((3 * c - b) / 2) * (fracEval (s - 1) (fracDeriv hs u) x) ^ 2 +
        (b / 2) * (fracEval s u x) ^ 2 := by
  rcases h1 with ⟨rfl, _, _⟩
  simp only [nonlocalDensity, Nat.cast_one, mul_one, Nat.sub_self, pow_zero]
  ring

theorem nonlocalRemainder_eq_zero_of_isH1 {b c : ℝ} {p : ℕ} (h1 : IsH1 b c p) {s : ℝ}
    (hs : 3 / 2 < s) (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    nonlocalRemainder b c p hs u x = 0 := by
  simp [nonlocalRemainder, h1.1]

theorem nonlocalRemainder_eq_zero_of_isH2 {b c : ℝ} {p : ℕ} (h2 : IsH2 b c p) {s : ℝ}
    (hs : 3 / 2 < s) (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    nonlocalRemainder b c p hs u x = 0 := by
  unfold nonlocalRemainder
  split_ifs
  · rfl
  · rw [h2]; ring

end FunctionalsAndNonlocal

/-! ### 5. Strong, Momentum, and Nonlocal Solution Predicates and Non-Vacuity -/

section SolutionPredicates

/-- Spatial convective term $u^p u_x$ for $u \in H^3(\mathbb{S})$ as an element of
$H^2(\mathbb{S})$. -/
def convTerm (p : ℕ) (u : PeriodicSobolev 1 1 3) : PeriodicSobolev 1 1 2 :=
  PeriodicSobolev.mul (by omega : 1 ≤ 2)
    (PeriodicSobolev.mulPow (by omega : 1 ≤ 2)
      (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u) p)
    (PeriodicSobolev.derivL 2 u)

theorem convTerm_def (p : ℕ) (u : PeriodicSobolev 1 1 3) :
    convTerm p u =
      PeriodicSobolev.mul (by omega : 1 ≤ 2)
        (PeriodicSobolev.mulPow (by omega : 1 ≤ 2)
          (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u) p)
        (PeriodicSobolev.derivL 2 u) := by rfl

/-- Spatial quadratic term $u^{p-1} u_x u_{xx}$ for $u \in H^3(\mathbb{S})$ as an element of
$H^1(\mathbb{S})$. -/
def quadTerm (p : ℕ) (u : PeriodicSobolev 1 1 3) : PeriodicSobolev 1 1 1 :=
  PeriodicSobolev.mul (by omega : 1 ≤ 1)
    (PeriodicSobolev.mul (by omega : 1 ≤ 1)
      (PeriodicSobolev.mulPow (by omega : 1 ≤ 1)
        (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u) (p - 1))
      (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u)))
    (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u))

theorem quadTerm_def (p : ℕ) (u : PeriodicSobolev 1 1 3) :
    quadTerm p u =
      PeriodicSobolev.mul (by omega : 1 ≤ 1)
        (PeriodicSobolev.mul (by omega : 1 ≤ 1)
          (PeriodicSobolev.mulPow (by omega : 1 ≤ 1)
            (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u) (p - 1))
          (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u)))
        (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u)) := by rfl

/-- Dispersive term $c u^p u_{xxx}$ for $u \in H^3(\mathbb{S})$ as an element of
$H^0(\mathbb{S})$. -/
def dispTerm (c : ℝ) (p : ℕ) (u : PeriodicSobolev 1 1 3) : PeriodicSobolev 1 1 0 :=
  zeroOrderMulCont
    (fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x ^ p)
    (continuous_const.mul ((PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 3) u).pow p))
    (fun x ↦ by
      dsimp only
      rw [PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 3) u x])
    (PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u)))

theorem dispTerm_def (c : ℝ) (p : ℕ) (u : PeriodicSobolev 1 1 3) :
    dispTerm c p u =
      zeroOrderMulCont
        (fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x ^ p)
        (continuous_const.mul ((PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 3) u).pow p))
        (fun x ↦ by
          dsimp only
          rw [PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 3) u x])
        (PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u))) := by
  rfl

/-- Strong solution $u \in C^0(J, H^3(\mathbb{S})) \cap C^1(J, H^2(\mathbb{S}))$ of the
generalized Camassa–Holm equation `(1.0.1)` (`template.tex:119`):
$$u_t - u_{txx} + (b+c) u^p u_x = b u^{p-1} u_x u_{xx} + c u^p u_{xxx}.$$ -/
def IsStrongSolutionOn (b c : ℝ) (p : ℕ) (J : Set ℝ) (u : ℝ → PeriodicSobolev 1 1 3) : Prop :=
  ContinuousOn u J ∧
    ∃ ut : ℝ → PeriodicSobolev 1 1 2,
      ContinuousOn ut J ∧
        (∀ t ∈ J,
          HasDerivWithinAt (fun τ ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u τ))
            (ut t) J t) ∧
        (∀ t ∈ J,
          PeriodicSobolev.helmholtzL 0 (ut t) +
              (b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p (u t)) =
            b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p (u t)) +
              dispTerm c p (u t))

theorem isStrongSolutionOn_iff (b c : ℝ) (p : ℕ) (J : Set ℝ)
    (u : ℝ → PeriodicSobolev 1 1 3) :
    IsStrongSolutionOn b c p J u ↔
      ContinuousOn u J ∧
        ∃ ut : ℝ → PeriodicSobolev 1 1 2,
          ContinuousOn ut J ∧
            (∀ t ∈ J,
              HasDerivWithinAt (fun τ ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u τ))
                (ut t) J t) ∧
            (∀ t ∈ J,
              PeriodicSobolev.helmholtzL 0 (ut t) +
                  (b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p (u t)) =
                b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p (u t)) +
                  dispTerm c p (u t)) := by rfl

/-- Strong solution of the $0$-equation `(2.2.1)` (`p = 1, b = 0`, `template.tex:194`). -/
def IsZeroEqSolutionOn (c : ℝ) (J : Set ℝ) (u : ℝ → PeriodicSobolev 1 1 3) : Prop :=
  IsStrongSolutionOn 0 c 1 J u

/-- Reformulation of `IsZeroEqSolutionOn` displaying the reduced `(2.2.1)` equation explicitly. -/
theorem isZeroEqSolutionOn_iff (c : ℝ) (J : Set ℝ) (u : ℝ → PeriodicSobolev 1 1 3) :
    IsZeroEqSolutionOn c J u ↔
      ContinuousOn u J ∧
        ∃ ut : ℝ → PeriodicSobolev 1 1 2,
          ContinuousOn ut J ∧
            (∀ t ∈ J,
              HasDerivWithinAt (fun τ ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u τ))
                (ut t) J t) ∧
            (∀ t ∈ J,
              PeriodicSobolev.helmholtzL 0 (ut t) +
                  c • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 (u t)) =
                dispTerm c 1 (u t)) := by
  simp only [IsZeroEqSolutionOn, IsStrongSolutionOn, zero_add, zero_smul]

/-- Momentum transport solution $u \in C^0(J, H^3(\mathbb{S})) \cap C^1(J, H^2(\mathbb{S}))$
satisfying `(3.0.1)` (`template.tex:246`): $m_t + c u^p m_x + b u^{p-1} u_x m = 0$. -/
def IsMomentumSolutionOn (b c : ℝ) (p : ℕ) (J : Set ℝ) (u : ℝ → PeriodicSobolev 1 1 3) :
    Prop :=
  ContinuousOn u J ∧
    ∃ ut : ℝ → PeriodicSobolev 1 1 2,
      ContinuousOn ut J ∧
        (∀ t ∈ J,
          HasDerivWithinAt (fun τ ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u τ))
            (ut t) J t) ∧
        (∀ t ∈ J,
          PeriodicSobolev.helmholtzL 0 (ut t) +
              zeroOrderMulCont
                (fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x ^ p)
                (continuous_const.mul
                  ((PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 3) (u t)).pow p))
                (fun x ↦ by
                  dsimp only
                  rw [PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 3) (u t) x])
                (PeriodicSobolev.derivL 0 (momentum (u t))) +
              b • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
                (PeriodicSobolev.mul (by omega : 1 ≤ 1)
                  (PeriodicSobolev.mul (by omega : 1 ≤ 1)
                    (PeriodicSobolev.mulPow (by omega : 1 ≤ 1)
                      (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u t)) (p - 1))
                    (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u t))))
                  (momentum (u t))) = 0)

theorem isMomentumSolutionOn_iff (b c : ℝ) (p : ℕ) (J : Set ℝ)
    (u : ℝ → PeriodicSobolev 1 1 3) :
    IsMomentumSolutionOn b c p J u ↔
      ContinuousOn u J ∧
        ∃ ut : ℝ → PeriodicSobolev 1 1 2,
          ContinuousOn ut J ∧
            (∀ t ∈ J,
              HasDerivWithinAt (fun τ ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u τ))
                (ut t) J t) ∧
            (∀ t ∈ J,
              PeriodicSobolev.helmholtzL 0 (ut t) +
                  zeroOrderMulCont
                    (fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x ^ p)
                    (continuous_const.mul
                      ((PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 3) (u t)).pow p))
                    (fun x ↦ by
                      dsimp only
                      rw [PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 3) (u t) x])
                    (PeriodicSobolev.derivL 0 (momentum (u t))) +
                  b • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
                    (PeriodicSobolev.mul (by omega : 1 ≤ 1)
                      (PeriodicSobolev.mul (by omega : 1 ≤ 1)
                        (PeriodicSobolev.mulPow (by omega : 1 ≤ 1)
                          (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u t)) (p - 1))
                        (PeriodicSobolev.toLower (by omega : 1 ≤ 2)
                          (PeriodicSobolev.derivL 2 (u t))))
                      (momentum (u t))) = 0) := by rfl

/-- Solution $u \in C^0(J, H^s(\mathbb{S})) \cap C^1(J, H^{s-1}(\mathbb{S}))$ ($s > 3/2$) of
the nonlocal equation `(6.0.5)` (`template.tex:579`). -/
def IsNonlocalSolutionOn (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s) (J : Set ℝ)
    (u : ℝ → RealFracSobolev (Fin 1) s) : Prop :=
  ContinuousOn u J ∧
    ∃ ut : ℝ → RealFracSobolev (Fin 1) (s - 1),
      ContinuousOn ut J ∧
        (∀ t ∈ J,
          HasDerivWithinAt
            (fun τ ↦ RealFracSobolev.toLower (by linarith : s - 1 ≤ s) (u τ)) (ut t) J t) ∧
        (∀ t ∈ J, ∀ x : ℝ,
          fracEval (s - 1) (ut t) x +
            c * (fracEval s (u t) x) ^ p * fracEval (s - 1) (fracDeriv hs (u t)) x =
            -nonlocalFlux b c p hs (u t) x - nonlocalRemainder b c p hs (u t) x)

theorem isNonlocalSolutionOn_iff (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s) (J : Set ℝ)
    (u : ℝ → RealFracSobolev (Fin 1) s) :
    IsNonlocalSolutionOn b c p hs J u ↔
      ContinuousOn u J ∧
        ∃ ut : ℝ → RealFracSobolev (Fin 1) (s - 1),
          ContinuousOn ut J ∧
            (∀ t ∈ J,
              HasDerivWithinAt
                (fun τ ↦ RealFracSobolev.toLower (by linarith : s - 1 ≤ s) (u τ)) (ut t) J t) ∧
            (∀ t ∈ J, ∀ x : ℝ,
              fracEval (s - 1) (ut t) x +
                c * (fracEval s (u t) x) ^ p * fracEval (s - 1) (fracDeriv hs (u t)) x =
                -nonlocalFlux b c p hs (u t) x - nonlocalRemainder b c p hs (u t) x) := by rfl

/-- Non-vacuity: every constant function $u(t, x) \equiv \alpha$ is a global strong solution of
`(1.0.1)` for all parameters `(b, c, p)`. -/
theorem const_isStrongSolutionOn (b c : ℝ) (p : ℕ) (α : ℝ) (J : Set ℝ) :
    IsStrongSolutionOn b c p J (fun _ ↦ PeriodicSobolev.const 3 α) := by
  refine ⟨continuousOn_const, fun _ ↦ 0, continuousOn_const, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · simpa using hasDerivWithinAt_const t J
      (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (PeriodicSobolev.const 3 α))
  · have hd : PeriodicSobolev.derivL 2 (PeriodicSobolev.const 3 α) = 0 :=
      PeriodicSobolev.derivL_const 2 α
    simp [convTerm, quadTerm, dispTerm, hd, PeriodicSobolev.mul_zero, zeroOrderMulCont_zero]

end SolutionPredicates

end Papers.arxiv_2202_07110

