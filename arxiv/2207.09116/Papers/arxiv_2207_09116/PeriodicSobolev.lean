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

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2207_09116.SpacetimeCalculus
public import TauCeti.Analysis.Calculus.PeriodicDeriv
public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Lp
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Real-Valued Circle Sobolev Spaces, Fourier Truncations, and Integration by Parts

Real-valued subspace `IsRealValued` of `TauCeti.CircleSobolev s ℂ`, orthogonal Fourier
projections `projN`, finite-dimensional trigonometric polynomial Galerkin subspaces
`trigPolySubmodule`, periodic $C^1$/$C^2$ constructors, Parseval identities on `[c, c + P]`,
and circle integration by parts for `arXiv:2207.09116v1`.

## Main declarations

- `Papers.arxiv_2207_09116.IsRealValued`,
  `Papers.arxiv_2207_09116.realToContinuousMap`,
  `Papers.arxiv_2207_09116.circleEmbedConst`,
  `Papers.arxiv_2207_09116.norm_ofContinuousMap_le_of_le`,
  `Papers.arxiv_2207_09116.circleSobolevOne_of_contDiff`,
  `Papers.arxiv_2207_09116.circleSobolevTwo_of_contDiff`.
- `Papers.arxiv_2207_09116.projN`,
  `Papers.arxiv_2207_09116.norm_inclusion_sub_projN_le`,
  `Papers.arxiv_2207_09116.trigPolySubmodule`,
  `Papers.arxiv_2207_09116.finiteDimensional_trigPolySubmodule`,
  `Papers.arxiv_2207_09116.trigPolyToSobolev`.
- `Papers.arxiv_2207_09116.realInner`,
  `Papers.arxiv_2207_09116.circleIntegral_eq_mul_realInner`,
  `Papers.arxiv_2207_09116.integral_periodic_mul_deriv_self`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open Complex Filter MeasureTheory Set TauCeti
open scoped ContDiff Real Topology

/-! ### 1. Real-Valued Circle Sobolev Elements and Continuous Representatives -/

section RealCircleSobolev

/-- A `CircleSobolev s ℂ` element is real-valued when its Fourier coefficients satisfy the
conjugate-symmetry condition `a.coeff (-n) = star (a.coeff n)`. -/
def IsRealValued {s : ℝ} (a : CircleSobolev s ℂ) : Prop :=
  ∀ n : ℤ, a.coeff (-n) = star (a.coeff n)

theorem isRealValued_def {s : ℝ} (a : CircleSobolev s ℂ) :
    IsRealValued a ↔ ∀ n : ℤ, a.coeff (-n) = star (a.coeff n) := Iff.rfl

theorem isRealValued_zero (s : ℝ) : IsRealValued (0 : CircleSobolev s ℂ) := fun n ↦ by simp

theorem isRealValued_add {s : ℝ} {a b : CircleSobolev s ℂ}
    (ha : IsRealValued a) (hb : IsRealValued b) : IsRealValued (a + b) := fun n ↦ by
  simp only [CircleSobolev.coeff_add, Pi.add_apply, star_add, ha n, hb n]

theorem isRealValued_neg {s : ℝ} {a : CircleSobolev s ℂ} (ha : IsRealValued a) :
    IsRealValued (-a) := fun n ↦ by
  simp only [CircleSobolev.coeff_neg, Pi.neg_apply, star_neg, ha n]

theorem isRealValued_sub {s : ℝ} {a b : CircleSobolev s ℂ}
    (ha : IsRealValued a) (hb : IsRealValued b) : IsRealValued (a - b) := fun n ↦ by
  simp only [CircleSobolev.coeff_sub, Pi.sub_apply, star_sub, ha n, hb n]

theorem isRealValued_real_smul {s : ℝ} (r : ℝ) {a : CircleSobolev s ℂ} (ha : IsRealValued a) :
    IsRealValued (r • a) := fun n ↦ by
  simp only [CircleSobolev.coeff_real_smul, Pi.smul_apply, real_smul, star_mul',
    RCLike.star_def, Complex.conj_ofReal, ha n]

theorem isRealValued_inclusion {s t : ℝ} (h : t ≤ s) {a : CircleSobolev s ℂ}
    (ha : IsRealValued a) : IsRealValued (CircleSobolev.inclusion h a) := fun n ↦ by
  simpa only [CircleSobolev.coeff_inclusion] using ha n

theorem isRealValued_derivative (P : ℝ) [Fact (0 < P)] {s t : ℝ} (h : s + 1 ≤ t)
    {a : CircleSobolev t ℂ} (ha : IsRealValued a) :
    IsRealValued (CircleSobolev.derivative P h a) := fun n ↦ by
  simp only [CircleSobolev.coeff_derivative, smul_eq_mul, Int.cast_neg]
  rw [ha n, star_mul']
  have hstar : star (2 * (π : ℂ) * I * (n : ℂ) / (P : ℂ)) =
      2 * (π : ℂ) * I * -(n : ℂ) / (P : ℂ) := by
    simp only [star_div₀, star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_I,
      map_intCast, map_ofNat]
    ring
  rw [hstar, mul_comm]

/-- A real-valued continuous loop on `AddCircle P` produces an `IsRealValued` element in `H⁰`. -/
theorem isRealValued_ofContinuousMap (P : ℝ) [Fact (0 < P)] (f : C(AddCircle P, ℂ))
    (hf : ∀ x : AddCircle P, (f x).im = 0) :
    IsRealValued (CircleSobolev.ofContinuousMap P f) := by
  intro n
  rw [CircleSobolev.coeff_ofContinuousMap, CircleSobolev.coeff_ofContinuousMap]
  have hf_star : (fun x : AddCircle P ↦ star (f x)) = f := funext fun x ↦ by
    apply Complex.ext
    · simp
    · simp [hf x]
  have hconj : fourierCoeff (fun x : AddCircle P ↦ star (f x)) (-n) =
      star (fourierCoeff f n) := by
    rw [fourierCoeff, fourierCoeff, RCLike.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, map_mul, fourier_neg, neg_neg, Complex.conj_conj]
  rw [hf_star] at hconj
  exact hconj

/-- The real continuous representative on `ℝ` of `a : CircleSobolev s ℂ` (`1 / 2 < s`). -/
def realToContinuousMap (P : ℝ) [Fact (0 < P)] {s : ℝ} (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) (t : ℝ) : ℝ :=
  (CircleSobolev.toContinuousMap P hs a (t : AddCircle P)).re

theorem realToContinuousMap_def (P : ℝ) [Fact (0 < P)] {s : ℝ} (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) (t : ℝ) :
    realToContinuousMap P hs a t =
      (CircleSobolev.toContinuousMap P hs a (t : AddCircle P)).re := rfl

theorem toContinuousMap_im_eq_zero_of_isRealValued (P : ℝ) [Fact (0 < P)] {s : ℝ}
    (hs : 1 / 2 < s) {a : CircleSobolev s ℂ} (ha : IsRealValued a) (x : AddCircle P) :
    (CircleSobolev.toContinuousMap P hs a x).im = 0 := by
  have hsum := CircleSobolev.hasSum_toContinuousMap P hs a
  have hev := hsum.mapL (ContinuousMap.evalCLM ℂ x)
  have hsum_val : HasSum (fun n : ℤ ↦ fourier n x * a.coeff n)
      (CircleSobolev.toContinuousMap P hs a x) := by
    simpa [ContinuousMap.smul_apply', smul_eq_mul] using hev
  have hstar_sum : HasSum (fun n : ℤ ↦ star (fourier n x * a.coeff n))
      (star (CircleSobolev.toContinuousMap P hs a x)) := by
    simpa [RCLike.star_def] using Complex.conjCLE.toContinuousLinearMap.hasSum hsum_val
  have hneg_sum : HasSum (fun n : ℤ ↦ fourier (-n) x * a.coeff (-n))
      (CircleSobolev.toContinuousMap P hs a x) := (Equiv.neg ℤ).hasSum_iff.mpr hsum_val
  have heq : (fun n : ℤ ↦ star (fourier n x * a.coeff n)) =
      fun n : ℤ ↦ fourier (-n) x * a.coeff (-n) := funext fun n ↦ by
    simp only [star_mul', fourier_neg, ha n, mul_comm, RCLike.star_def]
  rw [heq] at hstar_sum
  have hself : star (CircleSobolev.toContinuousMap P hs a x) =
      CircleSobolev.toContinuousMap P hs a x := hstar_sum.unique hneg_sum
  have him := congrArg Complex.im hself
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

theorem toContinuousMap_eq_ofReal_realToContinuousMap (P : ℝ) [Fact (0 < P)] {s : ℝ}
    (hs : 1 / 2 < s) {a : CircleSobolev s ℂ} (ha : IsRealValued a) (t : ℝ) :
    CircleSobolev.toContinuousMap P hs a (t : AddCircle P) =
      (realToContinuousMap P hs a t : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [toContinuousMap_im_eq_zero_of_isRealValued P hs ha]

theorem realToContinuousMap_inclusion (P : ℝ) [Fact (0 < P)] {s t : ℝ} (ht : 1 / 2 < t)
    (hts : t ≤ s) (a : CircleSobolev s ℂ) (τ : ℝ) :
    realToContinuousMap P ht (CircleSobolev.inclusion hts a) τ =
      realToContinuousMap P (ht.trans_le hts) a τ := by
  simp only [realToContinuousMap_def, CircleSobolev.toContinuousMap_inclusion]

theorem isRealValued_mul (s : ℝ) [Fact (1 / 2 < s)] {a b : CircleSobolev s ℂ}
    (ha : IsRealValued a) (hb : IsRealValued b) : IsRealValued (a * b) := by
  have hPF : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hs : (1 : ℝ) / 2 < s := Fact.out
  intro n
  rw [← CircleSobolev.fourierCoeff_toContinuousMap 1 hs (a * b) (-n),
    ← CircleSobolev.fourierCoeff_toContinuousMap 1 hs (a * b) n]
  have him : ∀ x : AddCircle (1 : ℝ), (CircleSobolev.toContinuousMap 1 hs (a * b) x).im = 0 := by
    intro x
    rw [CircleSobolev.toContinuousMap_mul, ContinuousMap.mul_apply, Complex.mul_im,
      toContinuousMap_im_eq_zero_of_isRealValued 1 hs ha x,
      toContinuousMap_im_eq_zero_of_isRealValued 1 hs hb x]
    ring
  have hreal := isRealValued_ofContinuousMap 1 (CircleSobolev.toContinuousMap 1 hs (a * b)) him
  simpa only [CircleSobolev.coeff_ofContinuousMap] using hreal n

theorem realToContinuousMap_periodic (P : ℝ) [Fact (0 < P)] {s : ℝ} (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) : Function.Periodic (realToContinuousMap P hs a) P := fun t ↦ by
  simp only [realToContinuousMap_def, AddCircle.coe_add_period]

theorem continuous_realToContinuousMap (P : ℝ) [Fact (0 < P)] {s : ℝ} (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) : Continuous (realToContinuousMap P hs a) :=
  Complex.continuous_re.comp
    ((CircleSobolev.toContinuousMap P hs a).continuous.comp (AddCircle.continuous_mk' P))

theorem realToContinuousMap_zero (P : ℝ) [Fact (0 < P)] {s : ℝ} (hs : 1 / 2 < s) (t : ℝ) :
    realToContinuousMap P hs 0 t = 0 := by
  simp [realToContinuousMap_def]

theorem realToContinuousMap_add (P : ℝ) [Fact (0 < P)] {s : ℝ} (hs : 1 / 2 < s)
    (a b : CircleSobolev s ℂ) (t : ℝ) :
    realToContinuousMap P hs (a + b) t =
      realToContinuousMap P hs a t + realToContinuousMap P hs b t := by
  simp [realToContinuousMap_def]

theorem realToContinuousMap_sub (P : ℝ) [Fact (0 < P)] {s : ℝ} (hs : 1 / 2 < s)
    (a b : CircleSobolev s ℂ) (t : ℝ) :
    realToContinuousMap P hs (a - b) t =
      realToContinuousMap P hs a t - realToContinuousMap P hs b t := by
  simp [realToContinuousMap_def]

theorem realToContinuousMap_smul (P : ℝ) [Fact (0 < P)] {s : ℝ} (hs : 1 / 2 < s)
    (c : ℝ) (a : CircleSobolev s ℂ) (t : ℝ) :
    realToContinuousMap P hs (c • a) t = c * realToContinuousMap P hs a t := by
  simp [realToContinuousMap_def]

theorem hasDerivAt_realToContinuousMap (P : ℝ) [Fact (0 < P)] {s t : ℝ} (hs : 1 / 2 < s)
    (hst : s + 1 ≤ t) (a : CircleSobolev t ℂ) (τ : ℝ) :
    HasDerivAt (realToContinuousMap P (by linarith) a)
      (realToContinuousMap P hs (CircleSobolev.derivative P hst a) τ) τ := by
  have hC := CircleSobolev.hasDerivAt_toContinuousMap P hs hst a τ
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hC

theorem contDiff_one_realToContinuousMap (P : ℝ) [Fact (0 < P)] (a : CircleSobolev 2 ℂ) :
    ContDiff ℝ 1 (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) a) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun τ ↦ (hasDerivAt_realToContinuousMap P (by norm_num)
      (show (1 : ℝ) + 1 ≤ 2 by norm_num) a τ).differentiableAt, ?_⟩
  have hderiv : deriv (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) a) =
      realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1)
        (CircleSobolev.derivative P (by norm_num) a) := funext fun τ ↦
    (hasDerivAt_realToContinuousMap P (by norm_num) (by norm_num) a τ).deriv
  rw [hderiv]
  exact continuous_realToContinuousMap P (by norm_num) _

/-- Circle Sobolev embedding constant $K_s = \sqrt{\sum_{n \in \mathbb{Z}} (1 + |n|)^{-2s}}$. -/
def circleEmbedConst (s : ℝ) : ℝ :=
  Real.sqrt (∑' n : ℤ, CircleSobolev.weight (-(2 * s)) n)

theorem circleEmbedConst_nonneg (s : ℝ) : 0 ≤ circleEmbedConst s := Real.sqrt_nonneg _

theorem abs_realToContinuousMap_le (P : ℝ) [Fact (0 < P)] {s : ℝ} (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) (τ : ℝ) :
    |realToContinuousMap P hs a τ| ≤ circleEmbedConst s * ‖a‖ := by
  calc |realToContinuousMap P hs a τ|
      ≤ ‖CircleSobolev.toContinuousMap P hs a (τ : AddCircle P)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖CircleSobolev.toContinuousMap P hs a‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ circleEmbedConst s * ‖a‖ := CircleSobolev.norm_toContinuousMap_le P hs a

/-- Real continuous loop lift from a $P$-periodic continuous function `f : ℝ → ℝ`. -/
def periodicRealToCircleC {P : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hper : Function.Periodic f P) : C(AddCircle P, ℂ) where
  toFun x := (hper.lift x : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (continuous_coinduced_dom.mpr hf)

@[simp]
theorem periodicRealToCircleC_coe {P : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hper : Function.Periodic f P) (t : ℝ) :
    periodicRealToCircleC hf hper (t : AddCircle P) = (f t : ℂ) := by
  simp [periodicRealToCircleC, Function.Periodic.lift_coe]

/-- Norm bound on `CircleSobolev.ofContinuousMap P f` from a uniform pointwise bound on `f`. -/
theorem norm_ofContinuousMap_le_of_le (P : ℝ) [Fact (0 < P)] (f : C(AddCircle P, ℂ)) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x : AddCircle P, ‖f x‖ ≤ M) :
    ‖CircleSobolev.ofContinuousMap P f‖ ≤ M := by
  have htoLp : CircleSobolev.toLpₗᵢ P (CircleSobolev.ofContinuousMap P f) =
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f := by
    refine (CircleSobolev.toLpₗᵢ P).symm.injective ?_
    apply CircleSobolev.ext
    funext n
    rw [LinearIsometryEquiv.symm_apply_apply, CircleSobolev.coeff_toLpₗᵢ_symm,
      CircleSobolev.coeff_ofContinuousMap, fourierCoeff_toLp]
  have hAe : ∀ᵐ x ∂AddCircle.haarAddCircle (T := P),
      ‖CircleSobolev.toLpₗᵢ P (CircleSobolev.ofContinuousMap P f) x‖ ≤ M := by
    rw [htoLp]
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := AddCircle.haarAddCircle)
      (𝕜 := ℂ) f] with x hx
    rw [hx]
    exact hf x
  calc ‖CircleSobolev.ofContinuousMap P f‖
      = ‖CircleSobolev.toLpₗᵢ P (CircleSobolev.ofContinuousMap P f)‖ :=
        ((CircleSobolev.toLpₗᵢ P).norm_map _).symm
    _ ≤ (measureUnivNNReal (AddCircle.haarAddCircle (T := P)) : ℝ) ^
          (2 : ENNReal).toReal⁻¹ * M :=
        Lp.norm_le_of_ae_bound hM hAe
    _ = M := by simp [measureUnivNNReal]

/-- Any real $P$-periodic $C^1$ function defines an `IsRealValued` element of
`CircleSobolev 1 ℂ` with explicit `H¹` norm bound from sup bounds `M0, M1`. -/
theorem circleSobolevOne_of_contDiff (P : ℝ) [Fact (0 < P)] {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f P) {M0 M1 : ℝ}
    (hM0_nn : 0 ≤ M0) (hM1_nn : 0 ≤ M1)
    (hM0 : ∀ t : ℝ, |f t| ≤ M0) (hM1 : ∀ t : ℝ, |deriv f t| ≤ M1) :
    ∃ a : CircleSobolev 1 ℂ, IsRealValued a ∧
      CircleSobolev.toContinuousMap P (by norm_num) a =
        periodicRealToCircleC hf.continuous hper ∧
      (∀ t : ℝ, realToContinuousMap P (by norm_num) a t = f t) ∧
      CircleSobolev.derivative P (by norm_num) a =
        CircleSobolev.ofContinuousMap P
          (periodicRealToCircleC (hf.continuous_deriv le_rfl) (Function.Periodic.deriv hper)) ∧
      ‖a‖ ^ 2 ≤ 2 * M0 ^ 2 + 2 * (P / (2 * π)) ^ 2 * M1 ^ 2 := by
  let F := periodicRealToCircleC hf.continuous hper
  let G := periodicRealToCircleC (hf.continuous_deriv le_rfl) (Function.Periodic.deriv hper)
  have hFG : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ F (y : AddCircle P)) (G (x : AddCircle P)) x := by
    intro x
    have hd : HasDerivAt f (deriv f x) x := (hf.differentiable one_ne_zero x).hasDerivAt
    have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd
    simpa [F, G, Function.comp_def] using hcomp
  obtain ⟨a, ha_eq, had⟩ := CircleSobolev.exists_toContinuousMap_eq_and_derivative_eq P F G hFG
  have hreal : IsRealValued a := by
    intro n
    rw [← CircleSobolev.fourierCoeff_toContinuousMap P (by norm_num) a (-n),
      ← CircleSobolev.fourierCoeff_toContinuousMap P (by norm_num) a n, ha_eq]
    have hF_real := isRealValued_ofContinuousMap P F fun x ↦ by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      simp [F]
    simpa only [CircleSobolev.coeff_ofContinuousMap] using hF_real n
  have hbound : ‖a‖ ^ 2 ≤ 2 * M0 ^ 2 + 2 * (P / (2 * π)) ^ 2 * M1 ^ 2 := by
    have hns := CircleSobolev.norm_sq_le_of_derivative P (show (0 : ℝ) + 1 = 1 by norm_num) a
    have hinc_eq : CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) a =
        CircleSobolev.ofContinuousMap P F := by
      rw [← CircleSobolev.ofContinuousMap_toContinuousMap P (by norm_num) a, ha_eq]
    have hnormF : ‖CircleSobolev.ofContinuousMap P F‖ ≤ M0 := by
      refine norm_ofContinuousMap_le_of_le P F hM0_nn fun x ↦ ?_
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      simpa [F] using hM0 t
    have hnormG : ‖CircleSobolev.ofContinuousMap P G‖ ≤ M1 := by
      refine norm_ofContinuousMap_le_of_le P G hM1_nn fun x ↦ ?_
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      simpa [G] using hM1 t
    rw [hinc_eq, had] at hns
    have hsqF := pow_le_pow_left₀ (norm_nonneg _) hnormF 2
    have hsqG := pow_le_pow_left₀ (norm_nonneg _) hnormG 2
    nlinarith [show 0 ≤ 2 * (P / (2 * π)) ^ 2 by positivity]
  refine ⟨a, hreal, ha_eq, fun t ↦ ?_, had, hbound⟩
  simp [realToContinuousMap_def, ha_eq, F]

/-- Any real $P$-periodic $C^2$ function defines an `IsRealValued` element of
`CircleSobolev 2 ℂ` with `H¹` and `H²` derivative identities and explicit `H²` norm bound. -/
theorem circleSobolevTwo_of_contDiff (P : ℝ) [Fact (0 < P)] {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f P) {M0 M1 M2 : ℝ}
    (hM0_nn : 0 ≤ M0) (hM1_nn : 0 ≤ M1) (hM2_nn : 0 ≤ M2)
    (hM0 : ∀ t : ℝ, |f t| ≤ M0) (hM1 : ∀ t : ℝ, |deriv f t| ≤ M1)
    (hM2 : ∀ t : ℝ, |iteratedDeriv 2 f t| ≤ M2) :
    ∃ a : CircleSobolev 2 ℂ, IsRealValued a ∧
      (∀ t : ℝ, realToContinuousMap P (by norm_num) a t = f t) ∧
      (∀ t : ℝ, realToContinuousMap P (by norm_num)
        (CircleSobolev.derivative P (s := 1) (by norm_num) a) t = deriv f t) ∧
      ‖a‖ ^ 2 ≤ 4 * M0 ^ 2 + 8 * (P / (2 * π)) ^ 2 * M1 ^ 2 +
        4 * (P / (2 * π)) ^ 4 * M2 ^ 2 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hdf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have h2_eq : ∀ t : ℝ, deriv (deriv f) t = iteratedDeriv 2 f t := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  obtain ⟨a1, ha1_real, _, ha1_eq, ha1_d, ha1_norm⟩ :=
    circleSobolevOne_of_contDiff P hf1 hper hM0_nn hM1_nn hM0 hM1
  obtain ⟨b1, _, hb1_C, _, _, hb1_norm⟩ :=
    circleSobolevOne_of_contDiff P hdf1 (Function.Periodic.deriv hper) hM1_nn hM2_nn hM1
      (fun t ↦ by simpa only [h2_eq] using hM2 t)
  have ha1_d_eq : CircleSobolev.derivative P (show (0 : ℝ) + 1 ≤ 1 by norm_num) a1 =
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) b1 := by
    rw [ha1_d, ← hb1_C, CircleSobolev.ofContinuousMap_toContinuousMap]
  have hb1_coeff : ∀ n : ℤ, b1.coeff n = ((2 * π * I * n / P : ℂ) • a1.coeff n) := by
    intro n
    have hcoeff := congrArg (fun z : CircleSobolev 0 ℂ ↦ z.coeff n) ha1_d_eq
    simpa only [CircleSobolev.coeff_derivative, CircleSobolev.coeff_inclusion] using hcoeff.symm
  obtain ⟨a2_raw, ha2_inc, ha2_d⟩ :=
    CircleSobolev.exists_inclusion_eq_and_derivative_eq P a1 b1 hb1_coeff
  let a2 : CircleSobolev 2 ℂ :=
    ⟨a2_raw.coeff, by
      simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using a2_raw.memℓp_weight_smul_coeff⟩
  have ha2_real : IsRealValued a2 := fun n ↦ by
    simpa only [← ha2_inc, CircleSobolev.coeff_inclusion] using ha1_real n
  have ha2_ns := CircleSobolev.norm_sq_le_of_derivative P (show (1 : ℝ) + 1 = 2 by norm_num) a2
  have ha2_inc2 : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a2 = a1 := by
    apply CircleSobolev.ext
    simpa [a2] using congrArg CircleSobolev.coeff ha2_inc
  have ha2_d2 : CircleSobolev.derivative P (show (1 : ℝ) + 1 ≤ 2 by norm_num) a2 = b1 := by
    apply CircleSobolev.ext
    funext n
    have hcoeff := congrArg (fun z : CircleSobolev 1 ℂ ↦ z.coeff n) ha2_d
    simpa only [CircleSobolev.coeff_derivative, a2] using hcoeff
  rw [ha2_inc2, ha2_d2] at ha2_ns
  have hP2_nn : 0 ≤ (P / (2 * π)) ^ 2 := by positivity
  refine ⟨a2, ha2_real, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · rw [← realToContinuousMap_inclusion P (by norm_num) (show (1 : ℝ) ≤ 2 by norm_num) a2 t,
      ha2_inc2]
    exact ha1_eq t
  · rw [ha2_d2, realToContinuousMap_def, hb1_C, periodicRealToCircleC_coe, Complex.ofReal_re]
  · calc ‖a2‖ ^ 2
        ≤ 2 * ‖a1‖ ^ 2 + 2 * (P / (2 * π)) ^ 2 * ‖b1‖ ^ 2 := ha2_ns
      _ ≤ 2 * (2 * M0 ^ 2 + 2 * (P / (2 * π)) ^ 2 * M1 ^ 2) +
            2 * (P / (2 * π)) ^ 2 * (2 * M1 ^ 2 + 2 * (P / (2 * π)) ^ 2 * M2 ^ 2) := by
          gcongr
      _ = 4 * M0 ^ 2 + 8 * (P / (2 * π)) ^ 2 * M1 ^ 2 +
            4 * (P / (2 * π)) ^ 4 * M2 ^ 2 := by ring

end RealCircleSobolev

/-! ### 2. Orthogonal Fourier Projection and Finite-Dimensional Galerkin Subspaces -/

section FourierProjection

theorem weight_mul_ite_le {s : ℝ} (N : ℕ) (a : CircleSobolev s ℂ) (n : ℤ) :
    CircleSobolev.weight s n * ‖if |n| ≤ (N : ℤ) then a.coeff n else 0‖ ≤
      1 * (CircleSobolev.weight s n * ‖a.coeff n‖) := by
  rw [one_mul]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, mul_zero]
    exact mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg _)

/-- Orthogonal Fourier projection onto frequencies `|n| ≤ N` on `CircleSobolev s ℂ`. -/
def projN (s : ℝ) (N : ℕ) : CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun a :=
        ⟨fun n ↦ if |n| ≤ (N : ℤ) then a.coeff n else 0,
          CircleSobolev.memℓp_of_forall_le (C := 1) (a := a) (weight_mul_ite_le N a)⟩
      map_add' a b := CircleSobolev.ext (funext fun n ↦ by
        dsimp; simp only [CircleSobolev.coeff_add, Pi.add_apply]; split_ifs <;> simp)
      map_smul' c a := CircleSobolev.ext (funext fun n ↦ by
        dsimp; simp only [CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp) }
    1
    fun a ↦ CircleSobolev.norm_le_of_forall_le fun n ↦ weight_mul_ite_le N a n

@[simp]
theorem coeff_projN (s : ℝ) (N : ℕ) (a : CircleSobolev s ℂ) (n : ℤ) :
    (projN s N a).coeff n = if |n| ≤ (N : ℤ) then a.coeff n else 0 := by
  simp [projN]

theorem norm_projN_le (s : ℝ) (N : ℕ) (a : CircleSobolev s ℂ) : ‖projN s N a‖ ≤ ‖a‖ := by
  simpa using CircleSobolev.norm_le_of_forall_le (a := a) (b := projN s N a) (C := 1) fun n ↦ by
    simpa [coeff_projN] using weight_mul_ite_le N a n

theorem isRealValued_projN {s : ℝ} (N : ℕ) {a : CircleSobolev s ℂ} (ha : IsRealValued a) :
    IsRealValued (projN s N a) := fun n ↦ by
  simp only [coeff_projN, abs_neg]
  split_ifs
  · exact ha n
  · simp

theorem inclusion_projN {s t : ℝ} (h : t ≤ s) (N : ℕ) (a : CircleSobolev s ℂ) :
    CircleSobolev.inclusion h (projN s N a) = projN t N (CircleSobolev.inclusion h a) :=
  CircleSobolev.ext (funext fun n ↦ by simp only [CircleSobolev.coeff_inclusion, coeff_projN])

theorem derivative_projN (P : ℝ) [Fact (0 < P)] {s t : ℝ} (h : s + 1 ≤ t) (N : ℕ)
    (a : CircleSobolev t ℂ) :
    CircleSobolev.derivative P h (projN t N a) =
      projN s N (CircleSobolev.derivative P h a) :=
  CircleSobolev.ext (funext fun n ↦ by
    simp only [CircleSobolev.coeff_derivative, coeff_projN]
    split_ifs <;> simp)

theorem inner_projN_left (s : ℝ) (N : ℕ) (a b : CircleSobolev s ℂ) :
    inner ℂ (projN s N a) b = inner ℂ a (projN s N b) := by
  have h1 := CircleSobolev.inner_eq_tsum (projN s N a) b
  have h2 := CircleSobolev.inner_eq_tsum a (projN s N b)
  rw [h1, h2]
  refine tsum_congr fun n ↦ ?_
  simp only [coeff_projN]
  split_ifs <;> simp

theorem inner_projN_eq_self {s : ℝ} (N : ℕ) (a b : CircleSobolev s ℂ)
    (hb : ∀ n : ℤ, (N : ℤ) < |n| → b.coeff n = 0) :
    inner ℂ (projN s N a) b = inner ℂ a b := by
  rw [inner_projN_left]
  congr 1
  apply CircleSobolev.ext
  funext n
  simp only [coeff_projN]
  split_ifs with hn
  · rfl
  · exact (hb n (lt_of_not_ge hn)).symm

/-- High-frequency tail decay `(I - P_N)` from `H^s` to `H^r` (`r ≤ s`). -/
theorem norm_inclusion_sub_projN_le {r s : ℝ} (hrs : r ≤ s) (N : ℕ) (a : CircleSobolev s ℂ) :
    ‖CircleSobolev.inclusion hrs (a - projN s N a)‖ ≤
      (1 + (N : ℝ)) ^ (r - s) * ‖a‖ := by
  refine CircleSobolev.norm_le_of_forall_le fun n ↦ ?_
  simp only [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_sub, Pi.sub_apply, coeff_projN]
  by_cases hn : |n| ≤ (N : ℤ)
  · simp only [hn, ↓reduceIte, sub_self, norm_zero, mul_zero]
    exact mul_nonneg (by positivity)
      (mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg _))
  · simp only [hn, ↓reduceIte, sub_zero]
    have hN : (N : ℝ) ≤ |(n : ℝ)| := by
      have hgt : (N : ℤ) < |n| := lt_of_not_ge hn
      rw [← Int.cast_abs]
      exact_mod_cast hgt.le
    have hw : CircleSobolev.weight r n =
        CircleSobolev.weight (r - s) n * CircleSobolev.weight s n := by
      rw [← CircleSobolev.weight_add, sub_add_cancel]
    rw [hw, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (CircleSobolev.weight_le_of_le_abs (sub_nonpos.mpr hrs) hN)
      (mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg _))

theorem tendsto_projN (s : ℝ) (a : CircleSobolev s ℂ) :
    Tendsto (fun N : ℕ ↦ projN s N a) atTop (𝓝 a) := by
  refine CircleSobolev.tendsto_of_tendsto_coeff
    (bound := fun n ↦ (CircleSobolev.weight s n * ‖a.coeff n‖) ^ 2)
    (CircleSobolev.hasSum_sq_weight_mul_norm_coeff a).summable (fun n ↦ ?_) ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n.natAbs] with N hN
    have hn : |n| ≤ (N : ℤ) := by
      rw [← Int.natCast_natAbs n]
      exact Int.ofNat_le.mpr hN
    simp [coeff_projN, hn]
  · refine Eventually.of_forall fun N n ↦ ?_
    simp only [coeff_projN]
    split_ifs
    · simp only [sub_self, norm_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      positivity
    · simp only [zero_sub, norm_neg, le_rfl]

/-- Real submodule of real-valued Fourier polynomials of degree at most `N` in `H⁰`. -/
def trigPolySubmodule (N : ℕ) : Submodule ℝ (CircleSobolev 0 ℂ) where
  carrier := {a : CircleSobolev 0 ℂ | IsRealValued a ∧ ∀ n : ℤ, (N : ℤ) < |n| → a.coeff n = 0}
  zero_mem' := ⟨isRealValued_zero 0, fun _ _ ↦ rfl⟩
  add_mem' ha hb := ⟨isRealValued_add ha.1 hb.1, fun n hn ↦ by
    simp [ha.2 n hn, hb.2 n hn]⟩
  smul_mem' r a ha := ⟨isRealValued_real_smul r ha.1, fun n hn ↦ by
    simp [ha.2 n hn]⟩

theorem mem_trigPolySubmodule_iff (N : ℕ) (a : CircleSobolev 0 ℂ) :
    a ∈ trigPolySubmodule N ↔ IsRealValued a ∧ ∀ n : ℤ, (N : ℤ) < |n| → a.coeff n = 0 := Iff.rfl

theorem finiteDimensional_trigPolySubmodule (N : ℕ) :
    FiniteDimensional ℝ (trigPolySubmodule N) := by
  let L : trigPolySubmodule N →ₗ[ℝ] (Icc (-(N : ℤ)) (N : ℤ) → ℂ) :=
    { toFun a k := (a : CircleSobolev 0 ℂ).coeff k.1
      map_add' _ _ := rfl
      map_smul' r a := by
        ext k
        simp only [SetLike.val_smul, CircleSobolev.coeff_real_smul, Pi.smul_apply, real_smul,
          RingHom.id_apply] }
  have hinj : Function.Injective L := by
    intro a b hab
    apply Subtype.ext
    apply CircleSobolev.ext
    funext n
    by_cases hn : |n| ≤ (N : ℤ)
    · have hmem : n ∈ Icc (-(N : ℤ)) (N : ℤ) := abs_le.mp hn
      exact congrFun hab ⟨n, hmem⟩
    · have hgt : (N : ℤ) < |n| := lt_of_not_ge hn
      rw [a.2.2 n hgt, b.2.2 n hgt]
  exact Module.Finite.of_injective L hinj

theorem weight_trigPoly_le (s : ℝ) (N : ℕ) (v : trigPolySubmodule N) (n : ℤ) :
    CircleSobolev.weight s n * ‖(v : CircleSobolev 0 ℂ).coeff n‖ ≤
      max ((1 + (N : ℝ)) ^ s) 1 *
        (CircleSobolev.weight 0 n * ‖(v : CircleSobolev 0 ℂ).coeff n‖) := by
  by_cases hn : |n| ≤ (N : ℤ)
  · have hle : CircleSobolev.weight s n ≤ max ((1 + (N : ℝ)) ^ s) 1 := by
      rcases le_total s 0 with hs | hs
      · exact (CircleSobolev.weight_le_weight hs n).trans (by simp)
      · have h1 : (1 + |(n : ℝ)|) ≤ 1 + (N : ℝ) := by
          have hna : |(n : ℝ)| ≤ (N : ℝ) := by
            rw [← Int.cast_abs]
            exact_mod_cast hn
          linarith
        rw [CircleSobolev.weight_def]
        exact (Real.rpow_le_rpow (by positivity) h1 hs).trans (le_max_left _ _)
    calc CircleSobolev.weight s n * ‖(v : CircleSobolev 0 ℂ).coeff n‖
        ≤ max ((1 + (N : ℝ)) ^ s) 1 * ‖(v : CircleSobolev 0 ℂ).coeff n‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = max ((1 + (N : ℝ)) ^ s) 1 *
            (CircleSobolev.weight 0 n * ‖(v : CircleSobolev 0 ℂ).coeff n‖) := by simp
  · rw [v.2.2 n (lt_of_not_ge hn), norm_zero, mul_zero]
    exact mul_nonneg (by positivity)
      (mul_nonneg (CircleSobolev.weight_nonneg 0 n) le_rfl)

/-- Lift an element of `trigPolySubmodule N` into `CircleSobolev s ℂ` as an `ℝ`-linear map. -/
def trigPolyToSobolev (s : ℝ) (N : ℕ) : trigPolySubmodule N →L[ℝ] CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun v :=
        ⟨(v : CircleSobolev 0 ℂ).coeff,
          CircleSobolev.memℓp_of_forall_le (s := 0) (t := s)
            (C := max ((1 + (N : ℝ)) ^ s) 1) (a := (v : CircleSobolev 0 ℂ))
            (weight_trigPoly_le s N v)⟩
      map_add' _ _ := CircleSobolev.ext rfl
      map_smul' r a := CircleSobolev.ext (funext fun n ↦ by
        dsimp; simp only [CircleSobolev.coeff_real_smul, Pi.smul_apply]) }
    (max ((1 + (N : ℝ)) ^ s) 1)
    fun v ↦ CircleSobolev.norm_le_of_forall_le (weight_trigPoly_le s N v)

@[simp]
theorem coeff_trigPolyToSobolev (s : ℝ) (N : ℕ) (v : trigPolySubmodule N) (n : ℤ) :
    (trigPolyToSobolev s N v).coeff n = (v : CircleSobolev 0 ℂ).coeff n := by
  simp [trigPolyToSobolev]

theorem isRealValued_trigPolyToSobolev (s : ℝ) (N : ℕ) (v : trigPolySubmodule N) :
    IsRealValued (trigPolyToSobolev s N v) := fun n ↦ by
  simp only [coeff_trigPolyToSobolev]
  exact v.2.1 n

theorem inclusion_trigPolyToSobolev {r s : ℝ} (hrs : r ≤ s) (N : ℕ) (v : trigPolySubmodule N) :
    CircleSobolev.inclusion hrs (trigPolyToSobolev s N v) = trigPolyToSobolev r N v :=
  CircleSobolev.ext (funext fun n ↦ by simp)

/-- Project an `IsRealValued` element of `CircleSobolev 0 ℂ` into `trigPolySubmodule N`. -/
def projToTrigPoly (N : ℕ) (a : CircleSobolev 0 ℂ) (ha : IsRealValued a) :
    trigPolySubmodule N :=
  ⟨projN 0 N a, isRealValued_projN N ha, fun n hn ↦ by
    simp [coeff_projN, not_le.mpr hn]⟩

@[simp]
theorem coe_projToTrigPoly (N : ℕ) (a : CircleSobolev 0 ℂ) (ha : IsRealValued a) :
    (projToTrigPoly N a ha : CircleSobolev 0 ℂ) = projN 0 N a := rfl

end FourierProjection

/-! ### 3. Real Inner Product, Parseval on `[c, c + P]`, and Integration by Parts -/

section RealInnerAndIBP

/-- Real $L^2$ inner product on `CircleSobolev 0 ℂ`. -/
def realInner (a b : CircleSobolev 0 ℂ) : ℝ := (inner ℂ a b).re

theorem realInner_symm (a b : CircleSobolev 0 ℂ) :
    realInner a b = realInner b a := by
  rw [realInner, realInner, ← inner_conj_symm a b, Complex.conj_re]

theorem realInner_self (a : CircleSobolev 0 ℂ) : realInner a a = ‖a‖ ^ 2 := by
  rw [realInner, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem abs_realInner_le (a b : CircleSobolev 0 ℂ) : |realInner a b| ≤ ‖a‖ * ‖b‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm a b)

theorem realInner_add_left (a b c : CircleSobolev 0 ℂ) :
    realInner (a + b) c = realInner a c + realInner b c := by
  simp [realInner, inner_add_left]

theorem realInner_add_right (a b c : CircleSobolev 0 ℂ) :
    realInner a (b + c) = realInner a b + realInner a c := by
  simp [realInner, inner_add_right]

theorem realInner_smul_left (r : ℝ) (a b : CircleSobolev 0 ℂ) :
    realInner (r • a) b = r * realInner a b := by
  simp [realInner, ← Complex.coe_smul, inner_smul_left]

theorem realInner_smul_right (r : ℝ) (a b : CircleSobolev 0 ℂ) :
    realInner a (r • b) = r * realInner a b := by
  simp [realInner, ← Complex.coe_smul, inner_smul_right]

theorem realInner_projN_left (N : ℕ) (a b : CircleSobolev 0 ℂ) :
    realInner (projN 0 N a) b = realInner a (projN 0 N b) := by
  rw [realInner, inner_projN_left, realInner]

/-- Parseval identity on `[c, c + P]`: the interval $L^2$ inner product of two $P$-periodic real
continuous functions equals `P` times the `realInner` of their `CircleSobolev.ofContinuousMap`
classes. -/
theorem circleIntegral_eq_mul_realInner (P : ℝ) [hP : Fact (0 < P)] (c : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hper_f : Function.Periodic f P) (hper_g : Function.Periodic g P) :
    ∫ t in c..c + P, f t * g t =
      P * realInner (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hf hper_f))
        (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hg hper_g)) := by
  let F := periodicRealToCircleC hf hper_f
  let G := periodicRealToCircleC hg hper_g
  let a := CircleSobolev.ofContinuousMap P F
  let b := CircleSobolev.ofContinuousMap P G
  have ha_lp : CircleSobolev.toLpₗᵢ P a = ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F := by
    refine (CircleSobolev.toLpₗᵢ P).symm.injective ?_
    apply CircleSobolev.ext; funext n
    rw [LinearIsometryEquiv.symm_apply_apply, CircleSobolev.coeff_toLpₗᵢ_symm,
      CircleSobolev.coeff_ofContinuousMap, fourierCoeff_toLp]
  have hb_lp : CircleSobolev.toLpₗᵢ P b = ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ G := by
    refine (CircleSobolev.toLpₗᵢ P).symm.injective ?_
    apply CircleSobolev.ext; funext n
    rw [LinearIsometryEquiv.symm_apply_apply, CircleSobolev.coeff_toLpₗᵢ_symm,
      CircleSobolev.coeff_ofContinuousMap, fourierCoeff_toLp]
  have hinner : inner ℂ a b = ∫ x : AddCircle P, star (F x) * G x ∂AddCircle.haarAddCircle := by
    rw [← (CircleSobolev.toLpₗᵢ P).inner_map_map a b, ha_lp, hb_lp, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := AddCircle.haarAddCircle) (𝕜 := ℂ) F,
      ContinuousMap.coeFn_toLp (p := 2) (μ := AddCircle.haarAddCircle) (𝕜 := ℂ) G] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, mul_comm, RCLike.star_def]
  have hhaar : (∫ x : AddCircle P, star (F x) * G x ∂AddCircle.haarAddCircle) =
      (P⁻¹ : ℝ) • ∫ t in c..c + P, ((f t * g t : ℝ) : ℂ) := by
    rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage P c
      (fun x ↦ star (F x) * G x)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [F, G]
  have hreal_int : ∫ t in c..c + P, ((f t * g t : ℝ) : ℂ) =
      ((∫ t in c..c + P, f t * g t : ℝ) : ℂ) := intervalIntegral.integral_ofReal
  rw [realInner, hinner, hhaar, hreal_int, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [Complex.ofReal_re]
  field_simp [hP.out.ne']

/-- Periodic integration by parts on `[c, c + P]`: if `q, w, w' : ℝ → ℝ` are $P$-periodic with
`HasDerivAt q (q' t) t` and `HasDerivAt w (w' t) t`, and continuous derivatives `q', w'`, then
`∫ t in c..c + P, q t * (w' t * w t) = -(1 / 2) * ∫ t in c..c + P, q' t * w t ^ 2`. -/
theorem integral_periodic_mul_deriv_self {P : ℝ} (c : ℝ) {q q' w w' : ℝ → ℝ}
    (hq_per : Function.Periodic q P) (hw_per : Function.Periodic w P)
    (hq' : Continuous q') (hw' : Continuous w')
    (hdq : ∀ t : ℝ, HasDerivAt q (q' t) t) (hdw : ∀ t : ℝ, HasDerivAt w (w' t) t) :
    ∫ t in c..c + P, q t * (w' t * w t) = -(1 / 2) * ∫ t in c..c + P, q' t * w t ^ 2 := by
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun t ↦ (hdq t).continuousAt
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hdw t).continuousAt
  have hderiv : ∀ t : ℝ, HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (q τ * w τ ^ 2))
      ((1 / 2 : ℝ) * (q' t * w t ^ 2) + q t * (w' t * w t)) t := fun t ↦ by
    have hsq : HasDerivAt (fun τ ↦ w τ ^ 2) (2 * w t * w' t) t := by
      have hmul := (hdw t).mul (hdw t)
      have heq : (fun τ ↦ w τ * w τ) = fun τ ↦ w τ ^ 2 := funext fun τ ↦ (sq (w τ)).symm
      change HasDerivAt (fun τ ↦ w τ * w τ) (w' t * w t + w t * w' t) t at hmul
      rw [heq] at hmul
      exact hmul.congr_deriv (by ring)
    have hmul : HasDerivAt (fun τ ↦ q τ * w τ ^ 2)
        (q' t * w t ^ 2 + q t * (2 * w t * w' t)) t := (hdq t).mul hsq
    refine (hmul.const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
  have hcont_deriv : Continuous fun t ↦ (1 / 2 : ℝ) * (q' t * w t ^ 2) + q t * (w' t * w t) :=
    (continuous_const.mul (hq'.mul (hw_cont.pow 2))).add (hq_cont.mul (hw'.mul hw_cont))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c) (b := c + P)
    (fun t _ ↦ hderiv t) (hcont_deriv.intervalIntegrable c (c + P))
  have hper_end : (1 / 2 : ℝ) * (q (c + P) * w (c + P) ^ 2) -
      (1 / 2 : ℝ) * (q c * w c ^ 2) = 0 := by
    rw [hq_per c, hw_per c, sub_self]
  rw [hper_end] at hftc
  have hi1 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * (q' t * w t ^ 2)) volume c (c + P) :=
    (continuous_const.mul (hq'.mul (hw_cont.pow 2))).intervalIntegrable c (c + P)
  have hi2 : IntervalIntegrable (fun t ↦ q t * (w' t * w t)) volume c (c + P) :=
    (hq_cont.mul (hw'.mul hw_cont)).intervalIntegrable c (c + P)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hftc
  linarith

end RealInnerAndIBP

end Papers.arxiv_2207_09116

end
