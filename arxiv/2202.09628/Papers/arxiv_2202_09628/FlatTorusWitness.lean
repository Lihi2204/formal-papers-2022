module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bailleul, H. Eulry, T. Robert,
   "Variational methods for some singular stochastic elliptic PDEs", arXiv:2202.09628v1,
   https://arxiv.org/abs/2202.09628. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.TorusHeatKernel
public import Papers.arxiv_2202_09628.Defs
public import Papers.arxiv_2202_09628.FlatTorusSobolev

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Flat 2-Torus Witnesses for Singular Stochastic Elliptic PDEs (`arXiv:2202.09628v1`)

Concrete unconditional witnesses for the elliptic heat-kernel operator, compact-resolvent
operator, and spatial white noise interfaces of `Papers.arxiv_2202_09628.Defs` on
`UnitAddTorus.FlatRiemannian 2` (using the canonical carrier and $H^1(\mathbb{T}^2)$ space from
`Papers.arxiv_2202_09628.FlatTorusSobolev`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `flatTorusHeatKernel`, `flatTorusGaussConst₁`, `flatTorusGaussConst₂`, `flatTorusGaussConst₂_pos`,
  `flatTorusResolvent`: shifted heat kernel $e^{-t} p_t^{\mathbb{T}^2}(x - y)$ with 2D Gaussian
  bounds on $(0, 1]$, semigroup identity, and spectral resolvent $(-\Delta + 1 + \lambda)^{-1}$.
- `flatTorusEllipticOp`, `flatTorusInvertibleOp`, `flatTorus_energy_infiniteDimensional`,
  `flatTorus_lp2_infiniteDimensional`, `exists_isRiemannianWhiteNoise`,
  `exists_isRiemannianWhiteNoise_flatTorus2`.
-/

public section

noncomputable section

open Bundle Complex Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
  UnitAddTorus WithLp
open TauCeti.UnitAddTorus (integral_mFourier mFourierCoeff_eq_integral_volume)
open scoped ComplexConjugate ENNReal InnerProductSpace Manifold NNReal Real

namespace Papers.arxiv_2202_09628

private abbrev T2 := UnitAddTorus (Fin 2)
private abbrev ℓ2Z2 := lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2
private abbrev torusVol : Measure T2 := volume
private abbrev flatTorusVol : Measure FlatTorus2 :=
  TauCeti.riemannianVolume flatTorus2Model FlatTorus2
private abbrev ofCLp2 := Complex.ofRealCLM.compLpL 2 torusVol
private abbrev reCLp2 := Complex.reCLM.compLpL 2 torusVol
private abbrev h1Sqrt (k : Fin 2 → ℤ) : ℝ := Real.sqrt (torusH1Weight k)

/-! ### 1. Shifted periodic heat kernel on `FlatTorus2` -/

section ShiftedHeatKernel

/-- Shifted periodic heat kernel $p_t(x, y) = e^{-t} p_t^{\mathbb{T}^2}(x - y)$ for $t > 0$
(and $0$ for $t \le 0$) on `FlatTorus2`. -/
def flatTorusHeatKernel (t : ℝ) (x y : FlatTorus2) : ℝ :=
  if 0 < t then
    Real.exp (-t) * UnitAddTorus.torusHeatKernel 2 t (flatTorus2ToTorus x - flatTorus2ToTorus y)
  else 0

/-- Definitional characterization of `flatTorusHeatKernel`. -/
theorem flatTorusHeatKernel_def (t : ℝ) (x y : FlatTorus2) :
    flatTorusHeatKernel t x y = if 0 < t then
      Real.exp (-t) * UnitAddTorus.torusHeatKernel 2 t (flatTorus2ToTorus x - flatTorus2ToTorus y)
    else 0 := by rfl

private abbrev intVec2 (m : Fin 2 → ℤ) : EuclideanSpace ℝ (Fin 2) := toLp 2 (fun i ↦ (m i : ℝ))
private theorem norm_intVec2_sq (m : Fin 2 → ℤ) : ‖intVec2 m‖ ^ 2 = ∑ i : Fin 2, (m i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
private theorem summable_exp_neg_mul_norm_intVec2_sq {c : ℝ} (hc : 0 < c) :
    Summable fun m : Fin 2 → ℤ ↦ Real.exp (-c * ‖intVec2 m‖ ^ 2) := by
  let A : ℝ := max 1 (8 * Real.pi ^ 2 / c) ^ 2
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun m ↦ ?_)
    ((summable_torusH1Weight_rpow_neg (α := 2) one_lt_two).mul_left A)
  have h1 : torusH1Weight m ≤ max 1 (8 * Real.pi ^ 2 / c) * (1 + (c / 2) * ‖intVec2 m‖ ^ 2) := by
    rw [torusH1Weight_def, ← norm_intVec2_sq]
    have hpi : 4 * Real.pi ^ 2 ≤ max 1 (8 * Real.pi ^ 2 / c) * (c / 2) :=
      (by field_simp; ring : 4 * Real.pi ^ 2 = 8 * Real.pi ^ 2 / c * (c / 2)).le.trans
        (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) _) (by positivity))
    nlinarith [le_max_left (1 : ℝ) (8 * Real.pi ^ 2 / c), sq_nonneg ‖intVec2 m‖]
  have h2 : (1 + (c / 2) * ‖intVec2 m‖ ^ 2) ^ 2 ≤ Real.exp (c * ‖intVec2 m‖ ^ 2) := by
    have h := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ((c / 2) * ‖intVec2 m‖ ^ 2)) 2
    rw [add_comm, ← Real.exp_nat_mul] at h; exact h.trans_eq (by congr 1; push_cast; ring)
  rw [Real.rpow_neg (torusH1Weight_pos m).le, Real.rpow_two, ← div_eq_mul_inv,
    le_div_iff₀ (sq_pos_of_pos (torusH1Weight_pos m)), neg_mul, Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
  exact (pow_le_pow_left₀ (torusH1Weight_pos m).le h1 2).trans <| by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
private theorem heatKernel_euclid2_apply (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.heatKernel t v = (4 * Real.pi * t)⁻¹ * Real.exp (-‖v‖ ^ 2 / (4 * t)) := by
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
  simp only [Nat.cast_ofNat, show -(2 : ℝ) / 2 = -1 by ring, Real.rpow_neg_one]
private theorem summable_heatKernel_add_intVec2 {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Summable fun m : Fin 2 → ℤ ↦ TauCeti.heatKernel t (x + intVec2 m) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ (TauCeti.heatKernel_pos ht _).le) (fun m ↦ ?_)
    ((summable_exp_neg_mul_norm_intVec2_sq (c := (8 * t)⁻¹) (by positivity)).mul_left
      (2 ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) *
        Real.exp (‖x‖ ^ 2 / (4 * t)) * (4 * Real.pi * (2 * t))⁻¹))
  have h := TauCeti.heatKernel_add_le ht (intVec2 m) x
  rw [add_comm, heatKernel_euclid2_apply (2 * t)] at h
  exact h.trans_eq (by
    rw [show -‖intVec2 m‖ ^ 2 / (4 * (2 * t)) = -(8 * t)⁻¹ * ‖intVec2 m‖ ^ 2 by
      rw [div_eq_mul_inv]; ring]; ring)
private theorem measurable_torusHeatKernel_ite :
    Measurable fun p : ℝ × T2 ↦ if 0 < p.1 then UnitAddTorus.torusHeatKernel 2 p.1 p.2 else 0 := by
  refine measurable_of_tendsto_metrizable (f := fun N p ↦ if 0 < p.1 then
      ∑ k ∈ intBox N, Real.exp (-4 * Real.pi ^ 2 * p.1 * ∑ i : Fin 2, (k i : ℝ) ^ 2) *
        (mFourier k p.2).re else 0)
    (fun N ↦ Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (Continuous.measurable <| by fun_prop) measurable_const)
    (tendsto_pi_nhds.2 fun p ↦ ?_)
  by_cases hp : 0 < p.1
  · simp only [hp, ite_true]
    let ev : C(T2, ℂ) →L[ℝ] ℝ := Complex.reCLM.comp
      ((ContinuousMap.evalCLM ℂ p.2).restrictScalars ℝ)
    refine (((UnitAddTorus.hasSum_torusHeatKernel_mFourier (n := 2) hp).map ev ev.continuous).comp
      tendsto_intBox_atTop).congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    change ((Real.exp (-4 * Real.pi ^ 2 * p.1 * ∑ i : Fin 2, (k i : ℝ) ^ 2) : ℂ) *
      mFourier k p.2).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · simp [hp]

/-- Joint Borel measurability of `(t, x, y) ↦ flatTorusHeatKernel t x y`. -/
theorem flatTorusHeatKernel_measurable :
    Measurable (fun p : (ℝ × FlatTorus2) × FlatTorus2 ↦ flatTorusHeatKernel p.1.1 p.1.2 p.2) := by
  rw [show (fun p : (ℝ × FlatTorus2) × FlatTorus2 ↦ flatTorusHeatKernel p.1.1 p.1.2 p.2) =
      fun p ↦ Real.exp (-p.1.1) * (if 0 < p.1.1 then UnitAddTorus.torusHeatKernel 2 p.1.1
        (flatTorus2ToTorus p.1.2 - flatTorus2ToTorus p.2) else 0) from
    funext fun p ↦ by simp only [flatTorusHeatKernel_def]; split_ifs <;> simp]
  exact (Real.continuous_exp.comp (continuous_fst.comp continuous_fst).neg).measurable.mul
    (measurable_torusHeatKernel_ite.comp ((measurable_fst.comp measurable_fst).prodMk
      ((continuous_flatTorus2ToTorus.comp (continuous_snd.comp continuous_fst)).sub
        (continuous_flatTorus2ToTorus.comp continuous_snd)).measurable))

/-- Strict positivity of `flatTorusHeatKernel` for `t > 0`. -/
theorem flatTorusHeatKernel_pos {t : ℝ} (ht : 0 < t) (x y : FlatTorus2) :
    0 < flatTorusHeatKernel t x y := by
  rw [flatTorusHeatKernel_def, ite_eq_left_iff.2 fun h ↦ (h ht).elim]
  exact mul_pos (Real.exp_pos _) (UnitAddTorus.torusHeatKernel_pos ht _)

/-- Spatial symmetry of `flatTorusHeatKernel` for `t > 0`. -/
theorem flatTorusHeatKernel_symm {t : ℝ} (ht : 0 < t) (x y : FlatTorus2) :
    flatTorusHeatKernel t x y = flatTorusHeatKernel t y x := by
  simp only [flatTorusHeatKernel_def, ht, ite_true]
  rw [← neg_sub (flatTorus2ToTorus y) (flatTorus2ToTorus x), UnitAddTorus.torusHeatKernel_neg]

/-- Continuity of `x ↦ flatTorusHeatKernel t x y` for fixed `t > 0` and `y`. -/
theorem flatTorusHeatKernel_continuous_left {t : ℝ} (ht : 0 < t) (y : FlatTorus2) :
    Continuous (fun x ↦ flatTorusHeatKernel t x y) := by
  rw [show (fun x ↦ flatTorusHeatKernel t x y) = fun x ↦ Real.exp (-t) *
      UnitAddTorus.torusHeatKernel 2 t (flatTorus2ToTorus x - flatTorus2ToTorus y) from
      funext fun _ ↦ by simp [flatTorusHeatKernel_def, ht]]
  exact continuous_const.mul ((UnitAddTorus.continuous_torusHeatKernel ht).comp
    (continuous_flatTorus2ToTorus.sub continuous_const))

/-- Exact mass identity $\int_{\mathrm{FlatTorus2}} p_t(x, y)\,dy = e^{-t}$ for $t > 0$. -/
theorem flatTorusHeatKernel_integral_eq {t : ℝ} (ht : 0 < t) (x : FlatTorus2) :
    ∫ y, flatTorusHeatKernel t x y ∂(TauCeti.riemannianVolume flatTorus2Model FlatTorus2) =
      Real.exp (-t) := by
  rw [show (fun y : FlatTorus2 ↦ flatTorusHeatKernel t x y) = fun y ↦ Real.exp (-t) *
        UnitAddTorus.torusHeatKernel 2 t (flatTorus2ToTorus x - flatTorus2ToTorus y) from
      funext fun _ ↦ by simp [flatTorusHeatKernel_def, ht],
    measurePreserving_flatTorus2ToTorus.integral_comp measurableEmbedding_flatTorus2ToTorus
      (fun z : T2 ↦ Real.exp (-t) * UnitAddTorus.torusHeatKernel 2 t (flatTorus2ToTorus x - z)),
    integral_const_mul, integral_congr_ae (ae_of_all _ fun z ↦ by
      change UnitAddTorus.torusHeatKernel 2 t (flatTorus2ToTorus x - z) =
        UnitAddTorus.torusHeatKernel 2 t (z - flatTorus2ToTorus x)
      rw [← neg_sub z (flatTorus2ToTorus x), UnitAddTorus.torusHeatKernel_neg]),
    integral_sub_right_eq_self (UnitAddTorus.torusHeatKernel 2 t) (flatTorus2ToTorus x),
    UnitAddTorus.integral_torusHeatKernel ht, mul_one]

/-- Exponential decay bound $\int_{\mathrm{FlatTorus2}} p_t(x, y)\,dy \le e^{-t \cdot 1}$. -/
theorem flatTorusHeatKernel_integral_le {t : ℝ} (ht : 0 < t) (x : FlatTorus2) :
    ∫ y, flatTorusHeatKernel t x y ∂(TauCeti.riemannianVolume flatTorus2Model FlatTorus2) ≤
      Real.exp (-t * 1) := by rw [mul_one, flatTorusHeatKernel_integral_eq ht x]

private theorem integrable_torusHeatKernel_mul {t : ℝ} (ht : 0 < t) {g : T2 → ℝ}
    (hg : Integrable g volume) (z : T2) :
    Integrable (fun y : T2 ↦ UnitAddTorus.torusHeatKernel 2 t (z - y) * g y) volume := by
  let K : C(T2, ℝ) := ⟨_, UnitAddTorus.continuous_torusHeatKernel ht⟩
  exact (hg.norm.const_mul ‖K‖).mono' (((UnitAddTorus.continuous_torusHeatKernel ht).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (K.norm_coe_le_norm _) (norm_nonneg _))
private theorem mFourier_add_arg (k : Fin 2 → ℤ) (u y : T2) :
    mFourier k (u + y) = mFourier k u * mFourier k y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.add_apply,
    fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]; ring
private theorem mFourierCoeff_torusHeatKernel_conv {t : ℝ} (ht : 0 < t) {g : T2 → ℝ}
    (hg : Integrable g volume) (k : Fin 2 → ℤ) :
    mFourierCoeff (fun z : T2 ↦
        (((∫ y : T2, UnitAddTorus.torusHeatKernel 2 t (z - y) * g y) : ℝ) : ℂ)) k =
      (Real.exp (-4 * Real.pi ^ 2 * t * ∑ i : Fin 2, (k i : ℝ) ^ 2) : ℂ) *
        mFourierCoeff (fun y : T2 ↦ (g y : ℂ)) k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  let K : C(T2, ℝ) := ⟨_, UnitAddTorus.continuous_torusHeatKernel ht⟩
  have hint_prod : Integrable (fun p : T2 × T2 ↦
      mFourier (-k) p.1 • ((UnitAddTorus.torusHeatKernel 2 t (p.1 - p.2) * g p.2 : ℝ) : ℂ))
      (torusVol.prod torusVol) := ((integrable_const ‖K‖).mul_prod hg.norm).mono'
    ((((mFourier (-k)).continuous.comp continuous_fst).aestronglyMeasurable).smul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (((UnitAddTorus.continuous_torusHeatKernel ht).comp
          (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
          hg.aestronglyMeasurable.comp_snd)))
    (ae_of_all _ fun p ↦ by
      rw [norm_smul, Complex.norm_real, norm_mul, Real.norm_eq_abs]
      exact (mul_le_mul (norm_mFourier_le_one (-k) p.1) (mul_le_mul_of_nonneg_right
        (K.norm_coe_le_norm _) (norm_nonneg _)) (by positivity) zero_le_one).trans_eq (one_mul _))
  simp_rw [show ∀ z : T2, mFourier (-k) z •
      ((∫ y : T2, UnitAddTorus.torusHeatKernel 2 t (z - y) * g y : ℝ) : ℂ) =
      ∫ y : T2, mFourier (-k) z • ((UnitAddTorus.torusHeatKernel 2 t (z - y) * g y : ℝ) : ℂ) from
    fun z ↦ by
      change mFourier (-k) z • Complex.ofRealCLM _ = _
      rw [← Complex.ofRealCLM.integral_comp_comm (integrable_torusHeatKernel_mul ht hg z),
        ← integral_smul]; rfl]
  rw [MeasureTheory.integral_integral_swap hint_prod]
  simp_rw [show ∀ y : T2, (∫ z : T2, mFourier (-k) z •
        ((UnitAddTorus.torusHeatKernel 2 t (z - y) * g y : ℝ) : ℂ)) =
      (Real.exp (-4 * Real.pi ^ 2 * t * ∑ i : Fin 2, (k i : ℝ) ^ 2) : ℂ) *
        (mFourier (-k) y • (g y : ℂ)) from fun y ↦ by
    have h1 : (∫ z : T2, mFourier (-k) z •
          ((UnitAddTorus.torusHeatKernel 2 t (z - y) * g y : ℝ) : ℂ)) =
        ∫ u : T2, mFourier (-k) (u + y) • ((UnitAddTorus.torusHeatKernel 2 t u * g y : ℝ) : ℂ) := by
      rw [← integral_sub_right_eq_self (fun u : T2 ↦ mFourier (-k) (u + y) •
        ((UnitAddTorus.torusHeatKernel 2 t u * g y : ℝ) : ℂ)) (μ := torusVol) y]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        change mFourier (-k) z • _ = mFourier (-k) (z - y + y) • _; rw [sub_add_cancel])
    rw [h1, show (fun u : T2 ↦ mFourier (-k) (u + y) •
          ((UnitAddTorus.torusHeatKernel 2 t u * g y : ℝ) : ℂ)) = fun u ↦
        (mFourier (-k) y * (g y : ℂ)) * (mFourier (-k) u • (UnitAddTorus.torusHeatKernel 2 t u : ℂ))
      from funext fun u ↦ by
        rw [mFourier_add_arg, Complex.ofReal_mul]; simp only [smul_eq_mul]; ring,
      integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      UnitAddTorus.mFourierCoeff_torusHeatKernel ht k]; simp only [smul_eq_mul]; ring]
  rw [integral_const_mul, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]

/-- Chapman–Kolmogorov semigroup identity for `flatTorusHeatKernel` on `FlatTorus2`. -/
theorem flatTorusHeatKernel_semigroup {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : FlatTorus2) :
    flatTorusHeatKernel (s + t) x y =
      ∫ z, flatTorusHeatKernel s x z * flatTorusHeatKernel t z y
        ∂(TauCeti.riemannianVolume flatTorus2Model FlatTorus2) := by
  have hst : 0 < s + t := add_pos hs ht
  let ps := UnitAddTorus.torusHeatKernel 2 s; let pt := UnitAddTorus.torusHeatKernel 2 t
  let x₀ := flatTorus2ToTorus x; let y₀ := flatTorus2ToTorus y
  rw [show (fun z : FlatTorus2 ↦ flatTorusHeatKernel s x z * flatTorusHeatKernel t z y) = fun z ↦
      (Real.exp (-s) * ps (x₀ - flatTorus2ToTorus z)) *
        (Real.exp (-t) * pt (flatTorus2ToTorus z - y₀)) from
      funext fun _ ↦ by simp [flatTorusHeatKernel_def, hs, ht, ps, pt, x₀, y₀],
    measurePreserving_flatTorus2ToTorus.integral_comp measurableEmbedding_flatTorus2ToTorus
      (fun w : T2 ↦ (Real.exp (-s) * ps (x₀ - w)) * (Real.exp (-t) * pt (w - y₀))),
    show (∫ w : T2, (Real.exp (-s) * ps (x₀ - w)) * (Real.exp (-t) * pt (w - y₀))) =
        Real.exp (-(s + t)) * ∫ u : T2, ps ((x₀ - y₀) - u) * pt u by
      rw [show (∫ w : T2, (Real.exp (-s) * ps (x₀ - w)) * (Real.exp (-t) * pt (w - y₀))) =
          Real.exp (-(s + t)) * ∫ w : T2, ps (x₀ - w) * pt (w - y₀) by
            rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by
              change (Real.exp (-s) * _) * (Real.exp (-t) * _) = Real.exp (-(s + t)) * (_ * _)
              rw [show -(s + t) = -s + -t by ring, Real.exp_add]; ring)]
      congr 1; rw [show (∫ w : T2, ps (x₀ - w) * pt (w - y₀)) =
            ∫ w : T2, ps (x₀ - (w - y₀ + y₀)) * pt (w - y₀) from integral_congr_ae (ae_of_all _
              fun w ↦ by dsimp only; rw [sub_add_cancel]),
        integral_sub_right_eq_self (fun u : T2 ↦ ps (x₀ - (u + y₀)) * pt u) (μ := torusVol) y₀]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by
        change ps (x₀ - (u + y₀)) * pt u = _; rw [show x₀ - (u + y₀) = x₀ - y₀ - u by abel]),
    flatTorusHeatKernel_def, ite_eq_left_iff.2 fun h ↦ (h hst).elim]; congr 1
  set d := x₀ - y₀
  let eF (r : ℝ) (k : Fin 2 → ℤ) : ℝ := Real.exp (-4 * Real.pi ^ 2 * r * ∑ i : Fin 2, (k i : ℝ) ^ 2)
  refine Complex.ofReal_injective ?_
  have hsum_r {r : ℝ} (hr : 0 < r) (w : T2) : (UnitAddTorus.torusHeatKernel 2 r w : ℂ) =
      ∑' k : Fin 2 → ℤ, (eF r k : ℂ) * mFourier k w :=
    (((UnitAddTorus.hasSum_torusHeatKernel_mFourier (n := 2) hr).map
      (ContinuousMap.evalCLM ℂ w) (ContinuousMap.evalCLM ℂ w).continuous).tsum_eq).symm
  let term (k : Fin 2 → ℤ) (u : T2) : ℂ := (eF s k : ℂ) * (mFourier k (d - u) * (pt u : ℂ))
  have hmul_sum (u : T2) : ((ps (d - u) * pt u : ℝ) : ℂ) = ∑' k : Fin 2 → ℤ, term k u := by
    rw [Complex.ofReal_mul, hsum_r hs (d - u), ← tsum_mul_right]; exact tsum_congr fun k ↦ by ring
  have hterm_int (k : Fin 2 → ℤ) : Integrable (term k) volume :=
    (continuous_const.mul (((mFourier k).continuous.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_ofReal.comp
        (UnitAddTorus.continuous_torusHeatKernel ht)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hnorm_sum : Summable fun k : Fin 2 → ℤ ↦ ∫ u : T2, ‖term k u‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ by
      calc ∫ u : T2, ‖term k u‖
          ≤ ∫ u : T2, Real.exp (-(4 * Real.pi ^ 2 * s) * ‖intVec2 k‖ ^ 2) * pt u :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (((UnitAddTorus.continuous_torusHeatKernel ht).integrable_of_hasCompactSupport
                (.of_compactSpace _)).const_mul _) (ae_of_all _ fun u ↦ by
              dsimp only [term, eF]
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
                (Real.exp_pos _).le, Real.norm_of_nonneg (UnitAddTorus.torusHeatKernel_pos ht u).le,
                norm_intVec2_sq, show -(4 * Real.pi ^ 2 * s) * ∑ i : Fin 2, (k i : ℝ) ^ 2 =
                  -4 * Real.pi ^ 2 * s * ∑ i : Fin 2, (k i : ℝ) ^ 2 by ring]
              exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
                (norm_mFourier_le_one k (d - u))
                (UnitAddTorus.torusHeatKernel_pos ht u).le).trans_eq (one_mul _))
                (Real.exp_pos _).le)
        _ = Real.exp (-(4 * Real.pi ^ 2 * s) * ‖intVec2 k‖ ^ 2) := by
            rw [integral_const_mul, UnitAddTorus.integral_torusHeatKernel ht, mul_one])
      (summable_exp_neg_mul_norm_intVec2_sq (c := 4 * Real.pi ^ 2 * s) (by positivity))
  have hint_conv : Integrable (fun u : T2 ↦ ps (d - u) * pt u) volume :=
    integrable_torusHeatKernel_mul hs
      ((UnitAddTorus.continuous_torusHeatKernel ht).integrable_of_hasCompactSupport
        (.of_compactSpace _)) d
  change (UnitAddTorus.torusHeatKernel 2 (s + t) d : ℂ) = Complex.ofRealCLM _
  rw [← Complex.ofRealCLM.integral_comp_comm hint_conv]; simp_rw [Complex.ofRealCLM_apply, hmul_sum]
  rw [← integral_tsum_of_summable_integral_norm hterm_int hnorm_sum, hsum_r hst d]
  refine tsum_congr fun k ↦ ?_
  have harg (u : T2) : mFourier k (d - u) = mFourier k d * mFourier (-k) u := by
    rw [sub_eq_add_neg, mFourier_add_arg]; congr 1
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.neg_apply,
      fourier_apply, smul_neg, neg_smul]
  rw [show term k = fun u ↦ ((eF s k : ℂ) * mFourier k d) * (mFourier (-k) u • (pt u : ℂ)) from
      funext fun u ↦ by dsimp only [term]; rw [harg]; simp only [smul_eq_mul]; ring,
    integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    UnitAddTorus.mFourierCoeff_torusHeatKernel ht k,
    show eF (s + t) k = eF s k * eF t k by dsimp only [eF]; rw [← Real.exp_add]; congr 1; ring,
    Complex.ofReal_mul]; change _ = ((eF s k : ℂ) * mFourier k d) * (eF t k : ℂ); ring

/-! #### Exact Riemannian distance and two-sided 2D Gaussian bounds on `FlatTorus2` -/

private def centeredRep (z : T2) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 fun i ↦ (AddCircle.equivIco 1 (-1 / 2) (z i) : ℝ)
private theorem coe_centeredRep (z : T2) :
    (fun i : Fin 2 ↦ ((centeredRep z).ofLp i : UnitAddCircle)) = z := by
  ext i; exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := -1 / 2) (y := z i)
private theorem abs_centeredRep_le_half (z : T2) (i : Fin 2) :
    |(centeredRep z).ofLp i| ≤ 1 / 2 := by
  have hmem := (AddCircle.equivIco 1 (-1 / 2) (z i)).2
  change |((AddCircle.equivIco 1 (-1 / 2) (z i)) : ℝ)| ≤ 1 / 2
  rw [abs_le]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
private theorem dist_flatTorus2_eq_norm_centeredRep (x y : FlatTorus2) :
    dist x y = ‖centeredRep (flatTorus2ToTorus x - flatTorus2ToTorus y)‖ := by
  set u := centeredRep (flatTorus2ToTorus x - flatTorus2ToTorus y)
  have hu_proj : y.ofWithMetric + UnitAddTorus.ofEuclidean 2 u = x.ofWithMetric := by
    change flatTorus2ToTorus y + UnitAddTorus.ofEuclidean 2 u = flatTorus2ToTorus x
    rw [show UnitAddTorus.ofEuclidean 2 u = flatTorus2ToTorus x - flatTorus2ToTorus y by
      ext i; rw [UnitAddTorus.ofEuclidean_apply]
      exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := -1 / 2) (y := _), add_sub_cancel]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ (Metric.mem_ball.1 <| by
    rw [UnitAddTorus.ball_eq_image_torusBall]
    exact ⟨x.ofWithMetric, UnitAddTorus.mem_torusBall_iff.2 ⟨u, by linarith, hu_proj⟩, rfl⟩).le)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hx_ball : x ∈ Metric.ball y (dist x y + ε) := by rw [Metric.mem_ball]; linarith
  rw [UnitAddTorus.ball_eq_image_torusBall] at hx_ball; rcases hx_ball with ⟨z, hz, hzx⟩
  have hzx' : z = x.ofWithMetric := congrArg TauCeti.WithMetric.ofWithMetric hzx
  rw [hzx'] at hz
  obtain ⟨v, hv_lt, hv_proj⟩ := UnitAddTorus.mem_torusBall_iff.1 hz
  have hsub0 : UnitAddTorus.ofEuclidean 2 (v - u) = 0 := by
    rw [UnitAddTorus.ofEuclidean_sub, sub_eq_zero]
    exact add_left_cancel (hv_proj.trans hu_proj.symm)
  have hsq : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi0 : ((v - u).ofLp i : AddCircle (1 : ℝ)) = 0 := by
      simpa only [UnitAddTorus.ofEuclidean_apply, Pi.zero_apply] using congrFun hsub0 i
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 hi0)
    have hvi : v.ofLp i = u.ofLp i + (k : ℝ) := by
      have hk' : (k : ℝ) * 1 = v.ofLp i - u.ofLp i := by simpa [zsmul_eq_mul] using hk
      linarith
    have hui := abs_centeredRep_le_half (flatTorus2ToTorus x - flatTorus2ToTorus y) i
    simp only [Real.norm_eq_abs, sq_abs, hvi]; rcases eq_or_ne k 0 with rfl | hne
    · simp
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have htri : |(k : ℝ)| - |u.ofLp i| ≤ |u.ofLp i + (k : ℝ)| := by
        simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub (k : ℝ) (-u.ofLp i)
      nlinarith [sq_abs (u.ofLp i), sq_abs (u.ofLp i + (k : ℝ)), abs_nonneg (u.ofLp i)]
  exact (le_of_sq_le_sq hsq (norm_nonneg v)).trans hv_lt.le

/-- First Gaussian constant $a_1 > 0$ for `flatTorusHeatKernel` on $t \in (0, 1]$. -/
def flatTorusGaussConst₁ : ℝ :=
  max (4 * Real.pi * Real.exp 1)
    ((∑' m : Fin 2 → ℤ, Real.exp (-‖intVec2 m‖ ^ 2 / 32)) / (4 * Real.pi))

/-- Second Gaussian constant $a_2 = 8 > 0$ for `flatTorusHeatKernel` on $t \in (0, 1]$. -/
def flatTorusGaussConst₂ : ℝ := 8

/-- Positivity of `flatTorusGaussConst₁`. -/
theorem flatTorusGaussConst₁_pos : 0 < flatTorusGaussConst₁ :=
  lt_of_lt_of_le (by positivity : 0 < 4 * Real.pi * Real.exp 1) (le_max_left _ _)

/-- Positivity of `flatTorusGaussConst₂`. -/
theorem flatTorusGaussConst₂_pos : 0 < flatTorusGaussConst₂ := by
  rw [flatTorusGaussConst₂]; norm_num

/-- Gaussian lower bound on $t \in (0, 1]$ for `flatTorusHeatKernel`. -/
theorem flatTorusHeatKernel_lower {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (x y : FlatTorus2) :
    (1 / (flatTorusGaussConst₁ * t)) * Real.exp (-flatTorusGaussConst₂ * dist x y ^ 2 / t) ≤
      flatTorusHeatKernel t x y := by
  rw [flatTorusHeatKernel_def, ite_eq_left_iff.2 fun h ↦ (h ht).elim]
  set z := flatTorus2ToTorus x - flatTorus2ToTorus y; set u := centeredRep z
  have h0_le : TauCeti.heatKernel t u ≤ UnitAddTorus.torusHeatKernel 2 t z := by
    rw [← coe_centeredRep z, UnitAddTorus.torusHeatKernel_coe]
    simpa [intVec2, show toLp 2 (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 by ext _; simp] using
      (summable_heatKernel_add_intVec2 ht u).le_tsum (0 : Fin 2 → ℤ)
        fun _ _ ↦ (TauCeti.heatKernel_pos ht _).le
  have hpref : 1 / (flatTorusGaussConst₁ * t) ≤ Real.exp (-1) * (4 * Real.pi * t)⁻¹ :=
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _)
      ht.le)).trans_eq (by rw [Real.exp_neg]; field_simp)
  have hexp_d : Real.exp (-flatTorusGaussConst₂ * dist x y ^ 2 / t) ≤
      Real.exp (-‖u‖ ^ 2 / (4 * t)) := by
    rw [← dist_flatTorus2_eq_norm_centeredRep, flatTorusGaussConst₂]; refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ ht (by positivity)]; nlinarith [sq_nonneg (dist x y)]
  calc (1 / (flatTorusGaussConst₁ * t)) * Real.exp (-flatTorusGaussConst₂ * dist x y ^ 2 / t)
      ≤ (Real.exp (-1) * (4 * Real.pi * t)⁻¹) * Real.exp (-‖u‖ ^ 2 / (4 * t)) :=
        mul_le_mul hpref hexp_d (Real.exp_pos _).le (by positivity)
    _ = Real.exp (-1) * TauCeti.heatKernel t u := by rw [heatKernel_euclid2_apply t]; ring
    _ ≤ Real.exp (-t) * TauCeti.heatKernel t u := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (by linarith)) (TauCeti.heatKernel_pos ht u).le
    _ ≤ Real.exp (-t) * UnitAddTorus.torusHeatKernel 2 t z :=
        mul_le_mul_of_nonneg_left h0_le (Real.exp_pos _).le

/-- Gaussian upper bound on $t \in (0, 1]$ for `flatTorusHeatKernel`. -/
theorem flatTorusHeatKernel_upper {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (x y : FlatTorus2) :
    flatTorusHeatKernel t x y ≤
      (flatTorusGaussConst₁ / t) * Real.exp (-dist x y ^ 2 / (flatTorusGaussConst₂ * t)) := by
  rw [flatTorusHeatKernel_def, ite_eq_left_iff.2 fun h ↦ (h ht).elim]
  set z := flatTorus2ToTorus x - flatTorus2ToTorus y; set u := centeredRep z
  have hnorm_lb (m : Fin 2 → ℤ) :
      (1 / 2 : ℝ) * dist x y ^ 2 + (1 / 8 : ℝ) * ‖intVec2 m‖ ^ 2 ≤ ‖u + intVec2 m‖ ^ 2 := by
    rw [dist_flatTorus2_eq_norm_centeredRep, EuclideanSpace.norm_sq_eq, norm_intVec2_sq,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, PiLp.add_apply, intVec2]
    have hs := abs_centeredRep_le_half z i
    rcases eq_or_ne (m i) 0 with hm0 | hm0
    · simp [hm0]; nlinarith [sq_nonneg (u.ofLp i)]
    · have hk1 : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have htri : |(m i : ℝ)| - |u.ofLp i| ≤ |u.ofLp i + (m i : ℝ)| := by
        simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub (m i : ℝ) (-u.ofLp i)
      nlinarith [sq_abs (u.ofLp i), sq_abs (m i : ℝ), sq_abs (u.ofLp i + (m i : ℝ)),
        abs_nonneg (u.ofLp i), abs_nonneg (m i : ℝ)]
  have hterm_ub (m : Fin 2 → ℤ) : TauCeti.heatKernel t (u + intVec2 m) ≤
      ((4 * Real.pi * t)⁻¹ * Real.exp (-dist x y ^ 2 / (8 * t))) *
        Real.exp (-‖intVec2 m‖ ^ 2 / 32) := by
    rw [heatKernel_euclid2_apply t, mul_assoc _ (Real.exp _), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hdiv1 : -‖u + intVec2 m‖ ^ 2 / (4 * t) ≤
        -dist x y ^ 2 / (8 * t) + -‖intVec2 m‖ ^ 2 / (32 * t) := by
      have h1 : -‖u + intVec2 m‖ ^ 2 ≤ -(1 / 2 * dist x y ^ 2 + 1 / 8 * ‖intVec2 m‖ ^ 2) := by
        linarith [hnorm_lb m]
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq (by field_simp; ring)
    have hdiv2 : -‖intVec2 m‖ ^ 2 / (32 * t) ≤ -‖intVec2 m‖ ^ 2 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg ‖intVec2 m‖]
    linarith
  have htsum_ub : UnitAddTorus.torusHeatKernel 2 t z ≤
      (((∑' m : Fin 2 → ℤ, Real.exp (-‖intVec2 m‖ ^ 2 / 32)) / (4 * Real.pi)) / t) *
        Real.exp (-dist x y ^ 2 / (8 * t)) := by
    rw [← coe_centeredRep z, UnitAddTorus.torusHeatKernel_coe]
    have hle := Summable.tsum_le_tsum hterm_ub (summable_heatKernel_add_intVec2 ht u)
      (((summable_exp_neg_mul_norm_intVec2_sq (c := 1 / 32) (by norm_num)).congr
        fun _ ↦ by congr 1; ring).mul_left _)
    rw [tsum_mul_left] at hle; exact hle.trans_eq (by field_simp)
  calc Real.exp (-t) * UnitAddTorus.torusHeatKernel 2 t z
      ≤ 1 * UnitAddTorus.torusHeatKernel 2 t z := mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.2 (by linarith)) (UnitAddTorus.torusHeatKernel_pos ht _).le
    _ ≤ (((∑' m : Fin 2 → ℤ, Real.exp (-‖intVec2 m‖ ^ 2 / 32)) / (4 * Real.pi)) / t) *
          Real.exp (-dist x y ^ 2 / (8 * t)) := by rw [one_mul]; exact htsum_ub
    _ ≤ (flatTorusGaussConst₁ / t) * Real.exp (-dist x y ^ 2 / (flatTorusGaussConst₂ * t)) := by
        rw [flatTorusGaussConst₂]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) ht.le)
          (Real.exp_pos _).le

end ShiftedHeatKernel

/-! ### 2. Spectral resolvent $(-\Delta + 1 + \lambda)^{-1}$ and Laplace kernel identity -/
section Resolvent
private def resolventMultiplier (lam : ℝ) (k : Fin 2 → ℤ) : ℝ := h1Sqrt k / (torusH1Weight k + lam)
/-- Spectral resolvent $R_\lambda = (-\Delta + 1 + \lambda)^{-1} : L^2(\mathrm{FlatTorus2}) \to
H^1(\mathbb{T}^2)$ for $\lambda \ge 0$, acting on Fourier coefficients by
$\widehat{R_\lambda f}(k) = (1 + 4\pi^2\|k\|_2^2 + \lambda)^{-1} \hat{f}(k)$. -/
def flatTorusResolvent (lam : ℝ) (hlam : 0 ≤ lam) :
    Lp ℝ 2 (TauCeti.riemannianVolume flatTorus2Model FlatTorus2) →L[ℝ] TorusH1 :=
  let diag := lpRealDiagCLM (resolventMultiplier lam) 1 zero_le_one fun k ↦ by
    have hw : 0 < torusH1Weight k + lam := by linarith [torusH1Weight_pos k]
    rw [resolventMultiplier, abs_of_pos (div_pos (h1Sqrt_pos k) hw), div_le_one hw]
    have h1 := le_self_pow₀ (one_le_h1Sqrt k) two_ne_zero; rw [h1Sqrt_sq] at h1; linarith
  (diag.comp ((mFourierReprVol.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    ((Complex.ofRealCLM.compLpL 2 torusVol).comp
      (flatTorus2LpEquiv 2).symm.toContinuousLinearEquiv.toContinuousLinearMap))).codRestrict
    torusH1Submodule fun f ↦ (mem_torusH1Submodule_iff _).2 fun k ↦ by
      simp only [ContinuousLinearMap.comp_apply, diag, lpRealDiagCLM_apply]
      change resolventMultiplier lam (-k) • mFourierReprVol (Complex.ofRealCLM.compLpL 2 torusVol
        ((flatTorus2LpEquiv 2).symm f)) (-k) = star (resolventMultiplier lam k • mFourierReprVol
          (Complex.ofRealCLM.compLpL 2 torusVol ((flatTorus2LpEquiv 2).symm f)) k)
      rw [show resolventMultiplier lam (-k) = resolventMultiplier lam k by
          simp [resolventMultiplier, h1Sqrt_neg, torusH1Weight_neg],
        fourierCoeff_ofReal_neg, Complex.real_smul, Complex.real_smul, star_mul',
        Complex.star_def, Complex.conj_ofReal]
/-- Variational characterization of $R_\lambda = (-\Delta + 1 + \lambda)^{-1}$ on `TorusH1`. -/
theorem flatTorusResolvent_inner_eq (lam : ℝ) (hlam : 0 ≤ lam)
    (f : Lp ℝ 2 (TauCeti.riemannianVolume flatTorus2Model FlatTorus2)) (v : TorusH1) :
    ⟪flatTorusResolvent lam hlam f, v⟫_ℝ +
        lam * ⟪torusH1ToL2 (flatTorusResolvent lam hlam f), torusH1ToL2 v⟫_ℝ =
      ⟪f, torusH1ToL2 v⟫_ℝ := by
  let b := mFourierReprVol (Complex.ofRealCLM.compLpL 2 torusVol ((flatTorus2LpEquiv 2).symm f))
  rw [show ⟪flatTorusResolvent lam hlam f, v⟫_ℝ =
        ∑' k, ⟪(flatTorusResolvent lam hlam f).1 k, v.1 k⟫_ℝ
      from lp.inner_eq_tsum _ _,
    show ⟪torusH1ToL2 (flatTorusResolvent lam hlam f), torusH1ToL2 v⟫_ℝ =
      ∑' k, ⟪torusH1Toℓ2 (flatTorusResolvent lam hlam f) k, torusH1Toℓ2 v k⟫_ℝ by
      rw [inner_torusH1ToL2_left, torusH1ToL2_apply, LinearIsometryEquiv.symm_apply_apply,
        mFourierReprVol_ofReal_torusH1ToL2Torus, lp.inner_eq_tsum],
    show ⟪f, torusH1ToL2 v⟫_ℝ = ∑' k, ⟪torusH1Toℓ2 v k, b k⟫_ℝ by
      rw [real_inner_comm, inner_torusH1ToL2_left, lp.inner_eq_tsum], ← tsum_mul_left,
    ← ((lp.summable_inner _ v.1).tsum_add ((lp.summable_inner _ (torusH1Toℓ2 v)).mul_left lam))]
  refine tsum_congr fun k ↦ ?_
  have hR : (flatTorusResolvent lam hlam f).1 k = resolventMultiplier lam k • b k :=
    lpRealDiagCLM_apply ..
  rw [torusH1Toℓ2_apply, torusH1Toℓ2_apply, hR]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; rw [real_inner_comm (v.1 k)]
  have hwpos : 0 < torusH1Weight k + lam := by linarith [torusH1Weight_pos k]
  have hsq : h1Sqrt k * h1Sqrt k = torusH1Weight k := by rw [← sq, h1Sqrt_sq]
  have hcoeff : resolventMultiplier lam k +
      lam * ((h1Sqrt k)⁻¹ * ((h1Sqrt k)⁻¹ * resolventMultiplier lam k)) = (h1Sqrt k)⁻¹ := by
    dsimp only [resolventMultiplier]
    have hsne : h1Sqrt k ≠ 0 := (h1Sqrt_pos k).ne'
    field_simp [hsne, hwpos.ne']
    nlinarith [hsq]
  calc resolventMultiplier lam k * ⟪v.1 k, b k⟫_ℝ +
        lam * ((h1Sqrt k)⁻¹ * ((h1Sqrt k)⁻¹ * (resolventMultiplier lam k * ⟪v.1 k, b k⟫_ℝ)))
      = (resolventMultiplier lam k +
          lam * ((h1Sqrt k)⁻¹ * ((h1Sqrt k)⁻¹ * resolventMultiplier lam k))) * ⟪v.1 k, b k⟫_ℝ := by
        ring
    _ = (h1Sqrt k)⁻¹ * ⟪v.1 k, b k⟫_ℝ := by rw [hcoeff]
private theorem lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {w f : α → ℝ≥0∞} (hw : AEMeasurable w μ) (hf : AEMeasurable f μ) :
    (∫⁻ a, w a * f a ∂μ) ^ (2 : ℝ) ≤ (∫⁻ a, w a ∂μ) * ∫⁻ a, w a * f a ^ (2 : ℝ) ∂μ := by
  have hm1 := hw.pow_const (1 / (2 : ℝ)); have hhalf : (1 / (2 : ℝ)) * 2 = 1 := by norm_num
  have hpow := ENNReal.rpow_le_rpow
    (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hm1 (hm1.mul hf)) zero_le_two
  rw [show (fun a ↦ w a * f a) = (fun a ↦ w a ^ (1 / (2 : ℝ))) *
      (fun a ↦ w a ^ (1 / (2 : ℝ)) * f a) from funext fun a ↦ by
    change w a * f a = w a ^ (1 / (2 : ℝ)) * (w a ^ (1 / (2 : ℝ)) * f a)
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (x := w a) (y := 1 / (2 : ℝ))
      (z := 1 / (2 : ℝ)) (by norm_num) (by norm_num)]; norm_num]
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hhalf,
    ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  refine hpow.trans_eq (congrArg₂ (· * ·) (lintegral_congr fun _ ↦ by
    rw [← ENNReal.rpow_mul, hhalf, ENNReal.rpow_one]) (lintegral_congr fun _ ↦ by
    simp only [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, hhalf,
      ENNReal.rpow_one]))
private theorem flatTorusResolvent_nonneg_and_ae_eq_lintegral (lam : ℝ) (hlam : 0 ≤ lam)
    (f : Lp ℝ 2 flatTorusVol) (hf : ∀ᵐ x ∂flatTorusVol, 0 ≤ f x) :
    (∀ᵐ x ∂flatTorusVol, 0 ≤ (torusH1ToL2 (flatTorusResolvent lam hlam f)) x) ∧
    (∀ᵐ x ∂flatTorusVol, ENNReal.ofReal ((torusH1ToL2 (flatTorusResolvent lam hlam f)) x) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t)) *
        ∫⁻ y, ENNReal.ofReal (flatTorusHeatKernel t x y) * ENNReal.ofReal (f y) ∂flatTorusVol) := by
  let gLp : Lp ℝ 2 torusVol := (flatTorus2LpEquiv 2).symm f
  let g0 : T2 → ℝ := fun z ↦ max 0 (gLp z); have hg0_nn (z : T2) : 0 ≤ g0 z := le_max_left 0 _
  have hg0_ae : g0 =ᵐ[volume] gLp := by
    filter_upwards [coeFn_flatTorus2LpEquiv_symm 2 f,
      measurePreserving_flatTorus2OfTorus.quasiMeasurePreserving.ae hf] with _ hz hfz
    exact max_eq_right (hz ▸ hfz)
  have hg0_mem : MemLp g0 2 volume := (Lp.memLp gLp).ae_eq hg0_ae.symm
  have hg0_int : Integrable g0 volume := hg0_mem.integrable one_le_two
  have hae_g0 : AEMeasurable (fun y ↦ ENNReal.ofReal (g0 y)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg0_int.aestronglyMeasurable.aemeasurable
  let K (t : ℝ) (z y : T2) : ℝ≥0∞ :=
    if 0 < t then ENNReal.ofReal (torusHeatKernel 2 t (z - y)) else 0
  have hK_pos {t : ℝ} (ht : 0 < t) (z y : T2) :
      K t z y = ENNReal.ofReal (torusHeatKernel 2 t (z - y)) :=
    ite_eq_left_iff.2 fun h ↦ (h ht).elim
  have hm_K : Measurable (fun p : (ℝ × T2) × T2 ↦ K p.1.1 p.1.2 p.2) := by
    rw [show (fun p : (ℝ × T2) × T2 ↦ K p.1.1 p.1.2 p.2) = fun p ↦ ENNReal.ofReal
        (if 0 < p.1.1 then torusHeatKernel 2 p.1.1 (p.1.2 - p.2) else 0) from
      funext fun p ↦ by simp only [K]; split_ifs <;> simp]
    exact ENNReal.measurable_ofReal.comp (measurable_torusHeatKernel_ite.comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd)))
  have hK_int_z {t : ℝ} (ht : 0 < t) (y : T2) : ∫⁻ z, K t z y ∂volume = 1 := by
    simp_rw [hK_pos ht]
    have hint : Integrable (fun z : T2 ↦ torusHeatKernel 2 t (z - y)) volume :=
      ((continuous_torusHeatKernel ht).comp
        (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ (torusHeatKernel_pos ht _).le),
      integral_sub_right_eq_self (torusHeatKernel 2 t) y, integral_torusHeatKernel ht,
      ENNReal.ofReal_one]
  have hK_int_y {t : ℝ} (ht : 0 < t) (z : T2) : ∫⁻ y, K t z y ∂volume = 1 := by
    simpa only [show ∀ y, K t z y = K t y z from fun y ↦ by
      rw [hK_pos ht, hK_pos ht, ← neg_sub y z, torusHeatKernel_neg]] using hK_int_z ht z
  let G (t : ℝ) (z : T2) : ℝ≥0∞ := ∫⁻ y, K t z y * ENNReal.ofReal (g0 y) ∂volume
  have hae_G : AEMeasurable G.uncurry (volume.prod volume) :=
    (hm_K.aemeasurable.mul hae_g0.comp_snd).lintegral_prod_right'
  have hae_G_left (z : T2) : AEMeasurable (fun t : ℝ ↦ G t z) volume :=
    ((hm_K.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable.mul
      hae_g0.comp_snd).lintegral_prod_right'
  let eL (t : ℝ) : ℝ := Real.exp (-(1 + lam) * t); let wExp (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (eL t)
  have hm_wExp : Measurable wExp :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hqmp_Ioi : QuasiMeasurePreserving (id : ℝ → ℝ) (volume.restrict (Ioi 0)) volume :=
    ⟨measurable_id.aemeasurable,
      by simpa [Measure.map_id] using Measure.restrict_le_self.absolutelyContinuous⟩
  have hqmp_prod : QuasiMeasurePreserving (id : ℝ × T2 → ℝ × T2)
      ((volume.restrict (Ioi 0)).prod volume) (volume.prod volume) :=
    ⟨measurable_id.aemeasurable, by simpa [Measure.map_id] using
      (Measure.prod_mono Measure.restrict_le_self le_rfl).absolutelyContinuous⟩
  set cLam : ℝ≥0∞ := ENNReal.ofReal ((1 + lam)⁻¹)
  have hwExp_int : ∫⁻ t in Ioi (0 : ℝ), wExp t = cLam := by
    have ha : -(1 + lam) < 0 := by linarith
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi ha 0)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_exp_mul_Ioi ha 0, mul_zero,
      Real.exp_zero]; congr 1; field_simp [(by linarith : 1 + lam ≠ 0)]
  let H (z : T2) : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), wExp t * G t z
  have hae_H : AEMeasurable H volume := (hm_wExp.aemeasurable.comp_fst.mul
    (hae_G.comp_quasiMeasurePreserving hqmp_prod)).lintegral_prod_left'
  have hG_sq_int {t : ℝ} (ht : 0 < t) :
      ∫⁻ z, G t z ^ (2 : ℝ) ∂volume ≤ ∫⁻ y, ENNReal.ofReal (g0 y) ^ (2 : ℝ) ∂volume :=
    calc ∫⁻ z, G t z ^ (2 : ℝ) ∂volume
        ≤ ∫⁻ z, ∫⁻ y, K t z y * ENNReal.ofReal (g0 y) ^ (2 : ℝ) ∂volume ∂volume :=
          lintegral_mono fun z ↦
            have hm_y : AEMeasurable (fun y : T2 ↦ K t z y) torusVol := (hm_K.comp
              ((measurable_const.prodMk measurable_const).prodMk measurable_id)).aemeasurable
            (lintegral_mul_sq_le torusVol hm_y hae_g0).trans_eq (by rw [hK_int_y ht z, one_mul])
      _ = ∫⁻ y, ∫⁻ z, K t z y * ENNReal.ofReal (g0 y) ^ (2 : ℝ) ∂volume ∂volume :=
          lintegral_lintegral_swap ((hm_K.comp ((measurable_const.prodMk measurable_fst).prodMk
            measurable_snd)).aemeasurable.mul (hae_g0.pow_const _).comp_snd)
      _ = ∫⁻ y, ENNReal.ofReal (g0 y) ^ (2 : ℝ) ∂volume := lintegral_congr fun y ↦ by
          rw [lintegral_mul_const' _ _ (ENNReal.rpow_lt_top_of_nonneg zero_le_two
            ENNReal.ofReal_ne_top).ne, hK_int_z ht y, one_mul]
  have hg0_sq_lt : ∫⁻ y, ENNReal.ofReal (g0 y) ^ (2 : ℝ) ∂volume < ∞ := by
    have hlt := hg0_mem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg0_mem.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div] at hlt
    rw [show (∫⁻ y, ENNReal.ofReal (g0 y) ^ (2 : ℝ) ∂volume) = ∫⁻ y, ‖g0 y‖ₑ ^ (2 : ℝ) ∂volume
      from lintegral_congr fun y ↦ by rw [Real.eNorm_eq_ofReal (hg0_nn y)]]
    by_contra htop; push Not at htop
    rw [top_le_iff.1 htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl ∞ hlt
  have hH_L2_lt_top : ∫⁻ z, H z ^ (2 : ℝ) ∂volume < ∞ :=
    have hF2 : AEMeasurable (fun p : T2 × ℝ ↦ wExp p.2 * G p.2 p.1 ^ (2 : ℝ))
        (torusVol.prod (volume.restrict (Ioi 0))) :=
      (hm_wExp.comp measurable_snd).aemeasurable.mul ((hae_G.comp_quasiMeasurePreserving
        (hqmp_prod.comp Measure.measurePreserving_swap.quasiMeasurePreserving)).pow_const _)
    calc ∫⁻ z, H z ^ (2 : ℝ) ∂volume
        ≤ ∫⁻ z, cLam * ∫⁻ t in Ioi (0 : ℝ), wExp t * G t z ^ (2 : ℝ) ∂volume :=
          lintegral_mono fun z ↦ by
            rw [← hwExp_int]
            exact lintegral_mul_sq_le _ hm_wExp.aemeasurable
              ((hae_G_left z).comp_quasiMeasurePreserving hqmp_Ioi)
      _ = cLam * ∫⁻ t in Ioi (0 : ℝ), wExp t * ∫⁻ z, G t z ^ (2 : ℝ) ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hF2]
          congr 1; exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ cLam * ∫⁻ t in Ioi (0 : ℝ), wExp t * ∫⁻ y, ENNReal.ofReal (g0 y) ^ (2 : ℝ) ∂volume :=
          mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun _ ht ↦
            mul_le_mul_right (hG_sq_int ht) _)) _
      _ = cLam * (cLam * ∫⁻ y, ENNReal.ofReal (g0 y) ^ (2 : ℝ) ∂volume) := by
          rw [lintegral_mul_const' _ _ hg0_sq_lt.ne, hwExp_int]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg0_sq_lt)
  have hH_ae_lt_top : ∀ᵐ z ∂volume, H z < ∞ :=
    (ae_lt_top' (hae_H.pow_const (2 : ℝ)) hH_L2_lt_top.ne).mono fun _ hz ↦ by
      by_contra htop; push Not at htop
      rw [top_le_iff.1 htop, ENNReal.top_rpow_of_pos zero_lt_two] at hz; exact lt_irrefl ∞ hz
  let h : T2 → ℝ := fun z ↦ (H z).toReal
  have hh_memLp : MemLp h 2 volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hae_H.ennreal_toReal.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt <| (lintegral_congr_ae <|
      hH_ae_lt_top.mono fun _ hz ↦ by
        rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz.ne]).trans_lt
      hH_L2_lt_top)
  let P (t : ℝ) (z : T2) : ℝ := ∫ y : T2, torusHeatKernel 2 t (z - y) * g0 y
  have hP_nn {t : ℝ} (ht : 0 < t) (z : T2) : 0 ≤ P t z :=
    integral_nonneg fun y ↦ mul_nonneg (torusHeatKernel_pos ht _).le (hg0_nn y)
  have hG_eq_P {t : ℝ} (ht : 0 < t) (z : T2) : G t z = ENNReal.ofReal (P t z) := by
    dsimp only [G, P]
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_torusHeatKernel_mul ht hg0_int z)
      (ae_of_all _ fun y ↦ mul_nonneg (torusHeatKernel_pos ht _).le (hg0_nn y))]
    exact lintegral_congr fun y ↦ by
      rw [hK_pos ht, ENNReal.ofReal_mul (torusHeatKernel_pos ht _).le]
  have hh_eq_int : ∀ᵐ z ∂volume, h z = ∫ t in Ioi (0 : ℝ), eL t * P t z := by
    filter_upwards [hH_ae_lt_top] with z hz
    have hcongr : H z = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (eL t * P t z) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        dsimp only [wExp]; rw [hG_eq_P ht z, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hae_m : AEMeasurable (fun t : ℝ ↦ eL t * P t z) (volume.restrict (Ioi 0)) :=
      (hm_wExp.aemeasurable.mul
        ((hae_G_left z).comp_quasiMeasurePreserving hqmp_Ioi)).ennreal_toReal
        |>.congr <| by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                       change (wExp t * G t z).toReal = _; dsimp only [wExp]
                       rw [hG_eq_P ht z, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
                         ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hP_nn ht z))]
    have hnn_ae : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ eL t * P t z :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦
        mul_nonneg (Real.exp_pos _).le (hP_nn ht z)
    have hfin_int : Integrable (fun t : ℝ ↦ eL t * P t z) (volume.restrict (Ioi 0)) :=
      ⟨hae_m.aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_eNorm, show (∫⁻ t in Ioi (0 : ℝ), ‖eL t * P t z‖ₑ) = H z by
          rw [hcongr]; exact setLIntegral_congr_fun measurableSet_Ioi fun _ ht ↦
            Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le (hP_nn ht z))]; exact hz⟩
    dsimp only [h]; rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hfin_int hnn_ae,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_ae)]
  have hG_int_z {t : ℝ} (ht : 0 < t) : ∫⁻ z, G t z ∂volume = ENNReal.ofReal (∫ y, g0 y) := by
    rw [lintegral_lintegral_swap (μ := torusVol) (ν := torusVol)
        (f := fun z y ↦ K t z y * ENNReal.ofReal (g0 y))
        ((hm_K.comp ((measurable_const.prodMk measurable_fst).prodMk
          measurable_snd)).aemeasurable.mul hae_g0.comp_snd),
      lintegral_congr fun y ↦ by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hK_int_z ht y, one_mul],
      ← ofReal_integral_eq_lintegral_ofReal hg0_int (ae_of_all _ hg0_nn)]
  have hres_eq_hLp : torusH1ToL2Torus (flatTorusResolvent lam hlam f) = hh_memLp.toLp h := by
    have hC : Complex.ofRealCLM.compLpL 2 torusVol
        (torusH1ToL2Torus (flatTorusResolvent lam hlam f)) =
        Complex.ofRealCLM.compLpL 2 torusVol (hh_memLp.toLp h) := by
      apply mFourierReprVol.injective; ext k
      rw [mFourierReprVol_ofReal_torusH1ToL2Torus, mFourierReprVol_apply]
      have hfg : mFourierReprVol (Complex.ofRealCLM.compLpL 2 torusVol gLp) k =
          mFourierCoeff (fun y : T2 ↦ (g0 y : ℂ)) k := by
        rw [mFourierReprVol_apply]; exact mFourierCoeff_congr_ae (by
          filter_upwards [Complex.ofRealCLM.coeFn_compLp gLp, hg0_ae] with y hy1 hy2
          change (Complex.ofRealCLM.compLp gLp) y = (g0 y : ℂ); rw [hy1, hy2]; rfl) k
      have hfh : mFourierCoeff (Complex.ofRealCLM.compLpL 2 torusVol (hh_memLp.toLp h)) k =
          mFourierCoeff (fun z : T2 ↦ (h z : ℂ)) k := mFourierCoeff_congr_ae (by
        filter_upwards [Complex.ofRealCLM.coeFn_compLp (hh_memLp.toLp h), hh_memLp.coeFn_toLp]
          with z hz1 hz2
        change (Complex.ofRealCLM.compLp (hh_memLp.toLp h)) z = (h z : ℂ); rw [hz1, hz2]; rfl) k
      rw [torusH1Toℓ2_apply,
        show (flatTorusResolvent lam hlam f).1 k = resolventMultiplier lam k •
          mFourierReprVol (Complex.ofRealCLM.compLpL 2 torusVol gLp) k from lpRealDiagCLM_apply ..]
      rw [hfg, hfh, mFourierCoeff_congr_ae (hh_eq_int.mono fun _ hz ↦ congrArg Complex.ofReal hz) k]
      symm; rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      have hpull_z (z : T2) : mFourier (-k) z • (((∫ t in Ioi (0 : ℝ), eL t * P t z) : ℝ) : ℂ) =
          ∫ t in Ioi (0 : ℝ), mFourier (-k) z • ((eL t * P t z : ℝ) : ℂ) := by
        by_cases hint_z : Integrable (fun t : ℝ ↦ eL t * P t z) (volume.restrict (Ioi 0))
        · change mFourier (-k) z • Complex.ofRealCLM _ = _
          rw [← Complex.ofRealCLM.integral_comp_comm hint_z, ← integral_smul]; rfl
        · rw [integral_undef hint_z, Complex.ofReal_zero, smul_zero, integral_undef]
          refine fun hint_c ↦ hint_z ((Complex.reCLM.integrable_comp
            (hint_c.const_mul (mFourier k z))).congr (ae_of_all _ fun _ ↦ ?_))
          have hmul1 : mFourier k z * mFourier (-k) z = 1 := by
            rw [← mFourier_add, add_neg_cancel, mFourier_zero]; rfl
          simp only [Complex.reCLM_apply, smul_eq_mul, ← mul_assoc, hmul1, one_mul,
            Complex.ofReal_re]
      have hint_joint : Integrable (fun p : T2 × ℝ ↦
            mFourier (-k) p.1 • ((eL p.2 * P p.2 p.1 : ℝ) : ℂ))
          (volume.prod (volume.restrict (Ioi 0))) := by
        have hae_P : AEStronglyMeasurable (fun p : T2 × ℝ ↦ P p.2 p.1)
            (volume.prod (volume.restrict (Ioi 0))) := by
          have haeG' : AEMeasurable (fun p : T2 × ℝ ↦ G p.2 p.1)
              (volume.prod (volume.restrict (Ioi 0))) := hae_G.comp_quasiMeasurePreserving
            (hqmp_prod.comp Measure.measurePreserving_swap.quasiMeasurePreserving)
          refine haeG'.ennreal_toReal.aestronglyMeasurable.congr ?_
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)]
            with p hp; rw [hG_eq_P hp p.1, ENNReal.toReal_ofReal (hP_nn hp p.1)]
        have hae_f : AEStronglyMeasurable (fun p : T2 × ℝ ↦
              mFourier (-k) p.1 • ((eL p.2 * P p.2 p.1 : ℝ) : ℂ))
            (volume.prod (volume.restrict (Ioi 0))) :=
          (((mFourier (-k)).continuous.comp continuous_fst).aestronglyMeasurable).smul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable ((Real.continuous_exp.comp
              (continuous_const.mul continuous_snd)).aestronglyMeasurable.mul hae_P))
        refine ⟨hae_f, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hae_f.eNorm]
        refine (lintegral_mono_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          calc ∫⁻ z, ‖mFourier (-k) z • ((eL t * P t z : ℝ) : ℂ)‖ₑ ∂volume
              ≤ ∫⁻ z, wExp t * ENNReal.ofReal (P t z) ∂volume := lintegral_mono fun z ↦ by
                rw [← ofReal_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                  abs_of_pos (Real.exp_pos _), abs_of_nonneg (hP_nn ht z),
                  ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (Real.exp_pos _).le]
                exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal (norm_mFourier_le_one (-k) z))
                  _).trans_eq (by rw [ENNReal.ofReal_one, one_mul])
            _ = wExp t * ENNReal.ofReal (∫ y, g0 y) := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                  lintegral_congr fun z ↦ (hG_eq_P ht z).symm, hG_int_z ht])).trans_lt
          (by rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hwExp_int]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      rw [integral_congr_ae (ae_of_all _ hpull_z), MeasureTheory.integral_integral_swap hint_joint]
      have hinner_lap : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
          (∫ z : T2, mFourier (-k) z • ((eL t * P t z : ℝ) : ℂ)) =
          (Real.exp (-(torusH1Weight k + lam) * t) : ℂ) *
            mFourierCoeff (fun y : T2 ↦ (g0 y : ℂ)) k := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [show (fun z : T2 ↦ mFourier (-k) z • ((eL t * P t z : ℝ) : ℂ)) =
            fun z ↦ (eL t : ℂ) * (mFourier (-k) z • (P t z : ℂ)) from
            funext fun z ↦ by rw [Complex.ofReal_mul]; simp only [smul_eq_mul]; ring,
          integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          mFourierCoeff_torusHeatKernel_conv ht hg0_int k, ← mul_assoc, ← Complex.ofReal_mul]
        dsimp only [eL]; rw [← Real.exp_add]; congr 3; rw [torusH1Weight_def]; ring
      rw [integral_congr_ae hinner_lap, integral_mul_const]
      have hwpos : 0 < torusH1Weight k + lam := by linarith [torusH1Weight_pos k]
      rw [show (∫ t in Ioi (0 : ℝ), (Real.exp (-(torusH1Weight k + lam) * t) : ℂ)) =
          (((torusH1Weight k + lam)⁻¹ : ℝ) : ℂ) by
        change ∫ t in Ioi (0 : ℝ), Complex.ofRealCLM (Real.exp (-(torusH1Weight k + lam) * t)) = _
        rw [Complex.ofRealCLM.integral_comp_comm
            (integrableOn_exp_mul_Ioi (a := -(torusH1Weight k + lam)) (by linarith) 0),
          integral_exp_mul_Ioi (a := -(torusH1Weight k + lam)) (by linarith) 0, mul_zero,
          Real.exp_zero]; change Complex.ofReal _ = Complex.ofReal _; congr 1
        simp only [Algebra.algebraMap_self, RingHom.id_apply]; field_simp [hwpos.ne']]
      dsimp only [resolventMultiplier]; simp only [Complex.real_smul, ← mul_assoc]; congr 1
      rw [← Complex.ofReal_mul]; congr 1; field_simp [(h1Sqrt_pos k).ne', hwpos.ne']
    rw [← re_compLp_ofReal (torusH1ToL2Torus (flatTorusResolvent lam hlam f)), hC, re_compLp_ofReal]
  have hrT_ae : (torusH1ToL2Torus (flatTorusResolvent lam hlam f) : T2 → ℝ) =ᵐ[volume] h := by
    rw [hres_eq_hLp]; exact hh_memLp.coeFn_toLp
  have hres_ae : (torusH1ToL2 (flatTorusResolvent lam hlam f) : FlatTorus2 → ℝ) =ᵐ[flatTorusVol]
      fun x ↦ h (flatTorus2ToTorus x) := by
    rw [torusH1ToL2_apply]
    exact (coeFn_flatTorus2LpEquiv 2 _).trans
      (measurePreserving_flatTorus2ToTorus.quasiMeasurePreserving.ae_eq_comp hrT_ae)
  refine ⟨hres_ae.mono fun _ hx ↦ hx ▸ ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [hres_ae,
    (measurePreserving_flatTorus2ToTorus.quasiMeasurePreserving.ae hH_ae_lt_top).mono
      fun _ hx ↦ ENNReal.ofReal_toReal hx.ne] with x hx1 hx2
  rw [hx1, hx2]; dsimp only [H, wExp, eL, G]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [show Real.exp (-(1 + lam) * t) = Real.exp (-lam * t) * Real.exp (-t) by
    rw [← Real.exp_add]; congr 1; ring, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]; congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← measurePreserving_flatTorus2ToTorus.lintegral_comp_emb measurableEmbedding_flatTorus2ToTorus
      (fun z : T2 ↦
        ENNReal.ofReal (Real.exp (-t)) * (K t (flatTorus2ToTorus x) z * ENNReal.ofReal (g0 z)))]
  refine lintegral_congr_ae ?_
  filter_upwards [measurePreserving_flatTorus2ToTorus.quasiMeasurePreserving.ae_eq_comp hg0_ae,
    coeFn_flatTorus2LpEquiv 2 gLp] with y hy1 hy2
  have hfy : ENNReal.ofReal (g0 (flatTorus2ToTorus y)) = ENNReal.ofReal (f y) := by
    have h1 : g0 (flatTorus2ToTorus y) = gLp (flatTorus2ToTorus y) := hy1
    have h2 : (flatTorus2LpEquiv 2 gLp : FlatTorus2 → ℝ) y = gLp (flatTorus2ToTorus y) := hy2
    rw [h1, ← h2, (flatTorus2LpEquiv 2).apply_symm_apply f]
  rw [flatTorusHeatKernel_def, ite_eq_left_iff.2 fun h ↦ (h (mem_Ioi.1 ht)).elim, hK_pos ht,
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc, hfy]
/-- Nonnegativity preservation of `flatTorusResolvent` on nonnegative $L^2$ functions. -/
theorem flatTorusResolvent_nonneg_ae (lam : ℝ) (hlam : 0 ≤ lam)
    (f : Lp ℝ 2 (TauCeti.riemannianVolume flatTorus2Model FlatTorus2))
    (hf : ∀ᵐ x ∂(TauCeti.riemannianVolume flatTorus2Model FlatTorus2), 0 ≤ f x) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume flatTorus2Model FlatTorus2),
      0 ≤ (torusH1ToL2 (flatTorusResolvent lam hlam f)) x :=
  (flatTorusResolvent_nonneg_and_ae_eq_lintegral lam hlam f hf).1
/-- Spectral Laplace-transform representation of `flatTorusResolvent` on nonnegative $L^2$
functions. -/
theorem flatTorusResolvent_ae_eq_lintegral (lam : ℝ) (hlam : 0 ≤ lam)
    (f : Lp ℝ 2 (TauCeti.riemannianVolume flatTorus2Model FlatTorus2))
    (hf : ∀ᵐ x ∂(TauCeti.riemannianVolume flatTorus2Model FlatTorus2), 0 ≤ f x) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume flatTorus2Model FlatTorus2),
      ENNReal.ofReal ((torusH1ToL2 (flatTorusResolvent lam hlam f)) x) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t)) *
          ∫⁻ y, ENNReal.ofReal (flatTorusHeatKernel t x y) * ENNReal.ofReal (f y)
            ∂(TauCeti.riemannianVolume flatTorus2Model FlatTorus2) :=
  (flatTorusResolvent_nonneg_and_ae_eq_lintegral lam hlam f hf).2
end Resolvent

/-! ### 5. Main elliptic operator, infinite-dimensionality, and white-noise witnesses -/
section Witnesses
/-- Concrete shifted elliptic heat-kernel operator $-\Delta + 1$ on `FlatTorus2` with energy space
`TorusH1`, shift $c = 1$, and decay rate $\varepsilon = 1$. -/
def flatTorusEllipticOp : EllipticHeatKernelOperator flatTorus2Model FlatTorus2 where
  Energy := TorusH1
  shift := 1
  toL2 := torusH1ToL2
  toL2_injective := torusH1ToL2_injective
  toL2_denseRange := torusH1ToL2_denseRange
  toLq := torusH1ToLq
  toLq_compact := torusH1ToLq_compact
  toLq_ae_eq_toL2 := torusH1ToLq_ae_eq_toL2
  heatKernel := flatTorusHeatKernel
  heatKernel_measurable := flatTorusHeatKernel_measurable
  heatKernel_pos := flatTorusHeatKernel_pos
  heatKernel_symm := flatTorusHeatKernel_symm
  heatKernel_continuous_left := flatTorusHeatKernel_continuous_left
  heatKernel_semigroup := flatTorusHeatKernel_semigroup
  gaussConst₁ := flatTorusGaussConst₁
  gaussConst₂ := flatTorusGaussConst₂
  gaussConst₁_pos := flatTorusGaussConst₁_pos
  gaussConst₂_pos := flatTorusGaussConst₂_pos
  heatKernel_lower := flatTorusHeatKernel_lower
  heatKernel_upper := flatTorusHeatKernel_upper
  decayRate := 1
  decayRate_pos := zero_lt_one
  heatKernel_integral_le := flatTorusHeatKernel_integral_le
  resolvent := flatTorusResolvent
  resolvent_inner_eq := flatTorusResolvent_inner_eq
  resolvent_nonneg_ae := flatTorusResolvent_nonneg_ae
  resolvent_ae_eq_lintegral := flatTorusResolvent_ae_eq_lintegral
/-- Concrete invertible compact-resolvent operator $(-\Delta + 1)^{-1}$ on
$L^2(\mathrm{FlatTorus2})$. -/
def flatTorusInvertibleOp : InvertibleCompactOperator flatTorus2Model FlatTorus2 where
  invOp := torusH1ToL2.comp (flatTorusResolvent 0 le_rfl)
  invOp_injective := fun f g hfg ↦ by
    have hR : flatTorusResolvent 0 le_rfl (f - g) = 0 := torusH1ToL2_injective <| by
      change torusH1ToL2 (flatTorusResolvent 0 le_rfl f) =
        torusH1ToL2 (flatTorusResolvent 0 le_rfl g) at hfg
      rw [map_sub, map_sub, map_zero, sub_eq_zero]; exact hfg
    exact sub_eq_zero.1 (eq_zero_of_forall_inner_torusH1ToL2_eq_zero fun v ↦ by
      have hv := flatTorusResolvent_inner_eq 0 le_rfl (f - g) v
      rw [hR, inner_zero_left, zero_mul, add_zero, real_inner_comm] at hv; exact hv.symm)
  invOp_compact := flatTorusEllipticOp.toL2_compact.comp_clm _
/-- Infinite-dimensionality of `flatTorusEllipticOp.Energy` (`TorusH1`). -/
theorem flatTorus_energy_infiniteDimensional :
    ¬ FiniteDimensional ℝ flatTorusEllipticOp.Energy := by
  let mode (n : ℕ) : Fin 2 → ℤ := ![((n + 1 : ℕ) : ℤ), 0]
  have hmode_inj : Function.Injective mode := fun _ _ hmn ↦ by
    have h0 := congrFun hmn 0; simp only [mode, Matrix.cons_val_zero] at h0; omega
  have hmode_ne (m n : ℕ) : -mode m ≠ mode n := fun h ↦ by
    have h0 := congrFun h 0; simp only [mode, Pi.neg_apply, Matrix.cons_val_zero] at h0; omega
  let e (n : ℕ) : TorusH1 := torusH1Pair (mode n) 1
  have he : LinearIndependent ℝ e := linearIndependent_iff'.2 fun s g hsum i hi ↦ by
    have heval := congrArg (fun u : TorusH1 ↦ u.1 (mode i)) hsum
    change (∑ j ∈ s, g j • e j).1 (mode i) = (0 : TorusH1).1 (mode i) at heval
    simp only [Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply, SetLike.val_smul,
      lp.coeFn_smul, Pi.smul_apply, e, torusH1Pair_coe_apply, ZeroMemClass.coe_zero,
      star_one] at heval
    have hterm (j : ℕ) : g j • ((if mode i = mode j then (1 : ℂ) else 0) +
        if mode i = -mode j then (1 : ℂ) else 0) = if j = i then (g i : ℂ) else 0 := by
      rw [show (if mode i = -mode j then (1 : ℂ) else 0) = 0 from
        ite_eq_right_iff.2 fun h ↦ (hmode_ne j i h.symm).elim, add_zero]
      by_cases hji : j = i
      · subst hji; simp [Complex.real_smul]
      · simp [hji, show mode i ≠ mode j from fun h ↦ hji (hmode_inj h.symm)]
    simp_rw [hterm, Finset.sum_ite_eq', hi] at heval; simpa using heval
  exact fun hfin ↦ by
    have : FiniteDimensional ℝ TorusH1 := hfin; have : Finite ℕ := he.finite; exact not_finite ℕ
/-- Infinite-dimensionality of $L^2(\mathrm{FlatTorus2}, \mathrm{vol}_g)$. -/
theorem flatTorus_lp2_infiniteDimensional :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (TauCeti.riemannianVolume flatTorus2Model FlatTorus2)) :=
  fun hfin ↦ flatTorus_energy_infiniteDimensional <| by
    have : FiniteDimensional ℝ (Lp ℝ 2 flatTorusVol) := hfin
    exact FiniteDimensional.of_injective torusH1ToL2.toLinearMap torusH1ToL2_injective
/-- Existence of a canonical centered Gaussian spatial white noise realization on any Riemannian
manifold $(\mathcal{S}, g)$ via `gaussianProcessLaw`. -/
theorem exists_isRiemannianWhiteNoise.{uE, uH, uS}
    {ME : Type uE} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
    {MH : Type uH} [TopologicalSpace MH] (I : ModelWithCorners ℝ ME MH)
    {S : Type uS} [TopologicalSpace S] [ChartedSpace MH S] [IsManifold I 1 S]
    [MeasurableSpace S] [BorelSpace S] [LindelofSpace S]
    [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)] :
    ∃ (Ω : Type uS) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ξ : (S → ℝ) → Ω → ℝ), IsRiemannianWhiteNoise I μ ξ := by
  classical
  let H := Lp ℝ 2 (TauCeti.riemannianVolume I S); let K : H → H → ℝ := fun u v ↦ ⟪u, v⟫_ℝ
  have hK : IsCovarianceKernel K := isCovarianceKernel_inner (id : H → H)
  let μ : Measure (H → ℝ) := gaussianProcessLaw (0 : H → ℝ) K hK
  let toL2 : (S → ℝ) → H := fun φ ↦
    if h : MemLp φ 2 (TauCeti.riemannianVolume I S) then h.toLp φ else 0
  let ξ : (S → ℝ) → (H → ℝ) → ℝ := fun φ ω ↦ ω (toL2 φ)
  have hgp_eval := isGaussianProcess_eval_gaussianProcessLaw (0 : H → ℝ) K hK
  have hmean : ∀ u : H, ∫ ω, ω u ∂μ = 0 := fun u ↦ integral_eval_gaussianProcessLaw 0 K hK u
  have hlp (a : H) : MemLp (fun ω : H → ℝ ↦ ω a) 2 μ := (hgp_eval.hasGaussianLaw_eval a).memLp_two
  have hmul (u v : H) : ∫ ω, ω u * ω v ∂μ = ⟪u, v⟫_ℝ := by
    have hcov := covariance_eq_sub (hlp u) (hlp v)
    rw [hmean u, zero_mul, sub_zero, covariance_eval_gaussianProcessLaw 0 K hK u v] at hcov
    simpa [Pi.mul_apply, K] using hcov.symm
  have hlin (a b : ℝ) (u v : H) : ∀ᵐ ω ∂μ, ω (a • u + b • v) = a * ω u + b * ω v := by
    let w := a • u + b • v
    have hL (x y : H) : ⟪(hlp x).toLp _, (hlp y).toLp _⟫_ℝ = ⟪x, y⟫_ℝ := by
      rw [L2.inner_def, ← hmul x y]; refine integral_congr_ae ?_
      filter_upwards [(hlp x).coeFn_toLp, (hlp y).coeFn_toLp] with _ h₁ h₂; simp [h₁, h₂, mul_comm]
    let d : Lp ℝ 2 μ := (hlp w).toLp _ - (a • (hlp u).toLp _ + b • (hlp v).toLp _)
    have hd0 : d = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <| by
      rw [← real_inner_self_eq_norm_sq]
      simp only [d, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, hL]
      simp only [w, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_comm v u]; ring
    filter_upwards [Lp.coeFn_sub ((hlp w).toLp _) (a • (hlp u).toLp _ + b • (hlp v).toLp _),
      Lp.coeFn_add (a • (hlp u).toLp _) (b • (hlp v).toLp _), Lp.coeFn_smul a ((hlp u).toLp _),
      Lp.coeFn_smul b ((hlp v).toLp _), (hlp w).coeFn_toLp, (hlp u).coeFn_toLp, (hlp v).coeFn_toLp,
      hd0 ▸ Lp.coeFn_zero ℝ 2 μ] with ω hsub hadd hsm1 hsm2 hw hu hv h0
    have h1 : (d : (H → ℝ) → ℝ) ω = 0 := h0
    simp only [d, hsub, Pi.sub_apply, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, smul_eq_mul,
      hw, hu, hv, sub_eq_zero] at h1; exact h1
  have htoL2 {φ} (h : MemLp φ 2 (TauCeti.riemannianVolume I S)) : toL2 φ = h.toLp φ := by
    simp only [toL2, h, dite_true]
  refine ⟨(H → ℝ), Function.Surjective.nontrivial (f := fun ω : H → ℝ ↦ ω 0)
    fun r ↦ ⟨fun _ ↦ r, rfl⟩, inferInstance, μ, ξ, ⟨hgp_eval.comp_right toL2, ?_, ?_, ?_,
    fun φ _ ↦ hmean (toL2 φ), fun φ₁ φ₂ h₁ h₂ ↦ ?_⟩⟩
  · have h0 : toL2 0 = 0 := by
      rw [htoL2 MemLp.zero]
      exact Lp.ext (MemLp.coeFn_toLp MemLp.zero |>.trans (Lp.coeFn_zero ℝ 2 _).symm)
    exact (hlin 0 0 0 0).mono fun _ hω ↦ by simpa [ξ, h0] using hω
  · intro φ₁ φ₂ h₁ h₂
    have hadd : toL2 (φ₁ + φ₂) = toL2 φ₁ + toL2 φ₂ := by
      rw [htoL2 (h₁.add h₂), htoL2 h₁, htoL2 h₂]; exact MemLp.toLp_add h₁ h₂
    exact (hlin 1 1 (toL2 φ₁) (toL2 φ₂)).mono fun _ hω ↦ by simpa [ξ, hadd] using hω
  · intro c φ hφ
    have hsm : toL2 (c • φ) = c • toL2 φ := by
      rw [htoL2 (hφ.const_smul c), htoL2 hφ]; exact MemLp.toLp_const_smul c hφ
    exact (hlin c 0 (toL2 φ) 0).mono fun _ hω ↦ by simpa [ξ, hsm] using hω
  · rw [show (fun ω ↦ ξ φ₁ ω * ξ φ₂ ω) = fun ω ↦ ω (toL2 φ₁) * ω (toL2 φ₂) from rfl, hmul,
      htoL2 h₁, htoL2 h₂, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with _ hz₁ hz₂; simp [hz₁, hz₂, mul_comm]
/-- Specialization of `exists_isRiemannianWhiteNoise` to `FlatTorus2`. -/
theorem exists_isRiemannianWhiteNoise_flatTorus2 :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ξ : (FlatTorus2 → ℝ) → Ω → ℝ), IsRiemannianWhiteNoise flatTorus2Model μ ξ :=
  exists_isRiemannianWhiteNoise flatTorus2Model
end Witnesses

end Papers.arxiv_2202_09628

