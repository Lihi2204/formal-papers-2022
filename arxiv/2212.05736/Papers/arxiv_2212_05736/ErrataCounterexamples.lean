module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of
   mean field type control system with major agent", arXiv:2212.05736 (v1),
   https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 Yurii Averboukh, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2212_05736.Discrepancy
public import Papers.arxiv_2212_05736.EulerApprox
public import Papers.arxiv_2212_05736.Trajectories

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Genuine-Carrier Counterexamples to Three Estimates in `arXiv:2212.05736v1`

This module constructs concrete, self-contained counterexamples on the canonical state,
Wasserstein, relaxed-control, Euler-delay, and dynamics carriers (`StateSpace`, `WassSpace`,
`RelaxedControl`, `MinorDynamics`, `MajorDynamics`, `IsMotion`, `IsMajorTraj`, `paperGrowthBound`,
`eulerApproxMajor`, `eulerApproxMinor`, `eulerApproxMeasure`, `tildeA`, `barA`) demonstrating
three mathematical discrepancies in Yurii Averboukh,
*"Stability analysis of mean field type control system with major agent"* (`arXiv:2212.05736v1`):

1. **Equation `(6)` (`counterexample_paperGrowthBound`)**:
   On $d = d' = 1$, $p = 1$, $A = 1$, $T = 5$, $x_0 = y_0 = 1$, $m_0 = \delta_1$ with coupled
   linear drifts $f_I(t, x, m, y, u) = 1 + x + \int z\,dm(z)$, $f_{II}(t, x, m, y, v) = y$, and
   $g(t, y, m, v) = 1 + y + \int z\,dm(z)$ (which belong to $\mathrm{SLLL}_0[1]$ and
   $\mathrm{SLLL}^0[1]$), the exact motion grows at rate
   $\lambda_1 = (3 + \sqrt{5})/2 \approx 2.618$ and violates
   `paperGrowthBound 1 1 1 5 = 3 * Real.exp 10` at $t = 5$, confirming that exponent
   $2 c_3 T$ in `(6)` must be repaired to $3 c_3 T$ (`growthBound`).
2. **Lemmas 5.1–5.2 (`counterexample_lemma51_first_step`, `counterexample_lemma51_eulerApprox`,
   `counterexample_lemma52_first_step`)**:
   On the first Euler step $[0, T/N]$ with $y_0 = 0$, $m_0 = \delta_0$, $A = 1$, $g = 1$, $f_I = 1$,
   $f_{II} = 0$, the piecewise-frozen Euler step satisfies
   $\|\hat{y}^N(t)\| + \varsigma_1(\hat{m}^N(t)) = 2t > t e^{2t}$ for $t \in (0, \tfrac{1}{2}\ln 2)$
   (in particular at $t = 1/4$), refuting the paper's un-repaired Lemma 5.1 bound
   $(t + \|y_0\| + 2\varsigma_p(m_0)) e^{2At}$ where a factor of $2A$ was omitted. Likewise, with
   $A = 3$, $f_I = 3$, $f_{II} = 0$, $g = 0$, $x_0 = 0$, $y_0 = 0$, $m_0 = \delta_0$,
   $\|\hat{x}^1(1/20, 0, \xi)\| = 3/20 > (1/20)(e^{3/20} + e^{3/10})$, refuting Lemma 5.2's
   missing factor $A$ in $(\|x_0\| + t) e^{At}$.
3. **Lemma 6.1 (`counterexample_lemma61_pointwise_tildeA`)**:
   On $d' = 1$, $T = 2$, $V = \mathrm{Bool}$, $g(t, y, m, v) = y + (\text{if } v \text{ then } 1
   \text{ else } -1)$, $y_0 = 0$, bang-bang controls $\zeta, \zeta' \in \mathcal{V}$ switching at
   $t = 1$ have identical terminal integrated action at $t = 2$ ($\tilde{a}(2) = 0$) yet distinct
   terminal states $\|y(2) - y'(2)\| = 2(e - 1)^2 > 0$, showing why Lemma 6.1 requires
   $\sup_{s \in [0, t]}$ in $\tilde{a}, \bar{a}, \hat{a}$.

## Main declarations

* `coord0`, `vec1`: canonical 1-dimensional coordinate projection and embedding on `StateSpace 1`.
* `erratum1MinorDyn`, `erratum1MajorDyn`, `counterexample_paperGrowthBound`: counterexample to
  equation `(6)` (`paperGrowthBound`).
* `erratum2MinorDyn`, `erratum2MajorDyn`, `counterexample_lemma51_first_step`,
  `counterexample_lemma51_eulerApprox`, `counterexample_lemma52_first_step`: counterexamples to
  Lemmas 5.1–5.2 on the first Euler step.
* `erratum3MajorDyn`, `zetaSwitch1`, `zetaSwitch2`, `counterexample_lemma61_pointwise_tildeA`:
  counterexample to pointwise $\tilde{a}(t)$ in Lemma 6.1.

## Source correspondence

Source file: `averboukh-stability_DI_ab.tex` (`arXiv:2212.05736v1`).

* Equation `(6)`: `counterexample_paperGrowthBound`.
* Lemmas 5.1–5.2: `counterexample_lemma51_first_step`, `counterexample_lemma51_eulerApprox`,
  `counterexample_lemma52_first_step`.
* Lemma 6.1: `counterexample_lemma61_pointwise_tildeA`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical discussion and repaired bounds.
-/

public section

noncomputable section

open Filter Set MeasureTheory TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_05736

section OneDimHelpers

private instance instFactOneLeOne : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩

/-- Scalar coordinate of a vector in `StateSpace 1 = EuclideanSpace ℝ (Fin 1)`. -/
def coord0 (x : StateSpace 1) : ℝ := x 0

/-- Definitional formula for `coord0`. -/
theorem coord0_def : coord0 = fun x : StateSpace 1 ↦ x 0 := by
  unfold coord0; rfl

/-- Pointwise evaluation formula for `coord0`. -/
@[simp, grind =]
theorem coord0_apply (x : StateSpace 1) : coord0 x = x 0 := by
  unfold coord0; rfl

/-- Embed a real number into `StateSpace 1`. -/
def vec1 (c : ℝ) : StateSpace 1 := EuclideanSpace.single 0 c

/-- Definitional formula for `vec1`. -/
theorem vec1_def : vec1 = fun c : ℝ ↦ EuclideanSpace.single (0 : Fin 1) c := by
  unfold vec1; rfl

/-- Pointwise evaluation formula for `vec1`. -/
@[simp, grind =]
theorem vec1_apply (c : ℝ) : vec1 c = EuclideanSpace.single 0 c := by
  unfold vec1; rfl

private theorem coord0_vec1 (c : ℝ) : coord0 (vec1 c) = c := by
  simp [coord0_apply, vec1_apply]

private theorem vec1_coord0 (x : StateSpace 1) : vec1 (coord0 x) = x := by
  ext i; fin_cases i; simp [vec1_apply, coord0_apply]

private theorem vec1_add (a b : ℝ) : vec1 (a + b) = vec1 a + vec1 b := by
  ext i; fin_cases i; simp [vec1_apply]

private theorem vec1_sub (a b : ℝ) : vec1 (a - b) = vec1 a - vec1 b := by
  ext i; fin_cases i; simp [vec1_apply]

private theorem vec1_smul (a b : ℝ) : vec1 (a * b) = a • vec1 b := by
  ext i; fin_cases i; simp [vec1_apply]

private theorem norm_vec1 (c : ℝ) : ‖vec1 c‖ = |c| := by
  rw [vec1_apply, EuclideanSpace.norm_eq, Finset.univ_unique, Finset.sum_singleton]
  simpa using Real.sqrt_sq_eq_abs c

private theorem norm_state1 (x : StateSpace 1) : ‖x‖ = |coord0 x| := by
  conv_lhs => rw [← vec1_coord0 x]
  exact norm_vec1 (coord0 x)

private theorem abs_coord0_sub_le (x y : StateSpace 1) : |coord0 x - coord0 y| ≤ ‖x - y‖ := by
  have h := norm_state1 (x - y)
  have hsub : coord0 (x - y) = coord0 x - coord0 y := by simp [coord0_apply]
  rw [hsub] at h
  exact h.ge

private theorem lipschitzWith_coord0 : LipschitzWith 1 coord0 :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_coord0_sub_le x y

private theorem continuous_coord0 : Continuous coord0 :=
  lipschitzWith_coord0.continuous

private theorem continuous_vec1 : Continuous vec1 :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, ← vec1_sub, norm_vec1, Real.dist_eq]).continuous

private def coord0CLM : StateSpace 1 →L[ℝ] ℝ where
  toFun := coord0
  map_add' x y := by simp [coord0_apply]
  map_smul' a x := by simp [coord0_apply]
  cont := continuous_coord0

private def vec1CLM : ℝ →L[ℝ] StateSpace 1 where
  toFun := vec1
  map_add' := vec1_add
  map_smul' a b := by simpa using vec1_smul a b
  cont := continuous_vec1

private theorem integral_vec1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :
    (∫ ω, vec1 (f ω) ∂μ) = vec1 (∫ ω, f ω ∂μ) := by
  by_cases hf : Integrable f μ
  · exact vec1CLM.integral_comp_comm hf
  · have hnot : ¬ Integrable (fun ω ↦ vec1 (f ω)) μ := by
      intro hvec
      have hcomp : Integrable (fun ω ↦ coord0CLM (vec1 (f ω))) μ := coord0CLM.integrable_comp hvec
      have heq : (fun ω ↦ coord0CLM (vec1 (f ω))) = f := funext fun ω ↦ coord0_vec1 (f ω)
      rw [heq] at hcomp
      exact hf hcomp
    rw [integral_undef hf, integral_undef hnot]
    ext i; fin_cases i; simp [vec1_apply]

private theorem setIntegral_vec1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Set Ω) (f : Ω → ℝ) :
    (∫ ω in s, vec1 (f ω) ∂μ) = vec1 (∫ ω in s, f ω ∂μ) :=
  integral_vec1 (μ.restrict s) f

private theorem intervalIntegral_vec1 (a b : ℝ) (f : ℝ → ℝ) :
    (∫ τ in a..b, vec1 (f τ)) = vec1 (∫ τ in a..b, f τ) := by
  rcases le_total a b with hab | hab
  · simp only [intervalIntegral.integral_of_le hab, setIntegral_vec1]
  · simp only [intervalIntegral.integral_of_ge hab, setIntegral_vec1]
    ext i; fin_cases i; simp [vec1_apply]

/-- First moment (mean) $\int_{\mathbb{R}} z\,dm(z)$ of $m \in \mathcal{P}^1(\mathbb{R})$. -/
private def wassMean (m : WassSpace 1 1) : ℝ :=
  ∫ z : StateSpace 1, coord0 z
    ∂((m : ProbabilityMeasure (StateSpace 1)) : Measure (StateSpace 1))

private theorem wassMean_dirac (x : StateSpace 1) : wassMean (diracWass 1 x) = coord0 x := by
  rw [wassMean, coe_diracWass]
  simp [diracProba]

private theorem le_toReal_ofReal (r : ℝ) : r ≤ (ENNReal.ofReal r).toReal := by
  by_cases hr : 0 ≤ r
  · rw [ENNReal.toReal_ofReal hr]
  · push Not at hr
    rw [ENNReal.ofReal_of_nonpos hr.le]
    simpa using hr.le

private theorem abs_wassMean_sub_le_dist (m₁ m₂ : WassSpace 1 1) :
    |wassMean m₁ - wassMean m₂| ≤ dist m₁ m₂ := by
  have hsub : ∀ a b : WassSpace 1 1, wassMean a - wassMean b ≤ dist a b := by
    intro a b
    have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one lipschitzWith_coord0
      (a.hasFiniteMoment.integrable_of_lipschitzWith lipschitzWith_coord0)
      (b.hasFiniteMoment.integrable_of_lipschitzWith lipschitzWith_coord0)
    have hfin : TauCeti.wassersteinEDist 1
        ((a : ProbabilityMeasure (StateSpace 1)) : Measure (StateSpace 1))
        ((b : ProbabilityMeasure (StateSpace 1)) : Measure (StateSpace 1)) ≠ ∞ := by
      rw [← TauCeti.WassersteinSpace.edist_def]
      exact edist_ne_top a b
    have hto := ENNReal.toReal_mono hfin hkr
    rw [← TauCeti.WassersteinSpace.dist_def] at hto
    exact (le_toReal_ofReal _).trans hto
  rw [abs_le]
  refine ⟨?_, hsub m₁ m₂⟩
  have h2 := hsub m₂ m₁
  rw [dist_comm] at h2
  linarith

private theorem abs_wassMean_le_momentNorm (m : WassSpace 1 1) :
    |wassMean m| ≤ momentNorm 1 m := by
  have h0 : wassMean (diracWass 1 0) = 0 := by simp [wassMean_dirac, coord0_apply]
  have h1 := abs_wassMean_sub_le_dist m (diracWass 1 0)
  rw [h0, sub_zero, dist_comm, ← momentNorm_eq_dist_dirac] at h1
  exact h1

private theorem continuous_wassMean : Continuous wassMean :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun m₁ m₂ ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
      abs_wassMean_sub_le_dist m₁ m₂).continuous

private theorem dist_diracWass_one (x₁ x₂ : StateSpace 1) :
    dist (diracWass 1 x₁) (diracWass 1 x₂) = ‖x₁ - x₂‖ := by
  simp only [TauCeti.WassersteinSpace.dist_def, coe_diracWass, diracProba,
    ProbabilityMeasure.coe_mk, TauCeti.wassersteinEDist_dirac_left measurable_edist,
    eLpNorm_dirac (fun y : StateSpace 1 ↦ edist x₁ y) x₂ one_ne_zero]
  rw [edist_dist, eNorm_eq_self, ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm]

private theorem continuous_diracWass_one :
    Continuous (diracWass 1 : StateSpace 1 → WassSpace 1 1) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x₁ x₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_diracWass_one, dist_eq_norm]).continuous

end OneDimHelpers

section Erratum1GrowthBound

/-- Coupled linear minor-agent dynamics $f_I(t,x,m,y,u) = 1 + x + \int z\,dm(z)$,
$f_{II}(t,x,m,y,v) = y$ on $d = d' = 1$, $p = 1$, $T = 5$. -/
def erratum1MinorDyn : MinorDynamics 5 1 1 1 Unit Unit where
  fI _ x m _ _ := vec1 (1 + coord0 x + wassMean m)
  fII _ _ _ y _ := vec1 (coord0 y)
  continuous_fI := continuous_vec1.comp
    ((continuous_const.add (continuous_coord0.comp (continuous_fst.comp continuous_snd))).add
      (continuous_wassMean.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  continuous_fII := continuous_vec1.comp
    (continuous_coord0.comp (continuous_fst.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd))))

/-- Coupled linear major-agent dynamics $g(t,y,m,v) = 1 + y + \int z\,dm(z)$ on
$d = d' = 1$, $p = 1$, $T = 5$. -/
def erratum1MajorDyn : MajorDynamics 5 1 1 1 Unit where
  g _ y m _ := vec1 (1 + coord0 y + wassMean m)
  continuous_g := continuous_vec1.comp
    ((continuous_const.add (continuous_coord0.comp (continuous_fst.comp continuous_snd))).add
      (continuous_wassMean.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))

/-- `erratum1MinorDyn` satisfies `IsSLLL0 1`. -/
theorem erratum1MinorDyn_isSLLL0 : IsSLLL0 1 erratum1MinorDyn := by
  refine ⟨fun _ x m y _ _ ↦ ?_, fun _ ↦ ⟨1, 1, zero_le_one, zero_le_one, ?_, ?_⟩⟩
  · simp only [erratum1MinorDyn, norm_vec1, one_mul]
    rw [norm_state1 x, norm_state1 y]
    have hm := abs_wassMean_le_momentNorm m
    have h1 : |1 + coord0 x + wassMean m| ≤ 1 + |coord0 x| + |wassMean m| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (by norm_num)) le_rfl)
    linarith
  · intro _ x₁ x₂ m₁ m₂ y₁ y₂ _ _ _ _ _
    simp only [erratum1MinorDyn, ← vec1_sub, norm_vec1, one_mul]
    have h1 : 1 + coord0 x₁ + wassMean m₁ - (1 + coord0 x₂ + wassMean m₂) =
        (coord0 x₁ - coord0 x₂) + (wassMean m₁ - wassMean m₂) := by ring
    rw [h1]
    have hx := abs_coord0_sub_le x₁ x₂
    have hm := abs_wassMean_sub_le_dist m₁ m₂
    have hy := norm_nonneg (y₁ - y₂)
    linarith [abs_add_le (coord0 x₁ - coord0 x₂) (wassMean m₁ - wassMean m₂)]
  · intro _ x₁ x₂ m₁ m₂ y₁ y₂ _ _ _ _ _
    simp only [erratum1MinorDyn, ← vec1_sub, norm_vec1, one_mul]
    have hy := abs_coord0_sub_le y₁ y₂
    have hx := norm_nonneg (x₁ - x₂)
    have hm := dist_nonneg (x := m₁) (y := m₂)
    linarith

/-- `erratum1MajorDyn` satisfies `IsSLLL0Major 1`. -/
theorem erratum1MajorDyn_isSLLL0Major : IsSLLL0Major 1 erratum1MajorDyn := by
  refine ⟨fun _ y m _ ↦ ?_, fun _ ↦ ⟨1, zero_le_one, ?_⟩⟩
  · simp only [erratum1MajorDyn, norm_vec1, one_mul]
    rw [norm_state1 y]
    have hm := abs_wassMean_le_momentNorm m
    have h1 : |1 + coord0 y + wassMean m| ≤ 1 + |coord0 y| + |wassMean m| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (by norm_num)) le_rfl)
    linarith
  · intro _ y₁ y₂ m₁ m₂ _ _ _ _ _
    simp only [erratum1MajorDyn, ← vec1_sub, norm_vec1, one_mul]
    have h1 : 1 + coord0 y₁ + wassMean m₁ - (1 + coord0 y₂ + wassMean m₂) =
        (coord0 y₁ - coord0 y₂) + (wassMean m₁ - wassMean m₂) := by ring
    rw [h1]
    have hy := abs_coord0_sub_le y₁ y₂
    have hm := abs_wassMean_sub_le_dist m₁ m₂
    linarith [abs_add_le (coord0 y₁ - coord0 y₂) (wassMean m₁ - wassMean m₂)]

private def lam1 : ℝ := (3 + Real.sqrt 5) / 2
private def lam2 : ℝ := (3 - Real.sqrt 5) / 2
private def coeff1 : ℝ := (1 + Real.sqrt 5) / 2
private def coeff2 : ℝ := (1 - Real.sqrt 5) / 2

private def xExact (t : ℝ) : ℝ :=
  coeff1 * Real.exp (lam1 * t) + coeff2 * Real.exp (lam2 * t)

private def yExact (t : ℝ) : ℝ :=
  Real.exp (lam1 * t) + Real.exp (lam2 * t) - 1

private theorem sq_sqrt_five : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private theorem coeff1_add_coeff2 : coeff1 + coeff2 = 1 := by dsimp only [coeff1, coeff2]; ring

private theorem coeff1_mul_lam1 : coeff1 * lam1 = 2 * coeff1 + 1 := by
  dsimp only [coeff1, lam1]; nlinarith [sq_sqrt_five]

private theorem coeff2_mul_lam2 : coeff2 * lam2 = 2 * coeff2 + 1 := by
  dsimp only [coeff2, lam2]; nlinarith [sq_sqrt_five]

private theorem coeff1_add_one : coeff1 + 1 = lam1 := by dsimp only [coeff1, lam1]; ring

private theorem coeff2_add_one : coeff2 + 1 = lam2 := by dsimp only [coeff2, lam2]; ring

private theorem xExact_zero : xExact 0 = 1 := by
  simp only [xExact, mul_zero, Real.exp_zero, mul_one]; exact coeff1_add_coeff2

private theorem yExact_zero : yExact 0 = 1 := by
  simp only [yExact, mul_zero, Real.exp_zero]; norm_num

private theorem hasDerivAt_xExact (t : ℝ) :
    HasDerivAt xExact (1 + 2 * xExact t + yExact t) t := by
  have h1 : HasDerivAt (fun τ ↦ coeff1 * Real.exp (lam1 * τ))
      (coeff1 * (Real.exp (lam1 * t) * lam1)) t :=
    ((Real.hasDerivAt_exp (lam1 * t)).comp t
      ((hasDerivAt_id t).const_mul lam1 |>.congr_deriv (by ring))).const_mul coeff1
  have h2 : HasDerivAt (fun τ ↦ coeff2 * Real.exp (lam2 * τ))
      (coeff2 * (Real.exp (lam2 * t) * lam2)) t :=
    ((Real.hasDerivAt_exp (lam2 * t)).comp t
      ((hasDerivAt_id t).const_mul lam2 |>.congr_deriv (by ring))).const_mul coeff2
  refine (h1.add h2).congr_deriv ?_
  dsimp only [xExact, yExact]
  have hm1 : coeff1 * (Real.exp (lam1 * t) * lam1) = (2 * coeff1 + 1) * Real.exp (lam1 * t) := by
    calc coeff1 * (Real.exp (lam1 * t) * lam1) = (coeff1 * lam1) * Real.exp (lam1 * t) := by ring
      _ = (2 * coeff1 + 1) * Real.exp (lam1 * t) := by rw [coeff1_mul_lam1]
  have hm2 : coeff2 * (Real.exp (lam2 * t) * lam2) = (2 * coeff2 + 1) * Real.exp (lam2 * t) := by
    calc coeff2 * (Real.exp (lam2 * t) * lam2) = (coeff2 * lam2) * Real.exp (lam2 * t) := by ring
      _ = (2 * coeff2 + 1) * Real.exp (lam2 * t) := by rw [coeff2_mul_lam2]
  rw [hm1, hm2]; ring

private theorem hasDerivAt_yExact (t : ℝ) :
    HasDerivAt yExact (1 + xExact t + yExact t) t := by
  have h1 : HasDerivAt (fun τ ↦ Real.exp (lam1 * τ)) (Real.exp (lam1 * t) * lam1) t :=
    (Real.hasDerivAt_exp (lam1 * t)).comp t
      ((hasDerivAt_id t).const_mul lam1 |>.congr_deriv (by ring))
  have h2 : HasDerivAt (fun τ ↦ Real.exp (lam2 * τ)) (Real.exp (lam2 * t) * lam2) t :=
    (Real.hasDerivAt_exp (lam2 * t)).comp t
      ((hasDerivAt_id t).const_mul lam2 |>.congr_deriv (by ring))
  refine ((h1.add h2).sub_const 1).congr_deriv ?_
  dsimp only [xExact, yExact]; rw [← coeff1_add_one, ← coeff2_add_one]; ring

private theorem continuous_xExact : Continuous xExact :=
  (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))

private theorem continuous_yExact : Continuous yExact :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub continuous_const

/-- Exact major-agent trajectory for `erratum1MajorDyn` and `erratum1MinorDyn`. -/
def erratum1MajorCurve : CurveSpace 5 1 where
  toFun t := vec1 (yExact t.1)
  continuous_toFun := continuous_vec1.comp (continuous_yExact.comp continuous_subtype_val)

/-- Exact minor-agent distribution flow $m(t) = \delta_{x(t)}$ for `erratum1MinorDyn`. -/
def erratum1MinorDistCurve : C(TimeInterval 5, WassSpace 1 1) where
  toFun t := diracWass 1 (vec1 (xExact t.1))
  continuous_toFun := continuous_diracWass_one.comp
    (continuous_vec1.comp (continuous_xExact.comp continuous_subtype_val))

private def erratum1MinorFlow (q : StateSpace 1 × RelaxedControl 5 Unit) : CurveSpace 5 1 where
  toFun t := vec1 (xExact t.1 + (coord0 q.1 - 1) * Real.exp t.1)
  continuous_toFun := continuous_vec1.comp
    ((continuous_xExact.comp continuous_subtype_val).add
      (continuous_const.mul (Real.continuous_exp.comp continuous_subtype_val)))

private theorem isMajorTraj_erratum1 (ζ : RelaxedControl 5 Unit) :
    IsMajorTraj erratum1MajorDyn erratum1MinorDistCurve (vec1 1) ζ erratum1MajorCurve := by
  intro t
  have hT5 : (0 : ℝ) ≤ 5 := by norm_num
  have hψ : Continuous (fun r : TimeInterval 5 ↦ vec1 (1 + yExact r.1 + xExact r.1)) :=
    continuous_vec1.comp ((continuous_const.add (continuous_yExact.comp continuous_subtype_val)).add
      (continuous_xExact.comp continuous_subtype_val))
  have hrew : (∫ q : TimeInterval 5 × Unit in {q | q.1.1 ≤ t.1},
      erratum1MajorDyn.g q.1 (erratum1MajorCurve q.1) (erratum1MinorDistCurve q.1) q.2
        ∂((ζ : FiniteMeasure (TimeInterval 5 × Unit)) : Measure (TimeInterval 5 × Unit))) =
      ∫ q : TimeInterval 5 × Unit in {q | q.1.1 ≤ t.1},
        vec1 (1 + yExact q.1.1 + xExact q.1.1)
          ∂((ζ : FiniteMeasure (TimeInterval 5 × Unit)) : Measure (TimeInterval 5 × Unit)) := by
    refine setIntegral_congr_fun
      (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).measurableSet
      fun q _ ↦ ?_
    simp [erratum1MajorDyn, erratum1MajorCurve, erratum1MinorDistCurve, wassMean_dirac]
  rw [hrew, setIntegral_relaxedControl_fst hT5 ζ t hψ, intervalIntegral_vec1]
  change vec1 (yExact t.1) = vec1 1 + vec1 _
  rw [← vec1_add]
  congr 1
  have hcongr : (∫ τ in (0 : ℝ)..t.1,
      (1 + yExact (clampTime hT5 τ).1 + xExact (clampTime hT5 τ).1)) =
      ∫ τ in (0 : ℝ)..t.1, (1 + xExact τ + yExact τ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le t.2.1] at hτ
    rw [clampTime_of_mem hT5 ⟨hτ.1, hτ.2.trans t.2.2⟩]
    ring
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hasDerivAt_yExact τ)
    (((continuous_const.add continuous_xExact).add continuous_yExact).intervalIntegrable 0 t.1),
    yExact_zero]
  ring

private theorem isMinorTraj_erratum1 (q : StateSpace 1 × RelaxedControl 5 Unit)
    (ζ : RelaxedControl 5 Unit) :
    IsMinorTraj erratum1MinorDyn erratum1MinorDistCurve erratum1MajorCurve q.1 q.2 ζ
      (erratum1MinorFlow q) := by
  intro t
  have hT5 : (0 : ℝ) ≤ 5 := by norm_num
  let z (τ : ℝ) : ℝ := xExact τ + (coord0 q.1 - 1) * Real.exp τ
  have hz_deriv : ∀ τ : ℝ,
      HasDerivAt z (1 + 2 * xExact τ + (coord0 q.1 - 1) * Real.exp τ + yExact τ) τ :=
    fun τ ↦ ((hasDerivAt_xExact τ).add
      ((Real.hasDerivAt_exp τ).const_mul (coord0 q.1 - 1))).congr_deriv (by ring)
  have hψI : Continuous (fun r : TimeInterval 5 ↦ vec1 (1 + z r.1 + xExact r.1)) :=
    continuous_vec1.comp ((continuous_const.add
      ((continuous_xExact.comp continuous_subtype_val).add
        (continuous_const.mul (Real.continuous_exp.comp continuous_subtype_val)))).add
      (continuous_xExact.comp continuous_subtype_val))
  have hψII : Continuous (fun r : TimeInterval 5 ↦ vec1 (yExact r.1)) :=
    continuous_vec1.comp (continuous_yExact.comp continuous_subtype_val)
  have hrewI : (∫ w : TimeInterval 5 × Unit in {w | w.1.1 ≤ t.1},
      erratum1MinorDyn.fI w.1 (erratum1MinorFlow q w.1)
        (erratum1MinorDistCurve w.1) (erratum1MajorCurve w.1) w.2
        ∂((q.2 : FiniteMeasure (TimeInterval 5 × Unit)) : Measure (TimeInterval 5 × Unit))) =
      ∫ w : TimeInterval 5 × Unit in {w | w.1.1 ≤ t.1},
        vec1 (1 + z w.1.1 + xExact w.1.1)
          ∂((q.2 : FiniteMeasure (TimeInterval 5 × Unit)) : Measure (TimeInterval 5 × Unit)) := by
    refine setIntegral_congr_fun
      (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).measurableSet
      fun w _ ↦ ?_
    simp [erratum1MinorDyn, erratum1MinorFlow, erratum1MinorDistCurve, wassMean_dirac, z]
  have hrewII : (∫ w : TimeInterval 5 × Unit in {w | w.1.1 ≤ t.1},
      erratum1MinorDyn.fII w.1 (erratum1MinorFlow q w.1)
        (erratum1MinorDistCurve w.1) (erratum1MajorCurve w.1) w.2
        ∂((ζ : FiniteMeasure (TimeInterval 5 × Unit)) : Measure (TimeInterval 5 × Unit))) =
      ∫ w : TimeInterval 5 × Unit in {w | w.1.1 ≤ t.1},
        vec1 (yExact w.1.1)
          ∂((ζ : FiniteMeasure (TimeInterval 5 × Unit)) : Measure (TimeInterval 5 × Unit)) := by
    refine setIntegral_congr_fun
      (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).measurableSet
      fun w _ ↦ ?_
    simp [erratum1MinorDyn, erratum1MajorCurve]
  rw [hrewI, hrewII, setIntegral_relaxedControl_fst hT5 q.2 t hψI,
    setIntegral_relaxedControl_fst hT5 ζ t hψII,
    intervalIntegral_vec1, intervalIntegral_vec1, ← vec1_coord0 q.1, ← vec1_add, ← vec1_add]
  change vec1 (xExact t.1 + (coord0 q.1 - 1) * Real.exp t.1) = vec1 _
  congr 1
  have hcont1 : Continuous (fun τ : ℝ ↦ 1 + z (clampTime hT5 τ).1 + xExact (clampTime hT5 τ).1) :=
    (continuous_const.add ((continuous_xExact.comp (continuous_subtype_val.comp
      (continuous_clampTime hT5))).add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_subtype_val.comp (continuous_clampTime hT5)))))).add
      (continuous_xExact.comp (continuous_subtype_val.comp (continuous_clampTime hT5)))
  dsimp only [z] at hcont1
  have hcont2 : Continuous (fun τ : ℝ ↦ yExact (clampTime hT5 τ).1) :=
    continuous_yExact.comp (continuous_subtype_val.comp (continuous_clampTime hT5))
  rw [add_assoc, ← intervalIntegral.integral_add (hcont1.intervalIntegrable 0 t.1)
    (hcont2.intervalIntegrable 0 t.1)]
  have hcongr : (∫ τ in (0 : ℝ)..t.1,
      (1 + z (clampTime hT5 τ).1 + xExact (clampTime hT5 τ).1 + yExact (clampTime hT5 τ).1)) =
      ∫ τ in (0 : ℝ)..t.1, (1 + 2 * xExact τ + (coord0 q.1 - 1) * Real.exp τ + yExact τ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le t.2.1] at hτ
    rw [clampTime_of_mem hT5 ⟨hτ.1, hτ.2.trans t.2.2⟩]
    dsimp only [z]; ring
  have hcont_rhs : Continuous
      (fun τ : ℝ ↦ 1 + 2 * xExact τ + (coord0 q.1 - 1) * Real.exp τ + yExact τ) :=
    ((continuous_const.add (continuous_const.mul continuous_xExact)).add
      (continuous_const.mul Real.continuous_exp)).add continuous_yExact
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hz_deriv τ)
    (hcont_rhs.intervalIntegrable 0 t.1)]
  simp [z, xExact_zero]

private theorem continuous_minorFlowSlice (ξ₀ : RelaxedControl 5 Unit) :
    Continuous (fun x : StateSpace 1 ↦ erratum1MinorFlow (x, ξ₀)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_vec1.comp
    ((continuous_xExact.comp (continuous_subtype_val.comp continuous_snd)).add
      (((continuous_coord0.comp continuous_fst).sub continuous_const).mul
        (Real.continuous_exp.comp (continuous_subtype_val.comp continuous_snd)))))

/-- `(erratum1MinorDistCurve, erratum1MajorCurve)` is a motion for `(erratum1MinorDyn,
erratum1MajorDyn)` with initial data `m₀ = diracWass 1 (vec1 1)` and `y₀ = vec1 1`. -/
theorem isMotion_erratum1
    (α : MinorControlDist 5 1 1 Unit (diracWass 1 (vec1 1)))
    (ζ : RelaxedControl 5 Unit) :
    IsMotion erratum1MinorDyn erratum1MajorDyn (diracWass 1 (vec1 1)) (vec1 1)
      α ζ erratum1MinorDistCurve erratum1MajorCurve := by
  let ξ₀ : RelaxedControl 5 Unit := Classical.arbitrary _
  let xCurve₀ : CurveSpace 5 1 := erratum1MinorFlow (vec1 1, ξ₀)
  have hfin_curve : TauCeti.HasFiniteMoment 1
      ((diracProba xCurve₀ : ProbabilityMeasure (CurveSpace 5 1)) :
        Measure (CurveSpace 5 1)) := by
    simp only [diracProba, ProbabilityMeasure.coe_mk]
    exact hasFiniteMoment_dirac 1 xCurve₀
  refine ⟨TauCeti.WassersteinSpace.mk (diracProba xCurve₀) hfin_curve,
    isMajorTraj_erratum1 ζ, fun t ↦ ?_, erratum1MinorFlow, ?_,
    fun q ↦ isMinorTraj_erratum1 q ζ, ?_⟩
  · rw [TauCeti.WassersteinSpace.coe_mk]
    simp [erratum1MinorDistCurve, diracProba, xCurve₀, erratum1MinorFlow]
  · exact ((continuous_minorFlowSlice ξ₀).comp continuous_fst).measurable
  · rw [TauCeti.WassersteinSpace.coe_mk]
    have hfac : erratum1MinorFlow = (fun x : StateSpace 1 ↦ erratum1MinorFlow (x, ξ₀)) ∘ Prod.fst :=
      rfl
    have hmeas1 : Measurable (fun x : StateSpace 1 ↦ erratum1MinorFlow (x, ξ₀)) :=
      (continuous_minorFlowSlice ξ₀).measurable
    rw [hfac, ← Measure.map_map hmeas1 measurable_fst]
    have hfst : (((α : ProbabilityMeasure (StateSpace 1 × RelaxedControl 5 Unit)) :
          Measure (StateSpace 1 × RelaxedControl 5 Unit)).map Prod.fst) =
        Measure.dirac (vec1 1) := by
      have h1 := congrArg ProbabilityMeasure.toMeasure α.fst_eq
      simpa [coe_diracWass, diracProba] using h1
    simp only [diracProba, ProbabilityMeasure.coe_mk, hfst, Measure.map_dirac]
    dsimp only [xCurve₀, vec1]

/-- **Equation `(6)` counterexample (`arXiv:2212.05736v1`, equation `(6)`)**:
For `erratum1MinorDyn ∈ SLLL₀[1]` and `erratum1MajorDyn ∈ SLLL⁰[1]` on $T = 5$ with
$\|y_0\| = 1$ and $\varsigma_1(m_0) = 1$, the exact motion satisfies
`paperGrowthBound ‖y₀‖ (momentNorm 1 m₀) 1 5 < ‖y 5‖ + momentNorm 1 (m 5)`
(specifically $3 e^{10} < \|y(5)\| + \varsigma_1(m(5))$), demonstrating that exponent $2 c_3 T$ in
`(6)` must be repaired to $3 c_3 T$ (`growthBound`). -/
theorem counterexample_paperGrowthBound
    (α : MinorControlDist 5 1 1 Unit (diracWass 1 (vec1 1)))
    (ζ : RelaxedControl 5 Unit) :
    IsSLLL0 1 erratum1MinorDyn ∧
    IsSLLL0Major 1 erratum1MajorDyn ∧
    IsMotion erratum1MinorDyn erratum1MajorDyn (diracWass 1 (vec1 1)) (vec1 1)
      α ζ erratum1MinorDistCurve erratum1MajorCurve ∧
    paperGrowthBound ‖vec1 1‖ (momentNorm 1 (diracWass 1 (vec1 1))) 1 5 <
      ‖erratum1MajorCurve ⟨5, ⟨by norm_num, le_rfl⟩⟩‖ +
        momentNorm 1 (erratum1MinorDistCurve ⟨5, ⟨by norm_num, le_rfl⟩⟩) := by
  refine ⟨erratum1MinorDyn_isSLLL0, erratum1MajorDyn_isSLLL0Major,
    isMotion_erratum1 α ζ, ?_⟩
  have hnorm_y0 : ‖vec1 1‖ = 1 := by rw [norm_vec1, abs_one]
  have hnorm_m0 : momentNorm 1 (diracWass 1 (vec1 1)) = 1 := by
    rw [momentNorm_dirac one_ne_zero ENNReal.one_ne_top, hnorm_y0]
  change (1 + ‖vec1 1‖ + momentNorm 1 (diracWass 1 (vec1 1))) * Real.exp (2 * 1 * 5) < _
  rw [hnorm_y0, hnorm_m0]
  simp only [erratum1MajorCurve, erratum1MinorDistCurve, ContinuousMap.coe_mk,
    momentNorm_dirac one_ne_zero ENNReal.one_ne_top, norm_vec1]
  have hsqrt5 : (22 / 10 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlam1_gt : (13 / 5 : ℝ) < lam1 := by dsimp only [lam1]; linarith
  have hlam2_lt_lam1 : lam2 < lam1 := by
    dsimp only [lam1, lam2]
    linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 5 by norm_num)]
  have hlam2_pos : 0 < lam2 := by
    dsimp only [lam2]
    have hlt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hexp_lam2 : 1 ≤ Real.exp (lam2 * 5) := Real.one_le_exp (by positivity)
  have hexp_lam1_ge : Real.exp 13 ≤ Real.exp (lam1 * 5) := Real.exp_le_exp.mpr (by linarith)
  have hx5_pos : 0 < xExact 5 := by
    dsimp only [xExact, coeff1, coeff2]
    have hdiff : 0 ≤ Real.exp (lam1 * 5) - Real.exp (lam2 * 5) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    have hlin : (1 + Real.sqrt 5) / 2 * Real.exp (lam1 * 5) +
        (1 - Real.sqrt 5) / 2 * Real.exp (lam2 * 5) =
        Real.exp (lam2 * 5) +
          (1 + Real.sqrt 5) / 2 * (Real.exp (lam1 * 5) - Real.exp (lam2 * 5)) := by
      ring
    rw [hlin]
    nlinarith [show (1 : ℝ) < Real.sqrt 5 by linarith]
  have hy5_pos : 0 < yExact 5 := by
    dsimp only [yExact]; linarith [Real.one_le_exp (show (0 : ℝ) ≤ lam1 * 5 by linarith)]
  rw [abs_of_pos hy5_pos, abs_of_pos hx5_pos]
  have hsum_eq : yExact 5 + xExact 5 =
      lam1 * Real.exp (lam1 * 5) + lam2 * Real.exp (lam2 * 5) - 1 := by
    dsimp only [yExact, xExact]; rw [← coeff1_add_one, ← coeff2_add_one]; ring
  rw [hsum_eq]
  norm_num only
  have hexp1_gt : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have hexp13_split : Real.exp 13 = Real.exp 1 ^ 3 * Real.exp 10 := by
    have h1 : (13 : ℝ) = (1 + 1 + 1) + 10 := by norm_num
    rw [h1, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  have hexp10_pos : 0 < Real.exp 10 := Real.exp_pos 10
  have hexp10_ge : (1 : ℝ) ≤ Real.exp 10 := Real.one_le_exp (by norm_num)
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h4_lt_sq : (4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith [sq_nonneg (Real.exp 1 - 2)]
  have h8_lt_cube : (8 : ℝ) < Real.exp 1 ^ 3 := by
    have hcube : Real.exp 1 ^ 3 = Real.exp 1 * Real.exp 1 ^ 2 := by ring
    rw [hcube]
    nlinarith
  have h8_exp10 : 8 * Real.exp 10 < Real.exp 13 := by
    rw [hexp13_split]
    exact mul_lt_mul_of_pos_right h8_lt_cube hexp10_pos
  have hlam_prod : (13 / 5 : ℝ) * Real.exp 13 ≤ lam1 * Real.exp (lam1 * 5) :=
    mul_le_mul hlam1_gt.le hexp_lam1_ge (Real.exp_pos 13).le (by linarith)
  have hlam2_prod : 0 ≤ lam2 * Real.exp (lam2 * 5) := by positivity
  linarith

end Erratum1GrowthBound

section Erratum2Lemma51

/-- Constant drift minor-agent dynamics $f_I(t,x,m,y,u) = 1$, $f_{II}(t,x,m,y,v) = 0$ on
$d = d' = 1$, $p = 1$, $T = 1$. -/
def erratum2MinorDyn : MinorDynamics 1 1 1 1 Unit Unit where
  fI _ _ _ _ _ := vec1 1
  fII _ _ _ _ _ := 0
  continuous_fI := continuous_const
  continuous_fII := continuous_const

/-- Constant drift major-agent dynamics $g(t,y,m,v) = 1$ on $d = d' = 1$, $p = 1$, $T = 1$. -/
def erratum2MajorDyn : MajorDynamics 1 1 1 1 Unit where
  g _ _ _ _ := vec1 1
  continuous_g := continuous_const

/-- `erratum2MinorDyn` satisfies `IsSLLL0 1`. -/
theorem erratum2MinorDyn_isSLLL0 : IsSLLL0 1 erratum2MinorDyn := by
  refine ⟨fun _ x m y _ _ ↦ ?_, fun _ ↦ ⟨0, 0, le_rfl, le_rfl, ?_, ?_⟩⟩
  · simp only [erratum2MinorDyn, norm_vec1, abs_one, norm_zero, add_zero, one_mul]
    linarith [norm_nonneg x, momentNorm_nonneg 1 m, norm_nonneg y]
  · intro _ _ _ _ _ _ _ _ _ _ _ _; simp [erratum2MinorDyn]
  · intro _ _ _ _ _ _ _ _ _ _ _ _; simp [erratum2MinorDyn]

/-- `erratum2MajorDyn` satisfies `IsSLLL0Major 1`. -/
theorem erratum2MajorDyn_isSLLL0Major : IsSLLL0Major 1 erratum2MajorDyn := by
  refine ⟨fun _ y m _ ↦ ?_, fun _ ↦ ⟨0, le_rfl, ?_⟩⟩
  · simp only [erratum2MajorDyn, norm_vec1, abs_one, one_mul]
    linarith [norm_nonneg y, momentNorm_nonneg 1 m]
  · intro _ _ _ _ _ _ _ _ _ _; simp [erratum2MajorDyn]

/-- First-step Euler major-agent state $\hat{y}^1(t)$ on $[0, 1]$ starting from $y_0 = 0$,
$m_0 = \delta_0$. -/
def eulerFirstMajor (ζ : RelaxedControl 1 Unit) (t : TimeInterval 1) : StateSpace 1 :=
  (0 : StateSpace 1) +
    ∫ q : TimeInterval 1 × Unit in {q | q.1.1 ≤ t.1},
      erratum2MajorDyn.g q.1 0 (diracWass 1 0) q.2
        ∂((ζ : FiniteMeasure (TimeInterval 1 × Unit)) : Measure (TimeInterval 1 × Unit))

/-- First-step Euler minor-agent state $\hat{x}^1(t, x_0, \xi)$ on $[0, 1]$ starting from
$m_0 = \delta_0$, $y_0 = 0$. -/
def eulerFirstMinorState (ξ ζ : RelaxedControl 1 Unit) (x₀ : StateSpace 1)
    (t : TimeInterval 1) : StateSpace 1 :=
  x₀ +
    (∫ q : TimeInterval 1 × Unit in {q | q.1.1 ≤ t.1},
      erratum2MinorDyn.fI q.1 x₀ (diracWass 1 0) 0 q.2
        ∂((ξ : FiniteMeasure (TimeInterval 1 × Unit)) : Measure (TimeInterval 1 × Unit))) +
    (∫ q : TimeInterval 1 × Unit in {q | q.1.1 ≤ t.1},
      erratum2MinorDyn.fII q.1 x₀ (diracWass 1 0) 0 q.2
        ∂((ζ : FiniteMeasure (TimeInterval 1 × Unit)) : Measure (TimeInterval 1 × Unit)))

theorem eulerFirstMajor_eq (ζ : RelaxedControl 1 Unit) (t : TimeInterval 1) :
    eulerFirstMajor ζ t = vec1 t.1 := by
  rw [eulerFirstMajor, zero_add]
  change (∫ q : TimeInterval 1 × Unit in {q | q.1.1 ≤ t.1},
    (fun _ : TimeInterval 1 ↦ vec1 1) q.1
      ∂((ζ : FiniteMeasure (TimeInterval 1 × Unit)) : Measure (TimeInterval 1 × Unit))) = vec1 t.1
  rw [setIntegral_relaxedControl_fst zero_le_one ζ t continuous_const,
    intervalIntegral.integral_const, sub_zero, ← vec1_smul, mul_one]

theorem eulerFirstMinorState_zero_eq (ξ ζ : RelaxedControl 1 Unit) (t : TimeInterval 1) :
    eulerFirstMinorState ξ ζ 0 t = vec1 t.1 := by
  rw [eulerFirstMinorState, zero_add]
  have h1 : (∫ q : TimeInterval 1 × Unit in {q | q.1.1 ≤ t.1},
      erratum2MinorDyn.fI q.1 0 (diracWass 1 0) 0 q.2
        ∂((ξ : FiniteMeasure (TimeInterval 1 × Unit)) : Measure (TimeInterval 1 × Unit))) =
      vec1 t.1 := by
    change (∫ q : TimeInterval 1 × Unit in {q | q.1.1 ≤ t.1},
      (fun _ : TimeInterval 1 ↦ vec1 1) q.1
        ∂((ξ : FiniteMeasure (TimeInterval 1 × Unit)) : Measure (TimeInterval 1 × Unit))) =
      vec1 t.1
    rw [setIntegral_relaxedControl_fst zero_le_one ξ t continuous_const,
      intervalIntegral.integral_const, sub_zero, ← vec1_smul, mul_one]
  have h2 : (∫ q : TimeInterval 1 × Unit in {q | q.1.1 ≤ t.1},
      erratum2MinorDyn.fII q.1 0 (diracWass 1 0) 0 q.2
        ∂((ζ : FiniteMeasure (TimeInterval 1 × Unit)) : Measure (TimeInterval 1 × Unit))) = 0 := by
    simp [erratum2MinorDyn]
  rw [h1, h2, add_zero]

/-- **Lemma 5.1 counterexample (`arXiv:2212.05736v1`, Lemma 5.1)**:
For $y_0 = 0$, $m_0 = \delta_0$, $A = 1$, $g = 1$, $f_I = 1$, $f_{II} = 0$, the first Euler step
gives $\|\hat{y}^1(t)\| + \varsigma_1(\hat{m}^1(t)) = 2t >
(t + \|y_0\| + 2\varsigma_1(m_0)) e^{2At}$ for every $t \in (0, \tfrac{1}{2}\ln 2)$, and in
particular at $t = 1/4 \in (0, 1/2)$. -/
theorem counterexample_lemma51_first_step
    (ξ ζ : RelaxedControl 1 Unit) :
    IsSLLL0 1 erratum2MinorDyn ∧
    IsSLLL0Major 1 erratum2MajorDyn ∧
    (∀ t : TimeInterval 1, 0 < t.1 → 2 * t.1 < Real.log 2 →
      (t.1 + ‖(0 : StateSpace 1)‖ + 2 * momentNorm 1 (diracWass 1 (0 : StateSpace 1))) *
        Real.exp (2 * 1 * t.1) <
      ‖eulerFirstMajor ζ t‖ +
        momentNorm 1 (diracWass 1 (eulerFirstMinorState ξ ζ 0 t))) ∧
    (let tQuarter : TimeInterval 1 := ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩
     (tQuarter.1 + ‖(0 : StateSpace 1)‖ + 2 * momentNorm 1 (diracWass 1 (0 : StateSpace 1))) *
       Real.exp (2 * 1 * tQuarter.1) <
     ‖eulerFirstMajor ζ tQuarter‖ +
       momentNorm 1 (diracWass 1 (eulerFirstMinorState ξ ζ 0 tQuarter))) := by
  refine ⟨erratum2MinorDyn_isSLLL0, erratum2MajorDyn_isSLLL0Major, ?_, ?_⟩
  · intro t ht0 htlog
    simp only [eulerFirstMajor_eq, eulerFirstMinorState_zero_eq,
      momentNorm_dirac one_ne_zero ENNReal.one_ne_top, norm_vec1, abs_of_pos ht0,
      norm_zero, add_zero, mul_zero, mul_one]
    have hexp : Real.exp (2 * t.1) < 2 := by
      calc Real.exp (2 * t.1) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr htlog
        _ = 2 := Real.exp_log (by norm_num)
    nlinarith
  · dsimp only
    let tQuarter : TimeInterval 1 := ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩
    simp only [eulerFirstMajor_eq, eulerFirstMinorState_zero_eq,
      momentNorm_dirac one_ne_zero ENNReal.one_ne_top, norm_vec1,
      abs_of_pos (show (0 : ℝ) < tQuarter.1 by norm_num),
      tQuarter, norm_zero, add_zero, mul_zero, mul_one]
    have hexp_half : Real.exp (2 * (1 / 4 : ℝ)) < 2 := by
      have hsq : Real.exp (2 * (1 / 4 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_one_lt_three, Real.exp_pos (2 * (1 / 4 : ℝ))]
    linarith

/-- For `erratum2MinorDyn` and `erratum2MajorDyn` with `N = 1`, `eulerApproxMajor` coincides
with `eulerFirstMajor`. -/
theorem eulerApproxMajor_erratum2_eq
    (α : MinorControlDist 1 1 1 Unit (diracWass 1 (0 : StateSpace 1)))
    (ζ : RelaxedControl 1 Unit) (t : TimeInterval 1) :
    eulerApproxMajor zero_lt_one Nat.one_pos erratum2MinorDyn erratum2MajorDyn
        (0 : StateSpace 1) α ζ t =
      eulerFirstMajor ζ t := by
  rw [eulerApproxMajor_eq_add_integral zero_le_one erratum2MinorDyn_isSLLL0 zero_lt_one
    Nat.one_pos erratum2MajorDyn 0 α ζ t]
  simp [erratum2MajorDyn, eulerFirstMajor, RelaxedControl.measure_def]

/-- For `erratum2MinorDyn` and `erratum2MajorDyn` with `N = 1`, `eulerApproxMinor` coincides
with `eulerFirstMinorState`. -/
theorem eulerApproxMinor_erratum2_eq
    (α : MinorControlDist 1 1 1 Unit (diracWass 1 (0 : StateSpace 1)))
    (ζ : RelaxedControl 1 Unit) (t : TimeInterval 1)
    (x₀ : StateSpace 1) (ξ : RelaxedControl 1 Unit) :
    eulerApproxMinor zero_lt_one Nat.one_pos erratum2MinorDyn erratum2MajorDyn
        (0 : StateSpace 1) α ζ t x₀ ξ =
      eulerFirstMinorState ξ ζ x₀ t := by
  rw [eulerApproxMinor_eq_add_integral zero_le_one erratum2MinorDyn_isSLLL0 zero_lt_one
    Nat.one_pos erratum2MajorDyn 0 α ζ t x₀ ξ]
  simp [erratum2MinorDyn, eulerFirstMinorState, RelaxedControl.measure_def]

private theorem eulerFirstMinorState_eq_add (ξ ζ : RelaxedControl 1 Unit)
    (x₀ : StateSpace 1) (t : TimeInterval 1) :
    eulerFirstMinorState ξ ζ x₀ t = x₀ + vec1 t.1 := by
  rw [eulerFirstMinorState]
  have h1 : (∫ q : TimeInterval 1 × Unit in {q | q.1.1 ≤ t.1},
      erratum2MinorDyn.fI q.1 x₀ (diracWass 1 0) 0 q.2
        ∂((ξ : FiniteMeasure (TimeInterval 1 × Unit)) : Measure (TimeInterval 1 × Unit))) =
      vec1 t.1 := by
    change (∫ q : TimeInterval 1 × Unit in {q | q.1.1 ≤ t.1},
      (fun _ : TimeInterval 1 ↦ vec1 1) q.1
        ∂((ξ : FiniteMeasure (TimeInterval 1 × Unit)) : Measure (TimeInterval 1 × Unit))) =
      vec1 t.1
    rw [setIntegral_relaxedControl_fst zero_le_one ξ t continuous_const,
      intervalIntegral.integral_const, sub_zero, ← vec1_smul, mul_one]
  have h2 : (∫ q : TimeInterval 1 × Unit in {q | q.1.1 ≤ t.1},
      erratum2MinorDyn.fII q.1 x₀ (diracWass 1 0) 0 q.2
        ∂((ζ : FiniteMeasure (TimeInterval 1 × Unit)) : Measure (TimeInterval 1 × Unit))) = 0 := by
    simp [erratum2MinorDyn]
  rw [h1, h2, add_zero]

/-- For `erratum2MinorDyn` and `erratum2MajorDyn` with `N = 1`, `eulerApproxMeasure` equals
`diracWass 1 (vec1 t.1)`. -/
theorem eulerApproxMeasure_erratum2_eq
    (α : MinorControlDist 1 1 1 Unit (diracWass 1 (0 : StateSpace 1)))
    (ζ : RelaxedControl 1 Unit) (t : TimeInterval 1) :
    eulerApproxMeasure zero_lt_one Nat.one_pos erratum2MinorDyn erratum2MajorDyn
        (0 : StateSpace 1) α ζ t =
      diracWass 1 (vec1 t.1) := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [eulerApproxMeasure_eq_map_evalAt zero_lt_one Nat.one_pos erratum2MinorDyn erratum2MajorDyn
      0 α ζ t,
    eulerApproxLaw_toMeasure,
    Measure.map_map (continuous_evalAt t).measurable
      (measurable_eulerApproxCurve zero_lt_one Nat.one_pos erratum2MinorDyn erratum2MajorDyn
        0 α ζ)]
  have hev : (evalAt t ∘ eulerApproxCurve zero_lt_one Nat.one_pos erratum2MinorDyn
      erratum2MajorDyn 0 α ζ) =
      (fun x₀ : StateSpace 1 ↦ id x₀ + vec1 t.1) ∘ Prod.fst := by
    funext q
    rw [Function.comp_apply, evalAt_apply, eulerApproxCurve_apply,
      eulerApproxMinor_erratum2_eq, eulerFirstMinorState_eq_add]; rfl
  rw [hev, ← Measure.map_map (measurable_id.add_const (vec1 t.1)) measurable_fst]
  have hfst : ((α : ProbabilityMeasure (StateSpace 1 × RelaxedControl 1 Unit)).toMeasure.map
      Prod.fst) = Measure.dirac (0 : StateSpace 1) := by
    have h := congrArg ProbabilityMeasure.toMeasure α.fst_eq
    rw [ProbabilityMeasure.toMeasure_map] at h
    simpa [coe_diracWass, diracProba] using h
  rw [hfst, coe_diracWass]
  simp only [diracProba, ProbabilityMeasure.coe_mk, Measure.map_dirac, id_eq, zero_add]

/-- **Lemma 5.1 canonical Euler-delay counterexample (`arXiv:2212.05736v1`, Lemma 5.1)**:
Directly on `eulerApproxMajor` and `eulerApproxMeasure` for `N = 1`, the paper's bound
$(t + \|y_0\| + 2\varsigma_p(m_0)) e^{2At}$ fails for all $t \in (0, \tfrac{1}{2}\ln 2)$ and in
particular at $t = 1/4$. -/
theorem counterexample_lemma51_eulerApprox
    (α : MinorControlDist 1 1 1 Unit (diracWass 1 (0 : StateSpace 1)))
    (ζ : RelaxedControl 1 Unit) :
    IsSLLL0 1 erratum2MinorDyn ∧
    IsSLLL0Major 1 erratum2MajorDyn ∧
    (∀ t : TimeInterval 1, 0 < t.1 → 2 * t.1 < Real.log 2 →
      (t.1 + ‖(0 : StateSpace 1)‖ + 2 * momentNorm 1 (diracWass 1 (0 : StateSpace 1))) *
        Real.exp (2 * 1 * t.1) <
      ‖eulerApproxMajor zero_lt_one Nat.one_pos erratum2MinorDyn erratum2MajorDyn 0 α ζ t‖ +
        momentNorm 1 (eulerApproxMeasure zero_lt_one Nat.one_pos
          erratum2MinorDyn erratum2MajorDyn 0 α ζ t)) ∧
    (let tQuarter : TimeInterval 1 := ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩
     (tQuarter.1 + ‖(0 : StateSpace 1)‖ + 2 * momentNorm 1 (diracWass 1 (0 : StateSpace 1))) *
       Real.exp (2 * 1 * tQuarter.1) <
     ‖eulerApproxMajor zero_lt_one Nat.one_pos erratum2MinorDyn erratum2MajorDyn
         0 α ζ tQuarter‖ +
       momentNorm 1 (eulerApproxMeasure zero_lt_one Nat.one_pos
         erratum2MinorDyn erratum2MajorDyn 0 α ζ tQuarter)) := by
  have h0 := counterexample_lemma51_first_step (Classical.arbitrary (RelaxedControl 1 Unit)) ζ
  refine ⟨h0.1, h0.2.1, ?_, ?_⟩
  · intro t ht0 htlog
    rw [eulerApproxMajor_erratum2_eq, eulerApproxMeasure_erratum2_eq,
      ← zero_add (vec1 t.1), ← eulerFirstMinorState_eq_add
        (Classical.arbitrary (RelaxedControl 1 Unit)) ζ 0 t]
    exact h0.2.2.1 t ht0 htlog
  · dsimp only
    let tQuarter : TimeInterval 1 := ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩
    rw [eulerApproxMajor_erratum2_eq, eulerApproxMeasure_erratum2_eq,
      ← zero_add (vec1 tQuarter.1), ← eulerFirstMinorState_eq_add
        (Classical.arbitrary (RelaxedControl 1 Unit)) ζ 0 tQuarter]
    exact h0.2.2.2

/-- Constant drift minor-agent dynamics $f_I = 3$, $f_{II} = 0$ on $d = d' = 1$, $p = 1$, $T = 1$,
belonging to $\mathrm{SLLL}_0[3]$. -/
def erratum2bMinorDyn : MinorDynamics 1 1 1 1 Unit Unit where
  fI _ _ _ _ _ := vec1 3
  fII _ _ _ _ _ := 0
  continuous_fI := continuous_const
  continuous_fII := continuous_const

/-- Zero major-agent dynamics $g = 0$ on $d = d' = 1$, $p = 1$, $T = 1$. -/
def erratum2bMajorDyn : MajorDynamics 1 1 1 1 Unit where
  g _ _ _ _ := 0
  continuous_g := continuous_const

/-- `erratum2bMinorDyn` satisfies `IsSLLL0 3`. -/
theorem erratum2bMinorDyn_isSLLL0 : IsSLLL0 3 erratum2bMinorDyn := by
  refine ⟨fun _ x m y _ _ ↦ ?_, fun _ ↦ ⟨0, 0, le_rfl, le_rfl, ?_, ?_⟩⟩
  · simp only [erratum2bMinorDyn, norm_vec1, show |(3 : ℝ)| = 3 by norm_num, norm_zero, add_zero]
    linarith [norm_nonneg x, momentNorm_nonneg 1 m, norm_nonneg y]
  · intro _ _ _ _ _ _ _ _ _ _ _ _; simp [erratum2bMinorDyn]
  · intro _ _ _ _ _ _ _ _ _ _ _ _; simp [erratum2bMinorDyn]

/-- `erratum2bMajorDyn` satisfies `IsSLLL0Major 3`. -/
theorem erratum2bMajorDyn_isSLLL0Major : IsSLLL0Major 3 erratum2bMajorDyn := by
  refine ⟨fun _ y m _ ↦ ?_, fun _ ↦ ⟨0, le_rfl, ?_⟩⟩
  · simp only [erratum2bMajorDyn, norm_zero]
    have hm := momentNorm_nonneg 1 m
    have hy := norm_nonneg y
    positivity
  · intro _ _ _ _ _ _ _ _ _ _; simp [erratum2bMajorDyn]

/-- **Lemma 5.2 counterexample (`arXiv:2212.05736v1`, Lemma 5.2)**:
For $A = 3$, $f_I = 3$, $f_{II} = 0$, $g = 0$, $x_0 = 0$, $y_0 = 0$, $m_0 = \delta_0$, $N = 1$, and
$t = 1/20$, $\hat{x}^1(t, 0, \xi) = 3t = 3/20$ strictly exceeds the paper's un-repaired Lemma 5.2
bound $(\|x_0\| + t) e^{At} + (t + \|y_0\| + 2\varsigma_1(m_0)) e^{2At}$ (which omitted the factor
$A$ in front of $t$). -/
theorem counterexample_lemma52_first_step
    (α : MinorControlDist 1 1 1 Unit (diracWass 1 (0 : StateSpace 1)))
    (ξ : RelaxedControl 1 Unit) (ζ : RelaxedControl 1 Unit) :
    let t20 : TimeInterval 1 := ⟨1 / 20, ⟨by norm_num, by norm_num⟩⟩
    IsSLLL0 3 erratum2bMinorDyn ∧
    IsSLLL0Major 3 erratum2bMajorDyn ∧
    (‖(0 : StateSpace 1)‖ + t20.1) * Real.exp (3 * t20.1) +
      (t20.1 + ‖(0 : StateSpace 1)‖ + 2 * momentNorm 1 (diracWass 1 (0 : StateSpace 1))) *
        Real.exp (2 * 3 * t20.1) <
      ‖eulerApproxMinor zero_lt_one Nat.one_pos erratum2bMinorDyn erratum2bMajorDyn
        (0 : StateSpace 1) α ζ t20 (0 : StateSpace 1) ξ‖ := by
  dsimp only
  let t20 : TimeInterval 1 := ⟨1 / 20, ⟨by norm_num, by norm_num⟩⟩
  refine ⟨erratum2bMinorDyn_isSLLL0, erratum2bMajorDyn_isSLLL0Major, ?_⟩
  have hval : eulerApproxMinor zero_lt_one Nat.one_pos erratum2bMinorDyn erratum2bMajorDyn
      (0 : StateSpace 1) α ζ t20 (0 : StateSpace 1) ξ = vec1 (3 / 20) := by
    rw [eulerApproxMinor_eq_add_integral (by norm_num : (0 : ℝ) ≤ 3) erratum2bMinorDyn_isSLLL0
      zero_lt_one Nat.one_pos erratum2bMajorDyn 0 α ζ t20 0 ξ, zero_add]
    have h1 : (∫ q : TimeInterval 1 × Unit in {q | q.1.1 ≤ t20.1},
        erratum2bMinorDyn.fI q.1
          (eulerApproxMinor zero_lt_one Nat.one_pos erratum2bMinorDyn erratum2bMajorDyn 0 α ζ
            (delayTime zero_lt_one Nat.one_pos q.1.1) 0 ξ)
          (eulerApproxMeasure zero_lt_one Nat.one_pos erratum2bMinorDyn erratum2bMajorDyn 0 α ζ
            (delayTime zero_lt_one Nat.one_pos q.1.1))
          (eulerApproxMajor zero_lt_one Nat.one_pos erratum2bMinorDyn erratum2bMajorDyn 0 α ζ
            (delayTime zero_lt_one Nat.one_pos q.1.1))
          q.2 ∂ξ.measure) =
        vec1 (3 / 20) := by
      have hconst : (fun q : TimeInterval 1 × Unit ↦
          erratum2bMinorDyn.fI q.1
            (eulerApproxMinor zero_lt_one Nat.one_pos erratum2bMinorDyn erratum2bMajorDyn 0 α ζ
              (delayTime zero_lt_one Nat.one_pos q.1.1) 0 ξ)
            (eulerApproxMeasure zero_lt_one Nat.one_pos erratum2bMinorDyn erratum2bMajorDyn 0 α ζ
              (delayTime zero_lt_one Nat.one_pos q.1.1))
            (eulerApproxMajor zero_lt_one Nat.one_pos erratum2bMinorDyn erratum2bMajorDyn 0 α ζ
              (delayTime zero_lt_one Nat.one_pos q.1.1))
            q.2) = fun q : TimeInterval 1 × Unit ↦ (fun _ : TimeInterval 1 ↦ vec1 3) q.1 := rfl
      rw [hconst, RelaxedControl.measure_def,
        setIntegral_relaxedControl_fst zero_le_one ξ t20 continuous_const,
        intervalIntegral.integral_const, sub_zero, ← vec1_smul]
      norm_num [t20]
    have h2 : (∫ q : TimeInterval 1 × Unit in {q | q.1.1 ≤ t20.1},
        erratum2bMinorDyn.fII q.1
          (eulerApproxMinor zero_lt_one Nat.one_pos erratum2bMinorDyn erratum2bMajorDyn 0 α ζ
            (delayTime zero_lt_one Nat.one_pos q.1.1) 0 ξ)
          (eulerApproxMeasure zero_lt_one Nat.one_pos erratum2bMinorDyn erratum2bMajorDyn 0 α ζ
            (delayTime zero_lt_one Nat.one_pos q.1.1))
          (eulerApproxMajor zero_lt_one Nat.one_pos erratum2bMinorDyn erratum2bMajorDyn 0 α ζ
            (delayTime zero_lt_one Nat.one_pos q.1.1))
          q.2 ∂ζ.measure) = 0 := by
      simp [erratum2bMinorDyn]
    rw [h1, h2, add_zero]
  rw [hval, norm_vec1, show |(3 / 20 : ℝ)| = 3 / 20 by norm_num]
  simp only [norm_zero, zero_add, momentNorm_dirac_zero, mul_zero, add_zero]
  have hexp1 : Real.exp (3 * t20.1) ≤ 20 / 17 := by
    have hneg : (17 / 20 : ℝ) ≤ Real.exp (-(3 * t20.1)) := by
      have h := Real.add_one_le_exp (-(3 * t20.1))
      dsimp only [t20] at h ⊢
      linarith
    rw [← inv_inv (Real.exp (3 * t20.1)), ← Real.exp_neg]
    calc (Real.exp (-(3 * t20.1)))⁻¹ ≤ (17 / 20 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) hneg
      _ = 20 / 17 := by norm_num
  have hexp2 : Real.exp (2 * 3 * t20.1) ≤ 10 / 7 := by
    have hneg : (7 / 10 : ℝ) ≤ Real.exp (-(2 * 3 * t20.1)) := by
      have h := Real.add_one_le_exp (-(2 * 3 * t20.1))
      dsimp only [t20] at h ⊢
      linarith
    rw [← inv_inv (Real.exp (2 * 3 * t20.1)), ← Real.exp_neg]
    calc (Real.exp (-(2 * 3 * t20.1)))⁻¹ ≤ (7 / 10 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) hneg
      _ = 10 / 7 := by norm_num
  have ht20 : t20.1 = 1 / 20 := rfl
  nlinarith

end Erratum2Lemma51

section Erratum3Lemma61

/-- Major-agent dynamics $g(t, y, m, v) = y + (\text{if } v \text{ then } 1 \text{ else } -1)$
on $d' = 1$, $d = 1$, $p = 1$, $T = 2$, $V = \mathrm{Bool}$. -/
def erratum3MajorDyn : MajorDynamics 2 1 1 1 Bool where
  g _ y _ v := vec1 (coord0 y + if v then (1 : ℝ) else -1)
  continuous_g := continuous_vec1.comp
    ((continuous_coord0.comp (continuous_fst.comp continuous_snd)).add
      ((continuous_of_discreteTopology (f := fun v : Bool ↦ if v then (1 : ℝ) else -1)).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))

/-- `erratum3MajorDyn` satisfies `IsSLLL0Major 2`. -/
theorem erratum3MajorDyn_isSLLL0Major : IsSLLL0Major 2 erratum3MajorDyn := by
  refine ⟨fun _ y m v ↦ ?_, fun _ ↦ ⟨2, by norm_num, ?_⟩⟩
  · simp only [erratum3MajorDyn, norm_vec1]
    rw [norm_state1 y]
    have hm := momentNorm_nonneg 1 m
    have hv : |(if v then (1 : ℝ) else -1)| ≤ 1 := by cases v <;> norm_num
    have h1 : |coord0 y + if v then (1 : ℝ) else -1| ≤ |coord0 y| + 1 :=
      (abs_add_le _ _).trans (add_le_add le_rfl hv)
    linarith [abs_nonneg (coord0 y)]
  · intro _ y₁ y₂ m₁ m₂ v _ _ _ _
    simp only [erratum3MajorDyn, ← vec1_sub, norm_vec1]
    have h1 : coord0 y₁ + (if v then (1 : ℝ) else -1) -
        (coord0 y₂ + (if v then (1 : ℝ) else -1)) = coord0 y₁ - coord0 y₂ := by ring
    rw [h1]
    have hy := abs_coord0_sub_le y₁ y₂
    have hm := dist_nonneg (x := m₁) (y := m₂)
    linarith [norm_nonneg (y₁ - y₂)]

private def uSwitch1 (t : TimeInterval 2) : Bool := decide (t.1 ≤ 1)

private def uSwitch2 (t : TimeInterval 2) : Bool := decide (1 < t.1)

private theorem measurable_uSwitch1 : Measurable uSwitch1 := by
  refine measurable_to_countable fun a ↦ ?_
  cases h : uSwitch1 a
  · have heq : uSwitch1 ⁻¹' {false} = {t : TimeInterval 2 | 1 < t.1} := by ext t; simp [uSwitch1]
    rw [heq]; exact (isOpen_lt continuous_const continuous_subtype_val).measurableSet
  · have heq : uSwitch1 ⁻¹' {true} = {t : TimeInterval 2 | t.1 ≤ 1} := by ext t; simp [uSwitch1]
    rw [heq]; exact (isClosed_le continuous_subtype_val continuous_const).measurableSet

private theorem measurable_uSwitch2 : Measurable uSwitch2 := by
  refine measurable_to_countable fun a ↦ ?_
  cases h : uSwitch2 a
  · have heq : uSwitch2 ⁻¹' {false} = {t : TimeInterval 2 | t.1 ≤ 1} := by ext t; simp [uSwitch2]
    rw [heq]; exact (isClosed_le continuous_subtype_val continuous_const).measurableSet
  · have heq : uSwitch2 ⁻¹' {true} = {t : TimeInterval 2 | 1 < t.1} := by ext t; simp [uSwitch2]
    rw [heq]; exact (isOpen_lt continuous_const continuous_subtype_val).measurableSet

/-- Bang-bang relaxed control $\zeta \in \mathcal{V}$ playing `true` on $[0, 1]$ and `false` on
$(1, 2]$. -/
def zetaSwitch1 : RelaxedControl 2 Bool :=
  ⟨(timeLebesgue 2).map fun t : TimeInterval 2 ↦ (t, uSwitch1 t), by
    rw [mem_relaxedControlSet_iff]
    have hm : Measurable (fun t : TimeInterval 2 ↦ (t, uSwitch1 t)) :=
      measurable_id.prodMk measurable_uSwitch1
    ext s hs
    rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map,
      Measure.map_apply measurable_fst hs, Measure.map_apply hm (measurable_fst hs)]
    rfl⟩

/-- Bang-bang relaxed control $\zeta' \in \mathcal{V}$ playing `false` on $[0, 1]$ and `true` on
$(1, 2]$. -/
def zetaSwitch2 : RelaxedControl 2 Bool :=
  ⟨(timeLebesgue 2).map fun t : TimeInterval 2 ↦ (t, uSwitch2 t), by
    rw [mem_relaxedControlSet_iff]
    have hm : Measurable (fun t : TimeInterval 2 ↦ (t, uSwitch2 t)) :=
      measurable_id.prodMk measurable_uSwitch2
    ext s hs
    rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map,
      Measure.map_apply measurable_fst hs, Measure.map_apply hm (measurable_fst hs)]
    rfl⟩

private theorem integrableOn_of_bounded_measure {E : Type*} [NormedAddCommGroup E]
    {s : Set ℝ} (hs : volume s < ∞) {g : ℝ → E}
    (hg : AEStronglyMeasurable g (volume.restrict s))
    (C : ℝ) (hb : ∀ τ, ‖g τ‖ ≤ C) :
    IntegrableOn g s volume := by
  have hfin : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs⟩
  exact Integrable.of_bound hg C (ae_of_all _ hb)

private theorem integrable_on_Icc_of_bounded {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 2)))
    (C : ℝ) (hb : ∀ τ, ‖g τ‖ ≤ C) :
    Integrable g (volume.restrict (Set.Icc (0 : ℝ) 2)) :=
  integrableOn_of_bounded_measure measure_Icc_lt_top hg C hb

private theorem setIntegral_zetaSwitch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : TimeInterval 2 → Bool) (hu : Measurable u)
    (ζ : RelaxedControl 2 Bool)
    (hζ : (ζ : FiniteMeasure (TimeInterval 2 × Bool)) = (timeLebesgue 2).map fun t ↦ (t, u t))
    (t : TimeInterval 2) {φ : TimeInterval 2 × Bool → E} (hφ : Continuous φ) :
    (∫ q : TimeInterval 2 × Bool in {q | q.1.1 ≤ t.1}, φ q ∂ζ.measure) =
      ∫ τ in (0 : ℝ)..t.1, φ (clampTime (by norm_num) τ, u (clampTime (by norm_num) τ)) := by
  have hT2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [RelaxedControl.measure_def, hζ, FiniteMeasure.toMeasure_map]
  have hmeas_emb : Measurable (fun r : TimeInterval 2 ↦ (r, u r)) := measurable_id.prodMk hu
  have hmeas_set : MeasurableSet {q : TimeInterval 2 × Bool | q.1.1 ≤ t.1} :=
    (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).measurableSet
  rw [setIntegral_map hmeas_set hφ.aestronglyMeasurable hmeas_emb.aemeasurable]
  let fBase : ℝ → E := fun τ ↦ φ (clampTime hT2 τ, u (clampTime hT2 τ))
  let g : ℝ → E := (Set.Iic t.1).indicator fBase
  have hfBase_aemeas_univ : AEStronglyMeasurable fBase volume :=
    hφ.aestronglyMeasurable.comp_aemeasurable (((continuous_clampTime hT2).measurable).prodMk
      (hu.comp (continuous_clampTime hT2).measurable)).aemeasurable
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have hg_meas : AEStronglyMeasurable g
      (((timeLebesgue 2 : FiniteMeasure (TimeInterval 2)) : Measure (TimeInterval 2)).map
        Subtype.val) := by
    rw [map_val_timeLebesgue]; exact hfBase_aemeas_univ.restrict.indicator measurableSet_Iic
  have hpre : (fun r : TimeInterval 2 ↦ (r, u r)) ⁻¹' {q : TimeInterval 2 × Bool | q.1.1 ≤ t.1} =
      {r : TimeInterval 2 | r.1 ≤ t.1} := rfl
  rw [hpre,
    ← integral_indicator (isClosed_le continuous_subtype_val continuous_const).measurableSet]
  have hcomp : ∀ r : TimeInterval 2,
      ({r : TimeInterval 2 | r.1 ≤ t.1}.indicator (fun r ↦ φ (r, u r))) r = g r.1 := by
    intro r
    by_cases hr : r.1 ≤ t.1
    · simp only [g, fBase, Set.indicator_of_mem (show r ∈ {r | r.1 ≤ t.1} from hr),
        Set.indicator_of_mem (show r.1 ∈ Set.Iic t.1 from hr), clampTime_of_mem hT2 r.2]
    · simp only [g, fBase, Set.indicator_of_notMem (show r ∉ {r | r.1 ≤ t.1} from hr),
        Set.indicator_of_notMem (show r.1 ∉ Set.Iic t.1 from hr)]
  simp_rw [hcomp]
  rw [← integral_map measurable_subtype_coe.aemeasurable hg_meas,
    map_val_timeLebesgue, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have hinter : Set.Iic t.1 ∩ Set.Icc (0 : ℝ) 2 = Set.Ioc (0 : ℝ) t.1 ∪ {0} := by
    ext τ
    simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_union, mem_Ioc, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h0, _⟩
      rcases eq_or_lt_of_le h0 with rfl | h0'
      · exact Or.inr rfl
      · exact Or.inl ⟨h0', h1⟩
    · rintro (⟨h0, h1⟩ | rfl)
      · exact ⟨h1, h0.le, h1.trans t.2.2⟩
      · exact ⟨t.2.1, le_rfl, hT2⟩
  have hIoc_int : IntegrableOn fBase (Set.Ioc (0 : ℝ) t.1) volume :=
    integrableOn_of_bounded_measure measure_Ioc_lt_top hfBase_aemeas_univ.restrict C
      fun τ ↦ hC _ (Set.mem_univ _)
  have h0_int : IntegrableOn fBase ({0} : Set ℝ) volume :=
    integrableOn_of_bounded_measure (by simp) hfBase_aemeas_univ.restrict C
      fun τ ↦ hC _ (Set.mem_univ _)
  rw [hinter, setIntegral_union (disjoint_singleton_right.mpr (by simp))
    (measurableSet_singleton 0) hIoc_int h0_int,
    setIntegral_measure_zero _ Real.volume_singleton, add_zero,
    ← intervalIntegral.integral_of_le t.2.1]

private def ySwitch1Val (t : ℝ) : ℝ :=
  if t ≤ 1 then Real.exp t - 1 else Real.exp t - 2 * Real.exp (t - 1) + 1

private def ySwitch2Val (t : ℝ) : ℝ := -ySwitch1Val t

private theorem continuous_ySwitch1Val : Continuous ySwitch1Val := by
  refine Continuous.if (p := fun t : ℝ ↦ t ≤ 1)
    (fun t ht ↦ ?_)
    (Real.continuous_exp.sub continuous_const)
    ((Real.continuous_exp.sub (continuous_const.mul
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)))).add continuous_const)
  change t ∈ frontier (Set.Iic (1 : ℝ)) at ht
  rw [frontier_Iic, Set.mem_singleton_iff] at ht
  rw [ht]
  simp only [sub_self, Real.exp_zero]
  ring

/-- Exact major-agent trajectory for `zetaSwitch1` on $[0, 2]$. -/
def ySwitch1 : CurveSpace 2 1 where
  toFun t := vec1 (ySwitch1Val t.1)
  continuous_toFun := continuous_vec1.comp (continuous_ySwitch1Val.comp continuous_subtype_val)

/-- Exact major-agent trajectory for `zetaSwitch2` on $[0, 2]$. -/
def ySwitch2 : CurveSpace 2 1 where
  toFun t := vec1 (ySwitch2Val t.1)
  continuous_toFun :=
    continuous_vec1.comp (continuous_ySwitch1Val.neg.comp continuous_subtype_val)

private theorem hasDerivAt_branch2 (t : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp τ - 2 * Real.exp (τ - 1))
      (Real.exp t - 2 * Real.exp (t - 1)) t := by
  have h2 : HasDerivAt (fun τ ↦ 2 * Real.exp (τ - 1)) (2 * Real.exp (t - 1)) t := by
    simpa using ((Real.hasDerivAt_exp (t - 1)).comp t ((hasDerivAt_id t).sub_const 1)).const_mul 2
  exact (Real.hasDerivAt_exp t).sub h2

private theorem intervalIntegrable_of_integrable_Icc2 {f : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Set.Icc (0 : ℝ) 2)))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2) (hab : a ≤ b) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact IntegrableOn.mono_set hf (Set.Icc_subset_Icc ha hb)

private theorem integral_ySwitch1_rhs (hT2 : (0 : ℝ) ≤ 2) (t : TimeInterval 2) :
    (∫ τ in (0 : ℝ)..t.1,
      (ySwitch1Val (clampTime hT2 τ).1 +
        if uSwitch1 (clampTime hT2 τ) then (1 : ℝ) else -1)) =
      ySwitch1Val t.1 := by
  have hcont_y : Continuous (fun τ : ℝ ↦ ySwitch1Val (clampTime hT2 τ).1) :=
    continuous_ySwitch1Val.comp (continuous_subtype_val.comp (continuous_clampTime hT2))
  let step : ℝ → ℝ := fun τ ↦ if uSwitch1 (clampTime hT2 τ) then 1 else -1
  have hstep_meas : Measurable step :=
    Measurable.ite (measurableSet_preimage (measurable_uSwitch1.comp
      (continuous_clampTime hT2).measurable) (measurableSet_singleton true))
      measurable_const measurable_const
  have hstep_int : Integrable step (volume.restrict (Set.Icc (0 : ℝ) 2)) :=
    integrable_on_Icc_of_bounded hstep_meas.aestronglyMeasurable 1
      fun τ ↦ by dsimp only [step]; split_ifs <;> norm_num
  have htot_int : Integrable (fun τ ↦ ySwitch1Val (clampTime hT2 τ).1 + step τ)
      (volume.restrict (Set.Icc (0 : ℝ) 2)) :=
    Integrable.add hcont_y.integrableOn_Icc hstep_int
  rcases le_or_gt t.1 1 with ht1 | ht1
  · have hcongr : (∫ τ in (0 : ℝ)..t.1, (ySwitch1Val (clampTime hT2 τ).1 + step τ)) =
        ∫ τ in (0 : ℝ)..t.1, Real.exp τ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le t.2.1] at hτ
      have hτ1 : τ ≤ 1 := hτ.2.trans ht1
      simp [step, uSwitch1, clampTime_of_mem hT2 ⟨hτ.1, hτ.2.trans t.2.2⟩, ySwitch1Val, hτ1]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ Real.hasDerivAt_exp τ) (Real.continuous_exp.intervalIntegrable 0 t.1),
      Real.exp_zero]
    simp [ySwitch1Val, ht1]
  · have h01 : IntervalIntegrable (fun τ ↦ ySwitch1Val (clampTime hT2 τ).1 + step τ) volume 0 1 :=
      intervalIntegrable_of_integrable_Icc2 htot_int le_rfl (by norm_num) (by norm_num)
    have h1t : IntervalIntegrable (fun τ ↦ ySwitch1Val (clampTime hT2 τ).1 + step τ) volume 1 t.1 :=
      intervalIntegrable_of_integrable_Icc2 htot_int (by norm_num) t.2.2 ht1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals h01 h1t]
    have hint01 : (∫ τ in (0 : ℝ)..1, (ySwitch1Val (clampTime hT2 τ).1 + step τ)) =
        Real.exp 1 - 1 := by
      have hcongr : (∫ τ in (0 : ℝ)..1, (ySwitch1Val (clampTime hT2 τ).1 + step τ)) =
          ∫ τ in (0 : ℝ)..1, Real.exp τ := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hτ
        simp [step, uSwitch1, clampTime_of_mem hT2 ⟨hτ.1, hτ.2.trans (by norm_num)⟩,
          ySwitch1Val, hτ.2]
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ Real.hasDerivAt_exp τ) (Real.continuous_exp.intervalIntegrable 0 1),
        Real.exp_zero]
    have hint1t : (∫ τ in (1 : ℝ)..t.1, (ySwitch1Val (clampTime hT2 τ).1 + step τ)) =
        (Real.exp t.1 - 2 * Real.exp (t.1 - 1)) - (Real.exp 1 - 2 * Real.exp 0) := by
      have hcongr : (∫ τ in (1 : ℝ)..t.1, (ySwitch1Val (clampTime hT2 τ).1 + step τ)) =
          ∫ τ in (1 : ℝ)..t.1, (Real.exp τ - 2 * Real.exp (τ - 1)) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
        rw [Set.uIoc_of_le ht1.le] at hτ
        have hnot : ¬ τ ≤ 1 := not_le.mpr hτ.1
        simp [step, uSwitch1, clampTime_of_mem hT2 ⟨zero_le_one.trans hτ.1.le, hτ.2.trans t.2.2⟩,
          ySwitch1Val, hnot]
      have hcont_b2 : Continuous (fun τ : ℝ ↦ Real.exp τ - 2 * Real.exp (τ - 1)) :=
        Real.continuous_exp.sub (continuous_const.mul
          (Real.continuous_exp.comp (continuous_id.sub continuous_const)))
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ hasDerivAt_branch2 τ) (hcont_b2.intervalIntegrable 1 t.1),
        sub_self, Real.exp_zero]
    rw [hint01, hint1t, Real.exp_zero]
    have hnot : ¬ t.1 ≤ 1 := not_le.mpr ht1
    simp only [ySwitch1Val, hnot, ↓reduceIte]; ring

private theorem isMajorTraj_ySwitch1 (m : C(TimeInterval 2, WassSpace 1 1)) :
    IsMajorTraj erratum3MajorDyn m 0 zetaSwitch1 ySwitch1 := by
  intro t
  have hT2 : (0 : ℝ) ≤ 2 := by norm_num
  have hφ : Continuous (fun q : TimeInterval 2 × Bool ↦
      erratum3MajorDyn.g q.1 (ySwitch1 q.1) (m q.1) q.2) :=
    erratum3MajorDyn.continuous_g.comp (continuous_fst.prodMk
      ((ySwitch1.continuous.comp continuous_fst).prodMk
        ((m.continuous.comp continuous_fst).prodMk continuous_snd)))
  rw [zero_add, ← RelaxedControl.measure_def,
    setIntegral_zetaSwitch uSwitch1 measurable_uSwitch1 zetaSwitch1 rfl t hφ]
  have hvec : (∫ τ in (0 : ℝ)..t.1,
      erratum3MajorDyn.g (clampTime hT2 τ) (ySwitch1 (clampTime hT2 τ))
        (m (clampTime hT2 τ)) (uSwitch1 (clampTime hT2 τ))) =
      ∫ τ in (0 : ℝ)..t.1,
        vec1 (ySwitch1Val (clampTime hT2 τ).1 +
          if uSwitch1 (clampTime hT2 τ) then (1 : ℝ) else -1) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp [erratum3MajorDyn, ySwitch1]
  rw [hvec, intervalIntegral_vec1, integral_ySwitch1_rhs hT2 t]; rfl

private theorem isMajorTraj_ySwitch2 (m : C(TimeInterval 2, WassSpace 1 1)) :
    IsMajorTraj erratum3MajorDyn m 0 zetaSwitch2 ySwitch2 := by
  intro t
  have hT2 : (0 : ℝ) ≤ 2 := by norm_num
  have hφ : Continuous (fun q : TimeInterval 2 × Bool ↦
      erratum3MajorDyn.g q.1 (ySwitch2 q.1) (m q.1) q.2) :=
    erratum3MajorDyn.continuous_g.comp (continuous_fst.prodMk
      ((ySwitch2.continuous.comp continuous_fst).prodMk
        ((m.continuous.comp continuous_fst).prodMk continuous_snd)))
  rw [zero_add, ← RelaxedControl.measure_def,
    setIntegral_zetaSwitch uSwitch2 measurable_uSwitch2 zetaSwitch2 rfl t hφ]
  have hvec : (∫ τ in (0 : ℝ)..t.1,
      erratum3MajorDyn.g (clampTime hT2 τ) (ySwitch2 (clampTime hT2 τ))
        (m (clampTime hT2 τ)) (uSwitch2 (clampTime hT2 τ))) =
      ∫ τ in (0 : ℝ)..t.1,
        vec1 (-(ySwitch1Val (clampTime hT2 τ).1 +
          if uSwitch1 (clampTime hT2 τ) then (1 : ℝ) else -1)) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [erratum3MajorDyn, ySwitch2, ySwitch2Val, ContinuousMap.coe_mk, coord0_vec1,
      uSwitch1, uSwitch2, decide_eq_true_eq]
    split_ifs <;> try linarith
    all_goals { congr 1; ring }
  rw [hvec, intervalIntegral_vec1, intervalIntegral.integral_neg, integral_ySwitch1_rhs hT2 t]; rfl

/-- **Lemma 6.1 counterexample (`arXiv:2212.05736v1`, Lemma 6.1)**:
With $g(t, y, m, v) = y + (\text{if } v \text{ then } 1 \text{ else } -1)$ on $T = 2$ and
bang-bang controls $\zeta, \zeta' \in \mathcal{V}$ switching at $t = 1$, the terminal integrated
action difference at $t = 2$ vanishes ($\tilde{a}(2) = 0$) whereas
$\|y(2) - y'(2)\| = 2(e - 1)^2 > 0$, showing why Lemma 6.1 requires $\sup_{s \in [0, t]}$ on
$\tilde{a}, \bar{a}, \hat{a}$. -/
theorem counterexample_lemma61_pointwise_tildeA
    (m : C(TimeInterval 2, WassSpace 1 1)) :
    let t₂ : TimeInterval 2 := ⟨2, ⟨by norm_num, le_rfl⟩⟩
    IsSLLL0Major 2 erratum3MajorDyn ∧
    IsMajorTraj erratum3MajorDyn m 0 zetaSwitch1 ySwitch1 ∧
    IsMajorTraj erratum3MajorDyn m 0 zetaSwitch2 ySwitch2 ∧
    (∫ q : TimeInterval 2 × Bool in {q | q.1.1 ≤ t₂.1},
        erratum3MajorDyn.g q.1 (ySwitch1 q.1) (m q.1) q.2
          ∂((zetaSwitch1 : FiniteMeasure (TimeInterval 2 × Bool)) :
            Measure (TimeInterval 2 × Bool))) =
      (∫ q : TimeInterval 2 × Bool in {q | q.1.1 ≤ t₂.1},
        erratum3MajorDyn.g q.1 (ySwitch1 q.1) (m q.1) q.2
          ∂((zetaSwitch2 : FiniteMeasure (TimeInterval 2 × Bool)) :
            Measure (TimeInterval 2 × Bool))) ∧
    ‖ySwitch1 t₂ - ySwitch2 t₂‖ = 2 * (Real.exp 1 - 1) ^ 2 ∧
    ySwitch1 t₂ ≠ ySwitch2 t₂ := by
  dsimp only
  let t₂ : TimeInterval 2 := ⟨2, ⟨by norm_num, le_rfl⟩⟩
  have hnorm_diff : ‖ySwitch1 t₂ - ySwitch2 t₂‖ = 2 * (Real.exp 1 - 1) ^ 2 := by
    simp only [ySwitch1, ySwitch2, ySwitch2Val, ContinuousMap.coe_mk, ← vec1_sub, norm_vec1]
    have hy2 : ySwitch1Val 2 = (Real.exp 1 - 1) ^ 2 := by
      simp only [ySwitch1Val, show ¬ ((2 : ℝ) ≤ 1) by norm_num, ↓reduceIte]
      have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      rw [he2, show (2 : ℝ) - 1 = 1 by norm_num]; ring
    have hdiff : ySwitch1Val 2 - -ySwitch1Val 2 = 2 * (Real.exp 1 - 1) ^ 2 := by rw [hy2]; ring
    rw [hdiff, abs_of_nonneg (by positivity)]
  refine ⟨erratum3MajorDyn_isSLLL0Major, isMajorTraj_ySwitch1 m, isMajorTraj_ySwitch2 m,
    ?_, hnorm_diff, fun heq ↦ ?_⟩
  · have hφ : Continuous (fun q : TimeInterval 2 × Bool ↦
        erratum3MajorDyn.g q.1 (ySwitch1 q.1) (m q.1) q.2) :=
      erratum3MajorDyn.continuous_g.comp (continuous_fst.prodMk
        ((ySwitch1.continuous.comp continuous_fst).prodMk
          ((m.continuous.comp continuous_fst).prodMk continuous_snd)))
    rw [← RelaxedControl.measure_def, ← RelaxedControl.measure_def,
      setIntegral_zetaSwitch uSwitch1 measurable_uSwitch1 zetaSwitch1 rfl t₂ hφ,
      setIntegral_zetaSwitch uSwitch2 measurable_uSwitch2 zetaSwitch2 rfl t₂ hφ]
    have hT2 : (0 : ℝ) ≤ 2 := by norm_num
    have hrew1 : (∫ τ in (0 : ℝ)..t₂.1,
        erratum3MajorDyn.g (clampTime hT2 τ) (ySwitch1 (clampTime hT2 τ))
          (m (clampTime hT2 τ)) (uSwitch1 (clampTime hT2 τ))) =
        vec1 (∫ τ in (0 : ℝ)..2,
          (ySwitch1Val (clampTime hT2 τ).1 +
            if uSwitch1 (clampTime hT2 τ) then (1 : ℝ) else -1)) := by
      rw [← intervalIntegral_vec1]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp [erratum3MajorDyn, ySwitch1]
    have hrew2 : (∫ τ in (0 : ℝ)..t₂.1,
        erratum3MajorDyn.g (clampTime hT2 τ) (ySwitch1 (clampTime hT2 τ))
          (m (clampTime hT2 τ)) (uSwitch2 (clampTime hT2 τ))) =
        vec1 (∫ τ in (0 : ℝ)..2,
          (ySwitch1Val (clampTime hT2 τ).1 +
            if uSwitch2 (clampTime hT2 τ) then (1 : ℝ) else -1)) := by
      rw [← intervalIntegral_vec1]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp [erratum3MajorDyn, ySwitch1]
    rw [hrew1, hrew2]; congr 1
    have hcont_y : Continuous (fun τ : ℝ ↦ ySwitch1Val (clampTime hT2 τ).1) :=
      continuous_ySwitch1Val.comp (continuous_subtype_val.comp (continuous_clampTime hT2))
    let s1 : ℝ → ℝ := fun τ ↦ if uSwitch1 (clampTime hT2 τ) then 1 else -1
    let s2 : ℝ → ℝ := fun τ ↦ if uSwitch2 (clampTime hT2 τ) then 1 else -1
    have hs1_int : Integrable s1 (volume.restrict (Set.Icc (0 : ℝ) 2)) :=
      integrable_on_Icc_of_bounded
        (Measurable.ite (measurableSet_preimage (measurable_uSwitch1.comp
          (continuous_clampTime hT2).measurable) (measurableSet_singleton true))
          measurable_const measurable_const).aestronglyMeasurable 1
        fun τ ↦ by dsimp only [s1]; split_ifs <;> norm_num
    have hs2_int : Integrable s2 (volume.restrict (Set.Icc (0 : ℝ) 2)) :=
      integrable_on_Icc_of_bounded
        (Measurable.ite (measurableSet_preimage (measurable_uSwitch2.comp
          (continuous_clampTime hT2).measurable) (measurableSet_singleton true))
          measurable_const measurable_const).aestronglyMeasurable 1
        fun τ ↦ by dsimp only [s2]; split_ifs <;> norm_num
    rw [intervalIntegral.integral_add (hcont_y.intervalIntegrable 0 2)
        (intervalIntegrable_of_integrable_Icc2 hs1_int (by norm_num) (by norm_num) (by norm_num)),
      intervalIntegral.integral_add (hcont_y.intervalIntegrable 0 2)
        (intervalIntegrable_of_integrable_Icc2 hs2_int (by norm_num) (by norm_num) (by norm_num))]
    congr 1
    have hs1_01 : IntervalIntegrable s1 volume 0 1 :=
      intervalIntegrable_of_integrable_Icc2 hs1_int (by norm_num) (by norm_num) (by norm_num)
    have hs1_12 : IntervalIntegrable s1 volume 1 2 :=
      intervalIntegrable_of_integrable_Icc2 hs1_int (by norm_num) (by norm_num) (by norm_num)
    have hs2_01 : IntervalIntegrable s2 volume 0 1 :=
      intervalIntegrable_of_integrable_Icc2 hs2_int (by norm_num) (by norm_num) (by norm_num)
    have hs2_12 : IntervalIntegrable s2 volume 1 2 :=
      intervalIntegrable_of_integrable_Icc2 hs2_int (by norm_num) (by norm_num) (by norm_num)
    rw [← intervalIntegral.integral_add_adjacent_intervals hs1_01 hs1_12,
      ← intervalIntegral.integral_add_adjacent_intervals hs2_01 hs2_12]
    have h1a : (∫ τ in (0 : ℝ)..1, s1 τ) = 1 := by
      have hc : (∫ τ in (0 : ℝ)..1, s1 τ) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hτ
          simp [s1, uSwitch1, clampTime_of_mem hT2 ⟨hτ.1, hτ.2.trans (by norm_num)⟩, hτ.2]
      rw [hc, intervalIntegral.integral_const]; norm_num
    have h1b : (∫ τ in (1 : ℝ)..2, s1 τ) = -1 := by
      have hc : (∫ τ in (1 : ℝ)..2, s1 τ) = ∫ _ in (1 : ℝ)..2, (-1 : ℝ) :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ by
          rw [Set.uIoc_of_le (by norm_num)] at hτ
          simp [s1, uSwitch1, clampTime_of_mem hT2 ⟨zero_le_one.trans hτ.1.le, hτ.2⟩,
            not_le.mpr hτ.1])
      rw [hc, intervalIntegral.integral_const]; norm_num
    have h2a : (∫ τ in (0 : ℝ)..1, s2 τ) = -1 := by
      have hc : (∫ τ in (0 : ℝ)..1, s2 τ) = ∫ _ in (0 : ℝ)..1, (-1 : ℝ) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hτ
          simp [s2, uSwitch2, clampTime_of_mem hT2 ⟨hτ.1, hτ.2.trans (by norm_num)⟩, hτ.2]
      rw [hc, intervalIntegral.integral_const]; norm_num
    have h2b : (∫ τ in (1 : ℝ)..2, s2 τ) = 1 := by
      have hc : (∫ τ in (1 : ℝ)..2, s2 τ) = ∫ _ in (1 : ℝ)..2, (1 : ℝ) :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ by
          rw [Set.uIoc_of_le (by norm_num)] at hτ
          simp [s2, uSwitch2, clampTime_of_mem hT2 ⟨zero_le_one.trans hτ.1.le, hτ.2⟩, hτ.1])
      rw [hc, intervalIntegral.integral_const]; norm_num
    rw [h1a, h1b, h2a, h2b]; norm_num
  · have hzero : ‖ySwitch1 t₂ - ySwitch2 t₂‖ = 0 := by rw [heq, sub_self, norm_zero]
    have he1 : (1 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    have hpos : 0 < 2 * (Real.exp 1 - 1) ^ 2 := by positivity
    linarith

end Erratum3Lemma61

attribute [nolint defsWithUnderscore] coord0 vec1 erratum1MinorDyn erratum1MajorDyn
  erratum1MajorCurve erratum1MinorDistCurve erratum2MinorDyn erratum2MajorDyn eulerFirstMajor
  eulerFirstMinorState erratum2bMinorDyn erratum2bMajorDyn erratum3MajorDyn zetaSwitch1 zetaSwitch2
  ySwitch1 ySwitch2

end Papers.arxiv_2212_05736
