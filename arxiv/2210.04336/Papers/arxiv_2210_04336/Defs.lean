module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Hassanlou, Ebrahim Abbasi, Mehdi
   Kanani Arpatapeh, Sepideh Nasresfahani, "Product-type operators between minimal M\"{o}bius
   invariant spaces and Zygmund type spaces", arXiv:2210.04336,
   https://arxiv.org/abs/2210.04336v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.BlochDuality
public import PaperLib.Analysis.Complex.DiskSpace.DirichletIso
public import PaperLib.Analysis.Complex.WeightedBanach.MoebiusKernels
public import PaperLib.Analysis.Fredholm.CalkinAlgebra

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Function-Space Carriers for `arxiv-2210.04336`

Formalizes the function-space definitions from Section 1 of Mostafa Hassanlou, Ebrahim Abbasi,
Mehdi Kanani Arpatapeh, and Sepideh Nasresfahani, *"Product-type operators between minimal Möbius
invariant spaces and Zygmund type spaces"* (`arXiv:2210.04336v1`):

* `Papers.arxiv_2210_04336.MinimalMoebiusSpace`: the minimal Möbius-invariant Banach space
  $B_1$ of analytic functions on $\mathbb{D} = \mathrm{ball}(0, 1)$ (normalized to `0` outside
  $\mathbb{D}$) whose first derivative belongs to `Complex.DiskDirichletSpace 1` (equivalently
  $f'' \in L^1(\mathbb{D}, dA) = \mathrm{DiskBergmanSpace}\ 1$), equipped with the norm
  $\|f\|_{B_1} = |f(0)| + |f'(0)| + \int_{\mathbb{D}} |f''(z)|\,dA(z)$, together with the atomic
  Möbius representation `MinimalMoebiusSpace.HasMoebiusAtomicRep` and infimum norm
  `MinimalMoebiusSpace.moebiusAtomicNorm` (`main.tex:109-117`; see `MoebiusAtomic.lean` for
  their equivalence and Eq. (2)).
* `Papers.arxiv_2210_04336.ZygmundSpace`: the Zygmund-type Banach space $\mathcal{Z}_\alpha$
  ($\alpha > 0$) of analytic functions on $\mathbb{D} = \mathrm{ball}(0, 1)$ (normalized to `0`
  outside $\mathbb{D}$) whose second derivative belongs to `Complex.DiskGrowthSpace α`, equipped
  with the seminorm $\|f\|_{s\mathcal{Z}_\alpha} = \sup_{z \in \mathbb{D}} (1 - |z|^2)^\alpha
  |f''(z)|$ and norm $\|f\|_{\mathcal{Z}_\alpha} = |f(0)| + |f'(0)| + \|f\|_{s\mathcal{Z}_\alpha}$
  (`main.tex:93-97`).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_04336

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

/-! ### Section 1.1: Radial Primitives on the Open Unit Disc -/

private lemma real_mul_mem_ball {t : ℝ} {z : ℂ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
  calc
    t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
    _ = ‖z‖ := one_mul _
    _ < 1 := mem_ball_zero_iff.mp hz

private lemma hasDerivAt_comp_ofReal_mul {f : ℂ → ℂ} {z : ℂ} {t : ℝ}
    (hf : HasDerivAt f (deriv f ((t : ℂ) * z)) ((t : ℂ) * z)) :
    HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z)) (z * deriv f ((t : ℂ) * z)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
  have hcomp := ((hf.hasFDerivAt.restrictScalars ℝ).comp t hlin.hasFDerivAt).hasDerivAt
  have hval : ((ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv f ((t : ℂ) * z)))).comp
      (ContinuousLinearMap.toSpanSingleton ℝ z)) 1 = z * deriv f ((t : ℂ) * z) := by
    simp
  rw [hval] at hcomp
  exact hcomp

private lemma sub_apply_zero_eq_integral_radial {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z - f 0 = ∫ t in (0 : ℝ)..1, z * deriv f ((t : ℂ) * z) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z)) (z * deriv f ((t : ℂ) * z)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_comp_ofReal_mul
      (hf.differentiableAt (isOpen_ball.mem_nhds (real_mul_mem_ball ht hz))).hasDerivAt
  have hcont : ContinuousOn (fun t : ℝ ↦ z * deriv f ((t : ℂ) * z)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hdf : ContinuousOn (deriv f) (ball (0 : ℂ) 1) :=
      (DifferentiableOn.deriv hf isOpen_ball).continuousOn
    exact continuousOn_const.mul
      (hdf.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ real_mul_mem_ball ht hz)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simpa using hftc.symm

private lemma hasDerivAt_radialPrimitive {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ ∫ t in (0 : ℝ)..1, w * g ((t : ℂ) * w)) (g z) z := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let R : ℝ := (1 + ‖z‖) / 2
  have hR_lt : R < 1 := by dsimp only [R]; linarith
  have hz_lt_R : ‖z‖ < R := by dsimp only [R]; linarith
  have hmem_nhds : ball (0 : ℂ) R ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz_lt_R)
  have hdg : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) 1) :=
    DifferentiableOn.deriv hg isOpen_ball
  let K : Set ℂ := closedBall (0 : ℂ) R
  have hK_sub : K ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hR_lt
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hg.continuousOn.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hdg.continuousOn.mono hK_sub)
  let F : ℂ → ℝ → ℂ := fun w t ↦ w * g ((t : ℂ) * w)
  let F' : ℂ → ℝ → ℂ := fun w t ↦ g ((t : ℂ) * w) + (t : ℂ) * w * deriv g ((t : ℂ) * w)
  have htw_mem : ∀ {w : ℂ} {t : ℝ}, w ∈ ball (0 : ℂ) R → t ∈ Icc (0 : ℝ) 1 →
      (t : ℂ) * w ∈ K := fun {w t} hw ht ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
    have hw' : ‖w‖ < R := mem_ball_zero_iff.mp hw
    calc
      t * ‖w‖ ≤ 1 * R := mul_le_mul ht.2 hw'.le (norm_nonneg w) zero_le_one
      _ = R := one_mul R
  have hF_cont : ∀ w ∈ ball (0 : ℂ) 1, ContinuousOn (F w) (Icc (0 : ℝ) 1) := fun w hw ↦
    continuousOn_const.mul (hg.continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun t ht ↦ real_mul_mem_ball ht hw)
  have hF'_cont : ContinuousOn (F' z) (Icc (0 : ℝ) 1) := by
    have hmap : MapsTo (fun t : ℝ ↦ (t : ℂ) * z) (Icc (0 : ℝ) 1) (ball (0 : ℂ) 1) :=
      fun t ht ↦ real_mul_mem_ball ht hz
    have hc1 : ContinuousOn (fun t : ℝ ↦ g ((t : ℂ) * z)) (Icc (0 : ℝ) 1) :=
      hg.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmap
    have hc2 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * z * deriv g ((t : ℂ) * z)) (Icc (0 : ℝ) 1) :=
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn).mul
        (hdg.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmap)
    exact hc1.add hc2
  have hF_meas : ∀ᶠ w in 𝓝 z,
      AEStronglyMeasurable (F w) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact ((hF_cont w hw).mono
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hF_int : IntervalIntegrable (F z) volume (0 : ℝ) 1 := by
    rw [← uIcc_of_le zero_le_one] at hF_cont
    exact (hF_cont z hz).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (uIoc (0 : ℝ) 1)) :=
    (hF'_cont.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hbound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ w ∈ ball (0 : ℂ) R,
      ‖F' w t‖ ≤ max M₁ 0 + max M₂ 0 := by
    refine Eventually.of_forall fun t ht w hw ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have htwK : (t : ℂ) * w ∈ K := htw_mem hw ht_icc
    have htw_le : ‖(t : ℂ) * w‖ ≤ 1 := by
      have : ‖(t : ℂ) * w‖ ≤ R := mem_closedBall_zero_iff.mp htwK
      linarith
    have h1 : ‖g ((t : ℂ) * w)‖ ≤ max M₁ 0 := (hM₁ _ htwK).trans (le_max_left _ _)
    have h2 : ‖deriv g ((t : ℂ) * w)‖ ≤ max M₂ 0 := (hM₂ _ htwK).trans (le_max_left _ _)
    calc
      ‖F' w t‖ ≤ ‖g ((t : ℂ) * w)‖ + ‖(t : ℂ) * w * deriv g ((t : ℂ) * w)‖ := norm_add_le _ _
      _ = ‖g ((t : ℂ) * w)‖ + ‖(t : ℂ) * w‖ * ‖deriv g ((t : ℂ) * w)‖ := by rw [norm_mul]
      _ ≤ max M₁ 0 + 1 * max M₂ 0 :=
        add_le_add h1 (mul_le_mul htw_le h2 (norm_nonneg _) zero_le_one)
      _ = max M₁ 0 + max M₂ 0 := by rw [one_mul]
  have hdiff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ w ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u : ℂ ↦ F u t) (F' w t) w := by
    refine Eventually.of_forall fun t ht w hw ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have htwB : (t : ℂ) * w ∈ ball (0 : ℂ) 1 := hK_sub (htw_mem hw (Ioc_subset_Icc_self ht))
    have hgtw : HasDerivAt g (deriv g ((t : ℂ) * w)) ((t : ℂ) * w) :=
      (hg.differentiableAt (isOpen_ball.mem_nhds htwB)).hasDerivAt
    have hlin : HasDerivAt (fun u : ℂ ↦ (t : ℂ) * u) (t : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (t : ℂ)
    have hcomp : HasDerivAt (fun u : ℂ ↦ g ((t : ℂ) * u)) (deriv g ((t : ℂ) * w) * (t : ℂ)) w :=
      hgtw.comp w hlin
    have hmul : HasDerivAt (fun u : ℂ ↦ u * g ((t : ℂ) * u))
        (1 * g ((t : ℂ) * w) + w * (deriv g ((t : ℂ) * w) * (t : ℂ))) w :=
      (hasDerivAt_id' w).mul hcomp
    convert hmul using 1
    dsimp only [F']
    ring
  have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hmem_nhds hF_meas hF_int hF'_meas hbound intervalIntegrable_const hdiff).2
  have hval : ∫ t in (0 : ℝ)..1, F' z t = g z := by
    have ht_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (s : ℂ) * g ((s : ℂ) * z)) (F' z t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have htzB : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := real_mul_mem_ball ht hz
      have hcomp := hasDerivAt_comp_ofReal_mul
        (hg.differentiableAt (isOpen_ball.mem_nhds htzB)).hasDerivAt
      have hmul : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * g ((s : ℂ) * z))
          (1 * g ((t : ℂ) * z) + (t : ℂ) * (z * deriv g ((t : ℂ) * z))) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul hcomp
      convert hmul using 1
      dsimp only [F']
      ring
    have hint : IntervalIntegrable (F' z) volume (0 : ℝ) 1 := by
      rw [← uIcc_of_le zero_le_one] at hF'_cont
      exact hF'_cont.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt ht_deriv hint
    simpa using hftc
  rwa [hval] at hleib

private lemma deriv_indicator_ball_eq {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv ((ball (0 : ℂ) 1).indicator f) z = deriv f z := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact indicator_of_mem hw f

private lemma iteratedDeriv_indicator_ball_eq (k : ℕ) {f : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k ((ball (0 : ℂ) 1).indicator f) z = iteratedDeriv k f z := by
  refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact indicator_of_mem hw f

private lemma differentiableOn_iteratedDeriv (m : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (iteratedDeriv m f) (ball (0 : ℂ) 1) := by
  induction m with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact DifferentiableOn.deriv ih isOpen_ball

/-! ### Section 1.2: The Minimal Möbius Invariant Space $B_1$ -/

/-- The minimal Möbius invariant Banach space $B_1$ (`main.tex:109-117`) of analytic functions
on $\mathbb{D} = \mathrm{ball}(0, 1)$ (normalized to `0` outside $\mathbb{D}$) whose first
derivative belongs to `Complex.DiskDirichletSpace 1` (equivalently, whose second derivative
belongs to $L^1(\mathbb{D}, dA) = \mathrm{DiskBergmanSpace}\ 1$), equipped with the norm
$\|f\|_{B_1} = |f(0)| + |f'(0)| + \int_{\mathbb{D}} |f''(z)|\,dA(z)$. -/
structure MinimalMoebiusSpace where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- The first derivative of `toFun` viewed as an element of `Complex.DiskDirichletSpace 1`. -/
  derivDirichlet : DiskDirichletSpace 1
  /-- Agreement of `deriv toFun` with `derivDirichlet` on `Metric.ball (0 : ℂ) 1`. -/
  deriv_eq' : ∀ ⦃z : ℂ⦄, z ∈ ball (0 : ℂ) 1 → deriv toFun z = derivDirichlet z
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace MinimalMoebiusSpace

/-- `FunLike` instance viewing an element of `MinimalMoebiusSpace` as a function `ℂ → ℂ`. -/
instance instFunLike : FunLike MinimalMoebiusSpace ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with
    | mk tf hd1 dd1 heq1 h01 =>
      cases g with
      | mk tg hd2 dd2 heq2 h02 =>
        dsimp only at h
        subst h
        have hdd : dd1 = dd2 := DiskDirichletSpace.ext fun z hz ↦ by
          rw [← heq1 hz, ← heq2 hz]
        subst hdd
        rfl

@[simp]
theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (g : DiskDirichletSpace 1) (hg : ∀ ⦃z : ℂ⦄, z ∈ ball (0 : ℂ) 1 → deriv f z = g z)
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, g, hg, h0⟩ : MinimalMoebiusSpace) z = f z := by
  rfl

/-- Every element of `MinimalMoebiusSpace` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : MinimalMoebiusSpace) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn'

/-- Every element of `MinimalMoebiusSpace` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : MinimalMoebiusSpace) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every element of `MinimalMoebiusSpace` is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : MinimalMoebiusSpace) : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn.analyticOnNhd isOpen_ball

/-- On `Metric.ball (0 : ℂ) 1`, `deriv f` agrees with `f.derivDirichlet`. -/
@[simp]
theorem deriv_eq_derivDirichlet (f : MinimalMoebiusSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv f z = f.derivDirichlet z :=
  f.deriv_eq' hz

/-- The second derivative of `f : MinimalMoebiusSpace` as an element of `DiskBergmanSpace 1`. -/
def deriv2Bergman (f : MinimalMoebiusSpace) : DiskBergmanSpace 1 :=
  f.derivDirichlet.derivBergman

/-- Unfolding of `MinimalMoebiusSpace.deriv2Bergman`. -/
theorem deriv2Bergman_def (f : MinimalMoebiusSpace) :
    f.deriv2Bergman = f.derivDirichlet.derivBergman := by rfl

/-- On `Metric.ball (0 : ℂ) 1`, `iteratedDeriv 2 f` agrees with `f.deriv2Bergman`. -/
@[simp]
theorem iteratedDeriv_two_eq_deriv2Bergman (f : MinimalMoebiusSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv 2 f z = f.deriv2Bergman z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv f =ᶠ[𝓝 z] (f.derivDirichlet : ℂ → ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact f.deriv_eq_derivDirichlet hw
  rw [heq.deriv_eq, f.derivDirichlet.deriv_eq_derivBergman hz, deriv2Bergman_def]

/-- Every element of `MinimalMoebiusSpace` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem apply_of_notMem (f : MinimalMoebiusSpace) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    f z = 0 :=
  f.eq_zero_of_notMem' hz

/-- Two elements of `MinimalMoebiusSpace` are equal iff they agree on `Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : MinimalMoebiusSpace} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]

/-- Radial fundamental theorem of calculus for `f : MinimalMoebiusSpace`. -/
theorem sub_apply_zero_eq_integral (f : MinimalMoebiusSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z - f 0 = ∫ t in (0 : ℝ)..1, z * f.derivDirichlet ((t : ℂ) * z) := by
  rw [sub_apply_zero_eq_integral_radial f.differentiableOn hz]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [f.deriv_eq_derivDirichlet (real_mul_mem_ball ht hz)]

/-- Extensionality via value at `0` and derivative in `DiskDirichletSpace 1`. -/
theorem ext_of_eval_zero_derivDirichlet {f g : MinimalMoebiusSpace} (h0 : f 0 = g 0)
    (hd : f.derivDirichlet = g.derivDirichlet) : f = g := by
  ext z hz
  have hf := f.sub_apply_zero_eq_integral hz
  have hg := g.sub_apply_zero_eq_integral hz
  rw [h0, hd] at hf
  exact sub_left_inj.mp (hf.trans hg.symm)

/-- Construct an element of `MinimalMoebiusSpace` from a holomorphic function on `ball (0 : ℂ) 1`
whose second derivative belongs to `L^1(diskAreaMeasure)`. -/
def mkOfDifferentiableOn (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (iteratedDeriv 2 f) (ENNReal.ofReal 1) diskAreaMeasure) :
    MinimalMoebiusSpace where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  derivDirichlet :=
    DiskDirichletSpace.mkOfDifferentiableOn 1 (deriv f)
      (DifferentiableOn.deriv hf isOpen_ball)
      (by
        have h2 : deriv (deriv f) = iteratedDeriv 2 f := by
          ext z; rw [iteratedDeriv_succ, iteratedDeriv_one]
        rwa [h2])
  deriv_eq' _ hz := by
    rw [deriv_indicator_ball_eq hz,
      DiskDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz]
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f

/-- Definitional expansion of `MinimalMoebiusSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (iteratedDeriv 2 f) (ENNReal.ofReal 1) diskAreaMeasure) (z : ℂ) :
    mkOfDifferentiableOn f hf hm z = (ball (0 : ℂ) 1).indicator f z := by
  rfl

@[simp]
theorem mkOfDifferentiableOn_apply_of_mem (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (iteratedDeriv 2 f) (ENNReal.ofReal 1) diskAreaMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn f hf hm z = f z := by
  exact indicator_of_mem hz f

theorem mkOfDifferentiableOn_apply_of_notMem (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (iteratedDeriv 2 f) (ENNReal.ofReal 1) diskAreaMeasure)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn f hf hm z = 0 := by
  exact indicator_of_notMem hz f

/-- Construct the unique element of `MinimalMoebiusSpace` with value `c` at `0` and derivative
`g : DiskDirichletSpace 1`. -/
def ofZeroDeriv (c : ℂ) (g : DiskDirichletSpace 1) : MinimalMoebiusSpace where
  toFun := (ball (0 : ℂ) 1).indicator (fun z ↦ c + ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z))
  differentiableOn' := by
    have hdiff : DifferentiableOn ℂ (fun z ↦ c + ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z))
        (ball (0 : ℂ) 1) := fun z hz ↦
      ((hasDerivAt_radialPrimitive g.differentiableOn hz).const_add c).differentiableAt
        |>.differentiableWithinAt
    exact hdiff.congr fun _ hz ↦ indicator_of_mem hz _
  derivDirichlet := g
  deriv_eq' z hz := by
    rw [deriv_indicator_ball_eq hz]
    exact ((hasDerivAt_radialPrimitive g.differentiableOn hz).const_add c).deriv
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz _

@[simp]
theorem ofZeroDeriv_apply_of_mem (c : ℂ) (g : DiskDirichletSpace 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ofZeroDeriv c g z = c + ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z) := by
  exact indicator_of_mem hz (fun w ↦ c + ∫ t in (0 : ℝ)..1, w * g ((t : ℂ) * w))

theorem ofZeroDeriv_apply_zero (c : ℂ) (g : DiskDirichletSpace 1) :
    ofZeroDeriv c g 0 = c := by
  rw [ofZeroDeriv_apply_of_mem c g (mem_ball_self zero_lt_one)]
  simp

@[simp]
theorem derivDirichlet_ofZeroDeriv (c : ℂ) (g : DiskDirichletSpace 1) :
    (ofZeroDeriv c g).derivDirichlet = g := by
  rfl

instance instZero : Zero MinimalMoebiusSpace where
  zero := ⟨0, differentiableOn_const 0, 0, fun _ _ ↦ by simp, fun _ _ ↦ rfl⟩

instance instAdd : Add MinimalMoebiusSpace where
  add f g :=
    ⟨(f : ℂ → ℂ) + (g : ℂ → ℂ), f.differentiableOn.add g.differentiableOn,
      f.derivDirichlet + g.derivDirichlet,
      fun z hz ↦ by
        have hf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
        have hg := g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
        change deriv (fun w ↦ f w + g w) z = f.derivDirichlet z + g.derivDirichlet z
        rw [deriv_fun_add hf hg, f.deriv_eq_derivDirichlet hz, g.deriv_eq_derivDirichlet hz],
      fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

instance instNeg : Neg MinimalMoebiusSpace where
  neg f :=
    ⟨-(f : ℂ → ℂ), f.differentiableOn.neg, -f.derivDirichlet,
      fun z hz ↦ by
        change deriv (-(f : ℂ → ℂ)) z = -f.derivDirichlet z
        rw [deriv.neg, f.deriv_eq_derivDirichlet hz],
      fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

instance instSub : Sub MinimalMoebiusSpace where
  sub f g :=
    ⟨(f : ℂ → ℂ) - (g : ℂ → ℂ), f.differentiableOn.sub g.differentiableOn,
      f.derivDirichlet - g.derivDirichlet,
      fun z hz ↦ by
        have hf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
        have hg := g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
        change deriv (fun w ↦ f w - g w) z = f.derivDirichlet z - g.derivDirichlet z
        rw [deriv_fun_sub hf hg, f.deriv_eq_derivDirichlet hz, g.deriv_eq_derivDirichlet hz],
      fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

instance instSMulComplex : SMul ℂ MinimalMoebiusSpace where
  smul c f :=
    ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c, c • f.derivDirichlet,
      fun z hz ↦ by
        have hf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
        change deriv (fun w ↦ c * f w) z = c * f.derivDirichlet z
        rw [deriv_const_mul c hf, f.deriv_eq_derivDirichlet hz],
      fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

instance instSMulReal : SMul ℝ MinimalMoebiusSpace where
  smul c f := (c : ℂ) • f

@[simp] theorem zero_apply (z : ℂ) : (0 : MinimalMoebiusSpace) z = 0 := rfl
@[simp] theorem add_apply (f g : MinimalMoebiusSpace) (z : ℂ) : (f + g) z = f z + g z := rfl
@[simp] theorem neg_apply (f : MinimalMoebiusSpace) (z : ℂ) : (-f) z = -f z := rfl
@[simp] theorem sub_apply (f g : MinimalMoebiusSpace) (z : ℂ) : (f - g) z = f z - g z := rfl
@[simp] theorem smul_apply (c : ℂ) (f : MinimalMoebiusSpace) (z : ℂ) :
    (c • f) z = c * f z := rfl
@[simp] theorem real_smul_apply (c : ℝ) (f : MinimalMoebiusSpace) (z : ℂ) :
    (c • f) z = (c : ℂ) * f z := rfl

@[simp] theorem derivDirichlet_zero : (0 : MinimalMoebiusSpace).derivDirichlet = 0 := rfl
@[simp] theorem derivDirichlet_add (f g : MinimalMoebiusSpace) :
    (f + g).derivDirichlet = f.derivDirichlet + g.derivDirichlet := rfl
@[simp] theorem derivDirichlet_neg (f : MinimalMoebiusSpace) :
    (-f).derivDirichlet = -f.derivDirichlet := rfl
@[simp] theorem derivDirichlet_sub (f g : MinimalMoebiusSpace) :
    (f - g).derivDirichlet = f.derivDirichlet - g.derivDirichlet := rfl
@[simp] theorem derivDirichlet_smul (c : ℂ) (f : MinimalMoebiusSpace) :
    (c • f).derivDirichlet = c • f.derivDirichlet := rfl

instance instAddCommGroup : AddCommGroup MinimalMoebiusSpace where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleComplex : Module ℂ MinimalMoebiusSpace where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

instance instModuleReal : Module ℝ MinimalMoebiusSpace where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ MinimalMoebiusSpace where
  smul_assoc r c f := by ext z _; simp [mul_assoc]

/-- Linear embedding of `MinimalMoebiusSpace` into
`WithLp 1 (ℂ × DiskDirichletSpace 1)` mapping `f ↦ (f 0, f.derivDirichlet)`. -/
@[expose]
def toWithLpLinearMap :
    MinimalMoebiusSpace →ₗ[ℂ] WithLp 1 (ℂ × DiskDirichletSpace 1) where
  toFun f := WithLp.toLp 1 (f 0, f.derivDirichlet)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toWithLpLinearMap_injective : Function.Injective toWithLpLinearMap := by
  intro f g hfg
  have hpair := congrArg WithLp.ofLp hfg
  exact ext_of_eval_zero_derivDirichlet (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)

instance instNormedAddCommGroup : NormedAddCommGroup MinimalMoebiusSpace :=
  NormedAddCommGroup.induced MinimalMoebiusSpace
    (WithLp 1 (ℂ × DiskDirichletSpace 1))
    toWithLpLinearMap.toAddMonoidHom toWithLpLinearMap_injective

instance instNormedSpaceComplex : NormedSpace ℂ MinimalMoebiusSpace :=
  NormedSpace.induced ℂ MinimalMoebiusSpace
    (WithLp 1 (ℂ × DiskDirichletSpace 1)) toWithLpLinearMap

instance instNormedSpaceReal : NormedSpace ℝ MinimalMoebiusSpace :=
  NormedSpace.restrictScalars ℝ ℂ MinimalMoebiusSpace

/-- Canonical isometric linear equivalence between `MinimalMoebiusSpace` and
`WithLp 1 (ℂ × DiskDirichletSpace 1)`. -/
@[expose]
def toWithLpEquiv :
    MinimalMoebiusSpace ≃ₗᵢ[ℂ] WithLp 1 (ℂ × DiskDirichletSpace 1) where
  toLinearMap := toWithLpLinearMap
  invFun x := ofZeroDeriv x.fst x.snd
  left_inv f := ext_of_eval_zero_derivDirichlet (ofZeroDeriv_apply_zero _ _)
    (derivDirichlet_ofZeroDeriv _ _)
  right_inv x := by
    apply WithLp.ofLp_injective
    exact Prod.ext (ofZeroDeriv_apply_zero _ _) rfl
  norm_map' _ := rfl

instance instCompleteSpace : CompleteSpace MinimalMoebiusSpace :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
      (toWithLpEquiv.isometry.uniformContinuous.comp_cauchySeq hf)
    refine ⟨toWithLpEquiv.symm u, ?_⟩
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      (toWithLpEquiv.symm.continuous.tendsto u).comp hu

/-- Norm decomposition $\|f\|_{B_1} = \|f(0)\| + \|f'\|_{\mathcal{D}^1}$. -/
theorem norm_eq_add_derivDirichlet (f : MinimalMoebiusSpace) :
    ‖f‖ = ‖f 0‖ + ‖f.derivDirichlet‖ := by
  change ‖toWithLpLinearMap f‖ = ‖f 0‖ + ‖f.derivDirichlet‖
  have h1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  rw [WithLp.prod_norm_eq_add h1]
  simp
  rfl

/-- Explicit $B_1$ norm formula (`main.tex:116`):
$\|f\|_{B_1} = |f(0)| + |f'(0)| + \int_{\mathbb{D}} |f''(z)|\,dA(z)$. -/
theorem norm_eq (f : MinimalMoebiusSpace) :
    ‖f‖ = ‖f 0‖ + ‖deriv f 0‖ + ∫ z, ‖f.deriv2Bergman z‖ ∂diskAreaMeasure := by
  rw [norm_eq_add_derivDirichlet]
  have hd : ‖f.derivDirichlet‖ = ‖f.derivDirichlet 0‖ + ‖f.derivDirichlet.derivBergman‖ := by
    simpa using DiskDirichletSpace.norm_eq f.derivDirichlet
  have hd0 : f.derivDirichlet 0 = deriv f 0 :=
    (f.deriv_eq_derivDirichlet (mem_ball_self zero_lt_one)).symm
  have hb : ‖f.derivDirichlet.derivBergman‖ =
      ∫ z, ‖f.derivDirichlet.derivBergman z‖ ∂diskAreaMeasure := by
    simpa [diskArea_eq_diskAreaMeasure] using
      DiskBergmanSpace.norm_eq_integral_norm f.derivDirichlet.derivBergman
  rw [hd, hd0, hb, deriv2Bergman_def, add_assoc]

theorem norm_apply_zero_le (f : MinimalMoebiusSpace) : ‖f 0‖ ≤ ‖f‖ := by
  rw [norm_eq_add_derivDirichlet]
  linarith [norm_nonneg f.derivDirichlet]

theorem norm_deriv_zero_le (f : MinimalMoebiusSpace) : ‖deriv f 0‖ ≤ ‖f‖ := by
  rw [norm_eq]
  have hint : 0 ≤ ∫ z, ‖f.deriv2Bergman z‖ ∂diskAreaMeasure :=
    integral_nonneg fun _ ↦ norm_nonneg _
  linarith [norm_nonneg (f 0)]

theorem norm_derivDirichlet_le (f : MinimalMoebiusSpace) : ‖f.derivDirichlet‖ ≤ ‖f‖ := by
  rw [norm_eq_add_derivDirichlet]
  linarith [norm_nonneg (f 0)]

theorem norm_deriv2Bergman_le (f : MinimalMoebiusSpace) : ‖f.deriv2Bergman‖ ≤ ‖f‖ :=
  (DiskDirichletSpace.norm_derivBergman_le f.derivDirichlet).trans (norm_derivDirichlet_le f)

/-- The analytic monomial $z \mapsto z^n$ in `MinimalMoebiusSpace`. -/
def monomial (n : ℕ) : MinimalMoebiusSpace where
  toFun := (ball (0 : ℂ) 1).indicator (fun z ↦ z ^ n)
  differentiableOn' := (differentiableOn_pow n).congr fun _ hz ↦ indicator_of_mem hz _
  derivDirichlet :=
    match n with
    | 0 => 0
    | m + 1 => ((m + 1 : ℂ)) • DiskDirichletSpace.monomial 1 m
  deriv_eq' z hz := by
    rw [deriv_indicator_ball_eq hz]
    cases n with
    | zero => simp
    | succ m =>
      have hd : deriv (fun w : ℂ ↦ w ^ (m + 1)) z = ((m + 1 : ℂ)) * z ^ m := by simp
      rw [hd]
      simp [hz]
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz _

theorem monomial_def (n : ℕ) (z : ℂ) :
    monomial n z = (ball (0 : ℂ) 1).indicator (fun w ↦ w ^ n) z := by
  rfl

@[simp]
theorem monomial_apply_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial n z = z ^ n := by
  exact indicator_of_mem hz _

theorem monomial_apply_of_notMem (n : ℕ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    monomial n z = 0 := by
  exact indicator_of_notMem hz _

@[simp]
theorem derivDirichlet_monomial_zero : (monomial 0).derivDirichlet = 0 := by rfl

@[simp]
theorem derivDirichlet_monomial_succ (n : ℕ) :
    (monomial (n + 1)).derivDirichlet = ((n + 1 : ℂ)) • DiskDirichletSpace.monomial 1 n := by
  rfl

instance instNontrivial : Nontrivial MinimalMoebiusSpace :=
  ⟨⟨monomial 0, 0, fun h ↦ by
    have h0 := congrArg (fun f : MinimalMoebiusSpace ↦ f 0) h
    simp [mem_ball_self zero_lt_one] at h0⟩⟩

/-- Atomic Möbius representation predicate from Section 1 (`main.tex:110-112`):
$f(z) = \sum_{k=0}^\infty c_k \sigma_{a_k}(z)$ on $\mathbb{D}$ with $a_k \in \mathbb{D}$ and
$\sum_{k=0}^\infty |c_k| < \infty$, where $\sigma_a(z) = \frac{a - z}{1 - \overline{a}z}$ is
`Complex.diskMoebius a z`. -/
def HasMoebiusAtomicRep (f : ℂ → ℂ) : Prop :=
  ∃ (c : ℕ → ℂ) (a : ℕ → ℂ),
    (∀ k : ℕ, a k ∈ ball (0 : ℂ) 1) ∧
    Summable (fun k : ℕ ↦ ‖c k‖) ∧
    ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * diskMoebius (a k) z) (f z)

@[simp]
theorem hasMoebiusAtomicRep_iff {f : ℂ → ℂ} :
    HasMoebiusAtomicRep f ↔
      ∃ (c : ℕ → ℂ) (a : ℕ → ℂ),
        (∀ k : ℕ, a k ∈ ball (0 : ℂ) 1) ∧
        Summable (fun k : ℕ ↦ ‖c k‖) ∧
        ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * diskMoebius (a k) z) (f z) :=
  Iff.rfl

/-- Atomic Möbius infimum norm (`main.tex:112`):
$\|f\|_{B_1,\mathrm{at}} = \inf \left\{ \sum_{k=0}^\infty |c_k| :
a_k \in \mathbb{D},\ \sum_{k=0}^\infty |c_k| < \infty,\
\forall z \in \mathbb{D},\ \sum_{k=0}^\infty c_k \sigma_{a_k}(z) = f(z) \right\}$.
(Totalized to `0` if `f` has no such representation.) -/
def moebiusAtomicNorm (f : ℂ → ℂ) : ℝ :=
  sInf { S : ℝ | ∃ (c a : ℕ → ℂ),
    (∀ k : ℕ, a k ∈ ball (0 : ℂ) 1) ∧
    Summable (fun k : ℕ ↦ ‖c k‖) ∧
    (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * diskMoebius (a k) z) (f z)) ∧
    S = ∑' k : ℕ, ‖c k‖ }

theorem moebiusAtomicNorm_def (f : ℂ → ℂ) :
    moebiusAtomicNorm f =
      sInf { S : ℝ | ∃ (c a : ℕ → ℂ),
        (∀ k : ℕ, a k ∈ ball (0 : ℂ) 1) ∧
        Summable (fun k : ℕ ↦ ‖c k‖) ∧
        (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * diskMoebius (a k) z) (f z)) ∧
        S = ∑' k : ℕ, ‖c k‖ } := by
  rfl

theorem moebiusAtomicNorm_nonneg (f : ℂ → ℂ) : 0 ≤ moebiusAtomicNorm f := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨c, _, _, _, _, rfl⟩
  exact tsum_nonneg fun _ ↦ norm_nonneg _

theorem moebiusAtomicNorm_le_tsum {f : ℂ → ℂ} {c a : ℕ → ℂ}
    (ha : ∀ k : ℕ, a k ∈ ball (0 : ℂ) 1) (hc : Summable (fun k : ℕ ↦ ‖c k‖))
    (hf : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * diskMoebius (a k) z) (f z)) :
    moebiusAtomicNorm f ≤ ∑' k : ℕ, ‖c k‖ := by
  refine csInf_le ⟨0, ?_⟩ ⟨c, a, ha, hc, hf, rfl⟩
  rintro _ ⟨c', _, _, _, _, rfl⟩
  exact tsum_nonneg fun _ ↦ norm_nonneg _

theorem moebiusAtomicNorm_congr {f g : ℂ → ℂ} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) :
    moebiusAtomicNorm f = moebiusAtomicNorm g := by
  simp only [moebiusAtomicNorm_def]
  congr 1
  ext S
  constructor <;> rintro ⟨c, a, ha, hc, hsum, rfl⟩ <;> refine ⟨c, a, ha, hc, fun z hz ↦ ?_, rfl⟩
  · simpa [h z hz] using hsum z hz
  · simpa [← h z hz] using hsum z hz

end MinimalMoebiusSpace

/-! ### Section 1.3: The Zygmund-Type Space $\mathcal{Z}_\alpha$ -/

/-- A function `f : ℂ → ℂ` satisfies the $\mathcal{Z}_\alpha$ Zygmund bound on
`Metric.ball (0 : ℂ) 1` (`main.tex:93-95`) if $(1 - |z|^2)^\alpha |f''(z)|$ is uniformly
bounded on $\mathbb{D}$. -/
def SatisfiesZygmundBound (α : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 f z‖ ≤ C

@[simp]
theorem satisfiesZygmundBound_iff {α : ℝ} {f : ℂ → ℂ} :
    SatisfiesZygmundBound α f ↔
      ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 f z‖ ≤ C :=
  Iff.rfl

/-- Function-level Zygmund seminorm $\|f\|_{s\mathcal{Z}_\alpha} =
\sup_{z \in \mathbb{D}} (1 - |z|^2)^\alpha |f''(z)|$ (`main.tex:94`). -/
def zygmundSeminorm (α : ℝ) (f : ℂ → ℂ) : ℝ :=
  ⨆ z : ball (0 : ℂ) 1, (1 - ‖(z : ℂ)‖ ^ 2) ^ α * ‖iteratedDeriv 2 f (z : ℂ)‖

theorem zygmundSeminorm_def (α : ℝ) (f : ℂ → ℂ) :
    zygmundSeminorm α f =
      ⨆ z : ball (0 : ℂ) 1, (1 - ‖(z : ℂ)‖ ^ 2) ^ α * ‖iteratedDeriv 2 f (z : ℂ)‖ := by
  rfl

/-- Function-level Zygmund norm $\|f\|_{\mathcal{Z}_\alpha} = |f(0)| + |f'(0)| +
\|f\|_{s\mathcal{Z}_\alpha}$ (`main.tex:96`). -/
def zygmundNorm (α : ℝ) (f : ℂ → ℂ) : ℝ :=
  ‖f 0‖ + ‖deriv f 0‖ + zygmundSeminorm α f

theorem zygmundNorm_def (α : ℝ) (f : ℂ → ℂ) :
    zygmundNorm α f = ‖f 0‖ + ‖deriv f 0‖ + zygmundSeminorm α f := by
  rfl

/-- The Zygmund-type Banach space $\mathcal{Z}_\alpha$ (`main.tex:93-97`) of analytic functions on
$\mathbb{D} = \mathrm{ball}(0, 1)$ (normalized to `0` outside $\mathbb{D}$) whose second derivative
belongs to `Complex.DiskGrowthSpace α`, equipped with the norm
$\|f\|_{\mathcal{Z}_\alpha} = |f(0)| + |f'(0)| + \sup_{z \in \mathbb{D}} (1 - |z|^2)^\alpha
|f''(z)|$. -/
structure ZygmundSpace (α : ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- The second derivative of `toFun` viewed as an element of `Complex.DiskGrowthSpace α`. -/
  deriv2Growth : DiskGrowthSpace α
  /-- Agreement of `iteratedDeriv 2 toFun` with `deriv2Growth` on `Metric.ball (0 : ℂ) 1`. -/
  iteratedDeriv_two_eq' : ∀ ⦃z : ℂ⦄, z ∈ ball (0 : ℂ) 1 →
    iteratedDeriv 2 toFun z = deriv2Growth z
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace ZygmundSpace

variable {α : ℝ}

instance instFunLike : FunLike (ZygmundSpace α) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with
    | mk tf hd1 dg1 heq1 h01 =>
      cases g with
      | mk tg hd2 dg2 heq2 h02 =>
        dsimp only at h
        subst h
        have hdg : dg1 = dg2 := DiskWeightedBanachSpace.ext fun z hz ↦ by
          rw [← heq1 hz, ← heq2 hz]
        subst hdg
        rfl

@[simp]
theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (g : DiskGrowthSpace α)
    (hg : ∀ ⦃z : ℂ⦄, z ∈ ball (0 : ℂ) 1 → iteratedDeriv 2 f z = g z)
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, g, hg, h0⟩ : ZygmundSpace α) z = f z := by
  rfl

theorem differentiableOn (f : ZygmundSpace α) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn'

theorem continuousOn (f : ZygmundSpace α) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

theorem analyticOnNhd (f : ZygmundSpace α) : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn.analyticOnNhd isOpen_ball

@[simp]
theorem iteratedDeriv_two_eq_deriv2Growth (f : ZygmundSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv 2 f z = f.deriv2Growth z :=
  f.iteratedDeriv_two_eq' hz

@[simp]
theorem apply_of_notMem (f : ZygmundSpace α) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    f z = 0 :=
  f.eq_zero_of_notMem' hz

@[ext]
theorem ext {f g : ZygmundSpace α} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]

/-- Every `f : ZygmundSpace α` satisfies `SatisfiesZygmundBound α f`. -/
theorem satisfiesZygmundBound (f : ZygmundSpace α) : SatisfiesZygmundBound α f := by
  refine ⟨‖f.deriv2Growth‖, fun z hz ↦ ?_⟩
  rw [f.iteratedDeriv_two_eq_deriv2Growth hz]
  exact f.deriv2Growth.mul_norm_apply_le_norm hz

/-- The Zygmund seminorm $\|f\|_{s\mathcal{Z}_\alpha}$ of `f : ZygmundSpace α`. -/
@[expose]
def seminorm (f : ZygmundSpace α) : ℝ :=
  ‖f.deriv2Growth‖

theorem seminorm_def (f : ZygmundSpace α) : f.seminorm = ‖f.deriv2Growth‖ := rfl

theorem seminorm_eq_zygmundSeminorm (f : ZygmundSpace α) :
    f.seminorm = zygmundSeminorm α f := by
  rw [seminorm_def, DiskWeightedBanachSpace.norm_def, zygmundSeminorm_def]
  congr 1
  ext z
  rw [f.iteratedDeriv_two_eq_deriv2Growth z.2]

theorem mul_norm_iteratedDeriv_two_le_seminorm (f : ZygmundSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 f z‖ ≤ f.seminorm := by
  rw [seminorm_def, f.iteratedDeriv_two_eq_deriv2Growth hz]
  exact f.deriv2Growth.mul_norm_apply_le_norm hz

theorem seminorm_le_of_forall_mem_ball (f : ZygmundSpace α) {C : ℝ}
    (hC : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 f z‖ ≤ C) :
    f.seminorm ≤ C := by
  rw [seminorm_def]
  refine DiskWeightedBanachSpace.norm_le_of_forall_mem_ball f.deriv2Growth fun z hz ↦ ?_
  rw [← f.iteratedDeriv_two_eq_deriv2Growth hz]
  exact hC z hz

/-- Construct an element of `ZygmundSpace α` from any holomorphic function on `ball (0 : ℂ) 1`
satisfying the Zygmund bound. -/
def mkOfDifferentiableOn (α : ℝ) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {C : ℝ} (hC : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 f z‖ ≤ C) :
    ZygmundSpace α where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  deriv2Growth :=
    DiskWeightedBanachSpace.mkOfDifferentiableOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ α)
      (iteratedDeriv 2 f) (differentiableOn_iteratedDeriv 2 hf) hC
  iteratedDeriv_two_eq' _ hz := by
    rw [iteratedDeriv_indicator_ball_eq 2 hz,
      DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz]
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f

@[simp]
theorem mkOfDifferentiableOn_apply_of_mem (α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {C : ℝ}
    (hC : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 f z‖ ≤ C)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn α f hf hC z = f z := by
  exact indicator_of_mem hz f

theorem mkOfDifferentiableOn_apply_of_notMem (α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {C : ℝ}
    (hC : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 f z‖ ≤ C)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn α f hf hC z = 0 := by
  exact indicator_of_notMem hz f

/-- Construct the unique element of `ZygmundSpace α` with prescribed $f(0) = c_0$,
$f'(0) = c_1$, and $f'' = g \in \mathrm{DiskGrowthSpace}\ \alpha$. -/
def ofZeroDeriv2 (c₀ c₁ : ℂ) (g : DiskGrowthSpace α) : ZygmundSpace α where
  toFun := (ball (0 : ℂ) 1).indicator fun z ↦
    c₀ + ∫ t in (0 : ℝ)..1,
      z * (c₁ + ∫ s in (0 : ℝ)..1, ((t : ℂ) * z) * g ((s : ℂ) * ((t : ℂ) * z)))
  differentiableOn' := by
    let g₁ : ℂ → ℂ := fun z ↦ c₁ + ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z)
    have hg₁_diff : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1) := fun z hz ↦
      ((hasDerivAt_radialPrimitive g.differentiableOn hz).const_add c₁).differentiableAt
        |>.differentiableWithinAt
    let g₀ : ℂ → ℂ := fun z ↦ c₀ + ∫ t in (0 : ℝ)..1, z * g₁ ((t : ℂ) * z)
    have hg₀_diff : DifferentiableOn ℂ g₀ (ball (0 : ℂ) 1) := fun z hz ↦
      ((hasDerivAt_radialPrimitive hg₁_diff hz).const_add c₀).differentiableAt
        |>.differentiableWithinAt
    exact hg₀_diff.congr fun _ hz ↦ indicator_of_mem hz g₀
  deriv2Growth := g
  iteratedDeriv_two_eq' z hz := by
    let g₁ : ℂ → ℂ := fun z ↦ c₁ + ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z)
    have hg₁_deriv : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt g₁ (g w) w := fun w hw ↦
      (hasDerivAt_radialPrimitive g.differentiableOn hw).const_add c₁
    have hg₁_diff : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1) := fun w hw ↦
      (hg₁_deriv w hw).differentiableAt.differentiableWithinAt
    let g₀ : ℂ → ℂ := fun z ↦ c₀ + ∫ t in (0 : ℝ)..1, z * g₁ ((t : ℂ) * z)
    have hg₀_deriv : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt g₀ (g₁ w) w := fun w hw ↦
      (hasDerivAt_radialPrimitive hg₁_diff hw).const_add c₀
    rw [iteratedDeriv_indicator_ball_eq 2 hz, iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv g₀ =ᶠ[𝓝 z] g₁ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (hg₀_deriv w hw).deriv
    rw [h1.deriv_eq, (hg₁_deriv z hz).deriv]
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz _

@[simp]
theorem ofZeroDeriv2_apply_of_mem (c₀ c₁ : ℂ) (g : DiskGrowthSpace α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ofZeroDeriv2 c₀ c₁ g z =
      c₀ + ∫ t in (0 : ℝ)..1,
        z * (c₁ + ∫ s in (0 : ℝ)..1, ((t : ℂ) * z) * g ((s : ℂ) * ((t : ℂ) * z))) := by
  exact indicator_of_mem hz fun w ↦
    c₀ + ∫ t in (0 : ℝ)..1,
      w * (c₁ + ∫ s in (0 : ℝ)..1, ((t : ℂ) * w) * g ((s : ℂ) * ((t : ℂ) * w)))

theorem ofZeroDeriv2_apply_zero (c₀ c₁ : ℂ) (g : DiskGrowthSpace α) :
    ofZeroDeriv2 c₀ c₁ g 0 = c₀ := by
  rw [ofZeroDeriv2_apply_of_mem c₀ c₁ g (mem_ball_self zero_lt_one)]
  simp

@[simp]
theorem deriv_ofZeroDeriv2_zero (c₀ c₁ : ℂ) (g : DiskGrowthSpace α) :
    deriv (ofZeroDeriv2 c₀ c₁ g) 0 = c₁ := by
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  let g₁ : ℂ → ℂ := fun z ↦ c₁ + ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z)
  have hg₁_diff : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1) := fun z hz ↦
    ((hasDerivAt_radialPrimitive g.differentiableOn hz).const_add c₁).differentiableAt
      |>.differentiableWithinAt
  let g₀ : ℂ → ℂ := fun z ↦ c₀ + ∫ t in (0 : ℝ)..1, z * g₁ ((t : ℂ) * z)
  have heq : (ofZeroDeriv2 c₀ c₁ g : ℂ → ℂ) =ᶠ[𝓝 0] g₀ := by
    filter_upwards [isOpen_ball.mem_nhds hz0] with w hw
    exact ofZeroDeriv2_apply_of_mem c₀ c₁ g hw
  rw [heq.deriv_eq, ((hasDerivAt_radialPrimitive hg₁_diff hz0).const_add c₀).deriv]
  dsimp only [g₁]
  simp

@[simp]
theorem deriv2Growth_ofZeroDeriv2 (c₀ c₁ : ℂ) (g : DiskGrowthSpace α) :
    (ofZeroDeriv2 c₀ c₁ g).deriv2Growth = g := by
  rfl

theorem ext_of_eval_zero_deriv2Growth {f g : ZygmundSpace α} (h0 : f 0 = g 0)
    (h1 : deriv f 0 = deriv g 0) (h2 : f.deriv2Growth = g.deriv2Growth) : f = g := by
  ext z hz
  have hderiv : ∀ w ∈ ball (0 : ℂ) 1, deriv f w = deriv g w := fun w hw ↦ by
    have hf1 := sub_apply_zero_eq_integral_radial
      (DifferentiableOn.deriv f.differentiableOn isOpen_ball) hw
    have hg1 := sub_apply_zero_eq_integral_radial
      (DifferentiableOn.deriv g.differentiableOn isOpen_ball) hw
    have hint : ∫ t in (0 : ℝ)..1, w * deriv (deriv f) ((t : ℂ) * w) =
        ∫ t in (0 : ℝ)..1, w * deriv (deriv g) ((t : ℂ) * w) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      have htw := real_mul_mem_ball ht hw
      have h2f : deriv (deriv f) ((t : ℂ) * w) = f.deriv2Growth ((t : ℂ) * w) := by
        have hdd : iteratedDeriv 2 (f : ℂ → ℂ) ((t : ℂ) * w) =
            deriv (deriv (f : ℂ → ℂ)) ((t : ℂ) * w) := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [← hdd, f.iteratedDeriv_two_eq_deriv2Growth htw]
      have h2g : deriv (deriv g) ((t : ℂ) * w) = g.deriv2Growth ((t : ℂ) * w) := by
        have hdd : iteratedDeriv 2 (g : ℂ → ℂ) ((t : ℂ) * w) =
            deriv (deriv (g : ℂ → ℂ)) ((t : ℂ) * w) := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [← hdd, g.iteratedDeriv_two_eq_deriv2Growth htw]
      rw [h2f, h2g, h2]
    rw [h1, hint] at hf1
    exact sub_left_inj.mp (hf1.trans hg1.symm)
  have hf0 := sub_apply_zero_eq_integral_radial f.differentiableOn hz
  have hg0 := sub_apply_zero_eq_integral_radial g.differentiableOn hz
  have hint0 : ∫ t in (0 : ℝ)..1, z * deriv f ((t : ℂ) * z) =
      ∫ t in (0 : ℝ)..1, z * deriv g ((t : ℂ) * z) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [hderiv _ (real_mul_mem_ball ht hz)]
  rw [h0, hint0] at hf0
  exact sub_left_inj.mp (hf0.trans hg0.symm)

instance instZero : Zero (ZygmundSpace α) where
  zero := ⟨0, differentiableOn_const 0, 0, fun _ _ ↦ by simp, fun _ _ ↦ rfl⟩

instance instAdd : Add (ZygmundSpace α) where
  add f g :=
    ⟨(f : ℂ → ℂ) + (g : ℂ → ℂ), f.differentiableOn.add g.differentiableOn,
      f.deriv2Growth + g.deriv2Growth,
      fun z hz ↦ by
        change iteratedDeriv 2 ((f : ℂ → ℂ) + (g : ℂ → ℂ)) z =
          f.deriv2Growth z + g.deriv2Growth z
        rw [iteratedDeriv_add (f.analyticOnNhd z hz).contDiffAt (g.analyticOnNhd z hz).contDiffAt,
          f.iteratedDeriv_two_eq_deriv2Growth hz, g.iteratedDeriv_two_eq_deriv2Growth hz],
      fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

instance instNeg : Neg (ZygmundSpace α) where
  neg f :=
    ⟨-(f : ℂ → ℂ), f.differentiableOn.neg, -f.deriv2Growth,
      fun z hz ↦ by
        change iteratedDeriv 2 (-(f : ℂ → ℂ)) z = -f.deriv2Growth z
        rw [iteratedDeriv_neg, f.iteratedDeriv_two_eq_deriv2Growth hz],
      fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

instance instSub : Sub (ZygmundSpace α) where
  sub f g :=
    ⟨(f : ℂ → ℂ) - (g : ℂ → ℂ), f.differentiableOn.sub g.differentiableOn,
      f.deriv2Growth - g.deriv2Growth,
      fun z hz ↦ by
        change iteratedDeriv 2 ((f : ℂ → ℂ) - (g : ℂ → ℂ)) z =
          f.deriv2Growth z - g.deriv2Growth z
        rw [iteratedDeriv_sub (f.analyticOnNhd z hz).contDiffAt (g.analyticOnNhd z hz).contDiffAt,
          f.iteratedDeriv_two_eq_deriv2Growth hz, g.iteratedDeriv_two_eq_deriv2Growth hz],
      fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

instance instSMulComplex : SMul ℂ (ZygmundSpace α) where
  smul c f :=
    ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c, c • f.deriv2Growth,
      fun z hz ↦ by
        change iteratedDeriv 2 (c • (f : ℂ → ℂ)) z = c * f.deriv2Growth z
        rw [iteratedDeriv_const_smul (f.analyticOnNhd z hz).contDiffAt,
          smul_eq_mul, f.iteratedDeriv_two_eq_deriv2Growth hz],
      fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

instance instSMulReal : SMul ℝ (ZygmundSpace α) where
  smul c f := (c : ℂ) • f

@[simp] theorem zero_apply (z : ℂ) : (0 : ZygmundSpace α) z = 0 := rfl
@[simp] theorem add_apply (f g : ZygmundSpace α) (z : ℂ) : (f + g) z = f z + g z := rfl
@[simp] theorem neg_apply (f : ZygmundSpace α) (z : ℂ) : (-f) z = -f z := rfl
@[simp] theorem sub_apply (f g : ZygmundSpace α) (z : ℂ) : (f - g) z = f z - g z := rfl
@[simp] theorem smul_apply (c : ℂ) (f : ZygmundSpace α) (z : ℂ) :
    (c • f) z = c * f z := rfl
@[simp] theorem real_smul_apply (c : ℝ) (f : ZygmundSpace α) (z : ℂ) :
    (c • f) z = (c : ℂ) * f z := rfl

@[simp] theorem deriv2Growth_zero : (0 : ZygmundSpace α).deriv2Growth = 0 := rfl
@[simp] theorem deriv2Growth_add (f g : ZygmundSpace α) :
    (f + g).deriv2Growth = f.deriv2Growth + g.deriv2Growth := rfl
@[simp] theorem deriv2Growth_neg (f : ZygmundSpace α) :
    (-f).deriv2Growth = -f.deriv2Growth := rfl
@[simp] theorem deriv2Growth_sub (f g : ZygmundSpace α) :
    (f - g).deriv2Growth = f.deriv2Growth - g.deriv2Growth := rfl
@[simp] theorem deriv2Growth_smul (c : ℂ) (f : ZygmundSpace α) :
    (c • f).deriv2Growth = c • f.deriv2Growth := rfl

instance instAddCommGroup : AddCommGroup (ZygmundSpace α) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleComplex : Module ℂ (ZygmundSpace α) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

instance instModuleReal : Module ℝ (ZygmundSpace α) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (ZygmundSpace α) where
  smul_assoc r c f := by ext z _; simp [mul_assoc]

/-- Linear embedding of `ZygmundSpace α` into
`WithLp 1 (ℂ × WithLp 1 (ℂ × DiskGrowthSpace α))` mapping
`f ↦ (f 0, (deriv f 0, f.deriv2Growth))`. -/
@[expose]
def toWithLpLinearMap :
    ZygmundSpace α →ₗ[ℂ] WithLp 1 (ℂ × WithLp 1 (ℂ × DiskGrowthSpace α)) where
  toFun f := WithLp.toLp 1 (f 0, WithLp.toLp 1 (deriv f 0, f.deriv2Growth))
  map_add' f g := by
    have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hf : DifferentiableAt ℂ f 0 :=
      f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz0)
    have hg : DifferentiableAt ℂ g 0 :=
      g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz0)
    have hd : deriv (⇑(f + g)) 0 = deriv f 0 + deriv g 0 := deriv_fun_add hf hg
    apply WithLp.ofLp_injective
    refine Prod.ext rfl ?_
    apply WithLp.ofLp_injective
    exact Prod.ext hd rfl
  map_smul' c f := by
    have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hf : DifferentiableAt ℂ f 0 :=
      f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz0)
    have hd : deriv (⇑(c • f)) 0 = c * deriv f 0 := deriv_const_mul c hf
    apply WithLp.ofLp_injective
    refine Prod.ext rfl ?_
    apply WithLp.ofLp_injective
    exact Prod.ext hd rfl

theorem toWithLpLinearMap_injective : Function.Injective (toWithLpLinearMap (α := α)) := by
  intro f g h
  have hpair := congrArg WithLp.ofLp h
  have h0 : f 0 = g 0 := congrArg Prod.fst hpair
  have hpair2 := congrArg WithLp.ofLp (congrArg Prod.snd hpair)
  have h1 : deriv f 0 = deriv g 0 := congrArg Prod.fst hpair2
  have h2 : f.deriv2Growth = g.deriv2Growth := congrArg Prod.snd hpair2
  exact ext_of_eval_zero_deriv2Growth h0 h1 h2

instance instNormedAddCommGroup : NormedAddCommGroup (ZygmundSpace α) :=
  NormedAddCommGroup.induced (ZygmundSpace α)
    (WithLp 1 (ℂ × WithLp 1 (ℂ × DiskGrowthSpace α)))
    toWithLpLinearMap.toAddMonoidHom toWithLpLinearMap_injective

instance instNormedSpaceComplex : NormedSpace ℂ (ZygmundSpace α) :=
  NormedSpace.induced ℂ (ZygmundSpace α)
    (WithLp 1 (ℂ × WithLp 1 (ℂ × DiskGrowthSpace α))) toWithLpLinearMap

instance instNormedSpaceReal : NormedSpace ℝ (ZygmundSpace α) :=
  NormedSpace.restrictScalars ℝ ℂ (ZygmundSpace α)

/-- Canonical isometric linear equivalence between `ZygmundSpace α` and
`WithLp 1 (ℂ × WithLp 1 (ℂ × DiskGrowthSpace α))`. -/
@[expose]
def toWithLpEquiv :
    ZygmundSpace α ≃ₗᵢ[ℂ] WithLp 1 (ℂ × WithLp 1 (ℂ × DiskGrowthSpace α)) where
  toLinearMap := toWithLpLinearMap
  invFun x := ofZeroDeriv2 x.fst x.snd.fst x.snd.snd
  left_inv f := ext_of_eval_zero_deriv2Growth
    (ofZeroDeriv2_apply_zero _ _ _)
    (deriv_ofZeroDeriv2_zero _ _ _)
    (deriv2Growth_ofZeroDeriv2 _ _ _)
  right_inv x := by
    apply WithLp.ofLp_injective
    refine Prod.ext (ofZeroDeriv2_apply_zero _ _ _) ?_
    apply WithLp.ofLp_injective
    exact Prod.ext (deriv_ofZeroDeriv2_zero _ _ _) rfl
  norm_map' _ := rfl

instance instCompleteSpace : CompleteSpace (ZygmundSpace α) :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
      (toWithLpEquiv.isometry.uniformContinuous.comp_cauchySeq hf)
    refine ⟨toWithLpEquiv.symm u, ?_⟩
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      (toWithLpEquiv.symm.continuous.tendsto u).comp hu

/-- Norm formula $\|f\|_{\mathcal{Z}_\alpha} = |f(0)| + |f'(0)| + \|f\|_{s\mathcal{Z}_\alpha}$
(`main.tex:96`). -/
theorem norm_eq (f : ZygmundSpace α) :
    ‖f‖ = ‖f 0‖ + ‖deriv f 0‖ + f.seminorm := by
  change ‖toWithLpLinearMap f‖ = ‖f 0‖ + ‖deriv f 0‖ + ‖f.deriv2Growth‖
  have h1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  rw [toWithLpLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.prod_norm_eq_add h1, WithLp.prod_norm_eq_add h1]
  simp [add_assoc]

theorem norm_eq_zygmundNorm (f : ZygmundSpace α) :
    ‖f‖ = zygmundNorm α f := by
  rw [norm_eq f, zygmundNorm_def, seminorm_eq_zygmundSeminorm f]

theorem seminorm_nonneg (f : ZygmundSpace α) : 0 ≤ f.seminorm :=
  norm_nonneg f.deriv2Growth

theorem norm_apply_zero_le (f : ZygmundSpace α) : ‖f 0‖ ≤ ‖f‖ := by
  rw [norm_eq]
  linarith [norm_nonneg (deriv f 0), f.seminorm_nonneg]

theorem norm_deriv_zero_le (f : ZygmundSpace α) : ‖deriv f 0‖ ≤ ‖f‖ := by
  rw [norm_eq]
  linarith [norm_nonneg (f 0), f.seminorm_nonneg]

theorem seminorm_le_norm (f : ZygmundSpace α) : f.seminorm ≤ ‖f‖ := by
  rw [norm_eq]
  linarith [norm_nonneg (f 0), norm_nonneg (deriv f 0)]

theorem mul_norm_iteratedDeriv_two_le_norm (f : ZygmundSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 f z‖ ≤ ‖f‖ :=
  (f.mul_norm_iteratedDeriv_two_le_seminorm hz).trans f.seminorm_le_norm

end ZygmundSpace

end Papers.arxiv_2210_04336
