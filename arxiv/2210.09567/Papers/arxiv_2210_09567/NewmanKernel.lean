module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liudmyla Kryvonos, "Almost optimal
   polynomial approximation on convex sets in $\mathbb{C}$", arXiv:2210.09567 (v1),
   https://arxiv.org/abs/2210.09567. Original paper copyright (c) 2022 Liudmyla Kryvonos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2210_09567.Defs
public import Papers.arxiv_2210_09567.FastCauchyKernel

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Contour.Dixon.H2.Diff

/-!
# Newman--Blaschke--Shirokov Rational Kernel Approximation Primitives

Newman--Blaschke rational interpolation products combined with Shirokov's fast-decreasing
polynomials (`shirokovPoly`): sector modulus decay, polynomial kernel numerators
(`newmanKernelNumPoly`), Cauchy kernel remainder identities, and coefficient-wise integrability
along negative real rays $[-a, 0)$.

## Main declarations

* `Papers.«arxiv-2210.09567».IsRationalOfDegOn.const_mul`,
  `Papers.«arxiv-2210.09567».closedRightSector`,
  `Papers.«arxiv-2210.09567».exp_mul_mem_closedRightSector`,
  `Papers.«arxiv-2210.09567».exp_neg_mul_mem_closedRightSector`.
* `Papers.«arxiv-2210.09567».rayCauchyIntegral`,
  `Papers.«arxiv-2210.09567».continuousOn_rayCauchyIntegral_re_nonneg`,
  `Papers.«arxiv-2210.09567».differentiableAt_rayCauchyIntegral_of_notMem`.
* `Papers.«arxiv-2210.09567».newmanNode`, `Papers.«arxiv-2210.09567».newmanNumPoly`,
  `Papers.«arxiv-2210.09567».newmanDenPoly`,
  `Papers.«arxiv-2210.09567».norm_newmanRatio_le_exp_of_gt_two_eps`.
* `Papers.«arxiv-2210.09567».newmanKernelNumPoly`,
  `Papers.«arxiv-2210.09567».newmanKernel_remainder_identity`,
  `Papers.«arxiv-2210.09567».intervalIntegrable_newmanKernel_coeff`.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`), Section 5, lines 473--536
(equation `\label{phiBound}` and kernel $q_n(\zeta, z)$): `closedRightSector`, `rayCauchyIntegral`,
`newmanNode`, `newmanNumPoly`, `newmanDenPoly`, `newmanKernelNumPoly`,
`newmanKernel_remainder_identity`.

-/

public section

namespace Papers.arxiv_2210_09567

open Complex Filter MeasureTheory Metric Set Topology
open scoped Polynomial Real

/-- Scalar multiplication preserves `IsRationalOfDegOn n S`. -/
theorem IsRationalOfDegOn.const_mul {n : ℕ} {S : Set ℂ} {r : ℂ → ℂ} (c : ℂ)
    (hr : IsRationalOfDegOn n S r) : IsRationalOfDegOn n S (fun z ↦ c * r z) := by
  rw [isRationalOfDegOn_iff] at hr ⊢; obtain ⟨p, q, hp, hq, hq0, heq⟩ := hr
  exact ⟨Polynomial.C c * p, q, (Polynomial.natDegree_C_mul_le c p).trans hp, hq, hq0,
    fun z hz ↦ by rw [heq z hz, Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc]⟩

/-! ### 1. Closed Right-Half-Plane Sectors and Rotation Stability -/

/-- Closed sector $\{z \mid \|z\| \le \rho,\; \|z\| \cos\Theta \le \mathrm{Re}\,z\}$. -/
def closedRightSector (ρ Θ : ℝ) : Set ℂ := {z : ℂ | ‖z‖ ≤ ρ ∧ ‖z‖ * Real.cos Θ ≤ z.re}

@[simp, grind =] theorem mem_closedRightSector_iff {ρ Θ : ℝ} {z : ℂ} :
    z ∈ closedRightSector ρ Θ ↔ ‖z‖ ≤ ρ ∧ ‖z‖ * Real.cos Θ ≤ z.re := by rfl

/-- Closedness of `closedRightSector ρ Θ`. -/
theorem isClosed_closedRightSector (ρ Θ : ℝ) : IsClosed (closedRightSector ρ Θ) :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le (continuous_norm.mul continuous_const) Complex.continuous_re)

/-- Compactness of `closedRightSector ρ Θ`. -/
theorem isCompact_closedRightSector (ρ Θ : ℝ) : IsCompact (closedRightSector ρ Θ) :=
  (isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset (isClosed_closedRightSector ρ Θ)
    fun _ hz ↦ mem_closedBall_zero_iff.mpr hz.1

/-- Nonnegativity of the real part on `closedRightSector ρ Θ` when $0 \le \Theta \le \pi / 2$. -/
theorem re_nonneg_of_mem_closedRightSector {ρ Θ : ℝ} (_hΘ₀ : 0 ≤ Θ) (hΘ₁ : Θ ≤ Real.pi / 2)
    {z : ℂ} (hz : z ∈ closedRightSector ρ Θ) : 0 ≤ z.re :=
  (mul_nonneg (norm_nonneg z)
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hΘ₁⟩)).trans hz.2

/-- Strict positivity of the real part on `closedRightSector ρ Θ \ {0}` ($\Theta < \pi / 2$). -/
theorem re_pos_of_mem_closedRightSector_of_ne_zero {ρ Θ : ℝ} (_hΘ₀ : 0 ≤ Θ)
    (hΘ₁ : Θ < Real.pi / 2) {z : ℂ} (hz : z ∈ closedRightSector ρ Θ) (hz0 : z ≠ 0) : 0 < z.re :=
  (mul_pos (norm_pos_iff.mpr hz0)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΘ₁⟩)).trans_le hz.2

private lemma abs_im_le_norm_mul_sin_of_mem_closedRightSector {ρ Θ : ℝ} (hΘ₀ : 0 ≤ Θ)
    (hΘ₁ : Θ ≤ Real.pi / 2) {z : ℂ} (hz : z ∈ closedRightSector ρ Θ) :
    |z.im| ≤ ‖z‖ * Real.sin Θ := by
  have hcos_nn : 0 ≤ Real.cos Θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hΘ₁⟩
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hΘ₀ (by linarith [Real.pi_pos])
  have hre_sq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg z) hcos_nn) hz.2 2
  have hnorm_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have him_sq : |z.im| ^ 2 ≤ (‖z‖ * Real.sin Θ) ^ 2 := by
    rw [sq_abs]; nlinarith [Real.cos_sq_add_sin_sq Θ]
  nlinarith [abs_nonneg z.im, mul_nonneg (norm_nonneg z) hsin_nn]

/-- Rotating `closedRightSector ρ Θ` by $e^{i\eta}$ lands in `closedRightSector ρ (Θ + η)`. -/
theorem exp_mul_mem_closedRightSector {ρ Θ η : ℝ} (hΘ₀ : 0 ≤ Θ) (hη₀ : 0 ≤ η)
    (hsum : Θ + η ≤ Real.pi / 2) {z : ℂ} (hz : z ∈ closedRightSector ρ Θ) :
    Complex.exp ((η : ℂ) * Complex.I) * z ∈ closedRightSector ρ (Θ + η) := by
  have him := abs_im_le_norm_mul_sin_of_mem_closedRightSector hΘ₀ (by linarith) hz
  have hcos_η := Real.cos_nonneg_of_mem_Icc (x := η) ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_η := Real.sin_nonneg_of_nonneg_of_le_pi hη₀ (by linarith [Real.pi_pos])
  rw [mem_closedRightSector_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine ⟨hz.1, ?_⟩; rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_add]
  linarith [mul_le_mul_of_nonneg_left hz.2 hcos_η,
    mul_le_mul_of_nonneg_left ((le_abs_self z.im).trans him) hsin_η]

/-- Rotating `closedRightSector ρ Θ` by $e^{-i\eta}$ lands in `closedRightSector ρ (Θ + η)`. -/
theorem exp_neg_mul_mem_closedRightSector {ρ Θ η : ℝ} (hΘ₀ : 0 ≤ Θ) (hη₀ : 0 ≤ η)
    (hsum : Θ + η ≤ Real.pi / 2) {z : ℂ} (hz : z ∈ closedRightSector ρ Θ) :
    Complex.exp (-(η : ℂ) * Complex.I) * z ∈ closedRightSector ρ (Θ + η) := by
  have him := abs_im_le_norm_mul_sin_of_mem_closedRightSector hΘ₀ (by linarith) hz
  have hcos_η := Real.cos_nonneg_of_mem_Icc (x := η) ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_η := Real.sin_nonneg_of_nonneg_of_le_pi hη₀ (by linarith [Real.pi_pos])
  rw [mem_closedRightSector_iff, show Complex.exp (-(η : ℂ) * Complex.I) =
      Complex.exp (((-η : ℝ) : ℂ) * Complex.I) by push_cast; ring_nf,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine ⟨hz.1, ?_⟩; rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg, Real.cos_add]
  linarith [mul_le_mul_of_nonneg_left hz.2 hcos_η,
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp him).1] : -(‖z‖ * Real.sin Θ) ≤ z.im) hsin_η]

/-! ### 2. Ray Cauchy Integrals, Continuity, and Off-Ray Holomorphicity -/

/-- Cauchy-type integral $\int_0^a \frac{g(t)}{-t - z}\,dt$ along $[-a, 0)$. -/
noncomputable def rayCauchyIntegral (a : ℝ) (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..a, g t / (-(t : ℂ) - z)

@[simp, grind =] theorem rayCauchyIntegral_apply (a : ℝ) (g : ℝ → ℂ) (z : ℂ) :
    rayCauchyIntegral a g z = ∫ t in (0 : ℝ)..a, g t / (-(t : ℂ) - z) := by rfl

/-- Bounds $t \le \|-t - z\|$ and $\|z\| \le \|-t - z\|$ ($t \ge 0$, $\mathrm{Re}\,z \ge 0$). -/
theorem norm_neg_ofReal_sub_ge_of_re_nonneg {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 ≤ z.re) :
    t ≤ ‖-(t : ℂ) - z‖ ∧ ‖z‖ ≤ ‖-(t : ℂ) - z‖ := by
  have hsq : ‖-(t : ℂ) - z‖ ^ 2 = ‖z‖ ^ 2 + 2 * t * z.re + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]; simp only [sub_re, neg_re, ofReal_re, sub_im, neg_im, ofReal_im]; ring
  have hnn : 0 ≤ 2 * t * z.re := by positivity
  exact ⟨by nlinarith [sq_nonneg ‖z‖, norm_nonneg (-(t : ℂ) - z)],
    by nlinarith [sq_nonneg t, norm_nonneg (-(t : ℂ) - z), norm_nonneg z]⟩

/-- Integrability of $t \mapsto c t^{\delta - 1}$ on $(0, a]$ for $a \ge 0$ and $\delta > 0$. -/
theorem integrableOn_const_mul_rpow_sub_one {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ c * t ^ (δ - 1)) (Ioc 0 a) volume :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul c

/-- Evaluation $\int_{(0, a]} t^{\delta - 1}\,dt = a^\delta / \delta$ ($a \ge 0$, $\delta > 0$). -/
theorem integral_Ioc_rpow_sub_one {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    (∫ t in Ioc 0 a, t ^ (δ - 1)) = a ^ δ / δ := by
  rw [← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl (by linarith : -1 < δ - 1)),
    show δ - 1 + 1 = δ by ring, Real.zero_rpow hδ.ne', sub_zero]

private lemma norm_rayCauchy_integrand_le {a δ B₀ : ℝ} (hB₀ : 0 ≤ B₀) {g : ℝ → ℂ}
    (hg_bdd : ∀ t ∈ Ioc 0 a, ‖g t‖ ≤ B₀ * t ^ δ) {z : ℂ} (hz : 0 ≤ z.re) (t : ℝ)
    (ht : t ∈ Ioc 0 a) : ‖g t / (-(t : ℂ) - z)‖ ≤ B₀ * t ^ (δ - 1) := by
  rw [norm_div]
  exact (div_le_div₀ (mul_nonneg hB₀ (Real.rpow_nonneg ht.1.le δ)) (hg_bdd t ht) ht.1
    (norm_neg_ofReal_sub_ge_of_re_nonneg ht.1.le hz).1).trans_eq
    (by rw [mul_div_assoc, ← Real.rpow_sub_one ht.1.ne'])

/-- Interval integrability of $t \mapsto g(t) / (-t - z)$ on $[0, a]$ ($\mathrm{Re}\,z \ge 0$). -/
theorem intervalIntegrable_rayCauchy_of_re_nonneg {a δ B₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hB₀ : 0 ≤ B₀) {g : ℝ → ℂ} (hg_cont : ContinuousOn g (Ioc 0 a))
    (hg_bdd : ∀ t ∈ Ioc 0 a, ‖g t‖ ≤ B₀ * t ^ δ) {z : ℂ} (hz : 0 ≤ z.re) :
    IntervalIntegrable (fun t : ℝ ↦ g t / (-(t : ℂ) - z)) volume 0 a := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
  have hne_den : ∀ t ∈ Ioc 0 a, -(t : ℂ) - z ≠ 0 := fun t ht h0 ↦ by
    have hge := (norm_neg_ofReal_sub_ge_of_re_nonneg ht.1.le hz).1
    rw [h0, norm_zero] at hge; linarith [ht.1]
  exact (integrableOn_const_mul_rpow_sub_one ha.le hδ B₀).mono'
    ((hg_cont.div (Complex.continuous_ofReal.neg.sub continuous_const).continuousOn
      hne_den).aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc (norm_rayCauchy_integrand_le hB₀ hg_bdd hz))

/-- Uniform norm bound $\|I_g(z)\| \le B_0 a^\delta / \delta$ on $\{\mathrm{Re}\,z \ge 0\}$. -/
theorem norm_rayCauchyIntegral_le_of_re_nonneg {a δ B₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hB₀ : 0 ≤ B₀) {g : ℝ → ℂ} (hg_cont : ContinuousOn g (Ioc 0 a))
    (hg_bdd : ∀ t ∈ Ioc 0 a, ‖g t‖ ≤ B₀ * t ^ δ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖rayCauchyIntegral a g z‖ ≤ B₀ * a ^ δ / δ := by
  rw [rayCauchyIntegral_apply, intervalIntegral.integral_of_le ha.le]
  have hint : IntegrableOn (fun t : ℝ ↦ g t / (-(t : ℂ) - z)) (Ioc 0 a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp
      (intervalIntegrable_rayCauchy_of_re_nonneg ha hδ hB₀ hg_cont hg_bdd hz)
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint.norm
    (integrableOn_const_mul_rpow_sub_one ha.le hδ B₀) measurableSet_Ioc
    (norm_rayCauchy_integrand_le hB₀ hg_bdd hz)).trans_eq ?_)
  rw [integral_const_mul, integral_Ioc_rpow_sub_one ha.le hδ, mul_div_assoc]

/-- Continuity of `rayCauchyIntegral a g` on $\{z \in \mathbb{C} \mid 0 \le \mathrm{Re}\,z\}$. -/
theorem continuousOn_rayCauchyIntegral_re_nonneg {a δ B₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hB₀ : 0 ≤ B₀) {g : ℝ → ℂ} (hg_cont : ContinuousOn g (Ioc 0 a))
    (hg_bdd : ∀ t ∈ Ioc 0 a, ‖g t‖ ≤ B₀ * t ^ δ) :
    ContinuousOn (rayCauchyIntegral a g) {z : ℂ | 0 ≤ z.re} := by
  rw [show rayCauchyIntegral a g = fun z ↦ ∫ t in Ioc 0 a, g t / (-(t : ℂ) - z) by
    ext z; rw [rayCauchyIntegral_apply, intervalIntegral.integral_of_le ha.le]]
  refine MeasureTheory.continuousOn_of_dominated (bound := fun t : ℝ ↦ B₀ * t ^ (δ - 1))
    (fun z hz ↦ ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp
      (intervalIntegrable_rayCauchy_of_re_nonneg ha hδ hB₀ hg_cont hg_bdd
        (Set.mem_ofPred.mp hz))).aestronglyMeasurable)
    (fun z hz ↦ ae_restrict_of_forall_mem measurableSet_Ioc
      (norm_rayCauchy_integrand_le hB₀ hg_bdd (Set.mem_ofPred.mp hz)))
    (integrableOn_const_mul_rpow_sub_one ha.le hδ B₀)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
  refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun z hz h0 ↦ ?_
  have ht_ge := (norm_neg_ofReal_sub_ge_of_re_nonneg ht.1.le (Set.mem_ofPred.mp hz)).1
  rw [h0, norm_zero] at ht_ge; linarith [ht.1]

/-- Complex differentiability of `rayCauchyIntegral a g` at any point avoiding $[-a, 0]$. -/
theorem differentiableAt_rayCauchyIntegral_of_notMem {a δ B₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (_hB₀ : 0 ≤ B₀) {g : ℝ → ℂ} (hg_cont : ContinuousOn g (Ioc 0 a))
    (hg_bdd : ∀ t ∈ Ioc 0 a, ‖g t‖ ≤ B₀ * t ^ δ) {w : ℂ} (hoff : ∀ t ∈ Icc 0 a, -(t : ℂ) ≠ w) :
    DifferentiableAt ℂ (rayCauchyIntegral a g) w := by
  let _ := hδ; let _ := hg_cont; let _ := hg_bdd
  let γ : ℝ → ℂ := fun t ↦ ((-t : ℝ) : ℂ); let f : ℂ → ℂ := fun z ↦ -g (-z.re)
  have hderiv_γ : ∀ t : ℝ, deriv γ t = -1 := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).neg.ofReal_comp).deriv
  rw [show rayCauchyIntegral a g = TauCeti.Contour.dixonH2 f γ 0 a by
    ext z; rw [rayCauchyIntegral_apply, TauCeti.Contour.dixonH2_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hderiv_γ t]; simp only [f, γ, ofReal_neg, neg_re, ofReal_re, neg_neg]; ring]
  have hγ_cont : ContinuousOn γ (uIcc 0 a) :=
    (Complex.continuous_ofReal.comp continuous_neg).continuousOn
  have hoff_u : ∀ t ∈ uIcc 0 a, γ t ≠ w := fun t ht ↦ by
    simpa [γ] using hoff t (uIcc_of_le ha.le ▸ ht)
  exact (TauCeti.Contour.hasDerivAt_dixonH2 hγ_cont hoff_u).differentiableAt

/-! ### 3. Newman--Blaschke Polynomials and Sector Decay -/

/-- Positive Newman--Blaschke node $\alpha_{m, j} = \exp(-j / \sqrt{m})$ for $j \ge 1$. -/
noncomputable def newmanNode (m j : ℕ) : ℝ := Real.exp (-(j : ℝ) / Real.sqrt m)

private lemma newmanNode_pos (m j : ℕ) : 0 < newmanNode m j := Real.exp_pos _

/-- Newman numerator polynomial $A_m(X) = X \prod_{j=1}^{m-1} (X - \alpha_{m, j})$. -/
noncomputable def newmanNumPoly (m : ℕ) : ℂ[X] :=
  Polynomial.X * ∏ j ∈ Finset.Ico 1 m, (Polynomial.X - Polynomial.C (newmanNode m j : ℂ))

/-- Newman denominator polynomial $B_m(X) = (X + 1) \prod_{j=1}^{m-1} (X + \alpha_{m, j})$. -/
noncomputable def newmanDenPoly (m : ℕ) : ℂ[X] :=
  (Polynomial.X + 1) * ∏ j ∈ Finset.Ico 1 m, (Polynomial.X + Polynomial.C (newmanNode m j : ℂ))

private lemma natDegree_newmanNumPoly_le {m : ℕ} (hm : 1 ≤ m) :
    (newmanNumPoly m).natDegree ≤ m := by
  dsimp [newmanNumPoly]
  have hprod : (∏ j ∈ Finset.Ico 1 m,
      (Polynomial.X - Polynomial.C (newmanNode m j : ℂ))).natDegree ≤ m - 1 :=
    (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 1) fun j _ ↦
      Polynomial.natDegree_X_sub_C_le (newmanNode m j : ℂ)).trans_eq (by simp))
  have hm_mul := Polynomial.natDegree_mul_le (p := (Polynomial.X : ℂ[X]))
    (q := ∏ j ∈ Finset.Ico 1 m, (Polynomial.X - Polynomial.C (newmanNode m j : ℂ)))
  have hX := Polynomial.natDegree_X_le (R := ℂ); omega

/-- Degree bound `(newmanDenPoly m).natDegree ≤ m` for $1 \le m$. -/
theorem natDegree_newmanDenPoly_le {m : ℕ} (hm : 1 ≤ m) :
    (newmanDenPoly m).natDegree ≤ m := by
  dsimp [newmanDenPoly]
  have hX1 : (Polynomial.X + 1 : ℂ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  have hprod : (∏ j ∈ Finset.Ico 1 m,
      (Polynomial.X + Polynomial.C (newmanNode m j : ℂ))).natDegree ≤ m - 1 :=
    (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦
      (Polynomial.natDegree_add_le _ _).trans (by simp)).trans_eq (by simp))
  have hm_mul := Polynomial.natDegree_mul_le (p := (Polynomial.X + 1 : ℂ[X]))
    (q := ∏ j ∈ Finset.Ico 1 m, (Polynomial.X + Polynomial.C (newmanNode m j : ℂ)))
  omega

/-- Nonvanishing of `newmanDenPoly m` on $\{\mathrm{Re}\,z \ge 0\}$. -/
theorem eval_newmanDenPoly_ne_zero_of_re_nonneg (m : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    (newmanDenPoly m).eval z ≠ 0 := by
  rw [newmanDenPoly, Polynomial.eval_mul, Polynomial.eval_prod]
  refine mul_ne_zero (fun h0 ↦ ?_) (Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_)
  · have hre := congrArg re h0; simp at hre; linarith
  · have hre := congrArg re h0; simp at hre; linarith [newmanNode_pos m j]

/-- Nonvanishing of `newmanNumPoly m` on the open negative real axis $(- \infty, 0)$. -/
theorem eval_newmanNumPoly_neg_ne_zero (m : ℕ) {t : ℝ} (ht : 0 < t) :
    (newmanNumPoly m).eval (-(t : ℂ)) ≠ 0 := by
  rw [newmanNumPoly, Polynomial.eval_mul, Polynomial.eval_prod]
  refine mul_ne_zero (by simpa using Complex.ofReal_ne_zero.mpr ht.ne')
    (Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_)
  have hre := congrArg re h0; simp at hre; linarith [newmanNode_pos m j]

/-- Negative-ray reciprocal bound $\|B_m(-t) / A_m(-t)\| \le 1 / t$ for $t \in (0, 1]$. -/
theorem norm_newmanDen_div_num_neg_le {m : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ‖(newmanDenPoly m).eval (-(t : ℂ)) / (newmanNumPoly m).eval (-(t : ℂ))‖ ≤ 1 / t := by
  rw [newmanDenPoly, newmanNumPoly, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_prod, mul_div_mul_comm, norm_mul, ← Finset.prod_div_distrib, Complex.norm_prod]
  have hfirst : ‖((Polynomial.X + 1 : ℂ[X]).eval (-(t : ℂ))) /
      ((Polynomial.X : ℂ[X]).eval (-(t : ℂ)))‖ ≤ 1 / t := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, norm_div, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg ht0.le]
    rw [show (-(t : ℂ) + 1) = ((1 - t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact div_le_div_of_nonneg_right (by linarith) ht0.le
  have hprod : ∏ j ∈ Finset.Ico 1 m,
      ‖((Polynomial.X + Polynomial.C (newmanNode m j : ℂ)).eval (-(t : ℂ))) /
        ((Polynomial.X - Polynomial.C (newmanNode m j : ℂ)).eval (-(t : ℂ)))‖ ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      norm_div]
    have hpos_a := newmanNode_pos m j
    rw [show -(t : ℂ) + (newmanNode m j : ℂ) = ((newmanNode m j - t : ℝ) : ℂ) by push_cast; ring,
      show -(t : ℂ) - (newmanNode m j : ℂ) = -((newmanNode m j + t : ℝ) : ℂ) by push_cast; ring,
      norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (mul_le_mul hfirst hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (by positivity)).trans_eq (mul_one _)

private lemma norm_newmanFactor_le_one {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖(z - (α : ℂ)) / (z + (α : ℂ))‖ ≤ 1 := by
  have hden_pos : 0 < ‖z + (α : ℂ)‖ := norm_pos_iff.mpr fun h0 ↦ by
    have := congrArg re h0; simp at this; linarith
  rw [norm_div, div_le_one hden_pos]
  have hsq : ‖z - (α : ℂ)‖ ^ 2 ≤ ‖z + (α : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [sub_re, ofReal_re, add_re, sub_im, ofReal_im, add_im]; nlinarith
  nlinarith [norm_nonneg (z - (α : ℂ))]

private lemma norm_div_one_add_le_norm {z : ℂ} (hz : 0 ≤ z.re) :
    ‖((Polynomial.X : ℂ[X]).eval z) / ((Polynomial.X + 1 : ℂ[X]).eval z)‖ ≤ ‖z‖ := by
  simp only [Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one, norm_div]
  have hsq : 1 ≤ ‖z + 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero]; nlinarith [sq_nonneg z.im]
  exact div_le_self (norm_nonneg z) (by nlinarith [norm_nonneg (z + 1)])

/-- Right-half-plane modulus bound $\|A_m(z) / B_m(z)\| \le \|z\|$ for $\mathrm{Re}\,z \ge 0$. -/
theorem norm_newmanRatio_le_norm (m : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖(newmanNumPoly m).eval z / (newmanDenPoly m).eval z‖ ≤ ‖z‖ := by
  rw [newmanNumPoly, newmanDenPoly, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_prod, mul_div_mul_comm, norm_mul, ← Finset.prod_div_distrib, Complex.norm_prod]
  have hprod : ∏ j ∈ Finset.Ico 1 m,
      ‖((Polynomial.X - Polynomial.C (newmanNode m j : ℂ)).eval z) /
        ((Polynomial.X + Polynomial.C (newmanNode m j : ℂ)).eval z)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
      simpa using norm_newmanFactor_le_one (newmanNode_pos m j) hz
  exact (mul_le_mul (norm_div_one_add_le_norm hz) hprod
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg z)).trans_eq (mul_one _)

private lemma norm_newmanFactor_le_exp_of_window {Θ' α : ℝ} (hΘ₀ : 0 < Θ')
    (hΘ₁ : Θ' < Real.pi / 2) {z : ℂ} (hz : z ∈ closedRightSector 1 Θ') (hz0 : z ≠ 0)
    (hα1 : ‖z‖ / 2 ≤ α) (hα2 : α ≤ ‖z‖) :
    ‖(z - (α : ℂ)) / (z + (α : ℂ))‖ ≤ Real.exp (-(Real.cos Θ' / 4)) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hα_pos : 0 < α := lt_of_lt_of_le (half_pos hz_pos) hα1
  have hcos_pos : 0 < Real.cos Θ' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΘ₁⟩
  have hcos_le1 : Real.cos Θ' ≤ 1 := Real.cos_le_one Θ'
  have hden_le : ‖z + (α : ℂ)‖ ≤ 2 * ‖z‖ :=
    (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg hα_pos.le]; linarith)
  have hden_sq_le : ‖z + (α : ℂ)‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 := by nlinarith [norm_nonneg (z + (α : ℂ))]
  have hdiff_sq : ‖z + (α : ℂ)‖ ^ 2 - ‖z - (α : ℂ)‖ ^ 2 = 4 * α * z.re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [add_re, ofReal_re, sub_re, add_im, ofReal_im, sub_im]; ring
  have hprod_re : 2 * Real.cos Θ' * ‖z‖ ^ 2 ≤ 4 * α * z.re := by
    have h2 := mul_le_mul hα1 hz.2 (by positivity) hα_pos.le; linarith
  have hratio_sq : ‖z - (α : ℂ)‖ ^ 2 ≤ (1 - Real.cos Θ' / 4) ^ 2 * ‖z + (α : ℂ)‖ ^ 2 :=
    (by nlinarith : ‖z - (α : ℂ)‖ ^ 2 ≤ (1 - Real.cos Θ' / 2) * ‖z + (α : ℂ)‖ ^ 2).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Real.cos Θ')]) (sq_nonneg _))
  have hden_pos : 0 < ‖z + (α : ℂ)‖ := norm_pos_iff.mpr fun h0 ↦ by
    have := congrArg re h0; simp at this
    linarith [re_nonneg_of_mem_closedRightSector hΘ₀.le hΘ₁.le hz]
  rw [norm_div, div_le_iff₀ hden_pos]
  exact (by nlinarith [norm_nonneg (z - (α : ℂ)),
      mul_nonneg (by linarith : 0 ≤ 1 - Real.cos Θ' / 4) hden_pos.le] :
    ‖z - (α : ℂ)‖ ≤ (1 - Real.cos Θ' / 4) * ‖z + (α : ℂ)‖).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(Real.cos Θ' / 4))])
      hden_pos.le)

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt two_pos]
  have hsq : (Real.exp (1 / 2)) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2)]

/-- Root-exponential decay $\|A_m(z) / B_m(z)\| \le \|z\| \exp(-(\cos \Theta' / 32) \sqrt{m})$ on
`closedRightSector 1 Θ'` away from $2 \exp(-(m - 1) / \sqrt{m})$. -/
theorem norm_newmanRatio_le_exp_of_gt_two_eps {Θ' : ℝ} (hΘ₀ : 0 < Θ')
    (hΘ₁ : Θ' < Real.pi / 2) {m : ℕ} (hm : 64 ≤ m) {z : ℂ} (hz : z ∈ closedRightSector 1 Θ')
    (hlarge : 2 * Real.exp (-((m : ℝ) - 1) / Real.sqrt m) < ‖z‖) :
    ‖(newmanNumPoly m).eval z / (newmanDenPoly m).eval z‖ ≤
      ‖z‖ * Real.exp (-(Real.cos Θ' / 32) * Real.sqrt m) := by
  have hexp_pos := Real.exp_pos (-((m : ℝ) - 1) / Real.sqrt m)
  have hz_pos : 0 < ‖z‖ := lt_trans (by positivity) hlarge
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hz_re_nn : 0 ≤ z.re := re_nonneg_of_mem_closedRightSector hΘ₀.le hΘ₁.le hz
  have hsqrt_ge8 : (8 : ℝ) ≤ Real.sqrt m := by
    rw [show (8 : ℝ) = Real.sqrt (8 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hm)
  have hsqrt_pos : 0 < Real.sqrt m := by linarith
  set L : ℝ := -Real.sqrt m * Real.log ‖z‖
  have hL_nn : 0 ≤ L :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (Real.log_nonpos hz_pos.le hz.1)
  have hlog_upper : L + Real.sqrt m * Real.log 2 < (m : ℝ) - 1 := by
    have hlog_lt := Real.log_lt_log hexp_pos (by linarith :
      Real.exp (-((m : ℝ) - 1) / Real.sqrt m) < ‖z‖ / 2)
    rw [Real.log_exp, Real.log_div hz_pos.ne' two_ne_zero] at hlog_lt
    have hmul := mul_lt_mul_of_pos_left hlog_lt hsqrt_pos
    rw [show Real.sqrt m * (-((m : ℝ) - 1) / Real.sqrt m) = -((m : ℝ) - 1) by
      field_simp [hsqrt_pos.ne']] at hmul
    dsimp [L]; linarith
  set a_idx : ℕ := max 1 ⌈L⌉₊; set b_idx : ℕ := ⌊L + Real.sqrt m * Real.log 2⌋₊
  have hb_pos : 0 ≤ L + Real.sqrt m * Real.log 2 :=
    add_nonneg hL_nn (mul_nonneg hsqrt_pos.le (lt_trans (by norm_num) log_two_gt_half).le)
  have hb_lt_m : b_idx < m := by
    exact_mod_cast (by linarith [Nat.floor_le hb_pos] : (b_idx : ℝ) < (m : ℝ))
  let W : Finset ℕ := Finset.Icc a_idx b_idx
  have hW_sub : W ⊆ Finset.Ico 1 m := fun j hj ↦
    Finset.mem_Ico.mpr ⟨(le_max_left 1 ⌈L⌉₊).trans (Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans_lt hb_lt_m⟩
  have hcard_ge : Real.sqrt m / 8 ≤ (W.card : ℝ) := by
    have hceil_lt : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL_nn
    have hfloor_gt : L + Real.sqrt m * Real.log 2 - 1 < (b_idx : ℝ) := Nat.sub_one_lt_floor _
    have ha_real : (a_idx : ℝ) < L + 1.1 := by
      dsimp [a_idx]; rw [Nat.cast_max, Nat.cast_one]; exact max_lt (by linarith) (by linarith)
    have hdiff_gt : Real.sqrt m / 8 < (b_idx : ℝ) + 1 - (a_idx : ℝ) := by
      nlinarith [log_two_gt_half]
    have hab : a_idx ≤ b_idx := by
      have : a_idx < b_idx + 1 := by exact_mod_cast (by linarith : (a_idx : ℝ) < (b_idx : ℝ) + 1)
      omega
    rw [show W.card = b_idx + 1 - a_idx by dsimp [W]; simp,
      Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    exact hdiff_gt.le
  have hfactor_W : ∀ j ∈ W,
      ‖((Polynomial.X - Polynomial.C (newmanNode m j : ℂ)).eval z) /
        ((Polynomial.X + Polynomial.C (newmanNode m j : ℂ)).eval z)‖ ≤
        Real.exp (-(Real.cos Θ' / 4)) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have hj_ge_L : L ≤ (j : ℝ) :=
      (Nat.le_ceil L).trans (by exact_mod_cast (le_max_right 1 ⌈L⌉₊).trans hj.1)
    have hj_le_U : (j : ℝ) ≤ L + Real.sqrt m * Real.log 2 :=
      (by exact_mod_cast hj.2 : (j : ℝ) ≤ (b_idx : ℝ)).trans (Nat.floor_le hb_pos)
    have hα_ge : ‖z‖ / 2 ≤ newmanNode m j := by
      rw [newmanNode, ← Real.exp_log (half_pos hz_pos), Real.exp_le_exp,
        Real.log_div hz_pos.ne' two_ne_zero, le_div_iff₀ hsqrt_pos]
      exact (by dsimp [L]; ring : (Real.log ‖z‖ - Real.log 2) * Real.sqrt m =
        -(L + Real.sqrt m * Real.log 2)).trans_le (by linarith)
    have hα_le : newmanNode m j ≤ ‖z‖ := by
      rw [newmanNode, ← Real.exp_log hz_pos, Real.exp_le_exp, div_le_iff₀ hsqrt_pos]
      exact (by linarith : -(j : ℝ) ≤ -L).trans_eq (by dsimp [L]; ring)
    simpa using norm_newmanFactor_le_exp_of_window hΘ₀ hΘ₁ hz hz0 hα_ge hα_le
  rw [newmanNumPoly, newmanDenPoly, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_prod, mul_div_mul_comm, norm_mul, ← Finset.prod_div_distrib, Complex.norm_prod]
  let f_fac (j : ℕ) : ℝ :=
    ‖((Polynomial.X - Polynomial.C (newmanNode m j : ℂ)).eval z) /
      ((Polynomial.X + Polynomial.C (newmanNode m j : ℂ)).eval z)‖
  have hsplit_prod : ∏ j ∈ Finset.Ico 1 m, f_fac j ≤
      Real.exp (-(Real.cos Θ' / 32) * Real.sqrt m) := by
    rw [← Finset.prod_sdiff hW_sub]
    have hsdiff_le : ∏ j ∈ Finset.Ico 1 m \ W, f_fac j ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
        simpa [f_fac] using norm_newmanFactor_le_one (newmanNode_pos m j) hz_re_nn
    have hW_le : ∏ j ∈ W, f_fac j ≤ (Real.exp (-(Real.cos Θ' / 4))) ^ W.card :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfactor_W).trans_eq (by simp)
    have hpow_le : (Real.exp (-(Real.cos Θ' / 4))) ^ W.card ≤
        Real.exp (-(Real.cos Θ' / 32) * Real.sqrt m) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hcos_pos : 0 < Real.cos Θ' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΘ₁⟩
      nlinarith
    exact ((mul_le_mul hsdiff_le hW_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)).trans hpow_le
  exact mul_le_mul (norm_div_one_add_le_norm hz_re_nn) hsplit_prod
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg z)

/-! ### 4. Polynomial Numerator, Remainder Identity, and Coefficient Integrability -/

private noncomputable def dividedDiffAt (H : ℂ[X]) (ζ : ℂ) : ℂ[X] :=
  ((H.comp (Polynomial.X + Polynomial.C ζ)).divX).comp (Polynomial.X - Polynomial.C ζ)

private lemma natDegree_dividedDiffAt_le (H : ℂ[X]) (ζ : ℂ) :
    (dividedDiffAt H ζ).natDegree ≤ H.natDegree - 1 := by
  dsimp [dividedDiffAt]
  have h1 : (Polynomial.X - Polynomial.C ζ).natDegree ≤ 1 := Polynomial.natDegree_X_sub_C_le ζ
  have h2 : (Polynomial.X + Polynomial.C ζ).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  refine (Polynomial.natDegree_comp_le.trans
    ((Nat.mul_le_mul_left _ h1).trans_eq (mul_one _))).trans ?_
  rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
  have hc := Polynomial.natDegree_comp_le (p := H) (q := Polynomial.X + Polynomial.C ζ)
  have hm := (Nat.mul_le_mul_left H.natDegree h2).trans_eq (mul_one H.natDegree); omega

private lemma sub_mul_eval_dividedDiffAt (H : ℂ[X]) (ζ z : ℂ) :
    (z - ζ) * (dividedDiffAt H ζ).eval z = H.eval z - H.eval ζ := by
  dsimp [dividedDiffAt]
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  set G : ℂ[X] := H.comp (Polynomial.X + Polynomial.C ζ)
  have hev := congrArg (fun p : ℂ[X] ↦ p.eval (z - ζ)) (Polynomial.X_mul_divX_add G)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.coeff_zero_eq_eval_zero] at hev
  rw [show G.eval 0 = H.eval ζ by simp [G], show G.eval (z - ζ) = H.eval z by simp [G]] at hev
  linear_combination hev

private noncomputable def shirokovRayDivPoly (m : ℕ) (ζ : ℂ) : ℂ[X] :=
  ((1 - shirokovPoly 2 m).divX).comp (-(Polynomial.X - Polynomial.C ζ))

private lemma natDegree_shirokovRayDivPoly_le {m : ℕ} (hm : 1 ≤ m) (ζ : ℂ) :
    (shirokovRayDivPoly m ζ).natDegree ≤ 3 * m - 1 := by
  dsimp [shirokovRayDivPoly]
  have hlin : (-(Polynomial.X - Polynomial.C ζ)).natDegree ≤ 1 := by
    rw [Polynomial.natDegree_neg]; exact Polynomial.natDegree_X_sub_C_le ζ
  refine (Polynomial.natDegree_comp_le.trans
    ((Nat.mul_le_mul_left _ hlin).trans_eq (mul_one _))).trans ?_
  rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
  have hsub : (1 - shirokovPoly 2 m).natDegree ≤ 3 * m :=
    (Polynomial.natDegree_sub_le _ _).trans (by simpa using natDegree_shirokovPoly_le 2 m)
  omega

private lemma mul_eval_shirokovRayDivPoly (m : ℕ) (ζ z : ℂ) :
    (ζ - z) * (shirokovRayDivPoly m ζ).eval z = 1 - (shirokovPoly 2 m).eval (-(z - ζ)) := by
  dsimp [shirokovRayDivPoly]
  rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, show ζ - z = -(z - ζ) by ring, ← dividedDiffZero_def]
  exact eval_mul_dividedDiffZero (eval_zero_shirokovPoly 2 m) (-(z - ζ))

/-- Polynomial numerator $P_m(\zeta, X)$ of the Newman--Shirokov rational Cauchy kernel. -/
noncomputable def newmanKernelNumPoly (m : ℕ) (ζ : ℂ) : ℂ[X] :=
  -dividedDiffAt (newmanDenPoly m) ζ +
    Polynomial.C ((newmanDenPoly m).eval ζ / (newmanNumPoly m).eval ζ) *
      (dividedDiffAt (newmanNumPoly m) ζ + newmanNumPoly m * shirokovRayDivPoly m ζ)

/-- Degree bound `(newmanKernelNumPoly m ζ).natDegree ≤ 4 * m - 1` for $1 \le m$. -/
theorem natDegree_newmanKernelNumPoly_le {m : ℕ} (hm : 1 ≤ m) (ζ : ℂ) :
    (newmanKernelNumPoly m ζ).natDegree ≤ 4 * m - 1 := by
  dsimp [newmanKernelNumPoly]; refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.natDegree_neg]
    have h1 := (natDegree_dividedDiffAt_le (newmanDenPoly m) ζ).trans
      (Nat.sub_le_sub_right (natDegree_newmanDenPoly_le hm) 1); omega
  · refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_))
    · have h1 := (natDegree_dividedDiffAt_le (newmanNumPoly m) ζ).trans
        (Nat.sub_le_sub_right (natDegree_newmanNumPoly_le hm) 1); omega
    · have h1 := natDegree_newmanNumPoly_le hm; have h2 := natDegree_shirokovRayDivPoly_le hm ζ
      have hm_mul := Polynomial.natDegree_mul_le (p := newmanNumPoly m)
        (q := shirokovRayDivPoly m ζ); omega

/-- Exact Cauchy kernel remainder identity for `newmanKernelNumPoly m (-t) / newmanDenPoly m`. -/
theorem newmanKernel_remainder_identity (m : ℕ) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 ≤ z.re) :
    (-(t : ℂ) - z)⁻¹ - (newmanKernelNumPoly m (-(t : ℂ))).eval z / (newmanDenPoly m).eval z =
      ((newmanDenPoly m).eval (-(t : ℂ)) / (newmanNumPoly m).eval (-(t : ℂ))) *
        ((newmanNumPoly m).eval z / (newmanDenPoly m).eval z) *
        (shirokovPoly 2 m).eval (-(z - (-(t : ℂ)))) / (-(t : ℂ) - z) := by
  set ζ : ℂ := -(t : ℂ)
  have hAζ : (newmanNumPoly m).eval ζ ≠ 0 := eval_newmanNumPoly_neg_ne_zero m ht
  have hBz : (newmanDenPoly m).eval z ≠ 0 := eval_newmanDenPoly_ne_zero_of_re_nonneg m hz
  have hζz : ζ - z ≠ 0 := fun h0 ↦ by
    have := (norm_neg_ofReal_sub_ge_of_re_nonneg ht.le hz).1
    rw [show -(t : ℂ) - z = ζ - z from rfl, h0, norm_zero] at this; linarith
  have hneg_B : (ζ - z) * -(dividedDiffAt (newmanDenPoly m) ζ).eval z =
      (newmanDenPoly m).eval z - (newmanDenPoly m).eval ζ := by
    linear_combination sub_mul_eval_dividedDiffAt (newmanDenPoly m) ζ z
  have hpos_A : (ζ - z) * (dividedDiffAt (newmanNumPoly m) ζ).eval z =
      (newmanNumPoly m).eval ζ - (newmanNumPoly m).eval z := by
    linear_combination -sub_mul_eval_dividedDiffAt (newmanNumPoly m) ζ z
  have hc_cancel : ((newmanDenPoly m).eval ζ / (newmanNumPoly m).eval ζ) *
      (newmanNumPoly m).eval ζ = (newmanDenPoly m).eval ζ := div_mul_cancel₀ _ hAζ
  have hmul_eq : (ζ - z) * (newmanKernelNumPoly m ζ).eval z =
      (newmanDenPoly m).eval z - ((newmanDenPoly m).eval ζ / (newmanNumPoly m).eval ζ) *
        (newmanNumPoly m).eval z * (shirokovPoly 2 m).eval (-(z - ζ)) := by
    dsimp [newmanKernelNumPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C]
    rw [show (ζ - z) * (-(dividedDiffAt (newmanDenPoly m) ζ).eval z +
        ((newmanDenPoly m).eval ζ / (newmanNumPoly m).eval ζ) *
          ((dividedDiffAt (newmanNumPoly m) ζ).eval z +
            (newmanNumPoly m).eval z * (shirokovRayDivPoly m ζ).eval z)) =
        (ζ - z) * -(dividedDiffAt (newmanDenPoly m) ζ).eval z +
          ((newmanDenPoly m).eval ζ / (newmanNumPoly m).eval ζ) *
            ((ζ - z) * (dividedDiffAt (newmanNumPoly m) ζ).eval z +
              (newmanNumPoly m).eval z * ((ζ - z) * (shirokovRayDivPoly m ζ).eval z)) by ring,
      hneg_B, hpos_A, mul_eval_shirokovRayDivPoly m ζ z]
    linear_combination hc_cancel
  apply mul_left_cancel₀ (mul_ne_zero hζz hBz)
  calc ((ζ - z) * (newmanDenPoly m).eval z) *
        ((ζ - z)⁻¹ - (newmanKernelNumPoly m ζ).eval z / (newmanDenPoly m).eval z)
      = (newmanDenPoly m).eval z - (ζ - z) * (newmanKernelNumPoly m ζ).eval z := by
          field_simp [hζz, hBz]
    _ = ((newmanDenPoly m).eval ζ / (newmanNumPoly m).eval ζ) * (newmanNumPoly m).eval z *
          (shirokovPoly 2 m).eval (-(z - ζ)) := by rw [hmul_eq]; ring
    _ = ((ζ - z) * (newmanDenPoly m).eval z) *
          (((newmanDenPoly m).eval ζ / (newmanNumPoly m).eval ζ) *
            ((newmanNumPoly m).eval z / (newmanDenPoly m).eval z) *
            (shirokovPoly 2 m).eval (-(z - ζ)) / (ζ - z)) := by field_simp [hζz, hBz]

/-- Membership of $-(z - (-t))$ in `shirokovSquare 2` ($t \in (0, a]$, $\|z\| \le \rho$,
$\mathrm{Re}\,z \ge 0$, $a, \rho \le 1$). -/
theorem neg_sub_neg_mem_shirokovSquare_two {a ρ : ℝ} (ha₁ : a ≤ 1) (hρ₁ : ρ ≤ 1)
    {t : ℝ} (ht : t ∈ Ioc 0 a) {z : ℂ} (hz_norm : ‖z‖ ≤ ρ) (hz_re : 0 ≤ z.re) :
    -(z - (-(t : ℂ))) ∈ shirokovSquare 2 := by
  rw [mem_shirokovSquare_iff]
  have hre_le : z.re ≤ 1 := (Complex.re_le_norm z).trans (hz_norm.trans hρ₁)
  have him_le : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans (hz_norm.trans hρ₁)
  have ht_le : t ≤ 1 := ht.2.trans ha₁
  rw [show (-(z - (-(t : ℂ)))).re = -(z.re + t) by simp,
    show (-(z - (-(t : ℂ)))).im = -z.im by simp, abs_neg]
  exact ⟨by linarith [ht.1], by linarith [ht.1], by linarith⟩

private lemma continuousOn_coeff_of_continuousOn_eval_pos {a : ℝ} {d : ℕ} {F : ℝ → ℂ[X]}
    (hdeg : ∀ t ∈ Icc 0 a, (F t).natDegree ≤ d)
    (hcont : ∀ z : ℂ, 1 ≤ z.re → ContinuousOn (fun t ↦ (F t).eval z) (Icc 0 a)) (k : ℕ) :
    ContinuousOn (fun t ↦ (F t).coeff k) (Icc 0 a) := by
  let s : Finset ℕ := Finset.range (d + 1); let v : ℕ → ℂ := fun j ↦ (j : ℂ) + 1
  have hvs : Set.InjOn v s := fun _ _ _ _ hij ↦ Nat.cast_injective (add_right_cancel hij)
  have heq : Set.EqOn (fun t ↦ (F t).coeff k)
      (fun t ↦ ∑ j ∈ s, (F t).eval (v j) * (Lagrange.basis s v j).coeff k) (Icc 0 a) :=
    fun t ht ↦ by
      dsimp only
      have hdeg_lt : (F t).degree < (s.card : WithBot ℕ) := by
        rw [Finset.card_range]; exact lt_of_le_of_lt Polynomial.degree_le_natDegree
          (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le (hdeg t ht)))
      conv_lhs => rw [Lagrange.eq_interpolate hvs hdeg_lt]
      simp [Lagrange.interpolate_apply]
  exact (continuousOn_finsetSum s fun j _ ↦
    (hcont (v j) (by dsimp [v]; simp)).mul continuousOn_const).congr heq

/-- Interval integrability of each $X^k$-coefficient of $C(g(t)) \cdot P_m(-t, X)$ on $[0, a]$. -/
theorem intervalIntegrable_newmanKernel_coeff {a δ B₀ : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1)
    (hδ : 0 < δ) (hB₀ : 0 ≤ B₀) {g : ℝ → ℂ} (hg_cont : ContinuousOn g (Ioc 0 a))
    (hg_bdd : ∀ t ∈ Ioc 0 a, ‖g t‖ ≤ B₀ * t ^ δ) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    IntervalIntegrable
      (fun t : ℝ ↦ (if 0 < t then Polynomial.C (g t) * newmanKernelNumPoly m (-(t : ℂ))
        else 0).coeff k) volume 0 a := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha₀.le]
  let P₁ (t : ℝ) : ℂ[X] := -dividedDiffAt (newmanDenPoly m) (-(t : ℂ))
  let P₂ (t : ℝ) : ℂ[X] := dividedDiffAt (newmanNumPoly m) (-(t : ℂ)) +
    newmanNumPoly m * shirokovRayDivPoly m (-(t : ℂ))
  have hcont_dd (H : ℂ[X]) (z : ℂ) (hz : 1 ≤ z.re) :
      ContinuousOn (fun t : ℝ ↦ (dividedDiffAt H (-(t : ℂ))).eval z) (Icc 0 a) := by
    have hne : ∀ t ∈ Icc 0 a, z - -(t : ℂ) ≠ 0 := fun t ht h0 ↦ by
      have hre := congrArg re h0; simp at hre; linarith [ht.1]
    have hnum_c : Continuous fun t : ℝ ↦ H.eval z - H.eval (-(t : ℂ)) :=
      continuous_const.sub (H.continuous.comp Complex.continuous_ofReal.neg)
    have hden_c : Continuous fun t : ℝ ↦ z - -(t : ℂ) :=
      continuous_const.sub Complex.continuous_ofReal.neg
    refine (hnum_c.continuousOn.div hden_c.continuousOn hne).congr fun t ht ↦ ?_
    rw [Pi.div_apply]; symm; rw [div_eq_iff (hne t ht), mul_comm]
    exact (sub_mul_eval_dividedDiffAt H (-(t : ℂ)) z).symm
  have hcont_sh (z : ℂ) (hz : 1 ≤ z.re) :
      ContinuousOn (fun t : ℝ ↦ (shirokovRayDivPoly m (-(t : ℂ))).eval z) (Icc 0 a) := by
    have hne : ∀ t ∈ Icc 0 a, -(t : ℂ) - z ≠ 0 := fun t ht h0 ↦ by
      have hre := congrArg re h0; simp at hre; linarith [ht.1]
    have hnum : Continuous fun t : ℝ ↦ 1 - (shirokovPoly 2 m).eval (-(z - -(t : ℂ))) :=
      continuous_const.sub ((shirokovPoly 2 m).continuous.comp
        (continuous_const.sub Complex.continuous_ofReal.neg).neg)
    have hden_c : Continuous fun t : ℝ ↦ -(t : ℂ) - z :=
      Complex.continuous_ofReal.neg.sub continuous_const
    refine (hnum.continuousOn.div hden_c.continuousOn hne).congr fun t ht ↦ ?_
    rw [Pi.div_apply]; symm; rw [div_eq_iff (hne t ht), mul_comm]
    exact (mul_eval_shirokovRayDivPoly m (-(t : ℂ)) z).symm
  have hc₁ : ContinuousOn (fun t ↦ (P₁ t).coeff k) (Icc 0 a) :=
    continuousOn_coeff_of_continuousOn_eval_pos (d := m) (fun t _ ↦ by
      dsimp [P₁]; rw [Polynomial.natDegree_neg]
      exact ((natDegree_dividedDiffAt_le _ _).trans
        (Nat.sub_le_sub_right (natDegree_newmanDenPoly_le hm) 1)).trans (Nat.sub_le m 1))
      (fun z hz ↦ by simpa [P₁] using (hcont_dd (newmanDenPoly m) z hz).neg) k
  have hc₂ : ContinuousOn (fun t ↦ (P₂ t).coeff k) (Icc 0 a) :=
    continuousOn_coeff_of_continuousOn_eval_pos (d := 4 * m - 1) (fun t _ ↦ by
      dsimp [P₂]; refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · have h1 := (natDegree_dividedDiffAt_le (newmanNumPoly m) (-(t : ℂ))).trans
          (Nat.sub_le_sub_right (natDegree_newmanNumPoly_le hm) 1); omega
      · have h1 := natDegree_newmanNumPoly_le hm
        have h2 := natDegree_shirokovRayDivPoly_le hm (-(t : ℂ))
        have hm_mul := Polynomial.natDegree_mul_le (p := newmanNumPoly m)
          (q := shirokovRayDivPoly m (-(t : ℂ))); omega)
      (fun z hz ↦ by
        dsimp [P₂]; simp only [Polynomial.eval_add, Polynomial.eval_mul]
        exact (hcont_dd (newmanNumPoly m) z hz).add (continuousOn_const.mul (hcont_sh z hz))) k
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
  set M₀ : ℝ := max M₁ 0 + max M₂ 0
  let ratio (t : ℝ) : ℂ := (newmanDenPoly m).eval (-(t : ℂ)) / (newmanNumPoly m).eval (-(t : ℂ))
  have hratio_cont : ContinuousOn ratio (Ioc 0 a) :=
    ((newmanDenPoly m).continuous.comp Complex.continuous_ofReal.neg).continuousOn.div
      ((newmanNumPoly m).continuous.comp Complex.continuous_ofReal.neg).continuousOn
      fun t ht ↦ eval_newmanNumPoly_neg_ne_zero m ht.1
  have hon_Ioc : EqOn (fun t : ℝ ↦ (if 0 < t then
      Polynomial.C (g t) * newmanKernelNumPoly m (-(t : ℂ)) else 0).coeff k)
      (fun t : ℝ ↦ g t * ((P₁ t).coeff k + ratio t * (P₂ t).coeff k)) (Ioc 0 a) := fun t ht ↦ by
    dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht.1 h)]
    simp [newmanKernelNumPoly, P₁, P₂, ratio, Polynomial.coeff_C_mul]
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (if 0 < t then
      Polynomial.C (g t) * newmanKernelNumPoly m (-(t : ℂ)) else 0).coeff k)
      (volume.restrict (Ioc 0 a)) :=
    ((hg_cont.mul ((hc₁.mono Ioc_subset_Icc_self).add
      (hratio_cont.mul (hc₂.mono Ioc_subset_Icc_self)))).congr hon_Ioc).aestronglyMeasurable
      measurableSet_Ioc
  refine (integrableOn_const_mul_rpow_sub_one ha₀.le hδ (B₀ * M₀)).mono' hmeas
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
  have hon_t : (if 0 < t then Polynomial.C (g t) * newmanKernelNumPoly m (-(t : ℂ))
      else 0).coeff k = g t * ((P₁ t).coeff k + ratio t * (P₂ t).coeff k) := hon_Ioc ht
  rw [hon_t, norm_mul]; have ht_pos : 0 < t := ht.1; have ht_le1 : t ≤ 1 := ht.2.trans ha₁
  have hb₁ := (hM₁ t (Ioc_subset_Icc_self ht)).trans (le_max_left M₁ 0)
  have hb₂ := (hM₂ t (Ioc_subset_Icc_self ht)).trans (le_max_left M₂ 0)
  have hrpow_le := Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 (by linarith : δ - 1 ≤ δ)
  have h1 : ‖g t‖ * ‖(P₁ t).coeff k‖ ≤ B₀ * max M₁ 0 * t ^ (δ - 1) :=
    ((mul_le_mul (hg_bdd t ht) hb₁ (norm_nonneg _)
      (mul_nonneg hB₀ (Real.rpow_nonneg ht_pos.le δ))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hB₀)
        (le_max_right _ _))).trans_eq (by ring)
  have h2 : ‖g t‖ * (‖ratio t‖ * ‖(P₂ t).coeff k‖) ≤ B₀ * max M₂ 0 * t ^ (δ - 1) :=
    (mul_le_mul (hg_bdd t ht) (mul_le_mul (norm_newmanDen_div_num_neg_le ht_pos ht_le1) hb₂
      (norm_nonneg _) (by positivity)) (by positivity)
      (mul_nonneg hB₀ (Real.rpow_nonneg ht_pos.le δ))).trans_eq
      (by rw [show (B₀ * t ^ δ) * ((1 / t) * max M₂ 0) = B₀ * max M₂ 0 * (t ^ δ / t) by ring,
        ← Real.rpow_sub_one ht_pos.ne'])
  exact ((mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [norm_mul]))
    (norm_nonneg _)).trans_eq (mul_add _ _ _)).trans
    ((add_le_add h1 h2).trans_eq (by dsimp [M₀]; ring))

end Papers.arxiv_2210_09567
