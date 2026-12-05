module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.FourQuadrantLemma
public import Papers.arxiv_2211_04510.ExpDecayOperators
public import Papers.arxiv_2211_04510.SlowVaryingDiag
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Momentum-Space TKNN Formula for Translation-Invariant Bloch Projectors (Section 2.1, Eq. 2.4)

Establishes the momentum-space TKNN formula relating Kitaev's real-space Chern number $\nu(P)$ to
the momentum-space Berry curvature integral over $[-\pi, \pi]^2$:
$$\nu(P) = \frac{1}{2\pi i} \int_{-\pi}^{\pi} \int_{-\pi}^{\pi}
  \mathrm{tr}\!\left(\tilde{P}(\partial_x \tilde{P}\partial_y \tilde{P} -
  \partial_y \tilde{P}\partial_x \tilde{P})\right) dq_y\, dq_x.$$

## Main declarations

- `partialX_mat`, `partialY_mat`, `fourierKernel`: momentum-space derivatives and Fourier kernel.
- `BlochProjector`, `BlochProjector.toGappedProjector`: smooth $2\pi$-periodic Bloch projector
  with exponentially decaying Fourier kernel and its real-space `GappedProjector`.
- `tknn_formula`: proof of Eq. (2.4) via `rhoQuadrant_one_one`, half-plane commutator trace,
  telescoping spatial sums, and 2D Fourier reconstruction.

## Source correspondence

`main.tex`, Section 2.1,
Eq. (2.4).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace MeasureTheory
open scoped BigOperators Matrix ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-! ### Matrix partial derivatives, Fourier kernels, and Bloch projector bundles -/

/-- Entrywise partial derivative $\partial_{q_x} P(q_x, q_y)$ of a matrix-valued function. -/
def partialX_mat {σ : Type*} (P : ℝ × ℝ → Matrix σ σ ℂ) (q : ℝ × ℝ) : Matrix σ σ ℂ :=
  Matrix.of fun a b ↦ deriv (fun x : ℝ ↦ P (x, q.2) a b) q.1

theorem partialX_mat_def {σ : Type*} (P : ℝ × ℝ → Matrix σ σ ℂ) (q : ℝ × ℝ) :
    partialX_mat P q = Matrix.of fun a b ↦ deriv (fun x : ℝ ↦ P (x, q.2) a b) q.1 := by
  rw [partialX_mat]

@[simp]
theorem partialX_mat_apply {σ : Type*} (P : ℝ × ℝ → Matrix σ σ ℂ) (q : ℝ × ℝ) (a b : σ) :
    partialX_mat P q a b = deriv (fun x : ℝ ↦ P (x, q.2) a b) q.1 := by
  rw [partialX_mat_def, Matrix.of_apply]

/-- Entrywise partial derivative $\partial_{q_y} P(q_x, q_y)$ of a matrix-valued function. -/
def partialY_mat {σ : Type*} (P : ℝ × ℝ → Matrix σ σ ℂ) (q : ℝ × ℝ) : Matrix σ σ ℂ :=
  Matrix.of fun a b ↦ deriv (fun y : ℝ ↦ P (q.1, y) a b) q.2

theorem partialY_mat_def {σ : Type*} (P : ℝ × ℝ → Matrix σ σ ℂ) (q : ℝ × ℝ) :
    partialY_mat P q = Matrix.of fun a b ↦ deriv (fun y : ℝ ↦ P (q.1, y) a b) q.2 := by
  rw [partialY_mat]

@[simp]
theorem partialY_mat_apply {σ : Type*} (P : ℝ × ℝ → Matrix σ σ ℂ) (q : ℝ × ℝ) (a b : σ) :
    partialY_mat P q a b = deriv (fun y : ℝ ↦ P (q.1, y) a b) q.2 := by
  rw [partialY_mat_def, Matrix.of_apply]

/-- Inverse Fourier kernel on $\mathbb{Z}^2$:
$\hat{P}(u) = \frac{1}{(2\pi)^2} \int_{-\pi}^{\pi} \int_{-\pi}^{\pi}
e^{i(q_x u_x + q_y u_y)} P(q_x, q_y)\, dq_y \, dq_x$. -/
def fourierKernel {σ : Type*} (P : ℝ × ℝ → Matrix σ σ ℂ) (u : ℤ × ℤ) : Matrix σ σ ℂ :=
  Matrix.of fun a b ↦ ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
    ∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * ((qx : ℂ) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) * P (qx, qy) a b

theorem fourierKernel_def {σ : Type*} (P : ℝ × ℝ → Matrix σ σ ℂ) (u : ℤ × ℤ) :
    fourierKernel P u = Matrix.of fun a b ↦ ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((qx : ℂ) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) *
          P (qx, qy) a b := by
  rw [fourierKernel]

@[simp]
theorem fourierKernel_apply {σ : Type*} (P : ℝ × ℝ → Matrix σ σ ℂ) (u : ℤ × ℤ) (a b : σ) :
    fourierKernel P u a b = ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((qx : ℂ) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) *
          P (qx, qy) a b := by
  rw [fourierKernel_def, Matrix.of_apply]

/-- Translation-invariant smooth Bloch projector bundle over the 2-torus $\mathbb{T}^2$,
consisting of a $2\pi$-periodic $C^2$ family of Hermitian idempotent matrices $\tilde{P}(q)$
whose inverse Fourier coefficients $\hat{P}(u)$ decay exponentially in $\|u\|_1$. -/
structure BlochProjector (σ : Type*) [Fintype σ] where
  /-- Momentum-space projector matrix $\tilde{P}(q_x, q_y)$. -/
  tildeP : ℝ × ℝ → Matrix σ σ ℂ
  /-- $2\pi$-periodicity in $q_x$. -/
  periodic_x : ∀ q : ℝ × ℝ, tildeP (q.1 + 2 * Real.pi, q.2) = tildeP q
  /-- $2\pi$-periodicity in $q_y$. -/
  periodic_y : ∀ q : ℝ × ℝ, tildeP (q.1, q.2 + 2 * Real.pi) = tildeP q
  /-- Twice continuous differentiability of every matrix entry. -/
  smooth : ∀ a b : σ, ContDiff ℝ 2 (fun q ↦ tildeP q a b)
  /-- Pointwise idempotence $\tilde{P}(q)^2 = \tilde{P}(q)$. -/
  isIdempotent : ∀ q : ℝ × ℝ, tildeP q * tildeP q = tildeP q
  /-- Pointwise self-adjointness $\tilde{P}(q)^\dagger = \tilde{P}(q)$. -/
  isHermitian : ∀ q : ℝ × ℝ, (tildeP q).IsHermitian
  /-- Prefactor $C > 0$ in the exponential decay bound for $\hat{P}(u)$. -/
  decayConst : ℝ
  /-- Correlation length $\xi > 0$. -/
  corrLength : ℝ
  /-- Positivity of $C$. -/
  decayConst_pos : 0 < decayConst
  /-- Positivity of $\xi$. -/
  corrLength_pos : 0 < corrLength
  /-- Exponential decay $\|\hat{P}(u)_{ab}\| \le C e^{-\|u\|_1 / \xi}$. -/
  decay : ∀ u : ℤ × ℤ, ∀ a b : σ,
    ‖fourierKernel tildeP u a b‖ ≤ decayConst * Real.exp (-latNorm u / corrLength)

/-! ### Exponentially decaying kernel operators and 2D Fourier reconstruction -/

section Helpers

private lemma norm_exp_I_pair (c qx qy : ℝ) (u1 u2 : ℤ) :
    ‖Complex.exp ((c : ℂ) * Complex.I * ((qx : ℂ) * (u1 : ℂ) + (qy : ℂ) * (u2 : ℂ)))‖ = 1 := by
  rw [show (c : ℂ) * Complex.I * ((qx : ℂ) * (u1 : ℂ) + (qy : ℂ) * (u2 : ℂ)) =
      Complex.I * ((c * (qx * u1 + qy * u2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp]; simp

private lemma norm_exp_neg_I_pair (qx qy : ℝ) (u1 u2 : ℤ) :
    ‖Complex.exp (-Complex.I * ((qx : ℂ) * (u1 : ℂ) + (qy : ℂ) * (u2 : ℂ)))‖ = 1 := by
  simpa using norm_exp_I_pair (-1) qx qy u1 u2

private lemma norm_exp_pos_I_pair (qx qy : ℝ) (u1 u2 : ℤ) :
    ‖Complex.exp (Complex.I * ((qx : ℂ) * (u1 : ℂ) + (qy : ℂ) * (u2 : ℂ)))‖ = 1 := by
  simpa using norm_exp_I_pair 1 qx qy u1 u2

private lemma norm_neg_I_int_mul (z : ℤ) (w : ℂ) :
    ‖(-Complex.I * (z : ℂ)) * w‖ = |(z : ℝ)| * ‖w‖ := by
  rw [norm_mul, neg_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]

private lemma intervalIntegral_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℝ → ℝ → E}
    (hf : Continuous (Function.uncurry f)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hcd]
  rw [MeasureTheory.integral_integral_swap hint]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦
    (intervalIntegral.integral_of_le hab).symm

private lemma intervalIntegral_tsum_of_continuous {ι : Type*} [Countable ι] {a b : ℝ}
    (hab : a ≤ b) {f : ι → ℝ → ℂ} (hf_cont : ∀ i : ι, Continuous (f i)) {B : ι → ℝ}
    (hB_sum : Summable B) (hbound : ∀ i x, x ∈ Set.Icc a b → ‖f i x‖ ≤ B i) :
    (∫ x in a..b, ∑' i : ι, f i x) = ∑' i : ι, ∫ x in a..b, f i x := by
  rw [intervalIntegral.integral_of_le hab]; simp_rw [intervalIntegral.integral_of_le hab]
  have hf_int : ∀ i : ι, Integrable (f i) (volume.restrict (Set.Ioc a b)) :=
    fun i ↦ (hf_cont i).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsum_int : Summable fun i : ι ↦ ∫ x in Set.Ioc a b, ‖f i x‖ := by
    refine (hB_sum.mul_left (b - a)).of_nonneg_of_le
      (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) fun i ↦ ?_
    simpa [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul] using
      MeasureTheory.setIntegral_mono_on (hf_int i).norm
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        fun x hx ↦ hbound i x ⟨hx.1.le, hx.2⟩
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hf_int hsum_int).symm

private lemma intervalIntegral2d_tsum {ι : Type*} [Countable ι]
    {f : ι → ℝ × ℝ → ℂ} (hf : ∀ i : ι, Continuous (f i)) {B : ι → ℝ} (hB : Summable B)
    (hbd : ∀ i, ∀ qx ∈ Set.Icc (-Real.pi) Real.pi, ∀ qy ∈ Set.Icc (-Real.pi) Real.pi,
      ‖f i (qx, qy)‖ ≤ B i) :
    (∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi, ∑' i : ι, f i (qx, qy)) =
      ∑' i : ι, ∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi, f i (qx, qy) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_congr fun qx hqx ↦ intervalIntegral_tsum_of_continuous hpi
    (f := fun i qy ↦ f i (qx, qy)) (fun i ↦ (hf i).comp (continuous_const.prodMk continuous_id))
    hB fun i qy hqy ↦ hbd i qx (by rwa [Set.uIcc_of_le hpi] at hqx) qy hqy]
  refine intervalIntegral_tsum_of_continuous hpi (fun i ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ f i (x, y)) (hf i) (-Real.pi) Real.pi) (hB.mul_left (2 * Real.pi))
    fun i qx hqx ↦ (intervalIntegral.norm_integral_le_integral_norm hpi).trans
      ((intervalIntegral.integral_mono_on hpi (Continuous.intervalIntegrable ((hf i).norm.comp
        (continuous_const.prodMk continuous_id)) _ _) intervalIntegrable_const
        fun qy hqy ↦ hbd i qx hqx qy hqy).trans_eq (by
          simp only [intervalIntegral.integral_const, smul_eq_mul]; ring))

private lemma intervalIntegral2d_sub {f g : ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    (∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi, f (qx, qy) - g (qx, qy)) =
      (∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi, f (qx, qy)) -
        (∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi, g (qx, qy)) := by
  simp_rw [show ∀ qx : ℝ, (∫ qy in (-Real.pi)..Real.pi, f (qx, qy) - g (qx, qy)) =
      (∫ qy in (-Real.pi)..Real.pi, f (qx, qy)) - (∫ qy in (-Real.pi)..Real.pi, g (qx, qy))
    from fun qx ↦ intervalIntegral.integral_sub
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
  exact intervalIntegral.integral_sub
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ f (x, y)) hf (-Real.pi) Real.pi).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ g (x, y)) hg (-Real.pi) Real.pi).intervalIntegrable _ _)

private lemma intervalIntegral2d_finsetSum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ × ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi, ∑ i ∈ s, f i (qx, qy)) =
      ∑ i ∈ s, ∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi, f i (qx, qy) := by
  simp_rw [show ∀ qx : ℝ, (∫ qy in (-Real.pi)..Real.pi, ∑ i ∈ s, f i (qx, qy)) =
      ∑ i ∈ s, ∫ qy in (-Real.pi)..Real.pi, f i (qx, qy) from fun qx ↦
    intervalIntegral.integral_finsetSum fun i hi ↦
      ((hf i hi).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _]
  exact intervalIntegral.integral_finsetSum fun i hi ↦
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ f i (x, y)) (hf i hi) (-Real.pi) Real.pi).intervalIntegrable _ _

private lemma intervalIntegral_exp_int_mul_I (k : ℤ) :
    (∫ t in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [intervalIntegral.integral_const, real_smul]; ring
  · simp only [hk, ↓reduceIte]
    have hk_ne : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hderiv : ∀ t : ℝ, HasDerivAt
        (fun s : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (s : ℂ)) / ((k : ℂ) * Complex.I))
        (Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))) t := fun t ↦
      (((Complex.hasDerivAt_exp _).comp t (by simpa using
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((k : ℂ) * Complex.I))).div_const
          ((k : ℂ) * Complex.I)).congr_deriv (by simp [mul_div_cancel_right₀ _ hk_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      show (k : ℂ) * Complex.I * (Real.pi : ℂ) = (k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) +
        (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]

private lemma latNorm_sub_eq_latDist (p q : ℤ × ℤ) : latNorm (p - q) = latDist p q := by
  rw [latNorm_def, latDist_def]; simp

private lemma summable_exp_neg_latNorm_prod_r {r : ℝ} (hr : 0 < r) :
    Summable fun u : ℤ × ℤ ↦ Real.exp (-r * latNorm u) :=
  (⟨fun u ↦ (u, ()), fun j ↦ j.1, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    ℤ × ℤ ≃ LatticeSite Unit).summable_iff.mpr (summable_exp_neg_latNorm_site (σ := Unit) hr)

private lemma summable_poly_exp_neg_latNorm {r : ℝ} (hr : 0 < r) :
    (Summable fun u : ℤ × ℤ ↦ |(u.1 : ℝ)| * Real.exp (-r * latNorm u)) ∧
      Summable fun u : ℤ × ℤ ↦ |(u.2 : ℝ)| * Real.exp (-r * latNorm u) := by
  have hbase := summable_exp_neg_latNorm_prod_r (half_pos hr)
  have h1 : ∀ t : ℝ, 0 ≤ t → t * Real.exp (-(r / 2) * t) ≤ 2 / r := fun t ht ↦ by
    rw [show -(r / 2) * t = -((r / 2) * t) by ring, Real.exp_neg]
    refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (Real.add_one_le_exp ((r / 2) * t))) ht).trans ?_
    rw [mul_inv_le_iff₀ (by positivity), mul_add,
      show (2 / r) * ((r / 2) * t) = t by field_simp [hr.ne']]; linarith [div_pos zero_lt_two hr]
  have hbd : ∀ c : ℤ × ℤ → ℝ, (∀ u, 0 ≤ c u ∧ c u ≤ latNorm u) →
      Summable fun u : ℤ × ℤ ↦ c u * Real.exp (-r * latNorm u) := fun c hc ↦
    (hbase.mul_left (2 / r)).of_nonneg_of_le (fun u ↦ mul_nonneg (hc u).1 (Real.exp_nonneg _))
      fun u ↦ by
        rw [show Real.exp (-r * latNorm u) = Real.exp (-(r / 2) * latNorm u) *
            Real.exp (-(r / 2) * latNorm u) by rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (hc u).2
          (Real.exp_nonneg _)).trans (h1 _ (latNorm_nonneg u))) (Real.exp_nonneg _)
  exact ⟨hbd _ fun u ↦ ⟨abs_nonneg _, by rw [latNorm_def]; linarith [abs_nonneg (u.2 : ℝ)]⟩,
    hbd _ fun u ↦ ⟨abs_nonneg _, by rw [latNorm_def]; linarith [abs_nonneg (u.1 : ℝ)]⟩⟩

private lemma eq_zero_of_forall_fourierCoeff_zero_1d (f : ℝ → ℂ) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_coeff : ∀ n : ℤ,
      ∫ x in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((x : ℂ) * (n : ℂ))) * f x = 0) :
    ∀ x : ℝ, f x = 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨hf_per.lift, continuous_coinduced_dom.mpr hf_cont⟩
  have hcoeff0 : ∀ n : ℤ, fourierCoeff F n = 0 := fun n ↦ by
    rw [fourierCoeff_eq_intervalIntegral _ n (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring]
    refine smul_eq_zero.mpr (Or.inr ?_)
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
    rw [intervalIntegral.integral_congr (g := fun x ↦
      Complex.exp (Complex.I * ((x : ℂ) * ((-n : ℤ) : ℂ))) * f x) fun x _ ↦ by
        rw [fourier_coe_apply, smul_eq_mul, show 2 * (Real.pi : ℂ) * Complex.I *
            ((-n : ℤ) : ℂ) * (x : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
            Complex.I * ((x : ℂ) * ((-n : ℤ) : ℂ)) by push_cast; field_simp [h2pi]]; rfl,
      hf_coeff (-n)]
  intro x
  have hsum := (has_pointwise_sum_fourier_series_of_summable
    (by rw [show fourierCoeff F = 0 from funext hcoeff0]; exact summable_zero)
    (x : AddCircle (2 * Real.pi))).tsum_eq
  simp_rw [hcoeff0, zero_smul, tsum_zero] at hsum; exact hsum.symm

private lemma fourier_reconstruct_2d (g : ℝ × ℝ → ℂ) (hg_cont : Continuous g)
    (hg_px : ∀ q : ℝ × ℝ, g (q.1 + 2 * Real.pi, q.2) = g q)
    (hg_py : ∀ q : ℝ × ℝ, g (q.1, q.2 + 2 * Real.pi) = g q)
    (c : ℤ × ℤ → ℂ) (hc_sum : Summable fun u : ℤ × ℤ ↦ ‖c u‖)
    (hc_eq : ∀ u : ℤ × ℤ, ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((qx : ℂ) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) * g (qx, qy) =
      c u) :
    ∀ q : ℝ × ℝ, g q = ∑' u : ℤ × ℤ,
      Complex.exp (-Complex.I * ((q.1 : ℂ) * (u.1 : ℂ) + (q.2 : ℂ) * (u.2 : ℂ))) * c u := by
  let S : ℝ × ℝ → ℂ := fun q ↦ ∑' u : ℤ × ℤ,
    Complex.exp (-Complex.I * ((q.1 : ℂ) * (u.1 : ℂ) + (q.2 : ℂ) * (u.2 : ℂ))) * c u
  have hS_bd : ∀ (u : ℤ × ℤ) (q : ℝ × ℝ),
      ‖Complex.exp (-Complex.I * ((q.1 : ℂ) * (u.1 : ℂ) + (q.2 : ℂ) * (u.2 : ℂ))) * c u‖ ≤
        ‖c u‖ := fun u q ↦ by rw [norm_mul, norm_exp_neg_I_pair, one_mul]
  have hS_cont : Continuous S := continuous_tsum (fun _ ↦ by fun_prop) hc_sum hS_bd
  have hS_px : ∀ q : ℝ × ℝ, S (q.1 + 2 * Real.pi, q.2) = S q := fun q ↦ tsum_congr fun u ↦ by
    congr 1; rw [show -Complex.I * (((q.1 + 2 * Real.pi : ℝ) : ℂ) * (u.1 : ℂ) +
        (q.2 : ℂ) * (u.2 : ℂ)) = -Complex.I * ((q.1 : ℂ) * (u.1 : ℂ) + (q.2 : ℂ) * (u.2 : ℂ)) +
          ((-u.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hS_py : ∀ q : ℝ × ℝ, S (q.1, q.2 + 2 * Real.pi) = S q := fun q ↦ tsum_congr fun u ↦ by
    congr 1; rw [show -Complex.I * ((q.1 : ℂ) * (u.1 : ℂ) +
        ((q.2 + 2 * Real.pi : ℝ) : ℂ) * (u.2 : ℂ)) =
        -Complex.I * ((q.1 : ℂ) * (u.1 : ℂ) + (q.2 : ℂ) * (u.2 : ℂ)) +
          ((-u.2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hS_coeff : ∀ v : ℤ × ℤ, ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((qx : ℂ) * (v.1 : ℂ) + (qy : ℂ) * (v.2 : ℂ))) * S (qx, qy) =
      c v := fun v ↦ by
    simp_rw [show ∀ qx qy : ℝ,
        Complex.exp (Complex.I * ((qx : ℂ) * (v.1 : ℂ) + (qy : ℂ) * (v.2 : ℂ))) * S (qx, qy) =
        ∑' u : ℤ × ℤ, Complex.exp (Complex.I * ((qx : ℂ) * (v.1 : ℂ) + (qy : ℂ) * (v.2 : ℂ))) *
          (Complex.exp (-Complex.I * ((qx : ℂ) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) * c u)
      from fun qx qy ↦ ((Summable.of_norm (hc_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun u ↦ hS_bd u (qx, qy))).tsum_mul_left _).symm]
    rw [intervalIntegral2d_tsum
      (f := fun (u : ℤ × ℤ) (q : ℝ × ℝ) ↦
        Complex.exp (Complex.I * ((q.1 : ℂ) * (v.1 : ℂ) + (q.2 : ℂ) * (v.2 : ℂ))) *
          (Complex.exp (-Complex.I * ((q.1 : ℂ) * (u.1 : ℂ) + (q.2 : ℂ) * (u.2 : ℂ))) * c u))
      (fun u ↦ by fun_prop) hc_sum fun u qx _ qy _ ↦ by
        rw [norm_mul, norm_exp_pos_I_pair, one_mul]; exact hS_bd u (qx, qy)]
    simp_rw [show ∀ u : ℤ × ℤ, (∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((qx : ℂ) * (v.1 : ℂ) + (qy : ℂ) * (v.2 : ℂ))) *
          (Complex.exp (-Complex.I * ((qx : ℂ) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) * c u)) =
        if u = v then ((2 * Real.pi) ^ 2 : ℝ) * c v else 0 from fun u ↦ by
      simp_rw [show ∀ qx qy : ℝ,
          Complex.exp (Complex.I * ((qx : ℂ) * (v.1 : ℂ) + (qy : ℂ) * (v.2 : ℂ))) *
            (Complex.exp (-Complex.I * ((qx : ℂ) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) * c u) =
          Complex.exp (((v.1 - u.1 : ℤ) : ℂ) * Complex.I * (qx : ℂ)) *
            (Complex.exp (((v.2 - u.2 : ℤ) : ℂ) * Complex.I * (qy : ℂ)) * c u)
        from fun qx qy ↦ by rw [← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add];
                            congr 2; push_cast; ring,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        intervalIntegral_exp_int_mul_I]
      by_cases huv : u = v
      · subst huv; simp only [sub_self, ↓reduceIte]; push_cast; ring
      · have hne : v.1 - u.1 ≠ 0 ∨ v.2 - u.2 ≠ 0 := by
          by_contra h; push Not at h
          exact huv (Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)
        rcases hne with h1 | h2 <;> simp [*]]
    rw [show (∑' u : ℤ × ℤ, if u = v then ((2 * Real.pi) ^ 2 : ℝ) * c v else 0) =
      ((2 * Real.pi) ^ 2 : ℝ) * c v by simp [eq_comm]]
    have h2pi : ((2 * Real.pi : ℝ) ^ 2 : ℂ) ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')
    push_cast; field_simp [h2pi]
  let D : ℝ × ℝ → ℂ := fun q ↦ g q - S q
  have hD_coeff : ∀ v : ℤ × ℤ, (∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * ((qx : ℂ) * (v.1 : ℂ) + (qy : ℂ) * (v.2 : ℂ))) * D (qx, qy)) =
      0 := fun v ↦ by
    have h2pi_ne : ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    simp_rw [show ∀ qx qy : ℝ,
        Complex.exp (Complex.I * ((qx : ℂ) * (v.1 : ℂ) + (qy : ℂ) * (v.2 : ℂ))) * D (qx, qy) =
        Complex.exp (Complex.I * ((qx : ℂ) * (v.1 : ℂ) + (qy : ℂ) * (v.2 : ℂ))) * g (qx, qy) -
          Complex.exp (Complex.I * ((qx : ℂ) * (v.1 : ℂ) + (qy : ℂ) * (v.2 : ℂ))) * S (qx, qy)
      from fun qx qy ↦ by simp [D, mul_sub]]
    rw [intervalIntegral2d_sub (f := fun q ↦
        Complex.exp (Complex.I * ((q.1 : ℂ) * (v.1 : ℂ) + (q.2 : ℂ) * (v.2 : ℂ))) * g q)
      (g := fun q ↦
        Complex.exp (Complex.I * ((q.1 : ℂ) * (v.1 : ℂ) + (q.2 : ℂ) * (v.2 : ℂ))) * S q)
      (by fun_prop) (by fun_prop), mul_left_cancel₀ h2pi_ne ((hc_eq v).trans (hS_coeff v).symm),
      sub_self]
  have hD_y_zero : ∀ vx : ℤ, ∀ qy : ℝ, (∫ qx in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * ((qx : ℂ) * (vx : ℂ))) * D (qx, qy)) = 0 := fun vx qy ↦
    eq_zero_of_forall_fourierCoeff_zero_1d
      (fun y ↦ ∫ qx in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((qx : ℂ) * (vx : ℂ))) * D (qx, y))
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by fun_prop) (-Real.pi) Real.pi)
      (fun y ↦ intervalIntegral.integral_congr fun qx _ ↦ by simp [D, hg_py (qx, y), hS_py (qx, y)])
      (fun vy ↦ by
        simp_rw [← intervalIntegral.integral_const_mul]
        rw [intervalIntegral_swap hpi hpi (f := fun y qx ↦
          Complex.exp (Complex.I * ((y : ℂ) * (vy : ℂ))) *
            (Complex.exp (Complex.I * ((qx : ℂ) * (vx : ℂ))) * D (qx, y))) (by fun_prop)]
        simp_rw [show ∀ qx y : ℝ, Complex.exp (Complex.I * ((y : ℂ) * (vy : ℂ))) *
            (Complex.exp (Complex.I * ((qx : ℂ) * (vx : ℂ))) * D (qx, y)) =
            Complex.exp (Complex.I * ((qx : ℂ) * (vx : ℂ) + (y : ℂ) * (vy : ℂ))) * D (qx, y)
          from fun qx y ↦ by rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring]
        exact hD_coeff (vx, vy)) qy
  exact fun ⟨qx, qy⟩ ↦ sub_eq_zero.mp (eq_zero_of_forall_fourierCoeff_zero_1d (fun x ↦ D (x, qy))
    ((hg_cont.sub hS_cont).comp (continuous_id.prodMk continuous_const))
    (fun x ↦ by simp [D, hg_px (x, qy), hS_px (x, qy)]) (fun vx ↦ hD_y_zero vx qy) qx)

end Helpers

/-! ### Construction of `BlochProjector.toGappedProjector` -/

section ToGappedProjector

private lemma hatP_norm_le_const {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (u : ℤ × ℤ) (a b : σ) : ‖fourierKernel B.tildeP u a b‖ ≤ B.decayConst :=
  (B.decay u a b).trans (mul_le_of_le_one_right B.decayConst_pos.le (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (latNorm_nonneg u)) B.corrLength_pos.le)))

private lemma summable_hatP {σ : Type*} [Fintype σ] (B : BlochProjector σ) (a b : σ) :
    Summable fun u : ℤ × ℤ ↦ ‖fourierKernel B.tildeP u a b‖ :=
  ((summable_exp_neg_latNorm_prod_r (div_pos zero_lt_one B.corrLength_pos)).mul_left
    B.decayConst).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun u ↦
      (B.decay u a b).trans_eq (by congr 2; ring)

private def blochSchurBound {σ : Type*} [Fintype σ] (B : BlochProjector σ) : ℝ :=
  (Fintype.card σ : ℝ) * B.decayConst * ∑' u : ℤ × ℤ, Real.exp (-(1 / B.corrLength) * latNorm u)

private lemma blochSchurBound_nonneg {σ : Type*} [Fintype σ] (B : BlochProjector σ) :
    0 ≤ blochSchurBound B :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) B.decayConst_pos.le)
    (tsum_nonneg fun _ ↦ Real.exp_nonneg _)

private lemma blochOp_sum_le_of_equiv {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (e : LatticeSite σ ≃ (ℤ × ℤ) × σ) (f : LatticeSite σ → ℝ)
    (hf : ∀ x : LatticeSite σ,
      0 ≤ f x ∧ f x ≤ B.decayConst * Real.exp (-(1 / B.corrLength) * latNorm (e x).1)) :
    Summable f ∧ (∑' x : LatticeSite σ, f x) ≤ blochSchurBound B := by
  have hr : 0 < 1 / B.corrLength := div_pos zero_lt_one B.corrLength_pos
  let dom : (ℤ × ℤ) × σ → ℝ := fun p ↦ B.decayConst * Real.exp (-(1 / B.corrLength) * latNorm p.1)
  have hdom : Summable dom :=
    (summable_prod_of_nonneg fun _ ↦ mul_nonneg B.decayConst_pos.le (Real.exp_nonneg _)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, by
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact ((summable_exp_neg_latNorm_prod_r hr).mul_left B.decayConst).mul_left _⟩
  have hval : (∑' p : (ℤ × ℤ) × σ, dom p) = blochSchurBound B := by
    rw [hdom.tsum_prod' fun _ ↦ (hasSum_fintype _).summable, blochSchurBound]
    simp only [dom, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, tsum_mul_left]
    ring
  have hdom_e : Summable fun x ↦ dom (e x) := e.summable_iff.mpr hdom
  have hs := hdom_e.of_nonneg_of_le (fun x ↦ (hf x).1) (fun x ↦ (hf x).2)
  exact ⟨hs, by rw [← hval, ← e.tsum_eq dom]; exact hs.tsum_le_tsum (fun x ↦ (hf x).2) hdom_e⟩

private lemma blochOp_row_bound {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (j : LatticeSite σ) :
    (Summable fun k : LatticeSite σ ↦ ‖fourierKernel B.tildeP (j.1 - k.1) j.2 k.2‖) ∧
      (∑' k : LatticeSite σ, ‖fourierKernel B.tildeP (j.1 - k.1) j.2 k.2‖) ≤ blochSchurBound B :=
  blochOp_sum_le_of_equiv B ⟨fun k ↦ (j.1 - k.1, k.2), fun p ↦ (j.1 - p.1, p.2),
    fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩ _ fun k ↦
    ⟨norm_nonneg _, (B.decay _ _ _).trans_eq (by simp only [Equiv.coe_fn_mk]; congr 2; ring)⟩

private lemma blochOp_col_bound {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (k : LatticeSite σ) :
    (Summable fun j : LatticeSite σ ↦ ‖fourierKernel B.tildeP (j.1 - k.1) j.2 k.2‖) ∧
      (∑' j : LatticeSite σ, ‖fourierKernel B.tildeP (j.1 - k.1) j.2 k.2‖) ≤ blochSchurBound B :=
  blochOp_sum_le_of_equiv B ⟨fun j ↦ (j.1 - k.1, j.2), fun p ↦ (p.1 + k.1, p.2),
    fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩ _ fun j ↦
    ⟨norm_nonneg _, (B.decay _ _ _).trans_eq (by simp only [Equiv.coe_fn_mk]; congr 2; ring)⟩

private def blochVec {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (ψ : SingleParticleHilbert σ) (j : LatticeSite σ) : ℂ :=
  ∑' k : LatticeSite σ, fourierKernel B.tildeP (j.1 - k.1) j.2 k.2 * (siteHilbertBasis σ).repr ψ k

private lemma siteHilbertBasis_coord_le {σ : Type*} (ψ : SingleParticleHilbert σ)
    (k : LatticeSite σ) : ‖(siteHilbertBasis σ).repr ψ k‖ ≤ ‖ψ‖ :=
  (lp.norm_apply_le_norm (by norm_num) ((siteHilbertBasis σ).repr ψ) k).trans_eq
    ((siteHilbertBasis σ).repr.norm_map ψ)

private lemma blochVec_summable {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (ψ : SingleParticleHilbert σ) (j : LatticeSite σ) :
    Summable fun k : LatticeSite σ ↦
      ‖fourierKernel B.tildeP (j.1 - k.1) j.2 k.2 * (siteHilbertBasis σ).repr ψ k‖ :=
  ((blochOp_row_bound B j).1.mul_right ‖ψ‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (siteHilbertBasis_coord_le ψ k) (norm_nonneg _)

private lemma blochVec_sq_summable {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (ψ : SingleParticleHilbert σ) (j : LatticeSite σ) :
    Summable fun k : LatticeSite σ ↦
      ‖fourierKernel B.tildeP (j.1 - k.1) j.2 k.2‖ * ‖(siteHilbertBasis σ).repr ψ k‖ ^ 2 :=
  ((blochOp_row_bound B j).1.mul_right (‖ψ‖ ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity)
    fun k ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (siteHilbertBasis_coord_le ψ k) 2) (norm_nonneg _)

private lemma blochVec_sq_le {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (ψ : SingleParticleHilbert σ) (j : LatticeSite σ) :
    ‖blochVec B ψ j‖ ^ 2 ≤ blochSchurBound B * ∑' k : LatticeSite σ,
      ‖fourierKernel B.tildeP (j.1 - k.1) j.2 k.2‖ * ‖(siteHilbertBasis σ).repr ψ k‖ ^ 2 := by
  have hB0 := blochSchurBound_nonneg B
  set R := blochSchurBound B * ∑' k : LatticeSite σ,
    ‖fourierKernel B.tildeP (j.1 - k.1) j.2 k.2‖ * ‖(siteHilbertBasis σ).repr ψ k‖ ^ 2
  have hfin_k : ∀ t : Finset (LatticeSite σ), ∑ k ∈ t,
      ‖fourierKernel B.tildeP (j.1 - k.1) j.2 k.2 * (siteHilbertBasis σ).repr ψ k‖ ≤
        Real.sqrt R := fun t ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq t
      (fun k ↦ Real.sqrt ‖fourierKernel B.tildeP (j.1 - k.1) j.2 k.2‖)
      (fun k ↦ Real.sqrt ‖fourierKernel B.tildeP (j.1 - k.1) j.2 k.2‖ *
        ‖(siteHilbertBasis σ).repr ψ k‖)
    simp_rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _), ← norm_mul, mul_pow,
      Real.sq_sqrt (norm_nonneg _)] at hcs
    exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul
      (((blochOp_row_bound B j).1.sum_le_tsum t (fun _ _ ↦ norm_nonneg _)).trans
        (blochOp_row_bound B j).2) ((blochVec_sq_summable B ψ j).sum_le_tsum t
          (fun _ _ ↦ by positivity)) (Finset.sum_nonneg fun _ _ ↦ by positivity) hB0))
  exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_tsum_le_tsum_norm (blochVec_summable B ψ j)).trans
    (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hfin_k)) 2).trans_eq
    (Real.sq_sqrt (mul_nonneg hB0 (tsum_nonneg fun _ ↦ by positivity)))

private lemma blochOp_schur_sum {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (ψ : SingleParticleHilbert σ) (s : Finset (LatticeSite σ)) :
    ∑ j ∈ s, ‖blochVec B ψ j‖ ^ 2 ≤ blochSchurBound B ^ 2 * ‖ψ‖ ^ 2 := by
  have hB0 := blochSchurBound_nonneg B
  have hψ_sq_sum : Summable fun k : LatticeSite σ ↦ ‖(siteHilbertBasis σ).repr ψ k‖ ^ 2 := by
    simpa [Real.rpow_two] using ((siteHilbertBasis σ).repr ψ).2.summable (by norm_num)
  have hnorm_sq : (∑' k : LatticeSite σ, ‖(siteHilbertBasis σ).repr ψ k‖ ^ 2) = ‖ψ‖ ^ 2 := by
    rw [← (siteHilbertBasis σ).repr.norm_map ψ, lp.norm_eq_tsum_rpow (by norm_num),
      ← Real.rpow_two, ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity)]; simp
  have hsum_j' : Summable fun k : LatticeSite σ ↦ (∑ j ∈ s,
      ‖fourierKernel B.tildeP (j.1 - k.1) j.2 k.2‖) * ‖(siteHilbertBasis σ).repr ψ k‖ ^ 2 :=
    (summable_sum fun j _ ↦ blochVec_sq_summable B ψ j).congr fun k ↦ (Finset.sum_mul s _ _).symm
  calc ∑ j ∈ s, ‖blochVec B ψ j‖ ^ 2
      ≤ ∑ j ∈ s, blochSchurBound B * ∑' k, ‖fourierKernel B.tildeP (j.1 - k.1) j.2 k.2‖ *
          ‖(siteHilbertBasis σ).repr ψ k‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ blochVec_sq_le B ψ j
    _ = blochSchurBound B * ∑' k, (∑ j ∈ s, ‖fourierKernel B.tildeP (j.1 - k.1) j.2 k.2‖) *
          ‖(siteHilbertBasis σ).repr ψ k‖ ^ 2 := by
        rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun j _ ↦ blochVec_sq_summable B ψ j]
        congr 1; exact tsum_congr fun k ↦ (Finset.sum_mul s _ _).symm
    _ ≤ blochSchurBound B * ∑' k : LatticeSite σ,
          blochSchurBound B * ‖(siteHilbertBasis σ).repr ψ k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hsum_j'.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
          (((blochOp_col_bound B k).1.sum_le_tsum s (fun _ _ ↦ norm_nonneg _)).trans
            (blochOp_col_bound B k).2) (sq_nonneg _)) (hψ_sq_sum.mul_left _)) hB0
    _ = blochSchurBound B ^ 2 * ‖ψ‖ ^ 2 := by rw [tsum_mul_left, hnorm_sq]; ring

private lemma blochOp_memℓp {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (ψ : SingleParticleHilbert σ) : Memℓp (blochVec B ψ) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa [Real.rpow_two] using summable_of_sum_le (fun _ ↦ by positivity) (blochOp_schur_sum B ψ)

private lemma blochOp_norm_le {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (ψ : SingleParticleHilbert σ) :
    ‖(siteHilbertBasis σ).repr.symm ⟨blochVec B ψ, blochOp_memℓp B ψ⟩‖ ≤
      blochSchurBound B * ‖ψ‖ := by
  rw [LinearIsometryEquiv.norm_map, lp.norm_eq_tsum_rpow (by norm_num)]
  have hb := blochSchurBound_nonneg B
  have hts : (∑' j : LatticeSite σ, ‖blochVec B ψ j‖ ^ (2 : ℝ)) ≤
      (blochSchurBound B * ‖ψ‖) ^ (2 : ℝ) := by
    simpa [Real.rpow_two, mul_pow] using
      Real.tsum_le_of_sum_le (fun _ ↦ by positivity) (blochOp_schur_sum B ψ)
  calc (∑' j, ‖blochVec B ψ j‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
      ≤ ((blochSchurBound B * ‖ψ‖) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hts (by norm_num)
    _ = blochSchurBound B * ‖ψ‖ := by rw [← Real.rpow_mul (by positivity)]; norm_num

private def blochOp {σ : Type*} [Fintype σ] (B : BlochProjector σ) :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ (siteHilbertBasis σ).repr.symm ⟨blochVec B ψ, blochOp_memℓp B ψ⟩
      map_add' := fun ψ φ ↦ by
        apply (siteHilbertBasis σ).repr.injective; ext j
        simp only [LinearIsometryEquiv.apply_symm_apply, map_add, lp.coeFn_add, Pi.add_apply,
          blochVec, mul_add]
        exact ((blochVec_summable B ψ j).of_norm).tsum_add ((blochVec_summable B φ j).of_norm)
      map_smul' := fun c ψ ↦ by
        apply (siteHilbertBasis σ).repr.injective; ext j
        simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul, blochVec]
        simp_rw [← mul_assoc, mul_comm _ c, mul_assoc]; exact tsum_mul_left }
    (blochSchurBound B) (blochOp_norm_le B)

private lemma blochOp_inner_siteBasis {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (j k : LatticeSite σ) :
    ⟪siteBasis j, blochOp B (siteBasis k)⟫_ℂ = fourierKernel B.tildeP (j.1 - k.1) j.2 k.2 := by
  classical
  rw [← siteHilbertBasis_apply, ← (siteHilbertBasis σ).repr_apply_apply]
  change (((siteHilbertBasis σ).repr ((siteHilbertBasis σ).repr.symm
    ⟨blochVec B (siteBasis k), blochOp_memℓp B (siteBasis k)⟩)) j) = _
  rw [LinearIsometryEquiv.apply_symm_apply]; dsimp only [blochVec]
  simp_rw [show ∀ l : LatticeSite σ,
      fourierKernel B.tildeP (j.1 - l.1) j.2 l.2 * (siteHilbertBasis σ).repr (siteBasis k) l =
        if l = k then fourierKernel B.tildeP (j.1 - k.1) j.2 k.2 else 0 from fun l ↦ by
    rw [(siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply, inner_siteBasis]
    split_ifs with h <;> simp [h]]
  exact tsum_ite_eq k _

private lemma blochOp_isSelfAdjoint {σ : Type*} [Fintype σ] (B : BlochProjector σ) :
    IsSelfAdjoint (blochOp B) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine eq_of_inner_siteBasis_eq fun j k ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (blochOp B (siteBasis j))
    (siteBasis k), blochOp_inner_siteBasis, blochOp_inner_siteBasis, fourierKernel_apply,
    fourierKernel_apply, map_mul]
  refine congrArg₂ (· * ·) (Complex.conj_ofReal _) ?_
  rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun qx _ ↦ ?_
  rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun qy _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj, show (starRingEnd ℂ) (B.tildeP (qx, qy) k.2 j.2) =
      B.tildeP (qx, qy) j.2 k.2 by simpa using (B.isHermitian (qx, qy)).apply j.2 k.2]
  congr 2; simp only [map_mul, Complex.conj_I, map_add, Complex.conj_ofReal,
    ← Complex.ofReal_intCast]
  rw [Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

private lemma blochProjector_fourier_series {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (a b : σ) (q : ℝ × ℝ) : B.tildeP q a b = ∑' u : ℤ × ℤ,
      Complex.exp (-Complex.I * ((q.1 : ℂ) * (u.1 : ℂ) + (q.2 : ℂ) * (u.2 : ℂ))) *
        fourierKernel B.tildeP u a b :=
  fourier_reconstruct_2d (fun p ↦ B.tildeP p a b) ((B.smooth a b).continuous)
    (fun p ↦ congr_fun (congr_fun (B.periodic_x p) a) b)
    (fun p ↦ congr_fun (congr_fun (B.periodic_y p) a) b)
    (fun u ↦ fourierKernel B.tildeP u a b) (summable_hatP B a b) (fun _ ↦ rfl) q

private lemma hasSum_inner_mul_siteBasis {σ : Type*}
    (A B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (j k : LatticeSite σ) :
    HasSum (fun l : LatticeSite σ ↦
        ⟪siteBasis j, A (siteBasis l)⟫_ℂ * ⟪siteBasis l, B (siteBasis k)⟫_ℂ)
      ⟪siteBasis j, (A * B) (siteBasis k)⟫_ℂ := by
  let f : SingleParticleHilbert σ →L[ℂ] ℂ := (innerSL ℂ (siteBasis j)).comp A
  refine (((siteHilbertBasis σ).hasSum_repr (B (siteBasis k))).map f f.continuous).congr_fun
    fun l ↦ ?_
  dsimp only [Function.comp_apply, f]
  rw [map_smul, smul_eq_mul, (siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, mul_comm]

private lemma tildeP_entry_bddAbove {σ : Type*} [Fintype σ] (B : BlochProjector σ) (a b : σ) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ qx qy, qx ∈ Set.Icc (-Real.pi) Real.pi →
      qy ∈ Set.Icc (-Real.pi) Real.pi → ‖B.tildeP (qx, qy) a b‖ ≤ M0 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    ((B.smooth a b).continuous.norm.continuousOn)
  exact ⟨max M 0, le_max_right _ _, fun qx qy hx hy ↦
    (hM ⟨(qx, qy), ⟨hx, hy⟩, rfl⟩).trans (le_max_left _ _)⟩

private lemma blochOp_isIdempotent {σ : Type*} [Fintype σ] (B : BlochProjector σ) :
    blochOp B * blochOp B = blochOp B := by
  refine eq_of_inner_siteBasis_eq fun j k ↦ ?_
  rw [← (hasSum_inner_mul_siteBasis (blochOp B) (blochOp B) j k).tsum_eq, blochOp_inner_siteBasis]
  simp_rw [blochOp_inner_siteBasis]
  let e : LatticeSite σ ≃ (ℤ × ℤ) × σ := ⟨fun l ↦ (l.1 - k.1, l.2), fun p ↦ (p.1 + k.1, p.2),
     fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩
  have hprod_sum : Summable fun p : (ℤ × ℤ) × σ ↦
      fourierKernel B.tildeP ((j.1 - k.1) - p.1) j.2 p.2 * fourierKernel B.tildeP p.1 p.2 k.2 := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩)
    simp only [tsum_fintype]
    exact (summable_sum fun a _ ↦ (summable_hatP B a k.2).mul_left B.decayConst).of_nonneg_of_le
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ Finset.sum_le_sum fun a _ ↦
        (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hatP_norm_le_const B _ _ _)
          (norm_nonneg _))
  have hs : ∀ a ∈ (Finset.univ : Finset σ), Summable fun v : ℤ × ℤ ↦
      fourierKernel B.tildeP ((j.1 - k.1) - v) j.2 a * fourierKernel B.tildeP v a k.2 :=
    fun a _ ↦ Summable.of_norm (((summable_hatP B a k.2).mul_left B.decayConst).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun v ↦ (norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right (hatP_norm_le_const B _ _ _) (norm_nonneg _)))
  have he_eq : ∀ l : LatticeSite σ,
      fourierKernel B.tildeP (j.1 - l.1) j.2 l.2 * fourierKernel B.tildeP (l.1 - k.1) l.2 k.2 =
        (fun p : (ℤ × ℤ) × σ ↦ fourierKernel B.tildeP ((j.1 - k.1) - p.1) j.2 p.2 *
          fourierKernel B.tildeP p.1 p.2 k.2) (e l) := fun l ↦ by
    have h1 : j.1 - l.1 = j.1 - k.1 - (l.1 - k.1) := by ext <;> simp
    simp only [e, Equiv.coe_fn_mk, h1]
  rw [tsum_congr he_eq, e.tsum_eq (fun p : (ℤ × ℤ) × σ ↦
      fourierKernel B.tildeP ((j.1 - k.1) - p.1) j.2 p.2 * fourierKernel B.tildeP p.1 p.2 k.2),
    hprod_sum.tsum_prod]
  dsimp only; simp_rw [tsum_fintype]
  rw [Summable.tsum_finsetSum (s := Finset.univ) (f := fun a v ↦
    fourierKernel B.tildeP ((j.1 - k.1) - v) j.2 a * fourierKernel B.tildeP v a k.2) hs]
  set w := j.1 - k.1
  rw [show fourierKernel B.tildeP w j.2 k.2 = ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
        ∑ a : σ, Complex.exp (Complex.I * ((qx : ℂ) * (w.1 : ℂ) + (qy : ℂ) * (w.2 : ℂ))) *
          (B.tildeP (qx, qy) j.2 a * B.tildeP (qx, qy) a k.2) from by
      rw [fourierKernel_apply]; congr 1; refine intervalIntegral.integral_congr fun qx _ ↦
        intervalIntegral.integral_congr fun qy _ ↦ ?_
      rw [← congr_fun (congr_fun (B.isIdempotent (qx, qy)) j.2) k.2, Matrix.mul_apply,
        Finset.mul_sum],
    intervalIntegral2d_finsetSum Finset.univ
      (fun a q ↦ Complex.exp (Complex.I * ((q.1 : ℂ) * (w.1 : ℂ) + (q.2 : ℂ) * (w.2 : ℂ))) *
        (B.tildeP q j.2 a * B.tildeP q a k.2))
      (fun a _ ↦ by have h1 := (B.smooth j.2 a).continuous
                    have h2 := (B.smooth a k.2).continuous; fun_prop), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  obtain ⟨M0, _, hM'⟩ := tildeP_entry_bddAbove B j.2 a
  have hsubst : ∀ qx qy : ℝ,
      Complex.exp (Complex.I * ((qx : ℂ) * (w.1 : ℂ) + (qy : ℂ) * (w.2 : ℂ))) *
        (B.tildeP (qx, qy) j.2 a * B.tildeP (qx, qy) a k.2) =
      ∑' v : ℤ × ℤ, Complex.exp (Complex.I * ((qx : ℂ) * ((w.1 - v.1 : ℤ) : ℂ) +
        (qy : ℂ) * ((w.2 - v.2 : ℤ) : ℂ))) *
        B.tildeP (qx, qy) j.2 a * fourierKernel B.tildeP v a k.2 := fun qx qy ↦ by
    have hs_v : Summable fun u : ℤ × ℤ ↦
        Complex.exp (-Complex.I * ((qx : ℂ) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) *
          fourierKernel B.tildeP u a k.2 :=
      Summable.of_norm ((summable_hatP B a k.2).congr fun u ↦ by
        rw [norm_mul, norm_exp_neg_I_pair, one_mul])
    rw [blochProjector_fourier_series B a k.2 (qx, qy)]; dsimp only
    rw [← hs_v.tsum_mul_left, ← (hs_v.mul_left (B.tildeP (qx, qy) j.2 a)).tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    have hexp : Complex.exp (Complex.I * ((qx : ℂ) * (w.1 : ℂ) + (qy : ℂ) * (w.2 : ℂ))) *
        Complex.exp (-Complex.I * ((qx : ℂ) * (v.1 : ℂ) + (qy : ℂ) * (v.2 : ℂ))) =
        Complex.exp (Complex.I * ((qx : ℂ) * ((w.1 - v.1 : ℤ) : ℂ) +
          (qy : ℂ) * ((w.2 - v.2 : ℤ) : ℂ))) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; ring
  rw [intervalIntegral.integral_congr fun qx _ ↦ intervalIntegral.integral_congr fun qy _ ↦
      hsubst qx qy,
    intervalIntegral2d_tsum (f := fun (v : ℤ × ℤ) (q : ℝ × ℝ) ↦
        Complex.exp (Complex.I * ((q.1 : ℂ) * ((w.1 - v.1 : ℤ) : ℂ) +
          (q.2 : ℂ) * ((w.2 - v.2 : ℤ) : ℂ))) *
          B.tildeP q j.2 a * fourierKernel B.tildeP v a k.2)
      (fun v ↦ by have hc := (B.smooth j.2 a).continuous; fun_prop)
      ((summable_hatP B a k.2).mul_left M0) fun v qx hqx qy hqy ↦ by
        dsimp only; rw [norm_mul, norm_mul, norm_exp_pos_I_pair, one_mul]
        exact mul_le_mul_of_nonneg_right (hM' qx qy hqx hqy) (norm_nonneg _), ← tsum_mul_left]
  refine tsum_congr fun v ↦ ?_
  simp_rw [intervalIntegral.integral_mul_const]; rw [← mul_assoc]; congr 1

/-- Real-space `GappedProjector σ` associated to a translation-invariant `BlochProjector σ`
with matrix elements $\langle j | P | k \rangle = \hat{P}(j_1 - k_1)_{j_2, k_2}$. -/
def BlochProjector.toGappedProjector {σ : Type*} [Fintype σ] (B : BlochProjector σ) :
    GappedProjector σ where
  op := blochOp B
  isIdempotent := blochOp_isIdempotent B
  isSelfAdjoint := blochOp_isSelfAdjoint B
  decayConst := B.decayConst
  corrLength := B.corrLength
  decayConst_pos := B.decayConst_pos
  corrLength_pos := B.corrLength_pos
  decay j k := by
    rw [blochOp_inner_siteBasis, ← latNorm_sub_eq_latDist]
    exact B.decay (j.1 - k.1) j.2 k.2

@[simp]
theorem BlochProjector.toGappedProjector_inner {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (j k : LatticeSite σ) :
    ⟪siteBasis j, B.toGappedProjector.op (siteBasis k)⟫_ℂ =
      fourierKernel B.tildeP (j.1 - k.1) j.2 k.2 :=
  blochOp_inner_siteBasis B j k

end ToGappedProjector

/-! ### Momentum-space Fourier derivative identities and TKNN integral expansion -/

section MomentumSide

private def coordWeight (dir : Bool) (u : ℤ × ℤ) : ℤ :=
  if dir then u.2 else u.1

private def derivMatDir {σ : Type*} (dir : Bool) (P : ℝ × ℝ → Matrix σ σ ℂ) (q : ℝ × ℝ) :
    Matrix σ σ ℂ :=
  if dir then partialY_mat P q else partialX_mat P q

private lemma partialX_mat_continuous {σ : Type*} [Fintype σ] (B : BlochProjector σ) (a b : σ) :
    Continuous fun q : ℝ × ℝ ↦ partialX_mat B.tildeP q a b := by
  rw [show (fun q : ℝ × ℝ ↦ partialX_mat B.tildeP q a b) =
      fun q ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ B.tildeP p a b) q (1, 0) from funext fun q ↦ by
    rw [partialX_mat_apply]
    exact (((B.smooth a b).differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv]
  exact ((B.smooth a b).continuous_fderiv (by decide)).clm_apply continuous_const

private lemma partialY_mat_continuous {σ : Type*} [Fintype σ] (B : BlochProjector σ) (a b : σ) :
    Continuous fun q : ℝ × ℝ ↦ partialY_mat B.tildeP q a b := by
  rw [show (fun q : ℝ × ℝ ↦ partialY_mat B.tildeP q a b) =
      fun q ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ B.tildeP p a b) q (0, 1) from funext fun q ↦ by
    rw [partialY_mat_apply]
    exact (((B.smooth a b).differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv]
  exact ((B.smooth a b).continuous_fderiv (by decide)).clm_apply continuous_const

private lemma derivMatDir_continuous {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (dir : Bool) (a b : σ) : Continuous fun q : ℝ × ℝ ↦ derivMatDir dir B.tildeP q a b := by
  cases dir <;> [exact partialX_mat_continuous B a b; exact partialY_mat_continuous B a b]

private lemma intervalIntegral_exp_mul_deriv {f : ℝ → ℂ} (hf_diff : Differentiable ℝ f)
    (hf_cont : Continuous (deriv f)) (hf_per : f Real.pi = f (-Real.pi)) (k : ℤ) (c : ℂ) :
    (∫ t in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((t : ℂ) * (k : ℂ) + c)) * deriv f t) =
      (-Complex.I * (k : ℂ)) * ∫ t in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((t : ℂ) * (k : ℂ) + c)) * f t := by
  have hu : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((t : ℂ) * (k : ℂ) + c)))
        ((Complex.I * (k : ℂ)) * Complex.exp (Complex.I * ((x : ℂ) * (k : ℂ) + c))) x :=
    fun x _ ↦ ((Complex.hasDerivAt_exp _).comp x
      ((((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (k : ℂ)).add_const c).const_mul
        Complex.I)).congr_deriv (by simp [Complex.ofRealCLM_apply]; ring)
  have hbp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
    (fun x _ ↦ hf_diff.differentiableAt.hasDerivAt)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable hf_cont _ _)
  have he : Complex.exp (Complex.I * ((Real.pi : ℂ) * (k : ℂ) + c)) =
      Complex.exp (Complex.I * (((-Real.pi : ℝ) : ℂ) * (k : ℂ) + c)) := by
    rw [show Complex.I * ((Real.pi : ℂ) * (k : ℂ) + c) = Complex.I * (((-Real.pi : ℝ) : ℂ) *
        (k : ℂ) + c) + (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hbp, hf_per, he, sub_self, zero_sub]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring

private lemma fourierKernel_partialX_mat {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (u : ℤ × ℤ) (a b : σ) :
    fourierKernel (partialX_mat B.tildeP) u a b =
      (-Complex.I * (u.1 : ℂ)) * fourierKernel B.tildeP u a b := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [fourierKernel_apply, fourierKernel_apply, intervalIntegral_swap hpi hpi
    (by have := partialX_mat_continuous B a b; fun_prop)]
  simp_rw [show ∀ qy : ℝ, (∫ qx in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * ((qx : ℂ) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) *
        partialX_mat B.tildeP (qx, qy) a b) =
      (-Complex.I * (u.1 : ℂ)) * ∫ qx in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((qx : ℂ) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) *
          B.tildeP (qx, qy) a b from fun qy ↦
    intervalIntegral_exp_mul_deriv (f := fun t : ℝ ↦ B.tildeP (t, qy) a b)
      (((B.smooth a b).differentiable (by decide)).comp
        (differentiable_id.prodMk (differentiable_const qy)))
      ((partialX_mat_continuous B a b).comp (continuous_id.prodMk continuous_const))
      (by simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
        congr_fun (congr_fun (B.periodic_x (-Real.pi, qy)) a) b) u.1 ((qy : ℂ) * (u.2 : ℂ)),
    intervalIntegral.integral_const_mul]
  rw [← intervalIntegral_swap hpi hpi (by have := (B.smooth a b).continuous; fun_prop)]; ring

private lemma fourierKernel_partialY_mat {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (u : ℤ × ℤ) (a b : σ) :
    fourierKernel (partialY_mat B.tildeP) u a b =
      (-Complex.I * (u.2 : ℂ)) * fourierKernel B.tildeP u a b := by
  rw [fourierKernel_apply, fourierKernel_apply]
  simp_rw [show ∀ qx : ℝ, (∫ qy in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * ((qx : ℂ) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) *
        partialY_mat B.tildeP (qx, qy) a b) =
      (-Complex.I * (u.2 : ℂ)) * ∫ qy in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((qx : ℂ) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) *
          B.tildeP (qx, qy) a b from fun qx ↦ by
    rw [intervalIntegral.integral_congr fun qy _ ↦ by
        rw [partialY_mat_apply, add_comm ((qx : ℂ) * (u.1 : ℂ))],
      intervalIntegral_exp_mul_deriv (f := fun t : ℝ ↦ B.tildeP (qx, t) a b)
        (((B.smooth a b).differentiable (by decide)).comp
          ((differentiable_const qx).prodMk differentiable_id))
        ((partialY_mat_continuous B a b).comp (continuous_const.prodMk continuous_id))
        (by simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
          congr_fun (congr_fun (B.periodic_y (qx, -Real.pi)) a) b) u.2 ((qx : ℂ) * (u.1 : ℂ))]
    congr 1; exact intervalIntegral.integral_congr fun qy _ ↦ by
      rw [add_comm ((qy : ℂ) * (u.2 : ℂ))],
    intervalIntegral.integral_const_mul]
  ring

private lemma summable_coordWeight_hatP {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (dir : Bool) (a b : σ) :
    Summable fun u : ℤ × ℤ ↦ |(coordWeight dir u : ℝ)| * ‖fourierKernel B.tildeP u a b‖ := by
  have hr : 0 < 1 / B.corrLength := div_pos zero_lt_one B.corrLength_pos
  have hpoly : Summable fun u : ℤ × ℤ ↦
      |(coordWeight dir u : ℝ)| * Real.exp (-(1 / B.corrLength) * latNorm u) := by
    cases dir <;> [exact (summable_poly_exp_neg_latNorm hr).1;
      exact (summable_poly_exp_neg_latNorm hr).2]
  refine (hpoly.mul_left B.decayConst).of_nonneg_of_le (fun _ ↦ by positivity) fun u ↦ ?_
  calc |(coordWeight dir u : ℝ)| * ‖fourierKernel B.tildeP u a b‖
      ≤ |(coordWeight dir u : ℝ)| * (B.decayConst * Real.exp (-latNorm u / B.corrLength)) :=
        mul_le_mul_of_nonneg_left (B.decay u a b) (abs_nonneg _)
    _ = B.decayConst * (|(coordWeight dir u : ℝ)| *
          Real.exp (-(1 / B.corrLength) * latNorm u)) := by
        rw [show -latNorm u / B.corrLength = -(1 / B.corrLength) * latNorm u by ring]; ring

private lemma derivMatDir_eq_tsum {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (dir : Bool) (a b : σ) (q : ℝ × ℝ) :
    derivMatDir dir B.tildeP q a b = ∑' u : ℤ × ℤ,
      Complex.exp (-Complex.I * ((q.1 : ℂ) * (u.1 : ℂ) + (q.2 : ℂ) * (u.2 : ℂ))) *
        ((-Complex.I * (coordWeight dir u : ℂ)) * fourierKernel B.tildeP u a b) := by
  have hsum : Summable fun u : ℤ × ℤ ↦
      ‖(-Complex.I * (coordWeight dir u : ℂ)) * fourierKernel B.tildeP u a b‖ :=
    (summable_coordWeight_hatP B dir a b).congr fun u ↦ (norm_neg_I_int_mul _ _).symm
  cases dir
  · refine fourier_reconstruct_2d (fun p ↦ partialX_mat B.tildeP p a b)
      (partialX_mat_continuous B a b)
      (fun p ↦ by
        rw [partialX_mat_apply, partialX_mat_apply, ← deriv_comp_add_const
          (f := fun x : ℝ ↦ B.tildeP (x, p.2) a b) (2 * Real.pi) p.1]
        exact congrArg (deriv · p.1)
          (funext fun x ↦ congr_fun (congr_fun (B.periodic_x (x, p.2)) a) b))
      (fun p ↦ by
        rw [partialX_mat_apply, partialX_mat_apply]
        exact congrArg (deriv · p.1)
          (funext fun x ↦ congr_fun (congr_fun (B.periodic_y (x, p.2)) a) b))
      _ hsum (fun u ↦ by
        simp only [coordWeight, Bool.false_eq_true, ↓reduceIte]
        rw [← fourierKernel_apply, fourierKernel_partialX_mat]) q
  · refine fourier_reconstruct_2d (fun p ↦ partialY_mat B.tildeP p a b)
      (partialY_mat_continuous B a b)
      (fun p ↦ by
        rw [partialY_mat_apply, partialY_mat_apply]
        exact congrArg (deriv · p.2)
          (funext fun y ↦ congr_fun (congr_fun (B.periodic_x (p.1, y)) a) b))
      (fun p ↦ by
        rw [partialY_mat_apply, partialY_mat_apply, ← deriv_comp_add_const
          (f := fun y : ℝ ↦ B.tildeP (p.1, y) a b) (2 * Real.pi) p.2]
        exact congrArg (deriv · p.2)
          (funext fun y ↦ congr_fun (congr_fun (B.periodic_y (p.1, y)) a) b))
      _ hsum (fun u ↦ by
        simp only [coordWeight, ↓reduceIte]
        rw [← fourierKernel_apply, fourierKernel_partialY_mat]) q

private lemma trace_three_eq_sum {σ : Type*} [Fintype σ] (A B C : Matrix σ σ ℂ) :
    (A * B * C).trace = ∑ a : σ, ∑ b : σ, ∑ c : σ, A a b * B b c * C c a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma summable_hatP_triple_prod {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (d₁ d₂ : Bool) (a b c : σ) :
    Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ ‖(coordWeight d₁ p.1 : ℂ) * (coordWeight d₂ p.2 : ℂ) *
      (fourierKernel B.tildeP (-(p.1 + p.2)) a b * fourierKernel B.tildeP p.1 b c *
        fourierKernel B.tildeP p.2 c a)‖ := by
  refine (((summable_coordWeight_hatP B d₁ b c).mul_of_nonneg (summable_coordWeight_hatP B d₂ c a)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left B.decayConst).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  have hdec := hatP_norm_le_const B (-(p.1 + p.2)) a b
  calc |(coordWeight d₁ p.1 : ℝ)| * |(coordWeight d₂ p.2 : ℝ)| *
        (‖fourierKernel B.tildeP (-(p.1 + p.2)) a b‖ *
          ‖fourierKernel B.tildeP p.1 b c‖ * ‖fourierKernel B.tildeP p.2 c a‖)
      ≤ |(coordWeight d₁ p.1 : ℝ)| * |(coordWeight d₂ p.2 : ℝ)| *
          (B.decayConst * ‖fourierKernel B.tildeP p.1 b c‖ *
            ‖fourierKernel B.tildeP p.2 c a‖) := by gcongr
    _ = _ := by ring

private lemma momentum_trace_entry {σ : Type*} [Fintype σ] (B : BlochProjector σ)
    (d₁ d₂ : Bool) (a b c : σ) :
    ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
        B.tildeP (qx, qy) a b * derivMatDir d₁ B.tildeP (qx, qy) b c *
          derivMatDir d₂ B.tildeP (qx, qy) c a =
      -∑' u : ℤ × ℤ, ∑' v : ℤ × ℤ, (coordWeight d₁ u : ℂ) * (coordWeight d₂ v : ℂ) *
        (fourierKernel B.tildeP (-(u + v)) a b * fourierKernel B.tildeP u b c *
          fourierKernel B.tildeP v c a) := by
  obtain ⟨M0, _, hM'⟩ := tildeP_entry_bddAbove B a b
  have hs1 := summable_coordWeight_hatP B d₁ b c
  have hs2 := summable_coordWeight_hatP B d₂ c a
  let G : (ℤ × ℤ) × (ℤ × ℤ) → ℝ × ℝ → ℂ := fun p q ↦
    Complex.exp (Complex.I * ((q.1 : ℂ) * ((-(p.1 + p.2)).1 : ℂ) +
      (q.2 : ℂ) * ((-(p.1 + p.2)).2 : ℂ))) * B.tildeP q a b *
      (((-Complex.I * (coordWeight d₁ p.1 : ℂ)) * fourierKernel B.tildeP p.1 b c) *
        ((-Complex.I * (coordWeight d₂ p.2 : ℂ)) * fourierKernel B.tildeP p.2 c a))
  have hsubst : ∀ qx qy : ℝ, B.tildeP (qx, qy) a b * derivMatDir d₁ B.tildeP (qx, qy) b c *
      derivMatDir d₂ B.tildeP (qx, qy) c a =
      ∑' p : (ℤ × ℤ) × (ℤ × ℤ), G p (qx, qy) := fun qx qy ↦ by
    rw [derivMatDir_eq_tsum B d₁ b c (qx, qy), derivMatDir_eq_tsum B d₂ c a (qx, qy)]
    have hnorm : ∀ (d : Bool) (x y : σ) (hs : Summable fun u : ℤ × ℤ ↦
        |(coordWeight d u : ℝ)| * ‖fourierKernel B.tildeP u x y‖),
        Summable fun u : ℤ × ℤ ↦
          ‖Complex.exp (-Complex.I * ((qx : ℂ) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) *
            ((-Complex.I * (coordWeight d u : ℂ)) * fourierKernel B.tildeP u x y)‖ :=
      fun d x y hs ↦ hs.congr fun u ↦ by
        rw [norm_mul, norm_exp_neg_I_pair, one_mul, norm_neg_I_int_mul]
    have hn1 := hnorm d₁ b c hs1; have hn2 := hnorm d₂ c a hs2
    have hn_prod : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
        (Complex.exp (-Complex.I * ((qx : ℂ) * (p.1.1 : ℂ) + (qy : ℂ) * (p.1.2 : ℂ))) *
            ((-Complex.I * (coordWeight d₁ p.1 : ℂ)) * fourierKernel B.tildeP p.1 b c)) *
          (Complex.exp (-Complex.I * ((qx : ℂ) * (p.2.1 : ℂ) + (qy : ℂ) * (p.2.2 : ℂ))) *
            ((-Complex.I * (coordWeight d₂ p.2 : ℂ)) * fourierKernel B.tildeP p.2 c a)) :=
      Summable.of_norm ((hn1.mul_of_nonneg hn2 (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).congr fun p ↦ (norm_mul _ _).symm)
    rw [mul_assoc, tsum_mul_tsum_of_summable_norm hn1 hn2, ← hn_prod.tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    have hexp : Complex.exp (-Complex.I * ((qx : ℂ) * (p.1.1 : ℂ) + (qy : ℂ) * (p.1.2 : ℂ))) *
        Complex.exp (-Complex.I * ((qx : ℂ) * (p.2.1 : ℂ) + (qy : ℂ) * (p.2.2 : ℂ))) =
        Complex.exp (Complex.I * ((qx : ℂ) * ((-(p.1 + p.2)).1 : ℂ) +
          (qy : ℂ) * ((-(p.1 + p.2)).2 : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; simp; ring
    dsimp only [G]; rw [← hexp]; ring
  simp_rw [hsubst]
  rw [intervalIntegral2d_tsum (f := G) (fun p ↦ by
      have hc := (B.smooth a b).continuous; dsimp only [G]; fun_prop)
    ((hs1.mul_of_nonneg hs2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left M0)
    fun p qx hqx qy hqy ↦ by
      dsimp only [G]; rw [norm_mul, norm_mul, norm_mul, norm_exp_pos_I_pair, one_mul,
        norm_neg_I_int_mul, norm_neg_I_int_mul]
      exact mul_le_mul_of_nonneg_right (hM' qx qy hqx hqy) (by positivity), ← tsum_mul_left,
    show (∑' p : (ℤ × ℤ) × (ℤ × ℤ), ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        ∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi, G p (qx, qy)) =
        ∑' p : (ℤ × ℤ) × (ℤ × ℤ), -((coordWeight d₁ p.1 : ℂ) * (coordWeight d₂ p.2 : ℂ) *
          (fourierKernel B.tildeP (-(p.1 + p.2)) a b * fourierKernel B.tildeP p.1 b c *
            fourierKernel B.tildeP p.2 c a)) from tsum_congr fun p ↦ by
      dsimp only [G]; simp_rw [intervalIntegral.integral_mul_const]
      rw [← mul_assoc, ← fourierKernel_apply]
      calc fourierKernel B.tildeP (-(p.1 + p.2)) a b * _
          = (Complex.I * Complex.I) * (coordWeight d₁ p.1 : ℂ) * (coordWeight d₂ p.2 : ℂ) *
              (fourierKernel B.tildeP (-(p.1 + p.2)) a b * fourierKernel B.tildeP p.1 b c *
                fourierKernel B.tildeP p.2 c a) := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring, tsum_neg]
  congr 1; exact (Summable.of_norm (summable_hatP_triple_prod B d₁ d₂ a b c)).tsum_prod

private lemma sum3_tsum_comm {σ α : Type*} [Fintype σ] (f : σ → σ → σ → α → ℂ)
    (hf : ∀ a b c, Summable (f a b c)) :
    (∑ a : σ, ∑ b : σ, ∑ c : σ, ∑' x : α, f a b c x) =
      ∑' x : α, ∑ a : σ, ∑ b : σ, ∑ c : σ, f a b c x := by
  simp_rw [← Summable.tsum_finsetSum (s := Finset.univ) fun c _ ↦ hf _ _ c,
    ← Summable.tsum_finsetSum (s := Finset.univ) fun b _ ↦ summable_sum fun c _ ↦ hf _ b c,
    ← Summable.tsum_finsetSum (s := Finset.univ) fun a _ ↦
      summable_sum fun b _ ↦ summable_sum fun c _ ↦ hf a b c]

private lemma momentum_trace_dir {σ : Type*} [Fintype σ] (B : BlochProjector σ) (d₁ d₂ : Bool) :
    ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
        (B.tildeP (qx, qy) * derivMatDir d₁ B.tildeP (qx, qy) *
          derivMatDir d₂ B.tildeP (qx, qy)).trace =
      -∑' u : ℤ × ℤ, ∑' v : ℤ × ℤ, (coordWeight d₁ u : ℂ) * (coordWeight d₂ v : ℂ) *
        (fourierKernel B.tildeP (-(u + v)) * fourierKernel B.tildeP u *
          fourierKernel B.tildeP v).trace := by
  simp_rw [trace_three_eq_sum]
  have hsplit := intervalIntegral2d_finsetSum (Finset.univ : Finset (σ × σ × σ))
    (fun p q ↦ B.tildeP q p.1 p.2.1 * derivMatDir d₁ B.tildeP q p.2.1 p.2.2 *
      derivMatDir d₂ B.tildeP q p.2.2 p.1) fun p _ ↦ by
    have h0 := (B.smooth p.1 p.2.1).continuous
    have h1 := derivMatDir_continuous B d₁ p.2.1 p.2.2
    have h2 := derivMatDir_continuous B d₂ p.2.2 p.1; fun_prop
  simp only [Fintype.sum_prod_type] at hsplit
  rw [hsplit, Finset.mul_sum]
  simp_rw [Finset.mul_sum, momentum_trace_entry, Finset.sum_neg_distrib]
  congr 1
  have hp : ∀ a b c : σ, Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
      (coordWeight d₁ p.1 : ℂ) * (coordWeight d₂ p.2 : ℂ) *
        (fourierKernel B.tildeP (-(p.1 + p.2)) a b * fourierKernel B.tildeP p.1 b c *
          fourierKernel B.tildeP p.2 c a) :=
    fun a b c ↦ Summable.of_norm (summable_hatP_triple_prod B d₁ d₂ a b c)
  rw [sum3_tsum_comm _ fun a b c ↦ (hp a b c).prod]
  refine tsum_congr fun u ↦ ?_
  rw [sum3_tsum_comm (fun a b c v ↦ (coordWeight d₁ u : ℂ) * (coordWeight d₂ v : ℂ) *
      (fourierKernel B.tildeP (-(u + v)) a b * fourierKernel B.tildeP u b c *
        fourierKernel B.tildeP v c a)) fun a b c ↦ (hp a b c).prod_factor u]

end MomentumSide

/-! ### Real-space half-plane commutator trace and `tknn_formula` -/

section RealSpaceSide

private def halfPlaneSet (dir : Bool) : Set (ℤ × ℤ) :=
  {p | if dir then 0 ≤ p.2 else 0 ≤ p.1}

private def halfPlaneInd (d : Bool) (p : ℤ × ℤ) : ℂ :=
  @ite _ (p ∈ halfPlaneSet d) (Classical.propDecidable _) 1 0

private def halfPlaneComm {σ : Type*} [Fintype σ] (P : GappedProjector σ) (d : Bool) :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  spatialProj (halfPlaneSet d) * P.op - P.op * spatialProj (halfPlaneSet d)

private lemma halfPlaneSet_false :
    halfPlaneSet false = standardFourQuadrantPartition.Q₁ ∪ standardFourQuadrantPartition.Q₄ := by
  ext p; simp only [halfPlaneSet, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_union,
    standardFourQuadrantPartition_Q₁, standardFourQuadrantPartition_Q₄]; omega

private lemma halfPlaneSet_true :
    halfPlaneSet true = standardFourQuadrantPartition.Q₁ ∪ standardFourQuadrantPartition.Q₂ := by
  ext p; simp only [halfPlaneSet, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_union,
    standardFourQuadrantPartition_Q₁, standardFourQuadrantPartition_Q₂]; omega

private lemma comm_halfPlane_alg {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    P.op * halfPlaneComm P false * halfPlaneComm P true * P.op -
        P.op * halfPlaneComm P true * halfPlaneComm P false * P.op =
      (P.op * spatialProj (halfPlaneSet false) * P.op) *
          (P.op * spatialProj (halfPlaneSet true) * P.op) -
        (P.op * spatialProj (halfPlaneSet true) * P.op) *
          (P.op * spatialProj (halfPlaneSet false) * P.op) := by
  have hcomm : (spatialProj (halfPlaneSet false) : SingleParticleHilbert σ →L[ℂ] _) *
      spatialProj (halfPlaneSet true) =
      spatialProj (halfPlaneSet true) * spatialProj (halfPlaneSet false) := by
    rw [spatialProj_mul_spatialProj, spatialProj_mul_spatialProj, Set.inter_comm]
  have hPP : ∀ X : SingleParticleHilbert σ →L[ℂ] _, P.op * (P.op * X) = P.op * X := fun X ↦ by
    rw [← mul_assoc, P.isIdempotent]
  simp only [halfPlaneComm, mul_sub, sub_mul, mul_assoc, P.isIdempotent, hPP]
  rw [show (spatialProj (halfPlaneSet false) : SingleParticleHilbert σ →L[ℂ] _) *
      (spatialProj (halfPlaneSet true) * P.op) =
      spatialProj (halfPlaneSet true) * (spatialProj (halfPlaneSet false) * P.op) by
    simp only [← mul_assoc, hcomm]]; abel

private lemma halfPlane_cross_bound_aux (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℤ)
    (h1 : 0 ≤ x₂ ↔ ¬ 0 ≤ x₃) (h2 : 0 ≤ y₃ ↔ ¬ 0 ≤ y₄) :
    |(x₁ : ℝ)| + |(y₁ : ℝ)| + (|(x₄ : ℝ)| + |(y₄ : ℝ)|) +
        (|(x₂ : ℝ)| + |(y₂ : ℝ)|) + (|(x₃ : ℝ)| + |(y₃ : ℝ)|) ≤
      3 * (|(x₁ - x₂ : ℝ)| + |(y₁ - y₂ : ℝ)| + (|(x₂ - x₃ : ℝ)| + |(y₂ - y₃ : ℝ)|) +
        (|(x₃ - x₄ : ℝ)| + |(y₃ - y₄ : ℝ)|)) := by
  have hx : ∀ u v : ℤ, (0 ≤ u ↔ ¬ 0 ≤ v) → |(u : ℝ)| + |(v : ℝ)| = |(u - v : ℝ)| := fun u v h ↦ by
    rcases le_or_gt 0 u with hu | hu
    · have hv : (v : ℝ) < 0 := by exact_mod_cast not_le.mp (h.mp hu)
      rw [abs_of_nonneg (by exact_mod_cast hu), abs_of_neg hv,
        abs_of_pos (by linarith [(show (0 : ℝ) ≤ u by exact_mod_cast hu)])]; ring
    · have hv : (0 : ℝ) ≤ v := by exact_mod_cast (by by_contra hnv; exact not_le.mpr hu (h.mpr hnv))
      rw [abs_of_neg (by exact_mod_cast hu), abs_of_nonneg hv,
        abs_of_neg (by linarith [(show (u : ℝ) < 0 by exact_mod_cast hu)])]; ring
  have htri : ∀ p q : ℝ, |p| ≤ |p - q| + |q| := fun p q ↦ by
    simpa [sub_add_cancel] using abs_add_le (p - q) q
  linarith [hx x₂ x₃ h1, hx y₃ y₄ h2, htri (x₁ : ℝ) x₂,
    (by rw [abs_sub_comm]; exact htri (x₄ : ℝ) x₃ : |(x₄ : ℝ)| ≤ |(x₃ : ℝ) - x₄| + |(x₃ : ℝ)|),
    htri (y₁ : ℝ) y₂, htri (y₂ : ℝ) y₃, abs_nonneg ((x₁ : ℝ) - x₂), abs_nonneg ((x₂ : ℝ) - x₃),
    abs_nonneg ((x₃ : ℝ) - x₄), abs_nonneg ((y₁ : ℝ) - y₂), abs_nonneg ((y₂ : ℝ) - y₃),
    abs_nonneg ((y₃ : ℝ) - y₄), abs_nonneg (y₃ : ℝ), abs_nonneg (y₄ : ℝ)]

private lemma halfPlane_cross_bound {d₁ d₂ : Bool} (hne : d₁ ≠ d₂) (a b d c : ℤ × ℤ)
    (h1 : b ∈ halfPlaneSet d₁ ↔ d ∉ halfPlaneSet d₁)
    (h2 : d ∈ halfPlaneSet d₂ ↔ c ∉ halfPlaneSet d₂) :
    latNorm a + latNorm c + latNorm b + latNorm d ≤
      3 * (latDist a b + latDist b d + latDist d c) := by
  cases d₁ <;> cases d₂
  · exact absurd rfl hne
  · simp only [halfPlaneSet, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at h1 h2
    simp only [latNorm_def, latDist_def]; exact halfPlane_cross_bound_aux _ _ _ _ _ _ _ _ h1 h2
  · simp only [halfPlaneSet, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at h1 h2
    simp only [latNorm_def, latDist_def]
    linarith [halfPlane_cross_bound_aux a.2 b.2 d.2 c.2 a.1 b.1 d.1 c.1 h1 h2]
  · exact absurd rfl hne

private lemma halfPlane_comm_entry {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (d₁ : Bool) (j k : LatticeSite σ) :
    ⟪siteBasis j, halfPlaneComm P d₁ (siteBasis k)⟫_ℂ =
      (halfPlaneInd d₁ j.1 - halfPlaneInd d₁ k.1) * ⟪siteBasis j, P.op (siteBasis k)⟫_ℂ := by
  classical
  rw [halfPlaneComm, sub_apply, inner_sub_right]
  have hL : ⟪siteBasis j, ((spatialProj (halfPlaneSet d₁) : SingleParticleHilbert σ →L[ℂ] _) *
      P.op) (siteBasis k)⟫_ℂ = halfPlaneInd d₁ j.1 * ⟪siteBasis j, P.op (siteBasis k)⟫_ℂ := by
    change ⟪siteBasis j, spatialProj (halfPlaneSet d₁) (P.op (siteBasis k))⟫_ℂ = _
    rw [← inner_spatialProj_left, spatialProj_siteBasis]
    dsimp only [halfPlaneInd]; split_ifs <;> simp
  have hR : ⟪siteBasis j, (P.op * (spatialProj (halfPlaneSet d₁) :
      SingleParticleHilbert σ →L[ℂ] _)) (siteBasis k)⟫_ℂ =
      halfPlaneInd d₁ k.1 * ⟪siteBasis j, P.op (siteBasis k)⟫_ℂ := by
    change ⟪siteBasis j, P.op (spatialProj (halfPlaneSet d₁) (siteBasis k))⟫_ℂ = _
    rw [spatialProj_siteBasis]; dsimp only [halfPlaneInd]; split_ifs <;> simp
  rw [hL, hR]; ring

private lemma norm_halfPlaneInd_sub_le (d : Bool) (p q : ℤ × ℤ) :
    ‖halfPlaneInd d p - halfPlaneInd d q‖ ≤ 1 := by
  dsimp only [halfPlaneInd]; split_ifs <;> norm_num

private lemma halfPlaneInd_sub_eq_zero {d : Bool} {p q : ℤ × ℤ}
    (h : ¬ (p ∈ halfPlaneSet d ↔ q ∉ halfPlaneSet d)) :
    halfPlaneInd d p - halfPlaneInd d q = 0 := by
  dsimp only [halfPlaneInd]; split_ifs <;> first | exact sub_self _ | tauto

private lemma halfPlane_triple_entry_bound {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {d₁ d₂ : Bool} (hne : d₁ ≠ d₂) (a₀ b d c₀ : LatticeSite σ) :
    ‖⟪siteBasis a₀, P.op (siteBasis b)⟫_ℂ * ⟪siteBasis b, halfPlaneComm P d₁ (siteBasis d)⟫_ℂ *
        ⟪siteBasis d, halfPlaneComm P d₂ (siteBasis c₀)⟫_ℂ‖ ≤
      P.decayConst ^ 3 * Real.exp (-(1 / (3 * P.corrLength)) * (latNorm a₀.1 + latNorm c₀.1)) *
        (Real.exp (-(1 / (3 * P.corrLength)) * latNorm b.1) *
          Real.exp (-(1 / (3 * P.corrLength)) * latNorm d.1)) := by
  have hC := P.decayConst_pos; have hξ := P.corrLength_pos; set r : ℝ := 1 / (3 * P.corrLength)
  rw [halfPlane_comm_entry P d₁ b d, halfPlane_comm_entry P d₂ d c₀]
  have hnonneg : 0 ≤ P.decayConst ^ 3 * Real.exp (-r * (latNorm a₀.1 + latNorm c₀.1)) *
      (Real.exp (-r * latNorm b.1) * Real.exp (-r * latNorm d.1)) := by positivity
  by_cases h1 : b.1 ∈ halfPlaneSet d₁ ↔ d.1 ∉ halfPlaneSet d₁
  · by_cases h2 : d.1 ∈ halfPlaneSet d₂ ↔ c₀.1 ∉ halfPlaneSet d₂
    · have hcross := halfPlane_cross_bound hne a₀.1 b.1 d.1 c₀.1 h1 h2
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      calc ‖⟪siteBasis a₀, P.op (siteBasis b)⟫_ℂ‖ *
            (‖halfPlaneInd d₁ b.1 - halfPlaneInd d₁ d.1‖ * ‖⟪siteBasis b, P.op (siteBasis d)⟫_ℂ‖) *
            (‖halfPlaneInd d₂ d.1 - halfPlaneInd d₂ c₀.1‖ *
              ‖⟪siteBasis d, P.op (siteBasis c₀)⟫_ℂ‖)
          ≤ (P.decayConst * Real.exp (-latDist a₀.1 b.1 / P.corrLength)) *
              (1 * (P.decayConst * Real.exp (-latDist b.1 d.1 / P.corrLength))) *
              (1 * (P.decayConst * Real.exp (-latDist d.1 c₀.1 / P.corrLength))) := by
            have := P.decay a₀ b; have := P.decay b d; have := P.decay d c₀
            have := norm_halfPlaneInd_sub_le d₁ b.1 d.1
            have := norm_halfPlaneInd_sub_le d₂ d.1 c₀.1; gcongr
        _ = P.decayConst ^ 3 * Real.exp
              (-(latDist a₀.1 b.1 + latDist b.1 d.1 + latDist d.1 c₀.1) / P.corrLength) := by
            rw [one_mul, one_mul]
            have hexp : Real.exp (-latDist a₀.1 b.1 / P.corrLength) *
                Real.exp (-latDist b.1 d.1 / P.corrLength) *
                Real.exp (-latDist d.1 c₀.1 / P.corrLength) =
                Real.exp (-(latDist a₀.1 b.1 + latDist b.1 d.1 +
                  latDist d.1 c₀.1) / P.corrLength) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            rw [← hexp]; ring
        _ ≤ P.decayConst ^ 3 * Real.exp (-r * (latNorm a₀.1 + latNorm c₀.1)) *
              (Real.exp (-r * latNorm b.1) * Real.exp (-r * latNorm d.1)) := by
            rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hC.le 3)
            dsimp only [r]; rw [← mul_add, ← mul_add, neg_mul, neg_div, neg_le_neg_iff,
              one_div_mul_eq_div, div_le_div_iff₀ (by positivity : 0 < 3 * P.corrLength) hξ]
            nlinarith
    · simpa [halfPlaneInd_sub_eq_zero h2] using hnonneg
  · simpa [halfPlaneInd_sub_eq_zero h1] using hnonneg

private lemma summable_P_comm_halfPlane_triple {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {d₁ d₂ : Bool} (hne : d₁ ≠ d₂) (a₀ c₀ : LatticeSite σ) :
    Summable fun p : LatticeSite σ × LatticeSite σ ↦
      ‖⟪siteBasis a₀, P.op (siteBasis p.1)⟫_ℂ *
        ⟪siteBasis p.1, halfPlaneComm P d₁ (siteBasis p.2)⟫_ℂ *
        ⟪siteBasis p.2, halfPlaneComm P d₂ (siteBasis c₀)⟫_ℂ‖ := by
  set r : ℝ := 1 / (3 * P.corrLength)
  have hr : 0 < r := div_pos zero_lt_one (mul_pos (by norm_num) P.corrLength_pos)
  have hbase := summable_exp_neg_latNorm_site (σ := σ) hr
  exact ((hbase.mul_of_nonneg hbase (fun _ ↦ Real.exp_nonneg _)
    (fun _ ↦ Real.exp_nonneg _)).mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun ⟨b, d⟩ ↦ halfPlane_triple_entry_bound P hne a₀ b d c₀

private lemma inner_P_comm_halfPlane_eq {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {d₁ d₂ : Bool} (hne : d₁ ≠ d₂) (a₀ c₀ : LatticeSite σ) :
    ⟪siteBasis a₀, (P.op * halfPlaneComm P d₁ * halfPlaneComm P d₂) (siteBasis c₀)⟫_ℂ =
      ∑' p : LatticeSite σ × LatticeSite σ,
        ⟪siteBasis a₀, P.op (siteBasis p.1)⟫_ℂ *
          ⟪siteBasis p.1, halfPlaneComm P d₁ (siteBasis p.2)⟫_ℂ *
          ⟪siteBasis p.2, halfPlaneComm P d₂ (siteBasis c₀)⟫_ℂ := by
  have hs := Summable.of_norm (summable_P_comm_halfPlane_triple P hne a₀ c₀)
  rw [mul_assoc, ← (hasSum_inner_mul_siteBasis P.op (halfPlaneComm P d₁ * halfPlaneComm P d₂)
    a₀ c₀).tsum_eq, hs.tsum_prod]
  refine tsum_congr fun b ↦ ?_
  rw [← (hasSum_inner_mul_siteBasis (halfPlaneComm P d₁) (halfPlaneComm P d₂) b c₀).tsum_eq,
    ← (hasSum_inner_mul_siteBasis (halfPlaneComm P d₁) (halfPlaneComm P d₂) b
      c₀).summable.tsum_mul_left]
  exact tsum_congr fun d ↦ by ring

private lemma isTraceClassOp_P_comm_halfPlane {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {d₁ d₂ : Bool} (hne : d₁ ≠ d₂) :
    IsTraceClassOp (P.op * halfPlaneComm P d₁ * halfPlaneComm P d₂) := by
  set r : ℝ := 1 / (3 * P.corrLength)
  have hr : 0 < r := div_pos zero_lt_one (mul_pos (by norm_num) P.corrLength_pos)
  have hbase := summable_exp_neg_latNorm_site (σ := σ) hr
  set Z : ℝ := ∑' x : LatticeSite σ, Real.exp (-r * latNorm x.1)
  refine isTraceClassOp_of_matrix_exp_decay (M := P.decayConst ^ 3 * Z ^ 2) hr fun a₀ c₀ ↦ ?_
  rw [inner_P_comm_halfPlane_eq P hne a₀ c₀]
  have hs := summable_P_comm_halfPlane_triple P hne a₀ c₀
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum
    (fun ⟨b, d⟩ ↦ halfPlane_triple_entry_bound P hne a₀ b d c₀)
    ((hbase.mul_of_nonneg hbase (fun _ ↦ Real.exp_nonneg _)
      (fun _ ↦ Real.exp_nonneg _)).mul_left _)).trans_eq ?_)
  rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hbase.norm hbase.norm]; dsimp only [Z]; ring

private def intShiftInd (m k : ℤ) : ℂ :=
  (if 0 ≤ k + m then (1 : ℂ) else 0) - if 0 ≤ k then 1 else 0

private lemma intShiftInd_props (m : ℤ) :
    Summable (intShiftInd m) ∧ Summable (fun k ↦ ‖intShiftInd m k‖) ∧
      (∑' k, intShiftInd m k) = (m : ℂ) ∧ (∑' k, ‖intShiftInd m k‖) = |(m : ℝ)| := by
  have hnonneg : ∀ n : ℕ, Summable (intShiftInd (n : ℤ)) ∧
      Summable (fun k ↦ ‖intShiftInd (n : ℤ) k‖) ∧ (∑' k, intShiftInd (n : ℤ) k) =
        ((n : ℤ) : ℂ) ∧ (∑' k, ‖intShiftInd (n : ℤ) k‖) = |((n : ℤ) : ℝ)| := fun n ↦ by
    let s : Finset ℤ := Finset.Ico (-(n : ℤ)) 0
    have hvan : ∀ k ∉ s, intShiftInd (n : ℤ) k = 0 := fun k hk ↦ by
      simp only [s, Finset.mem_Ico, not_and, not_lt] at hk
      rw [intShiftInd]; split_ifs <;> first | exact sub_self _ | omega
    have hmem : ∀ k ∈ s, intShiftInd (n : ℤ) k = 1 := fun k hk ↦ by
      simp only [s, Finset.mem_Ico] at hk
      rw [intShiftInd]; split_ifs <;> first | exact sub_zero _ | omega
    refine ⟨summable_of_ne_finset_zero (s := s) hvan,
      summable_of_ne_finset_zero (s := s) (fun k hk ↦ by simp [hvan k hk]), ?_, ?_⟩
    · rw [tsum_eq_sum hvan, Finset.sum_congr rfl hmem, Finset.sum_const, nsmul_eq_mul, mul_one,
        show s.card = n by simp [s, Int.card_Ico]]; simp
    · rw [tsum_eq_sum (fun k hk ↦ by simp [hvan k hk]), Finset.sum_congr rfl (fun k hk ↦ by
        rw [hmem k hk, norm_one]), Finset.sum_const, nsmul_eq_mul, mul_one,
        show s.card = n by simp [s, Int.card_Ico], abs_of_nonneg (Nat.cast_nonneg n)]; simp
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n : ℤ) := ⟨m.toNat, (Int.toNat_of_nonneg hm).symm⟩
    exact hnonneg n
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, -m = (n : ℤ) :=
      ⟨(-m).toNat, (Int.toNat_of_nonneg (neg_nonneg.mpr hm.le)).symm⟩
    have hpos := hnonneg n; let e : ℤ ≃ ℤ := Equiv.addRight m
    have hrel : ∀ k : ℤ, intShiftInd m (e.symm k) = -intShiftInd (n : ℤ) k := fun k ↦ by
      simp only [intShiftInd, e, Equiv.addRight_symm, Equiv.coe_addRight]
      rw [show k + -m + m = k by omega, show k + -m = k + (n : ℤ) by omega]; ring
    have hrel_n : ∀ k : ℤ, ‖intShiftInd m (e.symm k)‖ = ‖intShiftInd (n : ℤ) k‖ :=
      fun k ↦ by rw [hrel k, norm_neg]
    refine ⟨(e.symm.summable_iff (f := intShiftInd m)).mp (hpos.1.neg.congr fun k ↦ (hrel k).symm),
      (e.symm.summable_iff (f := fun k ↦ ‖intShiftInd m k‖)).mp (hpos.2.1.congr fun k ↦
        (hrel_n k).symm), ?_, ?_⟩
    · rw [← e.symm.tsum_eq (intShiftInd m)]; simp_rw [hrel, tsum_neg, hpos.2.2.1, ← hn]; simp
    · rw [← e.symm.tsum_eq (fun k ↦ ‖intShiftInd m k‖)]
      simp_rw [hrel_n, hpos.2.2.2, ← hn, Int.cast_neg, abs_neg]

private lemma prod_intShiftInd_props (a b : ℤ) (e₁ e₂ : ℤ ≃ ℤ) :
    Summable (fun x : ℤ × ℤ ↦ ‖intShiftInd a (e₁ x.1) * intShiftInd b (e₂ x.2)‖) ∧
      (∑' x : ℤ × ℤ, intShiftInd a (e₁ x.1) * intShiftInd b (e₂ x.2)) = (a : ℂ) * (b : ℂ) ∧
      (∑' x : ℤ × ℤ, ‖intShiftInd a (e₁ x.1) * intShiftInd b (e₂ x.2)‖) =
        |(a : ℝ)| * |(b : ℝ)| := by
  have h1 := intShiftInd_props a; have h2 := intShiftInd_props b
  have hsn1 : Summable fun x₁ ↦ ‖intShiftInd a (e₁ x₁)‖ := e₁.summable_iff.mpr h1.2.1
  have hsn2 : Summable fun x₂ ↦ ‖intShiftInd b (e₂ x₂)‖ := e₂.summable_iff.mpr h2.2.1
  have hg_n : Summable fun x : ℤ × ℤ ↦ ‖intShiftInd a (e₁ x.1) * intShiftInd b (e₂ x.2)‖ :=
    (hsn1.mul_of_nonneg hsn2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun x ↦
      (norm_mul _ _).symm
  refine ⟨hg_n, ?_, ?_⟩
  · rw [(Summable.of_norm hg_n).tsum_prod]; simp_rw [tsum_mul_left, tsum_mul_right]
    rw [e₁.tsum_eq (intShiftInd a), e₂.tsum_eq (intShiftInd b), h1.2.2.1, h2.2.2.1]
  · simp_rw [norm_mul]
    rw [(hsn1.mul_of_nonneg hsn2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).tsum_prod]
    simp_rw [tsum_mul_left, tsum_mul_right]
    rw [e₁.tsum_eq (fun k ↦ ‖intShiftInd a k‖), e₂.tsum_eq (fun k ↦ ‖intShiftInd b k‖),
      h1.2.2.2, h2.2.2.2]

private lemma trace_P_comm_halfPlane_inner {d₁ d₂ : Bool} (hne : d₁ ≠ d₂) (u v : ℤ × ℤ) :
    let fx : ℤ × ℤ → ℂ := fun x ↦
      (halfPlaneInd d₁ (x + u + v) - halfPlaneInd d₁ (x + v)) *
        (halfPlaneInd d₂ (x + v) - halfPlaneInd d₂ x)
    Summable (fun x ↦ ‖fx x‖) ∧
      (∑' x : ℤ × ℤ, fx x) = (coordWeight d₁ u : ℂ) * (coordWeight d₂ v : ℂ) ∧
      (∑' x : ℤ × ℤ, ‖fx x‖) = |(coordWeight d₁ u : ℝ)| * |(coordWeight d₂ v : ℝ)| := by
  classical
  intro fx; cases d₁ <;> cases d₂
  · exact absurd rfl hne
  · rw [show fx = fun x : ℤ × ℤ ↦
        intShiftInd u.1 (Equiv.addRight v.1 x.1) * intShiftInd v.2 (Equiv.refl ℤ x.2) from by
      ext x; simp only [fx, halfPlaneInd, halfPlaneSet, intShiftInd, Equiv.coe_addRight,
        Equiv.refl_apply, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, Prod.fst_add,
        Prod.snd_add]; rw [add_right_comm x.1 u.1 v.1]; rfl]
    exact prod_intShiftInd_props u.1 v.2 (Equiv.addRight v.1) (Equiv.refl ℤ)
  · rw [show fx = fun x : ℤ × ℤ ↦
        intShiftInd v.1 (Equiv.refl ℤ x.1) * intShiftInd u.2 (Equiv.addRight v.2 x.2) from by
      ext x; simp only [fx, halfPlaneInd, halfPlaneSet, intShiftInd, Equiv.coe_addRight,
        Equiv.refl_apply, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, Prod.fst_add,
        Prod.snd_add]; rw [add_right_comm x.2 u.2 v.2, mul_comm]; rfl]
    simpa [coordWeight, mul_comm] using
      prod_intShiftInd_props v.1 u.2 (Equiv.refl ℤ) (Equiv.addRight v.2)
  · exact absurd rfl hne

private def halfPlaneF {σ : Type*} (K : ℤ × ℤ → Matrix σ σ ℂ) (d₁ d₂ : Bool)
    (q : ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) × (σ × σ × σ)) : ℂ :=
  (halfPlaneInd d₁ (q.1.1 + q.1.2.1 + q.1.2.2) - halfPlaneInd d₁ (q.1.1 + q.1.2.2)) *
    (halfPlaneInd d₂ (q.1.1 + q.1.2.2) - halfPlaneInd d₂ q.1.1) *
    (K (-(q.1.2.1 + q.1.2.2)) q.2.1 q.2.2.1 * K q.1.2.1 q.2.2.1 q.2.2.2 *
      K q.1.2.2 q.2.2.2 q.2.1)

private lemma summable_halfPlaneF {σ : Type*} [Finite σ] (K : ℤ × ℤ → Matrix σ σ ℂ)
    {d₁ d₂ : Bool} (hne : d₁ ≠ d₂)
    (hK : ∀ a b c : σ, Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
      ‖(coordWeight d₁ p.1 : ℂ) * (coordWeight d₂ p.2 : ℂ) *
        (K (-(p.1 + p.2)) a b * K p.1 b c * K p.2 c a)‖) :
    Summable fun q ↦ ‖halfPlaneF K d₁ d₂ q‖ := by
  let _ := Fintype.ofFinite σ
  let eQ : ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) × (σ × σ × σ) ≃
      ((ℤ × ℤ) × (ℤ × ℤ)) × (σ × σ × σ) × (ℤ × ℤ) :=
    ⟨fun q ↦ (q.1.2, (q.2, q.1.1)), fun p ↦ ((p.2.2, p.1), p.2.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsy : ∀ u v : ℤ × ℤ, Summable fun y : (σ × σ × σ) × (ℤ × ℤ) ↦
      ‖halfPlaneF K d₁ d₂ (eQ.symm ((u, v), y))‖ := fun u v ↦
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
      ⟨fun ⟨a, b, c⟩ ↦ ((trace_P_comm_halfPlane_inner hne u v).1.mul_right _).congr fun x ↦ by
        dsimp only [eQ, Equiv.coe_fn_symm_mk, halfPlaneF]; exact (norm_mul _ _).symm,
      (hasSum_fintype _).summable⟩
  refine eQ.symm.summable_iff.mp ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
    ⟨fun ⟨u, v⟩ ↦ hsy u v, ?_⟩)
  have hts_uv : ∀ p : (ℤ × ℤ) × (ℤ × ℤ),
      (∑' y : (σ × σ × σ) × (ℤ × ℤ), ‖halfPlaneF K d₁ d₂ (eQ.symm (p, y))‖) =
      ∑ a : σ, ∑ b : σ, ∑ c : σ, |(coordWeight d₁ p.1 : ℝ)| * |(coordWeight d₂ p.2 : ℝ)| *
        ‖K (-(p.1 + p.2)) a b * K p.1 b c * K p.2 c a‖ := fun ⟨u, v⟩ ↦ by
    rw [(hsy u v).tsum_prod, tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [eQ, Equiv.coe_fn_symm_mk, halfPlaneF]
    simp_rw [norm_mul (_ * _) (K (-(u + v)) a b * K u b c * K v c a)]
    rw [tsum_mul_right, (trace_P_comm_halfPlane_inner hne u v).2.2]
  simp_rw [hts_uv]
  exact summable_sum fun a _ ↦ summable_sum fun b _ ↦ summable_sum fun c _ ↦
    (hK a b c).congr fun p ↦ by simp [Complex.norm_intCast]

private lemma trace_P_comm_halfPlane_K {σ : Type*} [Fintype σ]
    (K : ℤ × ℤ → Matrix σ σ ℂ) (P : GappedProjector σ)
    (hP : ∀ j k : LatticeSite σ, ⟪siteBasis j, P.op (siteBasis k)⟫_ℂ = K (j.1 - k.1) j.2 k.2)
    {d₁ d₂ : Bool} (hne : d₁ ≠ d₂)
    (hK : ∀ a b c : σ, Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
      ‖(coordWeight d₁ p.1 : ℂ) * (coordWeight d₂ p.2 : ℂ) *
        (K (-(p.1 + p.2)) a b * K p.1 b c * K p.2 c a)‖) :
    (P.op * halfPlaneComm P d₁ * halfPlaneComm P d₂).operatorTrace =
      ∑' u : ℤ × ℤ, ∑' v : ℤ × ℤ, (coordWeight d₁ u : ℂ) * (coordWeight d₂ v : ℂ) *
        (K (-(u + v)) * K u * K v).trace := by
  classical
  rw [operatorTrace_eq_tsum_siteBasis (isTraceClassOp_P_comm_halfPlane P hne)]
  simp_rw [inner_P_comm_halfPlane_eq P hne]
  have hF := Summable.of_norm (summable_halfPlaneF K hne hK)
  let eAll : LatticeSite σ × LatticeSite σ × LatticeSite σ ≃
      ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) × (σ × σ × σ) :=
    ⟨fun p ↦ ((p.1.1, p.2.1.1 - p.2.2.1, p.2.2.1 - p.1.1), (p.1.2, p.2.1.2, p.2.2.2)),
     fun q ↦ ((q.1.1, q.2.1), (q.1.1 + q.1.2.1 + q.1.2.2, q.2.2.1), (q.1.1 + q.1.2.2, q.2.2.2)),
     fun _ ↦ by refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
       exact Prod.ext (Prod.ext (by dsimp; ring) (by dsimp; ring)) rfl,
     fun _ ↦ by ext <;> simp⟩
  have hF_site : Summable fun q ↦ halfPlaneF K d₁ d₂ (eAll q) := eAll.summable_iff.mpr hF
  have hmatch : ∀ (a₀ : LatticeSite σ) (p : LatticeSite σ × LatticeSite σ),
      ⟪siteBasis a₀, P.op (siteBasis p.1)⟫_ℂ *
        ⟪siteBasis p.1, halfPlaneComm P d₁ (siteBasis p.2)⟫_ℂ *
        ⟪siteBasis p.2, halfPlaneComm P d₂ (siteBasis a₀)⟫_ℂ =
      halfPlaneF K d₁ d₂ (eAll (a₀, p)) := fun a₀ ⟨b, d⟩ ↦ by
    rw [halfPlane_comm_entry P d₁ b d, halfPlane_comm_entry P d₂ d a₀, hP a₀ b, hP b d, hP d a₀]
    have h1 : a₀.1 - b.1 = -(b.1 - d.1 + (d.1 - a₀.1)) := by ext <;> simp
    have h2 : a₀.1 + (b.1 - d.1) + (d.1 - a₀.1) = b.1 := by ext <;> simp <;> ring
    have h3 : a₀.1 + (d.1 - a₀.1) = d.1 := by ext <;> simp
    simp only [halfPlaneF, eAll, Equiv.coe_fn_mk, h1, h2, h3]; ring
  have hLHS : (∑' a₀ : LatticeSite σ, ∑' p : LatticeSite σ × LatticeSite σ,
      ⟪siteBasis a₀, P.op (siteBasis p.1)⟫_ℂ *
        ⟪siteBasis p.1, halfPlaneComm P d₁ (siteBasis p.2)⟫_ℂ *
        ⟪siteBasis p.2, halfPlaneComm P d₂ (siteBasis a₀)⟫_ℂ) = ∑' q, halfPlaneF K d₁ d₂ q := by
    rw [tsum_congr fun a₀ ↦ tsum_congr fun p ↦ hmatch a₀ p, ← hF_site.tsum_prod,
      eAll.tsum_eq (halfPlaneF K d₁ d₂)]
  let eOrd : ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) × (σ × σ × σ) ≃
      ((ℤ × ℤ) × (ℤ × ℤ)) × (σ × σ × σ) × (ℤ × ℤ) :=
    ⟨fun q ↦ (q.1.2, (q.2, q.1.1)), fun p ↦ ((p.2.2, p.1), p.2.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hFo : Summable fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × ((σ × σ × σ) × (ℤ × ℤ)) ↦
      halfPlaneF K d₁ d₂ (eOrd.symm p) := eOrd.symm.summable_iff.mpr hF
  rw [hLHS, ← eOrd.symm.tsum_eq (halfPlaneF K d₁ d₂), hFo.tsum_prod, hFo.prod.tsum_prod]
  refine tsum_congr fun u ↦ tsum_congr fun v ↦ ?_
  rw [(hFo.prod_factor (u, v)).tsum_prod, tsum_fintype, Fintype.sum_prod_type,
    trace_three_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  dsimp only [eOrd, Equiv.coe_fn_symm_mk, halfPlaneF]
  rw [tsum_mul_right, (trace_P_comm_halfPlane_inner hne u v).2.1]

/-- Momentum-space TKNN formula (Section 2.1, Eq. 2.4): for any smooth $2\pi$-periodic
translation-invariant Bloch projector `B` with exponentially decaying Fourier coefficients,
Kitaev's real-space Chern number equals the Brillouin-zone Berry curvature integral
$\frac{1}{2\pi i}\int_{[-\pi,\pi]^2} \mathrm{tr}(\tilde{P}[\partial_{q_x}\tilde{P},
\partial_{q_y}\tilde{P}])\, dq_y\, dq_x$. -/
theorem tknn_formula {σ : Type*} [Fintype σ] (B : BlochProjector σ) :
    realSpaceChern B.toGappedProjector standardKitaevPartition =
      (1 / (2 * Real.pi * Complex.I)) *
        ∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
          (B.tildeP (qx, qy) *
            (partialX_mat B.tildeP (qx, qy) * partialY_mat B.tildeP (qx, qy) -
              partialY_mat B.tildeP (qx, qy) * partialX_mat B.tildeP (qx, qy))).trace := by
  let P := B.toGappedProjector
  have hsec : realSpaceChern P standardFourQuadrantPartition.toSector =
      realSpaceChern P standardKitaevPartition := by
    have hA : standardFourQuadrantPartition.toSector.A = standardKitaevPartition.A := by
      rw [FourQuadrantPartition.toSector_A, standardFourQuadrantPartition_Q₁,
        standardKitaevPartition_A]
    have hB : standardFourQuadrantPartition.toSector.B = standardKitaevPartition.B := by
      rw [FourQuadrantPartition.toSector_B, standardFourQuadrantPartition_Q₂,
        standardKitaevPartition_B]
    have hC : standardFourQuadrantPartition.toSector.C = standardKitaevPartition.C := by
      rw [FourQuadrantPartition.toSector_C, standardFourQuadrantPartition_Q₃,
        standardFourQuadrantPartition_Q₄, standardKitaevPartition_C]
      ext p; change (p.1 < 0 ∧ p.2 < 0) ∨ (0 ≤ p.1 ∧ p.2 < 0) ↔ p.2 < 0; omega
    rw [realSpaceChern_def P _, realSpaceChern_def P _, hA, hB, hC]
  have htr : ∀ {d₁ d₂ : Bool} (hne : d₁ ≠ d₂),
      (P.op * halfPlaneComm P d₁ * halfPlaneComm P d₂ * P.op).operatorTrace =
        (P.op * halfPlaneComm P d₁ * halfPlaneComm P d₂).operatorTrace := fun hne ↦ by
    rw [← operatorTrace_mul_comm (isTraceClassOp_P_comm_halfPlane P hne) P.op]
    congr 1; simp only [← mul_assoc, P.isIdempotent]
  rw [← hsec, ← rhoQuadrant_one_one P standardFourQuadrantPartition, rhoQuadrant_def, pow_one,
    pow_one, FourQuadrantPartition.projX_def, FourQuadrantPartition.projY_def,
    ← halfPlaneSet_false, ← halfPlaneSet_true, ← comm_halfPlane_alg P,
    operatorTrace_sub ((isTraceClassOp_P_comm_halfPlane P Bool.false_ne_true).mul_right P.op)
      ((isTraceClassOp_P_comm_halfPlane P Bool.false_ne_true.symm).mul_right P.op),
    htr Bool.false_ne_true, htr Bool.false_ne_true.symm,
    trace_P_comm_halfPlane_K (fourierKernel B.tildeP) P B.toGappedProjector_inner
      Bool.false_ne_true (summable_hatP_triple_prod B false true),
    trace_P_comm_halfPlane_K (fourierKernel B.tildeP) P B.toGappedProjector_inner
      Bool.false_ne_true.symm (summable_hatP_triple_prod B true false)]
  have hm_xy := momentum_trace_dir B false true
  have hm_yx := momentum_trace_dir B true false
  dsimp only [derivMatDir] at hm_xy hm_yx; simp only [Bool.false_eq_true, ↓reduceIte] at hm_xy hm_yx
  have hcont_tr : ∀ M₁ M₂ M₃ : ℝ × ℝ → Matrix σ σ ℂ,
      (∀ a b, Continuous fun q ↦ M₁ q a b) → (∀ a b, Continuous fun q ↦ M₂ q a b) →
      (∀ a b, Continuous fun q ↦ M₃ q a b) → Continuous fun q ↦ (M₁ q * M₂ q * M₃ q).trace :=
    fun _ _ _ h1 h2 h3 ↦ (((continuous_matrix h1).matrix_mul (continuous_matrix h2)).matrix_mul
      (continuous_matrix h3)).matrix_trace
  rw [show (∑' u : ℤ × ℤ, ∑' v : ℤ × ℤ, (coordWeight false u : ℂ) * (coordWeight true v : ℂ) *
        (fourierKernel B.tildeP (-(u + v)) * fourierKernel B.tildeP u *
          fourierKernel B.tildeP v).trace) -
      (∑' u : ℤ × ℤ, ∑' v : ℤ × ℤ, (coordWeight true u : ℂ) * (coordWeight false v : ℂ) *
        (fourierKernel B.tildeP (-(u + v)) * fourierKernel B.tildeP u *
          fourierKernel B.tildeP v).trace) =
      -((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        ∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
          (B.tildeP (qx, qy) *
            (partialX_mat B.tildeP (qx, qy) * partialY_mat B.tildeP (qx, qy) -
              partialY_mat B.tildeP (qx, qy) * partialX_mat B.tildeP (qx, qy))).trace from by
      simp_rw [mul_sub, Matrix.trace_sub, ← mul_assoc]
      rw [intervalIntegral2d_sub
        (f := fun q ↦ (B.tildeP q * partialX_mat B.tildeP q * partialY_mat B.tildeP q).trace)
        (g := fun q ↦ (B.tildeP q * partialY_mat B.tildeP q * partialX_mat B.tildeP q).trace)
        (hcont_tr _ _ _ (fun a b ↦ (B.smooth a b).continuous)
          (partialX_mat_continuous B) (partialY_mat_continuous B))
        (hcont_tr _ _ _ (fun a b ↦ (B.smooth a b).continuous)
          (partialY_mat_continuous B) (partialX_mat_continuous B)), mul_sub]
      linear_combination hm_xy - hm_yx]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  rw [← mul_assoc, show (2 * (Real.pi : ℂ) * Complex.I) * (-(1 / (2 * (Real.pi : ℂ)) ^ 2)) =
    1 / (2 * (Real.pi : ℂ) * Complex.I) by
    field_simp [hpi_ne, Complex.I_ne_zero]; simp [Complex.I_sq]]

end RealSpaceSide

end Papers.arxiv_2211_04510
