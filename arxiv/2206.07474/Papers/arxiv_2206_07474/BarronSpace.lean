module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingfeng Li, Xue-cheng Tai, Jiang Yang,
   Quanhui Zhu, "Priori Error Estimate of Deep Mixed Residual Method for Elliptic PDEs",
   arXiv:2206.07474, https://arxiv.org/abs/2206.07474. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ShallowNetwork.Sobolev
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Fourier Barron Spaces, Gradient Stability, and Smooth Sobolev Embeddings

Formalizes the scalar and vector-valued Fourier Barron spaces $\mathcal{B}^s(\Omega)$ and
$\mathcal{B}^s(\Omega; \mathbb{R}^d)$ with $\ell^1$ frequency weight $(1 + |\omega|_1)^s$,
the polar complex-measure characterization, the gradient stability inequality on open domains,
global $C^k(\mathbb{R}^d)$ Fourier synthesis, automatic $L^\infty$ PDE-data bounds for
$u \in \mathcal{B}^4(\Omega)$, canonical $H^1(\Omega)$ and $H^1(\Omega; \mathbb{R}^d)$ embeddings
into `TauCeti.W1p` and `TauCeti.PDE.SobolevH1Vec`, and smooth-cutoff Fourier-inversion membership
for $C^\infty$ functions on bounded domains.

## Main declarations

* Frequency weights: `l1Norm`, `barronWeight`, `norm_le_l1Norm`, `l1Norm_le_sqrt_dim_mul_norm`.
* Scalar Barron space: `IsBarronDensityOn`, `exists_polar_barron_rep_iff`, `MemBarron`,
  `barronNorm`, `MemBarron3`, `barronNorm3`, `barronNorm_closure_eq`.
* Vector Barron space and gradient stability: `MemVecBarron`, `vecBarronNorm`, `MemVecBarron3`,
  `vecBarronNorm3`, `memVecBarron_gradient_of_memBarron_add_one`.
* Global smooth synthesis, $L^\infty$ PDE bounds, and $H^1$ embeddings: `barronEval`,
  `contDiff_barronEval`, `abs_apply_le_barronNorm`, `norm_gradient_le_barronNorm_of_mem_closure`,
  `abs_neg_laplacian_le_barronNorm`, `abs_neg_laplacian_add_self_le_barronNorm`,
  `w1pOfMemBarron`, `sobolevH1VecOfMemVecBarron`.
* Smooth Fourier-inversion constructor and witness: `ContDiff.memBarron_of_isBounded`,
  `witness_cos_memBarron_Ioo`.

## Source correspondence

Cites `arXiv:2206.07474v1` (`Error_MRM_SINUMv0.tex`,
Section 2.3, lines 192--230):
* Scalar Barron space $\mathcal{B}^s(\Omega)$ and $\mathcal{B}(\Omega) := \mathcal{B}^3(\Omega)$
  (lines 194--207): `IsBarronDensityOn`, `exists_polar_barron_rep_iff`, `MemBarron`, `barronNorm`,
  `MemBarron3`, `barronNorm3`.
* Vector Barron space $\mathcal{B}^s(\Omega; \mathbb{R}^d)$ (lines 213--215): `MemVecBarron`,
  `vecBarronNorm`, `MemVecBarron3`, `vecBarronNorm3`.
* Gradient Barron-norm bound (`\label{lem::vector_bnorm}`, lines 217--229):
  `memVecBarron_gradient_of_memBarron_add_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07474

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal FourierTransform Gradient InnerProductSpace Laplacian NNReal Topology

/-! ### Section 1: Frequency `ℓ¹` Norm and Barron Weight -/

section FrequencyWeight

private theorem sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; nlinarith

variable {d : ℕ}

/-- The $\ell^1$ norm $|\omega|_1 = \sum_{i=1}^d |\omega_i|$ on $\mathbb{R}^d$. -/
def l1Norm (ω : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : Fin d, |ω i|

theorem l1Norm_def (ω : EuclideanSpace ℝ (Fin d)) : l1Norm ω = ∑ i : Fin d, |ω i| := by rfl

@[simp]
theorem l1Norm_zero : l1Norm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [l1Norm]

/-- The $\ell^1$ norm on $\mathbb{R}^d$ is nonnegative. -/
theorem l1Norm_nonneg (ω : EuclideanSpace ℝ (Fin d)) : 0 ≤ l1Norm ω :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (ω i)

/-- Every coordinate magnitude $|\omega_i|$ is bounded by `l1Norm ω`. -/
theorem abs_coord_le_l1Norm (ω : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |ω i| ≤ l1Norm ω :=
  Finset.single_le_sum (fun j _ ↦ abs_nonneg (ω j)) (Finset.mem_univ i)

@[simp]
theorem l1Norm_neg (ω : EuclideanSpace ℝ (Fin d)) : l1Norm (-ω) = l1Norm ω := by simp [l1Norm]

/-- Scaling $\omega$ by $c \in \mathbb{R}$ scales `l1Norm ω` by $|c|$. -/
theorem l1Norm_smul (c : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : l1Norm (c • ω) = |c| * l1Norm ω := by
  simp [l1Norm, abs_mul, Finset.mul_sum]

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    l1Norm (ω₁ + ω₂) ≤ l1Norm ω₁ + l1Norm ω₂ := by
  rw [l1Norm, l1Norm, l1Norm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (ω₁ i) (ω₂ i)

/-- The Euclidean norm is bounded above by the $\ell^1$ norm: $\|\omega\|_2 \le |\omega|_1$. -/
theorem norm_le_l1Norm (ω : EuclideanSpace ℝ (Fin d)) : ‖ω‖ ≤ l1Norm ω := by
  refine le_of_sq_le_sq ?_ (l1Norm_nonneg ω)
  rw [EuclideanSpace.real_norm_sq_eq, l1Norm]
  simpa only [sq_abs] using
    sum_sq_le_sq_sum_of_nonneg Finset.univ (f := fun i ↦ |ω i|) (fun i _ ↦ abs_nonneg (ω i))

/-- Cauchy--Schwarz bound $|\omega|_1 \le \sqrt{d}\,\|\omega\|_2$ on $\mathbb{R}^d$. -/
theorem l1Norm_le_sqrt_dim_mul_norm (ω : EuclideanSpace ℝ (Fin d)) :
    l1Norm ω ≤ Real.sqrt d * ‖ω‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg ω))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), EuclideanSpace.real_norm_sq_eq, l1Norm]
  simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin d ↦ |ω i|))

/-- Continuity of `l1Norm` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_l1Norm : Continuous (l1Norm (d := d)) := by unfold l1Norm; fun_prop

/-- Frequency weight $(1 + |\omega|_1)^s$ defining the Barron space $\mathcal{B}^s(\Omega)$. -/
def barronWeight (s : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ := (1 + l1Norm ω) ^ s

theorem barronWeight_def (s : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    barronWeight s ω = (1 + l1Norm ω) ^ s := by rfl

@[simp] theorem barronWeight_zero_exp (ω : EuclideanSpace ℝ (Fin d)) : barronWeight 0 ω = 1 := by
  simp [barronWeight]

@[simp] theorem barronWeight_at_zero (s : ℝ) :
    barronWeight s (0 : EuclideanSpace ℝ (Fin d)) = 1 := by simp [barronWeight]

/-- The Barron frequency weight $(1 + |\omega|_1)^s$ is strictly positive everywhere. -/
theorem barronWeight_pos (s : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : 0 < barronWeight s ω :=
  Real.rpow_pos_of_pos (by linarith [l1Norm_nonneg ω]) s

/-- The Barron frequency weight $(1 + |\omega|_1)^s$ is nonnegative everywhere. -/
theorem barronWeight_nonneg (s : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : 0 ≤ barronWeight s ω :=
  (barronWeight_pos s ω).le

/-- For $s \ge 0$, the Barron frequency weight satisfies $1 \le (1 + |\omega|_1)^s$. -/
theorem one_le_barronWeight {s : ℝ} (hs : 0 ≤ s) (ω : EuclideanSpace ℝ (Fin d)) :
    1 ≤ barronWeight s ω := Real.one_le_rpow (by linarith [l1Norm_nonneg ω]) hs

/-- Monotonicity of `barronWeight s ω` in the regularity exponent $s$. -/
theorem barronWeight_mono {s t : ℝ} (hst : s ≤ t) (ω : EuclideanSpace ℝ (Fin d)) :
    barronWeight s ω ≤ barronWeight t ω :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [l1Norm_nonneg ω]) hst

/-- Multiplicativity $(1 + |\omega|_1)^{s + t} = (1 + |\omega|_1)^s (1 + |\omega|_1)^t$. -/
theorem barronWeight_add (s t : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    barronWeight (s + t) ω = barronWeight s ω * barronWeight t ω :=
  Real.rpow_add (by linarith [l1Norm_nonneg ω]) s t

/-- Continuity of `barronWeight s` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_barronWeight (s : ℝ) : Continuous (barronWeight (d := d) s) :=
  Continuous.rpow_const (continuous_const.add continuous_l1Norm)
    fun ω ↦ Or.inl (by linarith [l1Norm_nonneg ω])

private theorem barronWeight_mul_l1Norm_le (s : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    barronWeight s ω * l1Norm ω ≤ barronWeight (s + 1) ω := by
  rw [barronWeight_add, barronWeight_def 1 ω, Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (by linarith) (barronWeight_nonneg s ω)

private theorem l1Norm_le_barronWeight {s : ℝ} (hs : 1 ≤ s) (ω : EuclideanSpace ℝ (Fin d)) :
    l1Norm ω ≤ barronWeight s ω :=
  (by linarith : l1Norm ω ≤ 1 + l1Norm ω).trans
    ((by rw [barronWeight_def, Real.rpow_one] : 1 + l1Norm ω = barronWeight 1 ω) ▸
      barronWeight_mono hs ω)

private theorem sq_norm_le_barronWeight {s : ℝ} (hs : 2 ≤ s) (ω : EuclideanSpace ℝ (Fin d)) :
    ‖ω‖ ^ 2 ≤ barronWeight s ω :=
  calc ‖ω‖ ^ 2 ≤ (1 + l1Norm ω) ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg ω) (norm_le_l1Norm ω) 2).trans
          (pow_le_pow_left₀ (l1Norm_nonneg ω) (by linarith) 2)
    _ = barronWeight 2 ω := by rw [barronWeight_def, ← Real.rpow_natCast]; norm_num
    _ ≤ barronWeight s ω := barronWeight_mono hs ω

private theorem integrable_mul_norm_of_le_barronWeight {s : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hfm : AEStronglyMeasurable f volume)
    (hfi : Integrable (fun ω ↦ barronWeight s ω * ‖f ω‖) volume)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    (h0 : ∀ ω, 0 ≤ g ω) (hle : ∀ ω, g ω ≤ barronWeight s ω) :
    Integrable (fun ω ↦ g ω * ‖f ω‖) volume := by
  refine hfi.mono' (hg.aestronglyMeasurable.mul hfm.norm) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (h0 ω) (norm_nonneg (f ω)))]
  exact mul_le_mul_of_nonneg_right (hle ω) (norm_nonneg (f ω))

end FrequencyWeight

/-! ### Section 2: Scalar Barron Space, Polar Equivalence, and Closure Extension -/

section ScalarBarron

private theorem norm_cexp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

variable {d : ℕ}

private theorem continuous_fourierPhase (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun ω : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) :=
  Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))

private theorem abs_re_integral_fourier_mul_le (x : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    |(∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * g ω).re| ≤ ∫ ω, ‖g ω‖ :=
  calc |(∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * g ω).re|
      ≤ ‖∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * g ω‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ ω, ‖Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * g ω‖ := norm_integral_le_integral_norm _
    _ = ∫ ω, ‖g ω‖ := by simp_rw [norm_mul, norm_cexp_I_mul_ofReal, one_mul]

/-- Complex Fourier-Barron density predicate: `f` is a.e. strongly measurable, integrable against
$(1 + |\omega|_1)^s$, and synthesizes $u(x) = \int_{\mathbb{R}^d} e^{i \omega \cdot x} f(\omega)$
for every $x \in \Omega$. -/
def IsBarronDensityOn (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  AEStronglyMeasurable f volume ∧
    Integrable (fun ω ↦ barronWeight s ω * ‖f ω‖) volume ∧
    ∀ x ∈ Ω, (u x : ℂ) = ∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * f ω

theorem isBarronDensityOn_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsBarronDensityOn Ω s u f ↔
      AEStronglyMeasurable f volume ∧
        Integrable (fun ω ↦ barronWeight s ω * ‖f ω‖) volume ∧
        ∀ x ∈ Ω, (u x : ℂ) = ∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * f ω := by rfl

/-- For $s \ge 0$, any $\mathcal{B}^s(\Omega)$ density is integrable on $\mathbb{R}^d$. -/
theorem IsBarronDensityOn.integrable_density {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBarronDensityOn Ω s u f) (hs : 0 ≤ s) : Integrable f volume := by
  refine hf.2.1.mono' hf.1 (.of_forall fun ω ↦ ?_)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_barronWeight hs ω) (norm_nonneg _)

/-- For $s \ge 0$, the Fourier integrand $\omega \mapsto e^{i\langle\omega, x\rangle} f(\omega)$ is
Bochner integrable for every $x \in \mathbb{R}^d$. -/
theorem IsBarronDensityOn.integrable_exp_mul {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBarronDensityOn Ω s u f) (hs : 0 ≤ s) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * f ω) volume := by
  refine (hf.integrable_density hs).norm.mono'
    ((continuous_fourierPhase x).aestronglyMeasurable.mul hf.1) (.of_forall fun ω ↦ ?_)
  rw [norm_mul, norm_cexp_I_mul_ofReal, one_mul]

/-- Cost-preserving correspondence between polar Barron representations
$F(\mathrm{d}\omega) = e^{i\theta(\omega)} \rho(\omega)\,\mathrm{d}\omega$ and complex densities
$f(\omega)$. -/
theorem exists_polar_barron_rep_with_cost_iff (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (C : ℝ) :
    (∃ (θ ρ : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable θ ∧ AEStronglyMeasurable ρ volume ∧ (∀ ω, 0 ≤ ρ ω) ∧
        Integrable (fun ω ↦ barronWeight s ω * ρ ω) volume ∧
        (∀ x ∈ Ω, (u x : ℂ) =
          ∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) *
            (Complex.exp (Complex.I * (θ ω : ℂ)) * (ρ ω : ℂ))) ∧
        C = ∫ ω, barronWeight s ω * ρ ω) ↔
      ∃ f, IsBarronDensityOn Ω s u f ∧ C = ∫ ω, barronWeight s ω * ‖f ω‖ := by
  constructor
  · rintro ⟨θ, ρ, hθ, hρm, hρ0, hρi, hrep, rfl⟩
    let f : EuclideanSpace ℝ (Fin d) → ℂ :=
      fun ω ↦ Complex.exp (Complex.I * (θ ω : ℂ)) * (ρ ω : ℂ)
    have hfm : AEStronglyMeasurable f volume :=
      ((Complex.measurable_exp.comp (measurable_const.mul hθ.complex_ofReal)).aestronglyMeasurable)
        |>.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hρm)
    have hfnorm : ∀ ω, ‖f ω‖ = ρ ω := fun ω ↦ by simp [f, abs_of_nonneg (hρ0 ω)]
    exact ⟨f, ⟨hfm, by simpa only [hfnorm] using hρi, hrep⟩, by simp only [hfnorm]⟩
  · rintro ⟨f, ⟨hfm, hfi, hrep⟩, rfl⟩
    let θ : EuclideanSpace ℝ (Fin d) → ℝ := fun ω ↦ Complex.arg (hfm.mk f ω)
    refine ⟨θ, fun ω ↦ ‖f ω‖, Complex.measurable_arg.comp hfm.measurable_mk, hfm.norm,
      fun ω ↦ norm_nonneg (f ω), hfi, fun x hx ↦ ?_, rfl⟩
    rw [hrep x hx]
    refine integral_congr_ae (hfm.ae_eq_mk.mono fun ω hω ↦ ?_)
    dsimp only
    have hpolar : Complex.exp (Complex.I * (θ ω : ℂ)) * (‖f ω‖ : ℂ) = f ω := by
      dsimp only [θ]
      rw [← hω, mul_comm Complex.I, mul_comm _ (‖f ω‖ : ℂ), Complex.norm_mul_exp_arg_mul_I]
    rw [hpolar]

/-- Equivalence between polar complex-measure Barron representations
$F(\mathrm{d}\omega) = e^{i\theta(\omega)} |\tilde{u}(\omega)|\,\mathrm{d}\omega$ and complex
densities satisfying `IsBarronDensityOn`. -/
theorem exists_polar_barron_rep_iff (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∃ (θ ρ : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable θ ∧ AEStronglyMeasurable ρ volume ∧ (∀ ω, 0 ≤ ρ ω) ∧
        Integrable (fun ω ↦ barronWeight s ω * ρ ω) volume ∧
        ∀ x ∈ Ω, (u x : ℂ) = ∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) *
          (Complex.exp (Complex.I * (θ ω : ℂ)) * (ρ ω : ℂ))) ↔
      ∃ f, IsBarronDensityOn Ω s u f :=
  ⟨fun ⟨θ, ρ, hθ, hρm, hρ0, hρi, hrep⟩ ↦
    let ⟨f, hf, _⟩ := (exists_polar_barron_rep_with_cost_iff Ω s u
      (∫ ω, barronWeight s ω * ρ ω)).mp ⟨θ, ρ, hθ, hρm, hρ0, hρi, hrep, rfl⟩
    ⟨f, hf⟩,
   fun ⟨f, hf⟩ ↦
    let ⟨θ, ρ, hθ, hρm, hρ0, hρi, hrep, _⟩ := (exists_polar_barron_rep_with_cost_iff Ω s u
      (∫ ω, barronWeight s ω * ‖f ω‖)).mpr ⟨f, hf, rfl⟩
    ⟨θ, ρ, hθ, hρm, hρ0, hρi, hrep⟩⟩

/-- Membership in the scalar Fourier Barron space $\mathcal{B}^s(\Omega)$. -/
def MemBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop := ∃ f, IsBarronDensityOn Ω s u f

theorem memBarron_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : MemBarron Ω s u ↔ ∃ f, IsBarronDensityOn Ω s u f := by rfl

/-- Barron norm $\|u\|_{\mathcal{B}^s(\Omega)} := \inf_f \int (1 + |\omega|_1)^s \|f(\omega)\|$. -/
def barronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf {C : ℝ | ∃ f, IsBarronDensityOn Ω s u f ∧ C = ∫ ω, barronWeight s ω * ‖f ω‖}

theorem barronNorm_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : barronNorm Ω s u =
      sInf {C : ℝ | ∃ f, IsBarronDensityOn Ω s u f ∧ C = ∫ ω, barronWeight s ω * ‖f ω‖} := by rfl

/-- Shorthand $\mathcal{B}(\Omega) := \mathcal{B}^3(\Omega)$ for third-order Barron membership. -/
abbrev MemBarron3 (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  MemBarron Ω 3 u

/-- Shorthand $\|u\|_{\mathcal{B}(\Omega)} := \|u\|_{\mathcal{B}^3(\Omega)}$. -/
abbrev barronNorm3 (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  barronNorm Ω 3 u

private theorem bddBelow_barronCostSet (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    BddBelow {C : ℝ | ∃ f, IsBarronDensityOn Ω s u f ∧ C = ∫ ω, barronWeight s ω * ‖f ω‖} := by
  refine ⟨0, ?_⟩; rintro C ⟨f, _, rfl⟩
  exact integral_nonneg fun ω ↦ mul_nonneg (barronWeight_nonneg s ω) (norm_nonneg (f ω))

/-- The Barron norm is always nonnegative. -/
theorem barronNorm_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ barronNorm Ω s u := by
  refine Real.sInf_nonneg ?_; rintro C ⟨f, _, rfl⟩
  exact integral_nonneg fun ω ↦ mul_nonneg (barronWeight_nonneg s ω) (norm_nonneg (f ω))

/-- Any representing density gives an upper bound on `barronNorm Ω s u`. -/
theorem barronNorm_le_of_isBarronDensityOn {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBarronDensityOn Ω s u f) : barronNorm Ω s u ≤ ∫ ω, barronWeight s ω * ‖f ω‖ :=
  csInf_le (bddBelow_barronCostSet Ω s u) ⟨f, hf, rfl⟩

/-- Existence of an $\eta$-optimal density realizing `barronNorm Ω s u` within $\eta > 0$. -/
theorem exists_isBarronDensityOn_lt {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ} (hη : 0 < η) (hu : MemBarron Ω s u) :
    ∃ f, IsBarronDensityOn Ω s u f ∧
      (∫ ω, barronWeight s ω * ‖f ω‖) < barronNorm Ω s u + η := by
  obtain ⟨f₀, hf₀⟩ := hu
  have hne : {C : ℝ | ∃ f, IsBarronDensityOn Ω s u f ∧
      C = ∫ ω, barronWeight s ω * ‖f ω‖}.Nonempty :=
    ⟨∫ ω, barronWeight s ω * ‖f₀ ω‖, f₀, hf₀, rfl⟩
  obtain ⟨C, ⟨f, hf, rfl⟩, hC⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (barronNorm Ω s u) hη)
  exact ⟨f, hf, hC⟩

/-- The zero function belongs to $\mathcal{B}^s(\Omega)$ for all $\Omega$ and $s$. -/
theorem MemBarron.zero (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ) : MemBarron Ω s 0 :=
  ⟨0, aestronglyMeasurable_zero, by simp, fun _ _ ↦ by simp⟩

@[simp]
theorem barronNorm_zero (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ) : barronNorm Ω s 0 = 0 := by
  refine le_antisymm ?_ (barronNorm_nonneg Ω s 0)
  have hz : IsBarronDensityOn Ω s 0 0 := ⟨aestronglyMeasurable_zero, by simp, fun _ _ ↦ by simp⟩
  simpa using barronNorm_le_of_isBarronDensityOn hz

private theorem IsBarronDensityOn.add {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : 0 ≤ s)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBarronDensityOn Ω s u f) (hg : IsBarronDensityOn Ω s v g) :
    IsBarronDensityOn Ω s (u + v) (f + g) := by
  refine ⟨hf.1.add hg.1, (hf.2.1.add hg.2.1).mono'
    ((continuous_barronWeight s).aestronglyMeasurable.mul (hf.1.add hg.1).norm)
    (.of_forall fun ω ↦ ?_), fun x hx ↦ ?_⟩
  · dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (barronWeight_nonneg s ω) (norm_nonneg _)), ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le (f ω) (g ω)) (barronWeight_nonneg s ω)
  · simp only [Pi.add_apply, Complex.ofReal_add, mul_add]
    rw [integral_add (hf.integrable_exp_mul hs x) (hg.integrable_exp_mul hs x),
      ← hf.2.2 x hx, ← hg.2.2 x hx]

/-- Closure of $\mathcal{B}^s(\Omega)$ under addition for $s \ge 0$. -/
theorem MemBarron.add {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : 0 ≤ s)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemBarron Ω s u) (hv : MemBarron Ω s v) :
    MemBarron Ω s (u + v) :=
  let ⟨f, hf⟩ := hu; let ⟨g, hg⟩ := hv; ⟨f + g, hf.add hs hg⟩

/-- Subadditivity of `barronNorm` for $s \ge 0$. -/
theorem barronNorm_add_le {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : 0 ≤ s)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemBarron Ω s u) (hv : MemBarron Ω s v) :
    barronNorm Ω s (u + v) ≤ barronNorm Ω s u + barronNorm Ω s v := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  obtain ⟨f, hf, hfu⟩ := exists_isBarronDensityOn_lt (half_pos hη) hu
  obtain ⟨g, hg, hgv⟩ := exists_isBarronDensityOn_lt (half_pos hη) hv
  have hfg := hf.add hs hg
  have hle : (∫ ω, barronWeight s ω * ‖(f + g) ω‖) ≤
      (∫ ω, barronWeight s ω * ‖f ω‖) + ∫ ω, barronWeight s ω * ‖g ω‖ := by
    rw [← integral_add hf.2.1 hg.2.1]
    exact integral_mono hfg.2.1 (hf.2.1.add hg.2.1) fun ω ↦ by
      dsimp only [Pi.add_apply]; rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le (f ω) (g ω)) (barronWeight_nonneg s ω)
  linarith [barronNorm_le_of_isBarronDensityOn hfg]

private theorem isBarronDensityOn_smul {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBarronDensityOn Ω s u f) :
    IsBarronDensityOn Ω s (c • u) (fun ω ↦ (c : ℂ) * f ω) := by
  refine ⟨hf.1.const_mul (c : ℂ), ?_, fun x hx ↦ ?_⟩
  · rw [show (fun ω ↦ barronWeight s ω * ‖(c : ℂ) * f ω‖) =
        fun ω ↦ |c| * (barronWeight s ω * ‖f ω‖) by
      ext ω; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring]
    exact hf.2.1.const_mul |c|
  · simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [show (fun ω ↦ Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * ((c : ℂ) * f ω)) =
        fun ω ↦ (c : ℂ) * (Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * f ω) by ext ω; ring,
      integral_const_mul, hf.2.2 x hx]

/-- Closure of $\mathcal{B}^s(\Omega)$ under real scalar multiplication. -/
theorem MemBarron.smul {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemBarron Ω s u) : MemBarron Ω s (c • u) :=
  let ⟨f, hf⟩ := hu; ⟨fun ω ↦ (c : ℂ) * f ω, isBarronDensityOn_smul c hf⟩

private theorem barronNorm_smul_le {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemBarron Ω s u) :
    barronNorm Ω s (c • u) ≤ |c| * barronNorm Ω s u := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  by_cases hc : c = 0
  · subst hc; simp [hη]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨f, hf, hfu⟩ := exists_isBarronDensityOn_lt (div_pos hη hc_pos) hu
    have hcf := barronNorm_le_of_isBarronDensityOn (isBarronDensityOn_smul c hf)
    have hint : (∫ ω, barronWeight s ω * ‖(c : ℂ) * f ω‖) =
        |c| * ∫ ω, barronWeight s ω * ‖f ω‖ := by
      rw [show (fun ω ↦ barronWeight s ω * ‖(c : ℂ) * f ω‖) =
          fun ω ↦ |c| * (barronWeight s ω * ‖f ω‖) by
        ext ω; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring, integral_const_mul]
    have hmul := mul_lt_mul_of_pos_left hfu hc_pos
    rw [mul_add, mul_div_cancel₀ η hc_pos.ne'] at hmul
    linarith

/-- Absolute homogeneity $\|c u\|_{\mathcal{B}^s(\Omega)} = |c|\,\|u\|_{\mathcal{B}^s(\Omega)}$. -/
theorem barronNorm_smul (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : barronNorm Ω s (c • u) = |c| * barronNorm Ω s u := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hu : MemBarron Ω s u
    · refine le_antisymm (barronNorm_smul_le c hu) ?_
      have hinv := barronNorm_smul_le c⁻¹ (hu.smul c)
      rw [inv_smul_smul₀ hc, abs_inv] at hinv
      exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hinv
    · have hcu : ¬ MemBarron Ω s (c • u) :=
        fun h ↦ hu (by simpa [inv_smul_smul₀ hc] using h.smul c⁻¹)
      have he1 : {C : ℝ | ∃ f, IsBarronDensityOn Ω s u f ∧ C = ∫ ω, barronWeight s ω * ‖f ω‖} =
          ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨f, hf, _⟩ ↦ hu ⟨f, hf⟩
      have he2 :
          {C : ℝ | ∃ f, IsBarronDensityOn Ω s (c • u) f ∧ C = ∫ ω, barronWeight s ω * ‖f ω‖} =
          ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨f, hf, _⟩ ↦ hcu ⟨f, hf⟩
      simp [barronNorm, he1, he2]

/-- Closure of $\mathcal{B}^s(\Omega)$ under negation. -/
theorem MemBarron.neg {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemBarron Ω s u) : MemBarron Ω s (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1 : ℝ)

@[simp]
theorem barronNorm_neg (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : barronNorm Ω s (-u) = barronNorm Ω s u := by
  rw [← neg_one_smul ℝ u, barronNorm_smul]; simp

/-- Nested Barron-space inclusion $\mathcal{B}^t(\Omega) \subseteq \mathcal{B}^s(\Omega)$ for
$s \le t$. -/
theorem MemBarron.mono {Ω : Set (EuclideanSpace ℝ (Fin d))} {s t : ℝ} (hst : s ≤ t)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemBarron Ω t u) : MemBarron Ω s u :=
  let ⟨f, hfm, hfi, hrep⟩ := hu
  ⟨f, hfm, integrable_mul_norm_of_le_barronWeight hfm hfi (continuous_barronWeight s)
    (barronWeight_nonneg s) (barronWeight_mono hst), hrep⟩

/-- Monotonicity $\|u\|_{\mathcal{B}^s(\Omega)} \le \|u\|_{\mathcal{B}^t(\Omega)}$ for $s \le t$
and $u \in \mathcal{B}^t(\Omega)$. -/
theorem barronNorm_mono {Ω : Set (EuclideanSpace ℝ (Fin d))} {s t : ℝ} (hst : s ≤ t)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemBarron Ω t u) :
    barronNorm Ω s u ≤ barronNorm Ω t u := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  obtain ⟨f, hf, hft⟩ := exists_isBarronDensityOn_lt hη hu
  have hfs : IsBarronDensityOn Ω s u f :=
    ⟨hf.1, integrable_mul_norm_of_le_barronWeight hf.1 hf.2.1 (continuous_barronWeight s)
      (barronWeight_nonneg s) (barronWeight_mono hst), hf.2.2⟩
  linarith [barronNorm_le_of_isBarronDensityOn hfs, integral_mono hfs.2.1 hf.2.1 fun ω ↦
    mul_le_mul_of_nonneg_right (barronWeight_mono hst ω) (norm_nonneg (f ω))]

/-- Domain restriction $\Omega_1 \subseteq \Omega_2$ preserves Barron membership. -/
theorem MemBarron.anti_set {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} (hsub : Ω₁ ⊆ Ω₂)
    {s : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemBarron Ω₂ s u) : MemBarron Ω₁ s u :=
  let ⟨f, hfm, hfi, hrep⟩ := hu; ⟨f, hfm, hfi, fun x hx ↦ hrep x (hsub hx)⟩

/-- Domain monotonicity $\|u\|_{\mathcal{B}^s(\Omega_1)} \le \|u\|_{\mathcal{B}^s(\Omega_2)}$ for
$\Omega_1 \subseteq \Omega_2$ and $u \in \mathcal{B}^s(\Omega_2)$. -/
theorem barronNorm_mono_set {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} (hsub : Ω₁ ⊆ Ω₂)
    {s : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemBarron Ω₂ s u) :
    barronNorm Ω₁ s u ≤ barronNorm Ω₂ s u := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  obtain ⟨f, hf, hf₂⟩ := exists_isBarronDensityOn_lt hη hu
  exact (barronNorm_le_of_isBarronDensityOn
    ⟨hf.1, hf.2.1, fun x hx ↦ hf.2.2 x (hsub hx)⟩).trans_lt hf₂

private def barronEvalComplex (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * f ω

/-- Global real-valued Fourier synthesis `x ↦ (∫ ω, exp(i ⟪ω, x⟫) f(ω)).re` on $\mathbb{R}^d$. -/
def barronEval (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * f ω).re

theorem barronEval_def (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    barronEval f x = (∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * f ω).re := by rfl

/-- On $\Omega$, `barronEval f` agrees pointwise with `u` for any representing density `f`. -/
theorem IsBarronDensityOn.barronEval_eq {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBarronDensityOn Ω s u f) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    barronEval f x = u x := by
  rw [barronEval, ← hf.2.2 x hx, Complex.ofReal_re]

private theorem continuous_barronEvalComplex {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hfm : AEStronglyMeasurable f volume) (hfi : Integrable f volume) :
    Continuous (barronEvalComplex f) := by
  refine MeasureTheory.continuous_of_dominated
    (fun x ↦ (continuous_fourierPhase x).aestronglyMeasurable.mul hfm)
    (fun _ ↦ .of_forall fun ω ↦ by rw [norm_mul, norm_cexp_I_mul_ofReal, one_mul]) hfi.norm
    (.of_forall fun ω ↦ ?_)
  exact (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul continuous_const

/-- Continuity of `barronEval f` on all of $\mathbb{R}^d$ for integrable `f`. -/
theorem continuous_barronEval {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hfm : AEStronglyMeasurable f volume) (hfi : Integrable f volume) :
    Continuous (barronEval f) :=
  Complex.continuous_re.comp (continuous_barronEvalComplex hfm hfi)

/-- Closure extension: if $s \ge 0$, $u$ is continuous on $\overline{\Omega}$, and $f$ represents
$u$ on $\Omega$, then $f$ represents $u$ on all of $\overline{\Omega}$. -/
theorem IsBarronDensityOn.closure {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : 0 ≤ s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hcont : ContinuousOn u (closure Ω))
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : IsBarronDensityOn Ω s u f) :
    IsBarronDensityOn (closure Ω) s u f := by
  refine ⟨hf.1, hf.2.1, fun x hx ↦ ?_⟩
  have _ : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have h1 : Tendsto (fun y ↦ (u y : ℂ)) (𝓝[Ω] x) (𝓝 (u x : ℂ)) :=
    ((Complex.continuous_ofReal.comp_continuousOn hcont x hx).mono subset_closure).tendsto
  have h2 := (continuous_barronEvalComplex hf.1
    (hf.integrable_density hs)).continuousAt.continuousWithinAt (s := Ω) (x := x) |>.tendsto
  exact tendsto_nhds_unique h1
    (h2.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hf.2.2 y hy).symm))

/-- Equivalence of `IsBarronDensityOn` on $\Omega$ and $\overline{\Omega}$ for $u$ continuous on
$\overline{\Omega}$ and $s \ge 0$. -/
theorem isBarronDensityOn_closure_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : 0 ≤ s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hcont : ContinuousOn u (closure Ω))
    {f : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsBarronDensityOn (closure Ω) s u f ↔ IsBarronDensityOn Ω s u f :=
  ⟨fun hf ↦ ⟨hf.1, hf.2.1, fun x hx ↦ hf.2.2 x (subset_closure hx)⟩,
    fun hf ↦ hf.closure hs hcont⟩

/-- Closure extension for `MemBarron`: if $s \ge 0$ and $u$ is continuous on $\overline{\Omega}$,
then $u \in \mathcal{B}^s(\Omega)$ implies $u \in \mathcal{B}^s(\overline{\Omega})$. -/
theorem MemBarron.closure {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : 0 ≤ s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hcont : ContinuousOn u (closure Ω))
    (hu : MemBarron Ω s u) : MemBarron (closure Ω) s u :=
  let ⟨f, hf⟩ := hu; ⟨f, hf.closure hs hcont⟩

/-- Barron norm invariance
$\|u\|_{\mathcal{B}^s(\overline{\Omega})} = \|u\|_{\mathcal{B}^s(\Omega)}$ for $s \ge 0$ and $u$
continuous on $\overline{\Omega}$. -/
theorem barronNorm_closure_eq {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : 0 ≤ s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hcont : ContinuousOn u (closure Ω)) :
    barronNorm (closure Ω) s u = barronNorm Ω s u := by
  simp only [barronNorm_def, isBarronDensityOn_closure_iff hs hcont]

end ScalarBarron

/-! ### Section 3: Differentiation Under the Fourier Integral, Vector Barron Space, and Gradient
Bound -/

section VectorBarronAndDifferentiation

variable {d : ℕ}

private theorem hasFDerivAt_barronEvalComplex {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hfm : AEStronglyMeasurable f volume) (hfi : Integrable f volume)
    (hf1 : Integrable (fun ω ↦ ‖ω‖ * ‖f ω‖) volume) (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (barronEvalComplex f)
      (∑ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
        (barronEvalComplex (fun ω ↦ Complex.I * (ω j : ℂ) * f ω) x₀)) x₀ := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ω ↦ Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * f ω
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) :=
    fun x ω ↦ (innerSL ℝ ω).smulRight
      (Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * (Complex.I * f ω))
  have hF_int : Integrable (F x₀) volume :=
    hfi.norm.mono' ((continuous_fourierPhase x₀).aestronglyMeasurable.mul hfm)
      (.of_forall fun ω ↦ by simp [F])
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume := by
    have hsum : F' x₀ = fun ω ↦ ∑ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
        ((ω j : ℂ) * (Complex.exp (Complex.I * (⟪ω, x₀⟫_ℝ : ℂ)) * (Complex.I * f ω))) := by
      ext ω v
      simp only [F', FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        PiLp.proj_apply, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    refine Finset.univ.aestronglyMeasurable_fun_sum fun j _ ↦ ?_
    exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) ℂ
      (EuclideanSpace.proj (𝕜 := ℝ) j)).continuous.comp_aestronglyMeasurable
      (((Complex.continuous_ofReal.comp
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable).mul
        ((continuous_fourierPhase x₀).aestronglyMeasurable.mul (hfm.const_mul Complex.I)))
  have h_bound : ∀ᵐ ω ∂volume, ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin d))),
      ‖F' x ω‖ ≤ ‖ω‖ * ‖f ω‖ := .of_forall fun ω x _ ↦ by
    dsimp only [F']
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_mul,
      norm_cexp_I_mul_ofReal, one_mul, norm_mul, Complex.norm_I, one_mul]
  have h_diff : ∀ᵐ ω ∂volume, ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin d))),
      HasFDerivAt (F · ω) (F' x ω) x := .of_forall fun ω x _ ↦ by
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ := (innerSL ℝ ω).smulRight Complex.I
    let M : ℂ →L[ℝ] ℂ := ((1 : ℂ →L[ℂ] ℂ).smulRight (f ω)).restrictScalars ℝ
    have hL_eq : (fun y ↦ Complex.I * (⟪ω, y⟫_ℝ : ℂ)) = L := by
      ext y; simp [L, ContinuousLinearMap.smulRight_apply, Complex.real_smul, mul_comm]
    have hcomp := M.hasFDerivAt.comp x
      (((Complex.hasDerivAt_exp (L x)).hasFDerivAt.restrictScalars ℝ).comp x L.hasFDerivAt)
    have hF_eq : (F · ω) = fun y ↦ M (Complex.exp (L y)) := by
      ext y; simp [F, M, ← hL_eq, ContinuousLinearMap.smulRight_apply]
    rw [hF_eq]
    refine hcomp.congr_fderiv ?_
    ext v
    have hLx : L x = Complex.I * (⟪ω, x⟫_ℝ : ℂ) := (congrFun hL_eq x).symm
    rw [hLx]
    simp [F', L, M, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
    ring
  have hmain : HasFDerivAt (barronEvalComplex f) (∫ ω, F' x₀ ω) x₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
      (.of_forall fun x ↦ (continuous_fourierPhase x).aestronglyMeasurable.mul hfm)
      hF_int hF'_meas h_bound hf1 h_diff
  have hint_F' : Integrable (F' x₀) volume :=
    hf1.mono' hF'_meas (h_bound.mono fun ω hω ↦ hω x₀ (mem_univ x₀))
  have heq : (∫ ω, F' x₀ ω) = ∑ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
      (barronEvalComplex (fun ω ↦ Complex.I * (ω j : ℂ) * f ω) x₀) := by
    ext v
    rw [ContinuousLinearMap.integral_apply hint_F' v, FunLike.coe_sum, Finset.sum_apply]
    have hcoord_int : ∀ j : Fin d, Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦
        (v j : ℂ) * (Complex.exp (Complex.I * (⟪ω, x₀⟫_ℝ : ℂ)) *
          (Complex.I * (ω j : ℂ) * f ω))) volume := fun j ↦ by
      refine (hf1.const_mul ‖v j‖).mono' (((continuous_fourierPhase x₀).aestronglyMeasurable.mul
        (((continuous_const.mul (Complex.continuous_ofReal.comp
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).aestronglyMeasurable).mul hfm)).const_mul
          (v j : ℂ)) (.of_forall fun ω ↦ ?_)
      simp only [norm_mul, Complex.norm_real, norm_cexp_I_mul_ofReal, one_mul, Complex.norm_I]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le ω j) (norm_nonneg (f ω))) (norm_nonneg _)
    have hpt : ∀ ω : EuclideanSpace ℝ (Fin d), F' x₀ ω v =
        ∑ j : Fin d, (v j : ℂ) * (Complex.exp (Complex.I * (⟪ω, x₀⟫_ℝ : ℂ)) *
          (Complex.I * (ω j : ℂ) * f ω)) := fun ω ↦ by
      simp only [F', ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun j _ ↦ hcoord_int j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    simp [ContinuousLinearMap.smulRight_apply, barronEvalComplex, Complex.real_smul]
  rwa [heq] at hmain

private theorem contDiff_barronEvalComplex_of_weight :
    ∀ (k : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℂ},
      AEStronglyMeasurable f volume →
      Integrable (fun ω ↦ barronWeight (k : ℝ) ω * ‖f ω‖) volume →
      ContDiff ℝ (k : ℕ∞) (barronEvalComplex f)
  | 0, f, hfm, hfi => by
    rw [Nat.cast_zero] at hfi
    exact contDiff_zero.mpr (continuous_barronEvalComplex hfm
      (hfi.mono' hfm (.of_forall fun ω ↦ by simp [barronWeight_zero_exp])))
  | k + 1, f, hfm, hfi => by
    have hk1 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hfi0 : Integrable f volume := hfi.mono' hfm (.of_forall fun ω ↦ by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (one_le_barronWeight hk1 ω) (norm_nonneg (f ω)))
    have hfi1 : Integrable (fun ω ↦ ‖ω‖ * ‖f ω‖) volume :=
      integrable_mul_norm_of_le_barronWeight hfm hfi continuous_norm norm_nonneg fun ω ↦
        (norm_le_l1Norm ω).trans (l1Norm_le_barronWeight (by exact_mod_cast Nat.le_add_left 1 k) ω)
    have hcoord_cd : ∀ j : Fin d,
        ContDiff ℝ (k : ℕ∞) (barronEvalComplex (fun ω ↦ Complex.I * (ω j : ℂ) * f ω)) := fun j ↦ by
      have hfjm : AEStronglyMeasurable
          (fun ω : EuclideanSpace ℝ (Fin d) ↦ Complex.I * (ω j : ℂ) * f ω) volume :=
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).aestronglyMeasurable).mul hfm
      have hfji : Integrable (fun ω ↦ barronWeight (k : ℝ) ω *
          ‖Complex.I * (ω j : ℂ) * f ω‖) volume := by
        refine hfi.mono' ((continuous_barronWeight (k : ℝ)).aestronglyMeasurable.mul hfjm.norm)
          (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (barronWeight_nonneg _ ω) (norm_nonneg _)), norm_mul,
          norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
        have hw : barronWeight (k : ℝ) ω * |ω j| ≤ barronWeight ((k + 1 : ℕ) : ℝ) ω :=
          (mul_le_mul_of_nonneg_left (abs_coord_le_l1Norm ω j) (barronWeight_nonneg _ ω)).trans
            ((barronWeight_mul_l1Norm_le (k : ℝ) ω).trans_eq (by push_cast; rfl))
        exact mul_le_mul_of_nonneg_right hw (norm_nonneg (f ω))
      exact contDiff_barronEvalComplex_of_weight k hfjm hfji
    change ContDiff ℝ ((k : WithTop ℕ∞) + 1) (barronEvalComplex f)
    rw [contDiff_succ_iff_hasFDerivAt]
    exact ⟨fun x ↦ ∑ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
        (barronEvalComplex (fun ω ↦ Complex.I * (ω j : ℂ) * f ω) x),
      ContDiff.sum fun j _ ↦ ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) ℂ
        (EuclideanSpace.proj (𝕜 := ℝ) j)).contDiff).comp (hcoord_cd j),
      hasFDerivAt_barronEvalComplex hfm hfi0 hfi1⟩

/-- Global $C^k(\mathbb{R}^d)$ smoothness of the Fourier synthesis `barronEval f` whenever
$(k : \mathbb{R}) \le s$ and `IsBarronDensityOn Ω s u f`. -/
theorem contDiff_barronEval {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} {k : ℕ}
    (hks : (k : ℝ) ≤ s) {u : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBarronDensityOn Ω s u f) : ContDiff ℝ (k : ℕ∞) (barronEval f) :=
  Complex.reCLM.contDiff.comp (contDiff_barronEvalComplex_of_weight k hf.1
    (integrable_mul_norm_of_le_barronWeight hf.1 hf.2.1 (continuous_barronWeight (k : ℝ))
      (barronWeight_nonneg _) (barronWeight_mono hks)))

private theorem hasFDerivAt_barronEval {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : 1 ≤ s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBarronDensityOn Ω s u f) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (barronEval f)
      (Complex.reCLM.comp (∑ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
        (barronEvalComplex (fun ω ↦ Complex.I * (ω j : ℂ) * f ω) x))) x :=
  Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_barronEvalComplex hf.1
    (hf.integrable_density (by linarith))
    (integrable_mul_norm_of_le_barronWeight hf.1 hf.2.1 continuous_norm norm_nonneg
      fun ω ↦ (norm_le_l1Norm ω).trans (l1Norm_le_barronWeight hs ω)) x)

/-- Coordinate formula for the classical gradient of `barronEval f` when $1 \le s$. -/
theorem gradient_barronEval_apply {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : 1 ≤ s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBarronDensityOn Ω s u f) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ∇ (barronEval f) x j = barronEval (fun ω ↦ Complex.I * (ω j : ℂ) * f ω) x := by
  have hinner : ⟪∇ (barronEval f) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      fderiv ℝ (barronEval f) x (EuclideanSpace.single j (1 : ℝ)) := inner_gradient_left
  rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at hinner
  rw [hinner, (hasFDerivAt_barronEval hs hf x).fderiv]
  simp [ContinuousLinearMap.smulRight_apply, PiLp.single_apply, barronEval, barronEvalComplex]

/-- Membership in the vector-valued Barron space $\mathcal{B}^s(\Omega; \mathbb{R}^d)$. -/
def MemVecBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : Fin d, MemBarron Ω s (fun x ↦ u x j)

@[simp] theorem memVecBarron_iff (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    MemVecBarron Ω s u ↔ ∀ j : Fin d, MemBarron Ω s (fun x ↦ u x j) := by rfl

/-- Vector Barron norm
$\|\boldsymbol{u}\|_{\mathcal{B}^s(\Omega; \mathbb{R}^d)} =
(\sum_{j=1}^d \|u_j\|_{\mathcal{B}^s(\Omega)}^2)^{1/2}$. -/
def vecBarronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (∑ j : Fin d, barronNorm Ω s (fun x ↦ u x j) ^ 2)

theorem vecBarronNorm_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    vecBarronNorm Ω s u = Real.sqrt (∑ j : Fin d, barronNorm Ω s (fun x ↦ u x j) ^ 2) := by rfl

/-- Shorthand $\mathcal{B}(\Omega; \mathbb{R}^d) := \mathcal{B}^3(\Omega; \mathbb{R}^d)$. -/
abbrev MemVecBarron3 (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop := MemVecBarron Ω 3 u

/-- Shorthand $\|\boldsymbol{u}\|_{\mathcal{B}(\Omega; \mathbb{R}^d)} :=
\|\boldsymbol{u}\|_{\mathcal{B}^3(\Omega; \mathbb{R}^d)}$. -/
abbrev vecBarronNorm3 (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ := vecBarronNorm Ω 3 u

/-- The vector Barron norm is always nonnegative. -/
theorem vecBarronNorm_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : 0 ≤ vecBarronNorm Ω s u :=
  Real.sqrt_nonneg _

/-- Squared vector Barron norm identity
$\|\boldsymbol{u}\|_{\mathcal{B}^s(\Omega; \mathbb{R}^d)}^2 =
\sum_{j=1}^d \|u_j\|_{\mathcal{B}^s(\Omega)}^2$. -/
theorem vecBarronNorm_sq (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    vecBarronNorm Ω s u ^ 2 = ∑ j : Fin d, barronNorm Ω s (fun x ↦ u x j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Every coordinate Barron norm $\|u_j\|_{\mathcal{B}^s(\Omega)}$ is bounded by
`vecBarronNorm Ω s u`. -/
theorem barronNorm_coord_le_vecBarronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    barronNorm Ω s (fun x ↦ u x j) ≤ vecBarronNorm Ω s u := by
  refine le_of_sq_le_sq ?_ (vecBarronNorm_nonneg Ω s u)
  rw [vecBarronNorm_sq]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (barronNorm Ω s fun x ↦ u x i))
    (Finset.mem_univ j)

private theorem isBarronDensityOn_gradient_coord {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    (hs : 0 ≤ s) {u : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBarronDensityOn (Ω : Set (EuclideanSpace ℝ (Fin d))) (s + 1) u f) (j : Fin d) :
    IsBarronDensityOn (Ω : Set (EuclideanSpace ℝ (Fin d))) s (fun x ↦ ∇ u x j)
      (fun ω ↦ Complex.I * (ω j : ℂ) * f ω) := by
  have hs1 : 1 ≤ s + 1 := by linarith
  have hfjm : AEStronglyMeasurable
      (fun ω : EuclideanSpace ℝ (Fin d) ↦ Complex.I * (ω j : ℂ) * f ω) volume :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).aestronglyMeasurable).mul hf.1
  have hfji : Integrable (fun ω ↦ barronWeight s ω *
      ‖Complex.I * (ω j : ℂ) * f ω‖) volume := by
    refine hf.2.1.mono' ((continuous_barronWeight s).aestronglyMeasurable.mul hfjm.norm)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (barronWeight_nonneg s ω) (norm_nonneg _)),
      norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (abs_coord_le_l1Norm ω j) (barronWeight_nonneg s ω)).trans
        (barronWeight_mul_l1Norm_le s ω)) (norm_nonneg (f ω))
  refine ⟨hfjm, hfji, fun x hx ↦ ?_⟩
  have hf1 : Integrable (fun ω ↦ ‖ω‖ * ‖f ω‖) volume :=
    integrable_mul_norm_of_le_barronWeight hf.1 hf.2.1 continuous_norm norm_nonneg
      fun ω ↦ (norm_le_l1Norm ω).trans (l1Norm_le_barronWeight hs1 ω)
  have hG := hasFDerivAt_barronEvalComplex hf.1 (hf.integrable_density (by linarith)) hf1 x
  have heqC : (fun y ↦ (u y : ℂ)) =ᶠ[𝓝 x] barronEvalComplex f :=
    Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) hf.2.2
  have heqR : u =ᶠ[𝓝 x] barronEval f :=
    Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦ (hf.barronEval_eq hy).symm
  have hu_fd := (hasFDerivAt_barronEval hs1 hf x).congr_of_eventuallyEq heqR
  have heqL := (Complex.ofRealCLM.hasFDerivAt.comp x hu_fd).unique (hG.congr_of_eventuallyEq heqC)
  dsimp only
  rw [heqR.gradient_eq, gradient_barronEval_apply hs1 hf x j]
  have heval := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ ↦
    L (EuclideanSpace.single j (1 : ℝ))) heqL
  simpa [FunLike.coe_sum, ContinuousLinearMap.smulRight_apply, PiLp.single_apply,
    barronEval, barronEvalComplex] using heval

/-- Gradient Barron-norm bound on an open domain $\Omega \subseteq \mathbb{R}^d$: for $s \ge 0$ and
$u \in \mathcal{B}^{s+1}(\Omega)$, one has $\nabla u \in \mathcal{B}^s(\Omega; \mathbb{R}^d)$ and
$\|\nabla u\|_{\mathcal{B}^s(\Omega; \mathbb{R}^d)} \le \|u\|_{\mathcal{B}^{s+1}(\Omega)}$. -/
theorem memVecBarron_gradient_of_memBarron_add_one {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    (hs : 0 ≤ s) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) (s + 1) u) :
    MemVecBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) s (∇ u) ∧
      vecBarronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) s (∇ u) ≤
        barronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) (s + 1) u := by
  refine ⟨fun j ↦ ⟨_, isBarronDensityOn_gradient_coord hs hu.choose_spec j⟩,
    le_of_forall_pos_lt_add fun η hη ↦ ?_⟩
  obtain ⟨f, hf, hfu⟩ := exists_isBarronDensityOn_lt hη hu
  have hfj := fun j : Fin d ↦ isBarronDensityOn_gradient_coord hs hf j
  have hcoord : ∀ j : Fin d,
      barronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) s (fun x ↦ ∇ u x j) ≤
        ∫ ω, barronWeight s ω * |ω j| * ‖f ω‖ := fun j ↦
    (barronNorm_le_of_isBarronDensityOn (hfj j)).trans_eq (integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_assoc]))
  have hint_j : ∀ j : Fin d,
      Integrable (fun ω ↦ barronWeight s ω * |ω j| * ‖f ω‖) volume := fun j ↦
    (hfj j).2.1.congr (.of_forall fun ω ↦ by
      dsimp only
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_assoc])
  have hsum_nonneg : 0 ≤ ∑ j : Fin d, ∫ ω, barronWeight s ω * |ω j| * ‖f ω‖ :=
    Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦
      mul_nonneg (mul_nonneg (barronWeight_nonneg s ω) (abs_nonneg (ω j))) (norm_nonneg (f ω))
  have hsq : vecBarronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) s (∇ u) ^ 2 ≤
      (∫ ω, barronWeight (s + 1) ω * ‖f ω‖) ^ 2 := by
    rw [vecBarronNorm_sq]
    calc ∑ j : Fin d, barronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) s (fun x ↦ ∇ u x j) ^ 2
        ≤ ∑ j : Fin d, (∫ ω, barronWeight s ω * |ω j| * ‖f ω‖) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (barronNorm_nonneg _ s _) (hcoord j) 2
      _ ≤ (∑ j : Fin d, ∫ ω, barronWeight s ω * |ω j| * ‖f ω‖) ^ 2 :=
          sum_sq_le_sq_sum_of_nonneg Finset.univ fun j _ ↦ integral_nonneg fun ω ↦
            mul_nonneg (mul_nonneg (barronWeight_nonneg s ω) (abs_nonneg (ω j))) (norm_nonneg _)
      _ ≤ (∫ ω, barronWeight (s + 1) ω * ‖f ω‖) ^ 2 := by
          refine pow_le_pow_left₀ hsum_nonneg ?_ 2
          rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
          refine integral_mono (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j) hf.2.1
            fun ω ↦ ?_
          simp only [← Finset.sum_mul, ← Finset.mul_sum, ← l1Norm_def]
          exact mul_le_mul_of_nonneg_right (barronWeight_mul_l1Norm_le s ω) (norm_nonneg (f ω))
  exact (le_of_sq_le_sq hsq
    (integral_nonneg fun ω ↦ mul_nonneg (barronWeight_nonneg _ ω) (norm_nonneg (f ω)))).trans_lt hfu

end VectorBarronAndDifferentiation

/-! ### Section 4: Laplacian Identity, Automatic $L^\infty$ PDE Bounds, and $H^1$ Embeddings -/

section LaplacianBoundsAndSobolev

variable {d : ℕ}

private theorem contDiff_one_fderiv_barronEval {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    (hs : 2 ≤ s) {u : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBarronDensityOn Ω s u f) : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ (barronEval f)) := by
  have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (barronEval f) :=
    contDiff_barronEval (k := 2) (by exact_mod_cast hs) hf
  obtain ⟨f', hf'cd, hf'hd⟩ := contDiff_succ_iff_hasFDerivAt.mp h2
  rwa [funext fun y ↦ (hf'hd y).fderiv]

/-- Explicit Fourier representation of the Laplacian $\Delta(\mathrm{barronEval}\ f)(x)$ when
$2 \le s$. -/
theorem laplacian_barronEval_eq {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : 2 ≤ s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBarronDensityOn Ω s u f) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (barronEval f) x =
      (∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * (-(‖ω‖ ^ 2 : ℂ) * f ω)).re := by
  have hcd1_fd := contDiff_one_fderiv_barronEval hs hf
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (f := barronEval f)
    (EuclideanSpace.basisFun (Fin d) ℝ)) x]
  have hterm : ∀ j : Fin d, iteratedFDeriv ℝ 2 (barronEval f) x
      ![EuclideanSpace.basisFun (Fin d) ℝ j, EuclideanSpace.basisFun (Fin d) ℝ j] =
        (∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * (-((ω j : ℂ) ^ 2) * f ω)).re := fun j ↦ by
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
    have hbj : EuclideanSpace.basisFun (Fin d) ℝ j = ej := by
      simp [ej, EuclideanSpace.basisFun_apply]
    rw [hbj, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have happ : HasFDerivAt (fun y ↦ fderiv ℝ (barronEval f) y ej)
        ((ContinuousLinearMap.apply ℝ ℝ ej).comp (fderiv ℝ (fderiv ℝ (barronEval f)) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp x
        (hcd1_fd.differentiable one_ne_zero x).hasFDerivAt
    have happ_eq : fderiv ℝ (fderiv ℝ (barronEval f)) x ej ej =
        fderiv ℝ (fun y ↦ fderiv ℝ (barronEval f) y ej) x ej :=
      (ContinuousLinearMap.ext_iff.mp happ.fderiv ej).symm
    have heq_fn : (fun y ↦ fderiv ℝ (barronEval f) y ej) =
        barronEval (fun ω ↦ Complex.I * (ω j : ℂ) * f ω) := funext fun y ↦ by
      have h1 : ⟪∇ (barronEval f) y, ej⟫_ℝ = fderiv ℝ (barronEval f) y ej := inner_gradient_left
      rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at h1
      rw [← h1, gradient_barronEval_apply (by linarith) hf y j]
    have hfj_dens : IsBarronDensityOn ∅ 1 (fun _ ↦ 0) (fun ω ↦ Complex.I * (ω j : ℂ) * f ω) := by
      have hfjm : AEStronglyMeasurable
          (fun ω : EuclideanSpace ℝ (Fin d) ↦ Complex.I * (ω j : ℂ) * f ω) volume :=
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).aestronglyMeasurable).mul hf.1
      refine ⟨hfjm, hf.2.1.mono' ((continuous_barronWeight 1).aestronglyMeasurable.mul hfjm.norm)
        (.of_forall fun ω ↦ ?_), fun _ hx ↦ hx.elim⟩
      rw [Real.norm_of_nonneg (mul_nonneg (barronWeight_nonneg 1 ω) (norm_nonneg _)), norm_mul,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (((mul_le_mul_of_nonneg_left (abs_coord_le_l1Norm ω j) (barronWeight_nonneg 1 ω)).trans
          (barronWeight_mul_l1Norm_le 1 ω)).trans (barronWeight_mono (by linarith) ω))
        (norm_nonneg (f ω))
    have h2 : ⟪∇ (barronEval (fun ω ↦ Complex.I * (ω j : ℂ) * f ω)) x, ej⟫_ℝ =
        fderiv ℝ (barronEval (fun ω ↦ Complex.I * (ω j : ℂ) * f ω)) x ej := inner_gradient_left
    rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at h2
    rw [happ_eq, heq_fn, ← h2, gradient_barronEval_apply le_rfl hfj_dens x j, barronEval_def]
    congr 1
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    have hI2 : Complex.I * (ω j : ℂ) * (Complex.I * (ω j : ℂ) * f ω) = -((ω j : ℂ) ^ 2) * f ω :=
      calc Complex.I * (ω j : ℂ) * (Complex.I * (ω j : ℂ) * f ω)
          = (Complex.I * Complex.I) * ((ω j : ℂ) ^ 2 * f ω) := by ring
        _ = -((ω j : ℂ) ^ 2) * f ω := by rw [Complex.I_mul_I]; ring
    rw [hI2]
  simp_rw [hterm, ← Complex.re_sum]
  have hint_sq : ∀ j : Fin d, Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * (-((ω j : ℂ) ^ 2) * f ω)) volume := fun j ↦ by
    refine hf.2.1.mono' ((continuous_fourierPhase x).aestronglyMeasurable.mul
      ((((Complex.continuous_ofReal.comp
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).pow 2).neg).aestronglyMeasurable.mul hf.1))
      (.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_cexp_I_mul_ofReal, one_mul, norm_mul, norm_neg, norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le ω j) 2).trans
        (sq_norm_le_barronWeight hs ω)) (norm_nonneg (f ω))
  congr 1
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_sq j]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum]
  congr 1
  have hsum : (∑ j : Fin d, -((ω j : ℂ) ^ 2) * f ω) = -(∑ j : Fin d, (ω j : ℂ) ^ 2) * f ω := by
    rw [← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]
  rw [hsum, ← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum]
  simp [Complex.ofReal_pow]

/-- Uniform $L^\infty$ bound $|u(x)| \le \|u\|_{\mathcal{B}^s(\Omega)}$ for $s \ge 0$ and
$x \in \Omega$. -/
theorem abs_apply_le_barronNorm {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : 0 ≤ s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemBarron Ω s u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) : |u x| ≤ barronNorm Ω s u := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  obtain ⟨f, hf, hfu⟩ := exists_isBarronDensityOn_lt hη hu
  have h1 : |u x| ≤ ∫ ω, barronWeight s ω * ‖f ω‖ := by
    rw [← hf.barronEval_eq hx, barronEval_def]
    exact (abs_re_integral_fourier_mul_le x f).trans
      (integral_mono (hf.integrable_density hs).norm hf.2.1 fun ω ↦ by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (one_le_barronWeight hs ω) (norm_nonneg (f ω)))
  exact h1.trans_lt hfu

/-- Uniform $L^\infty$ bound $|u(x)| \le \|u\|_{\mathcal{B}^s(\Omega)}$ on $\overline{\Omega}$ when
$s \ge 0$ and $u$ is continuous on $\overline{\Omega}$. -/
theorem abs_apply_le_barronNorm_of_mem_closure {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    (hs : 0 ≤ s) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hcont : ContinuousOn u (closure Ω))
    (hu : MemBarron Ω s u) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    |u x| ≤ barronNorm Ω s u := by
  rw [← barronNorm_closure_eq hs hcont]
  exact abs_apply_le_barronNorm hs (hu.closure hs hcont) hx

private theorem norm_gradient_barronEval_le {Ω : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    (hs : 1 ≤ s) {u : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBarronDensityOn Ω s u f) (x : EuclideanSpace ℝ (Fin d)) :
    ‖∇ (barronEval f) x‖ ≤ ∫ ω, barronWeight s ω * ‖f ω‖ := by
  have hint_j : ∀ j : Fin d, Integrable (fun ω ↦ |ω j| * ‖f ω‖) volume := fun j ↦
    integrable_mul_norm_of_le_barronWeight hf.1 hf.2.1
      (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous) (fun ω ↦ abs_nonneg (ω j))
      (fun ω ↦ (abs_coord_le_l1Norm ω j).trans (l1Norm_le_barronWeight hs ω))
  have hcoord : ∀ j : Fin d, |∇ (barronEval f) x j| ≤ ∫ ω, |ω j| * ‖f ω‖ := fun j ↦ by
    rw [gradient_barronEval_apply hs hf x j, barronEval_def]
    refine (abs_re_integral_fourier_mul_le x _).trans_eq (integral_congr_ae (.of_forall fun ω ↦ ?_))
    dsimp only
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine le_of_sq_le_sq ?_
    (integral_nonneg fun ω ↦ mul_nonneg (barronWeight_nonneg s ω) (norm_nonneg (f ω)))
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsum_nonneg : 0 ≤ ∑ j : Fin d, ∫ ω, |ω j| * ‖f ω‖ :=
    Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
  calc ∑ j : Fin d, (∇ (barronEval f) x j) ^ 2
      = ∑ j : Fin d, |∇ (barronEval f) x j| ^ 2 := by simp only [sq_abs]
    _ ≤ ∑ j : Fin d, (∫ ω, |ω j| * ‖f ω‖) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
    _ ≤ (∑ j : Fin d, ∫ ω, |ω j| * ‖f ω‖) ^ 2 :=
        sum_sq_le_sq_sum_of_nonneg Finset.univ fun j _ ↦
          integral_nonneg fun ω ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
    _ ≤ (∫ ω, barronWeight s ω * ‖f ω‖) ^ 2 := by
        refine pow_le_pow_left₀ hsum_nonneg ?_ 2
        rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
        refine integral_mono (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j) hf.2.1
          fun ω ↦ ?_
        rw [← Finset.sum_mul, ← l1Norm_def]
        exact mul_le_mul_of_nonneg_right (l1Norm_le_barronWeight hs ω) (norm_nonneg (f ω))

/-- Uniform gradient bound $\|\nabla u(x)\|_2 \le \|u\|_{\mathcal{B}^s(\Omega)}$ on
$\overline{\Omega}$ when $\Omega$ is open, $1 \le s$, $u \in \mathcal{B}^s(\Omega)$, and $\nabla u$
is continuous on $\overline{\Omega}$. -/
theorem norm_gradient_le_barronNorm_of_mem_closure {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    (hs : 1 ≤ s) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgrad_cont : ContinuousOn (∇ u) (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : MemBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) s u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ‖∇ u x‖ ≤ barronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) s u := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  obtain ⟨f, hf, hfu⟩ := exists_isBarronDensityOn_lt hη hu
  have hcd1 : ContDiff ℝ (1 : ℕ∞) (barronEval f) :=
    contDiff_barronEval (k := 1) (by exact_mod_cast hs) hf
  have hgrad_eval_cont : Continuous (∇ (barronEval f)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hcd1.continuous_fderiv one_ne_zero)
  have _ : (𝓝[(Ω : Set (EuclideanSpace ℝ (Fin d)))] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hx
  have h1 : Tendsto (∇ u) (𝓝[(Ω : Set (EuclideanSpace ℝ (Fin d)))] x) (𝓝 (∇ u x)) :=
    ((hgrad_cont x hx).mono subset_closure).tendsto
  have h2 : Tendsto (∇ (barronEval f)) (𝓝[(Ω : Set (EuclideanSpace ℝ (Fin d)))] x)
      (𝓝 (∇ (barronEval f) x)) := hgrad_eval_cont.continuousAt.continuousWithinAt.tendsto
  have heq_on : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∇ (barronEval f) y = ∇ u y :=
    fun y hy ↦ (Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hy)
      fun z hz ↦ hf.barronEval_eq hz).gradient_eq
  rw [tendsto_nhds_unique h1 (h2.congr' (eventually_nhdsWithin_of_forall heq_on))]
  exact (norm_gradient_barronEval_le hs hf x).trans_lt hfu

/-- Normal-derivative bound $|\langle \nabla u(x), \nu \rangle| \le \|u\|_{\mathcal{B}^4(\Omega)}$
for $x \in \overline{\Omega}$ and $\|\nu\|_2 \le 1$ when $u \in \mathcal{B}^4(\Omega)$ has
continuous gradient on $\overline{\Omega}$. -/
theorem abs_inner_gradient_le_barronNorm_four_of_mem_closure {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgrad_cont : ContinuousOn (∇ u) (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : MemBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    {x ν : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hν : ‖ν‖ ≤ 1) :
    |⟪∇ u x, ν⟫_ℝ| ≤ barronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) 4 u :=
  calc |⟪∇ u x, ν⟫_ℝ| ≤ ‖∇ u x‖ * ‖ν‖ := abs_real_inner_le_norm (∇ u x) ν
    _ ≤ ‖∇ u x‖ * 1 := mul_le_mul_of_nonneg_left hν (norm_nonneg _)
    _ = ‖∇ u x‖ := mul_one _
    _ ≤ barronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) 4 u :=
        norm_gradient_le_barronNorm_of_mem_closure (by norm_num) hgrad_cont hu hx

/-- Uniform Poisson source bound $|-\Delta u(x)| \le \|u\|_{\mathcal{B}^s(\Omega)}$ on an open
domain $\Omega$ for $2 \le s$ (in particular $s = 4$). -/
theorem abs_neg_laplacian_le_barronNorm {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    (hs : 2 ≤ s) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) s u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    |-Δ u x| ≤ barronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) s u := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  obtain ⟨f, hf, hfu⟩ := exists_isBarronDensityOn_lt hη hu
  have heq : u =ᶠ[𝓝 x] barronEval f :=
    Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦ (hf.barronEval_eq hy).symm
  rw [abs_neg, (InnerProductSpace.laplacian_congr_nhds heq).self_of_nhds,
    laplacian_barronEval_eq hs hf x]
  have hint := integrable_mul_norm_of_le_barronWeight hf.1 hf.2.1 (g := fun ω ↦ ‖ω‖ ^ 2)
    (continuous_norm.pow 2) (fun ω ↦ sq_nonneg ‖ω‖) (sq_norm_le_barronWeight hs)
  have hle : |(∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * (-(‖ω‖ ^ 2 : ℂ) * f ω)).re| ≤
      ∫ ω, barronWeight s ω * ‖f ω‖ := by
    refine (abs_re_integral_fourier_mul_le x _).trans ?_
    have heq_n : (∫ ω, ‖-(‖ω‖ ^ 2 : ℂ) * f ω‖) = ∫ ω, ‖ω‖ ^ 2 * ‖f ω‖ :=
      integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    rw [heq_n]
    exact integral_mono hint hf.2.1 fun ω ↦
      mul_le_mul_of_nonneg_right (sq_norm_le_barronWeight hs ω) (norm_nonneg (f ω))
  exact hle.trans_lt hfu

/-- Uniform Yukawa/Neumann source bound $|-\Delta u(x) + u(x)| \le \|u\|_{\mathcal{B}^s(\Omega)}$
on an open domain $\Omega$ for $2 \le s$ (in particular $s = 4$). -/
theorem abs_neg_laplacian_add_self_le_barronNorm {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    (hs : 2 ≤ s) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) s u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    |-Δ u x + u x| ≤ barronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) s u := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  obtain ⟨f, hf, hfu⟩ := exists_isBarronDensityOn_lt hη hu
  have hw_le : ∀ ω : EuclideanSpace ℝ (Fin d), 1 + ‖ω‖ ^ 2 ≤ barronWeight s ω := fun ω ↦ by
    have h1 : ‖ω‖ ^ 2 ≤ l1Norm ω ^ 2 := pow_le_pow_left₀ (norm_nonneg ω) (norm_le_l1Norm ω) 2
    have h2 : 1 + l1Norm ω ^ 2 ≤ (1 + l1Norm ω) ^ 2 := by nlinarith [l1Norm_nonneg ω]
    have h3 : (1 + l1Norm ω) ^ 2 = barronWeight 2 ω := by
      rw [barronWeight_def, ← Real.rpow_natCast]; norm_num
    exact (by linarith : 1 + ‖ω‖ ^ 2 ≤ barronWeight 2 ω).trans (barronWeight_mono hs ω)
  have heq : u =ᶠ[𝓝 x] barronEval f :=
    Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦ (hf.barronEval_eq hy).symm
  let glap : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun ω ↦ Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * (-(‖ω‖ ^ 2 : ℂ) * f ω)
  have hint_lap : Integrable glap volume := by
    refine hf.2.1.mono' ((continuous_fourierPhase x).aestronglyMeasurable.mul
      ((((Complex.continuous_ofReal.comp continuous_norm).pow 2).neg
        |>.aestronglyMeasurable).mul hf.1)) (.of_forall fun ω ↦ ?_)
    dsimp only [glap]
    rw [norm_mul, norm_cexp_I_mul_ofReal, one_mul, norm_mul, norm_neg, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (sq_norm_le_barronWeight hs ω) (norm_nonneg (f ω))
  have hint_sum := integrable_mul_norm_of_le_barronWeight hf.1 hf.2.1 (g := fun ω ↦ 1 + ‖ω‖ ^ 2)
    (continuous_const.add (continuous_norm.pow 2)) (fun ω ↦ by positivity) hw_le
  have hint_u := hf.integrable_exp_mul (by linarith) x
  have hcomb : -Δ u x + u x =
      (∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * (((1 + ‖ω‖ ^ 2 : ℝ) : ℂ) * f ω)).re := by
    rw [(InnerProductSpace.laplacian_congr_nhds heq).self_of_nhds,
      laplacian_barronEval_eq hs hf x, ← hf.barronEval_eq hx, barronEval_def]
    change -(∫ ω, glap ω).re + _ = _
    rw [← Complex.neg_re, ← Complex.add_re, ← integral_neg,
      ← integral_add (show Integrable (fun a ↦ -glap a) volume from hint_lap.neg) hint_u]
    congr 1
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only [glap]; push_cast; ring)
  rw [hcomb]
  have hle : |(∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) *
        (((1 + ‖ω‖ ^ 2 : ℝ) : ℂ) * f ω)).re| ≤ ∫ ω, barronWeight s ω * ‖f ω‖ := by
    refine (abs_re_integral_fourier_mul_le x _).trans ?_
    have heq_n : (∫ ω, ‖((1 + ‖ω‖ ^ 2 : ℝ) : ℂ) * f ω‖) = ∫ ω, (1 + ‖ω‖ ^ 2) * ‖f ω‖ :=
      integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)])
    rw [heq_n]
    exact integral_mono hint_sum hf.2.1 fun ω ↦
      mul_le_mul_of_nonneg_right (hw_le ω) (norm_nonneg (f ω))
  exact hle.trans_lt hfu

/-- Canonical scalar $H^1(\Omega) = W^{1,2}(\Omega)$ embedding of $u \in \mathcal{B}^s(\Omega)$ on
a bounded open domain $\Omega$ for $1 \le s$. -/
def w1pOfMemBarron {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {s : ℝ} (hs : 1 ≤ s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) s u) : TauCeti.W1p volume Ω 2 :=
  TauCeti.Wkp.firstOrder 0 (ShallowNetwork.ofContDiffWkp hΩ 2
    (contDiff_barronEval (k := 1) (by exact_mod_cast hs) hu.choose_spec))

/-- The $L^2(\Omega)$ value of `w1pOfMemBarron hΩ hs hu` agrees a.e. on $\Omega$ with $u$. -/
theorem w1pOfMemBarron_value_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {s : ℝ} (hs : 1 ≤ s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) s u) :
    (TauCeti.W1p.value (w1pOfMemBarron hΩ hs hu) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] u := by
  rw [w1pOfMemBarron, TauCeti.Wkp.value_firstOrder 0]
  filter_upwards [ShallowNetwork.ofContDiffWkp_value_ae (p := 2) hΩ
      (contDiff_barronEval (k := 1) (by exact_mod_cast hs) hu.choose_spec),
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  exact hx.trans (hu.choose_spec.barronEval_eq hxΩ)

/-- Uniqueness of `w1pOfMemBarron hΩ hs hu` from its a.e. value on $\Omega$ (hence independent of
the representing density $f$). -/
theorem eq_w1pOfMemBarron_of_value_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {s : ℝ} (hs : 1 ≤ s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) s u) {U : TauCeti.W1p volume Ω 2}
    (hU : (TauCeti.W1p.value U : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] u) :
    U = w1pOfMemBarron hΩ hs hu :=
  TauCeti.W1p.ext_value (Lp.ext (hU.trans (w1pOfMemBarron_value_ae hΩ hs hu).symm))

/-- The weak gradient of `w1pOfMemBarron hΩ hs hu` agrees a.e. on $\Omega$ with the classical
gradient $\nabla u$. -/
theorem w1pOfMemBarron_gradient_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {s : ℝ} (hs : 1 ≤ s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) s u) :
    (TauCeti.W1p.gradient (w1pOfMemBarron hΩ hs hu) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ∇ u := by
  let w : TauCeti.Wkp volume Ω 2 1 := ShallowNetwork.ofContDiffWkp hΩ 2
    (contDiff_barronEval (k := 1) (by exact_mod_cast hs) hu.choose_spec)
  have hgw : (TauCeti.Wkp.iteratedGradient 0 w :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ∇ (barronEval hu.choose) := by
    simpa only [TauCeti.iteratedGradientChain_zero] using
      TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 w
        (contDiff_barronEval (k := 1) (by exact_mod_cast hs) hu.choose_spec).contDiffOn
        (ShallowNetwork.ofContDiffWkp_value_ae (p := 2) hΩ _)
  have heq : TauCeti.W1p.gradient (w1pOfMemBarron hΩ hs hu) = TauCeti.Wkp.iteratedGradient 0 w := by
    dsimp only [w1pOfMemBarron, w]
    rw [TauCeti.Wkp.firstOrder_zero, TauCeti.Wkp.iteratedGradient_zero]
  rw [heq]
  filter_upwards [hgw, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  exact hx.trans ((Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hxΩ)
    fun y hy ↦ hu.choose_spec.barronEval_eq hy).gradient_eq)

/-- Canonical vector-valued $H^1(\Omega; \mathbb{R}^d)$ embedding of
$\boldsymbol{v} \in \mathcal{B}^s(\Omega; \mathbb{R}^d)$ on a bounded open domain $\Omega$ for
$1 \le s$. -/
def sobolevH1VecOfMemVecBarron {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {s : ℝ} (hs : 1 ≤ s)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : MemVecBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) s v) :
    TauCeti.PDE.SobolevH1Vec Ω :=
  WithLp.toLp 2 (fun j : Fin d ↦ w1pOfMemBarron hΩ hs (memVecBarron_iff _ _ _ |>.mp hv j))

@[simp]
theorem sobolevH1VecOfMemVecBarron_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {s : ℝ} (hs : 1 ≤ s)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : MemVecBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) s v) (j : Fin d) :
    sobolevH1VecOfMemVecBarron hΩ hs hv j =
      w1pOfMemBarron hΩ hs (memVecBarron_iff _ _ _ |>.mp hv j) := by rfl

/-- Each coordinate of `sobolevH1VecOfMemVecBarron hΩ hs hv` agrees a.e. on $\Omega$ with $v_j$. -/
theorem sobolevH1VecOfMemVecBarron_value_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {s : ℝ} (hs : 1 ≤ s)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : MemVecBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) s v) (j : Fin d) :
    (TauCeti.W1p.value (sobolevH1VecOfMemVecBarron hΩ hs hv j) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ v x j :=
  w1pOfMemBarron_value_ae hΩ hs (memVecBarron_iff _ _ _ |>.mp hv j)

/-- Weak divergence compatibility: for $1 \le s$ and $u \in \mathcal{B}^{s+1}(\Omega)$ on a bounded
open domain $\Omega$, the weak divergence of `sobolevH1VecOfMemVecBarron` applied to $\nabla u$
agrees a.e. on $\Omega$ with the classical Laplacian $\Delta u$. -/
theorem sobolevDivL_sobolevH1VecOfMemVecBarron_gradient_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {s : ℝ} (hs : 1 ≤ s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) (s + 1) u) :
    (TauCeti.PDE.sobolevDivL (sobolevH1VecOfMemVecBarron hΩ hs
        (memVecBarron_gradient_of_memBarron_add_one (by linarith) hu).1) :
        EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] Δ u := by
  let hgu := (memVecBarron_gradient_of_memBarron_add_one (by linarith) hu).1
  let V := sobolevH1VecOfMemVecBarron hΩ hs hgu
  rw [TauCeti.PDE.sobolevDivL_apply]
  have hsum_ae := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin d))
    fun j ↦ TauCeti.PDE.w1pPartialDerivL j (V j)
  have hcoord_ae : ∀ j : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.PDE.w1pPartialDerivL j (V j) x =
        ⟪∇ (fun y ↦ ∇ u y j) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := fun j ↦ by
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j (V j),
      w1pOfMemBarron_gradient_ae hΩ hs (memVecBarron_iff _ _ _ |>.mp hgu j)] with x h1 h2
    rw [h1]; dsimp only [V]; rw [sobolevH1VecOfMemVecBarron_apply, h2]
  filter_upwards [hsum_ae, ae_all_iff.mpr hcoord_ae,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hsum hx hxΩ
  rw [hsum]
  have hs2 : 2 ≤ s + 1 := by linarith
  have hf := hu.choose_spec
  have heq : u =ᶠ[𝓝 x] barronEval hu.choose :=
    Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hxΩ) fun y hy ↦ (hf.barronEval_eq hy).symm
  have hcd1_fd := contDiff_one_fderiv_barronEval hs2 hf
  rw [(InnerProductSpace.laplacian_congr_nhds heq).self_of_nhds,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (f := barronEval hu.choose) (EuclideanSpace.basisFun (Fin d) ℝ)) x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hx j]
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have hbj : EuclideanSpace.basisFun (Fin d) ℝ j = ej := by
    simp [ej, EuclideanSpace.basisFun_apply]
  rw [hbj, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have heq_grad : (fun y ↦ ∇ u y j) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ (barronEval hu.choose) y ej := by
    filter_upwards [Ω.isOpen.mem_nhds hxΩ] with y hy
    have hg : ∇ u y = ∇ (barronEval hu.choose) y :=
      (Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hy)
        fun z hz ↦ (hf.barronEval_eq hz).symm).gradient_eq
    have hi : ⟪∇ (barronEval hu.choose) y, ej⟫_ℝ = fderiv ℝ (barronEval hu.choose) y ej :=
      inner_gradient_left
    rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at hi
    rw [hg, ← hi]
  have happ : HasFDerivAt (fun y ↦ fderiv ℝ (barronEval hu.choose) y ej)
      ((ContinuousLinearMap.apply ℝ ℝ ej).comp (fderiv ℝ (fderiv ℝ (barronEval hu.choose)) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp x
      (hcd1_fd.differentiable one_ne_zero x).hasFDerivAt
  rw [heq_grad.gradient_eq, inner_gradient_left, ContinuousLinearMap.ext_iff.mp happ.fderiv ej]
  rfl

end LaplacianBoundsAndSobolev

/-! ### Section 5: Smooth-Cutoff Fourier-Inversion Constructor and Concrete Witness -/

section SmoothCutoffConstructor

/-- Every globally $C^\infty$ scalar function belongs to $\mathcal{B}^s(\Omega)$ on any bounded
set $\Omega \subseteq \mathbb{R}^d$ for every $s \ge 0$. -/
theorem ContDiff.memBarron_of_isBounded {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) {s : ℝ} (hs : 0 ≤ s) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) : MemBarron Ω s u := by
  obtain ⟨χ, hχ_smooth, _, hχ_one, hχ_supp, _⟩ :=
    hΩ.isCompact_closure.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  let v : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ((χ x * u x : ℝ) : ℂ)
  have hv_smooth : ContDiff ℝ (⊤ : ℕ∞) v := Complex.ofRealCLM.contDiff.comp (hχ_smooth.mul hu)
  have hv_supp : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact hχ_supp fun x hx ↦
      subset_tsupport χ fun h0 ↦ hx (by simp [v, h0])
  have hv_int : Integrable v volume := hv_smooth.continuous.integrable_of_hasCompactSupport hv_supp
  let S : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := 𝓕 (hv_supp.toSchwartzMap hv_smooth)
  have hS_coe : (S : EuclideanSpace ℝ (Fin d) → ℂ) = 𝓕 v := by
    dsimp only [S]; rw [SchwartzMap.fourier_coe]
    exact congrArg 𝓕 (funext (hv_supp.toSchwartzMap_toFun hv_smooth))
  have h𝓕v_cont : Continuous (𝓕 v) := hS_coe ▸ S.continuous
  have h𝓕v_int : Integrable (𝓕 v) volume := hS_coe ▸ S.integrable
  have h_inv_int : Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖ω‖) ^ (-(d + 1 : ℝ))) volume :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr Real.two_pi_pos
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun ω ↦ ((c ^ d : ℝ) : ℂ) * 𝓕 v (c • ω)
  have hf_cont : Continuous f :=
    continuous_const.mul (h𝓕v_cont.comp (continuous_const_smul c))
  obtain ⟨C₂, hC₂⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hv_smooth hv_supp
    (⌈s⌉₊ + (d + 1))
  have hf_int : Integrable (fun ω ↦ barronWeight s ω * ‖f ω‖) volume := by
    let A : ℝ := max 1 (Real.sqrt d * (2 * Real.pi))
    have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let K : ℝ := c ^ d * A ^ s * max C₂ 0 * (2 * Real.pi) ^ (d + 1)
    refine (h_inv_int.const_mul K).mono'
      ((continuous_barronWeight s).aestronglyMeasurable.mul hf_cont.aestronglyMeasurable.norm)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (barronWeight_nonneg s ω) (norm_nonneg (f ω))),
      show ‖f ω‖ = c ^ d * ‖𝓕 v (c • ω)‖ by simp [f, Complex.norm_real, abs_of_pos hc_pos]]
    have hω_eq : ‖ω‖ = 2 * Real.pi * ‖c • ω‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      dsimp only [c]; field_simp [Real.two_pi_pos.ne']
    have h1n : 0 ≤ 1 + ‖c • ω‖ := by linarith [norm_nonneg (c • ω)]
    have h1 : 1 + l1Norm ω ≤ A * (1 + ‖c • ω‖) := by
      have hl : l1Norm ω ≤ (Real.sqrt d * (2 * Real.pi)) * ‖c • ω‖ :=
        (l1Norm_le_sqrt_dim_mul_norm ω).trans_eq (by rw [hω_eq]; ring)
      nlinarith [le_max_left 1 (Real.sqrt d * (2 * Real.pi)),
        le_max_right 1 (Real.sqrt d * (2 * Real.pi)), norm_nonneg (c • ω)]
    have hw_bound : barronWeight s ω ≤ A ^ s * (1 + ‖c • ω‖) ^ ⌈s⌉₊ :=
      calc barronWeight s ω = (1 + l1Norm ω) ^ s := by rfl
        _ ≤ (A * (1 + ‖c • ω‖)) ^ s := Real.rpow_le_rpow (by linarith [l1Norm_nonneg ω]) h1 hs
        _ = A ^ s * (1 + ‖c • ω‖) ^ s := Real.mul_rpow hA0.le h1n
        _ ≤ A ^ s * (1 + ‖c • ω‖) ^ (⌈s⌉₊ : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (c • ω)]) (Nat.le_ceil s))
              (Real.rpow_nonneg hA0.le s)
        _ = A ^ s * (1 + ‖c • ω‖) ^ ⌈s⌉₊ := by rw [Real.rpow_natCast]
    have hp2 : 0 < 1 + ‖c • ω‖ := by linarith [norm_nonneg (c • ω)]
    have hdec : (1 + ‖c • ω‖) ^ ⌈s⌉₊ * ‖𝓕 v (c • ω)‖ ≤
        max C₂ 0 * ((1 + ‖c • ω‖) ^ (d + 1))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hp2 _)]
      calc ((1 + ‖c • ω‖) ^ ⌈s⌉₊ * ‖𝓕 v (c • ω)‖) * (1 + ‖c • ω‖) ^ (d + 1)
          = (1 + ‖c • ω‖) ^ (⌈s⌉₊ + (d + 1)) * ‖𝓕 v (c • ω)‖ := by rw [pow_add]; ring
        _ ≤ max C₂ 0 := (hC₂ (c • ω)).trans (le_max_left _ _)
    have hinv_le : ((1 + ‖c • ω‖) ^ (d + 1))⁻¹ ≤
        (2 * Real.pi) ^ (d + 1) * (1 + ‖ω‖) ^ (-(d + 1 : ℝ)) := by
      have hp1 : 0 < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
      have hcmp : 1 + ‖ω‖ ≤ (2 * Real.pi) * (1 + ‖c • ω‖) := by
        rw [hω_eq]; nlinarith [Real.two_le_pi, norm_nonneg (c • ω)]
      have hpow : (1 + ‖ω‖) ^ (d + 1) ≤ (2 * Real.pi) ^ (d + 1) * (1 + ‖c • ω‖) ^ (d + 1) :=
        (pow_le_pow_left₀ hp1.le hcmp (d + 1)).trans_eq (mul_pow _ _ _)
      rw [show -(d + 1 : ℝ) = -(((d + 1 : ℕ) : ℝ)) by push_cast; ring,
        Real.rpow_neg hp1.le, Real.rpow_natCast, inv_le_iff_one_le_mul₀ (pow_pos hp2 _)]
      calc (1 : ℝ) = (1 + ‖ω‖) ^ (d + 1) * ((1 + ‖ω‖) ^ (d + 1))⁻¹ :=
            (mul_inv_cancel₀ (pow_pos hp1 _).ne').symm
        _ ≤ ((2 * Real.pi) ^ (d + 1) * (1 + ‖c • ω‖) ^ (d + 1)) * ((1 + ‖ω‖) ^ (d + 1))⁻¹ :=
            mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr (pow_pos hp1 _).le)
        _ = (2 * Real.pi) ^ (d + 1) * ((1 + ‖ω‖) ^ (d + 1))⁻¹ * (1 + ‖c • ω‖) ^ (d + 1) := by ring
    calc barronWeight s ω * (c ^ d * ‖𝓕 v (c • ω)‖)
        ≤ (A ^ s * (1 + ‖c • ω‖) ^ ⌈s⌉₊) * (c ^ d * ‖𝓕 v (c • ω)‖) :=
          mul_le_mul_of_nonneg_right hw_bound (mul_nonneg (pow_nonneg hc_pos.le d) (norm_nonneg _))
      _ = (c ^ d * A ^ s) * ((1 + ‖c • ω‖) ^ ⌈s⌉₊ * ‖𝓕 v (c • ω)‖) := by ring
      _ ≤ (c ^ d * A ^ s) * (max C₂ 0 * ((1 + ‖c • ω‖) ^ (d + 1))⁻¹) :=
          mul_le_mul_of_nonneg_left hdec
            (mul_nonneg (pow_nonneg hc_pos.le d) (Real.rpow_nonneg hA0.le s))
      _ = (c ^ d * A ^ s * max C₂ 0) * ((1 + ‖c • ω‖) ^ (d + 1))⁻¹ := by ring
      _ ≤ (c ^ d * A ^ s * max C₂ 0) * ((2 * Real.pi) ^ (d + 1) * (1 + ‖ω‖) ^ (-(d + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_le (mul_nonneg
            (mul_nonneg (pow_nonneg hc_pos.le d) (Real.rpow_nonneg hA0.le s)) (le_max_right _ _))
      _ = K * (1 + ‖ω‖) ^ (-(d + 1 : ℝ)) := by dsimp only [K]; ring
  refine ⟨f, hf_cont.aestronglyMeasurable, hf_int, fun x hx ↦ ?_⟩
  have hmem : x ∈ χ ⁻¹' {1} := interior_subset (hχ_one (subset_closure hx))
  have hvx : v x = (u x : ℂ) := by simp [v, mem_singleton_iff.mp hmem]
  have hinv := congrFun (Continuous.fourierInv_fourier_eq hv_smooth.continuous hv_int h𝓕v_int) x
  rw [← hvx, ← hinv, Real.fourierInv_eq']
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
    Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) * (((c ^ d : ℝ) : ℂ) * 𝓕 v ξ)
  have hg_meas : AEStronglyMeasurable g (Measure.map (c • ·) volume) :=
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).mul
      (continuous_const.mul h𝓕v_cont)).aestronglyMeasurable
  have hmap := integral_map (continuous_const_smul c).aemeasurable hg_meas
  have hhaar := MeasureTheory.Measure.map_addHaar_smul
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hc_pos.ne'
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hc_pos d))] at hhaar
  rw [hhaar, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hc_pos.le d))]
    at hmap
  have hpull : ((c ^ d)⁻¹ : ℝ) • ∫ ξ, g ξ =
      ∫ ξ, Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) • 𝓕 v ξ := by
    have hg_eq : g = fun ξ ↦ ((c ^ d : ℝ) : ℂ) *
        (Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) • 𝓕 v ξ) := by
      funext ξ; simp [g, mul_left_comm]
    rw [hg_eq, integral_const_mul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (pow_pos hc_pos d).ne', Complex.ofReal_one, one_mul]
  rw [← hpull, hmap]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only [g, f]; congr 1; rw [real_inner_smul_left]
  have h2pi_c : 2 * Real.pi * (c * ⟪ω, x⟫_ℝ) = ⟪ω, x⟫_ℝ := by
    dsimp only [c]; field_simp [Real.two_pi_pos.ne']
  rw [h2pi_c, mul_comm]

/-- Non-vacuity check: $u(x) = \cos(\pi x_0)$ on $\mathbb{R}^2$ belongs to
$\mathcal{B}^4(\mathrm{Ioo}(0, \mathbf{1}))$ with strictly positive Barron norm. -/
theorem witness_cos_memBarron_Ioo :
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.cos (Real.pi * x 0)
    MemBarron (Set.Ioo 0 e1) 4 u ∧ 0 < barronNorm (Set.Ioo 0 e1) 4 u := by
  intro e1 u
  have hbdd : Bornology.IsBounded (Set.Ioo (0 : EuclideanSpace ℝ (Fin 2)) e1) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt 2, fun x hx ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    have hle0 : ∀ i : Fin 2, 0 ≤ x i := hx.1.1
    have hle1 : ∀ i : Fin 2, x i ≤ 1 := hx.2.1
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg 2)
    rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (by norm_num), Fin.sum_univ_two]
    have hx0 : (x 0) ^ 2 ≤ 1 := by nlinarith [hle0 0, hle1 0]
    have hx1 : (x 1) ^ 2 ≤ 1 := by nlinarith [hle0 1, hle1 1]
    linarith
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u :=
    Real.contDiff_cos.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  have hmem : MemBarron (Set.Ioo 0 e1) 4 u :=
    ContDiff.memBarron_of_isBounded hbdd (by norm_num) hu_smooth
  refine ⟨hmem, ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (1 / 2 : ℝ)]
  have hx₀ : x₀ ∈ Set.Ioo (0 : EuclideanSpace ℝ (Fin 2)) e1 := by
    refine ⟨⟨fun i ↦ ?_, fun h ↦ ?_⟩, ⟨fun i ↦ ?_, fun h ↦ ?_⟩⟩
    · fin_cases i <;> simp [x₀]
    · have := h 1; simp [x₀] at this; linarith
    · fin_cases i <;> simp [x₀, e1]; norm_num
    · have := h 0; simp [x₀, e1] at this; linarith
  have hle := abs_apply_le_barronNorm (by norm_num) hmem hx₀
  have hval : u x₀ = 1 := by simp [u, x₀]
  rw [hval, abs_one] at hle; linarith

end SmoothCutoffConstructor

end Papers.arxiv_2206_07474
