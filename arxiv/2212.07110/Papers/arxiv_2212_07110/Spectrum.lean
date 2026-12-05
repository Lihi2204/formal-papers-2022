module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Caggio, Filippo Dell'Oro, "Gevrey
   regularity for the Euler-Bernoulli beam equation with localized structural damping",
   arXiv:2212.07110 (arXiv:2212.07110v1), https://arxiv.org/abs/2212.07110. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07110.Generator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Spectral Location and Imaginary-Axis Resolvent for the Beam Generator (`arXiv:2212.07110v1`, §3)

Under standard Lean axioms, this module proves that every spectral point of the beam generator `𝒜`
is an eigenvalue in the open left half-plane `{z ∈ ℂ | Re z < 0}`, so the entire imaginary axis
`i ℝ` lies in the resolvent set `ρ(𝒜)`.

## Main declarations

* `Papers.arxiv_2212_07110.exists_eigenstate_of_mem_spectrum_beamOperator`
* `Papers.arxiv_2212_07110.re_le_zero_of_mem_spectrum_beamOperator`
* `Papers.arxiv_2212_07110.clampedModeAlpha`, `Papers.arxiv_2212_07110.clampedModeBeta`,
  `Papers.arxiv_2212_07110.clampedBeamMode`,
  `Papers.arxiv_2212_07110.iteratedDeriv_four_clampedBeamMode`
* `Papers.arxiv_2212_07110.eq_zero_of_d4_eq_smul_and_right_cauchy_zero`
* `Papers.arxiv_2212_07110.not_eigenstate_imag_beamOperator`
* `Papers.arxiv_2212_07110.spectrum_beamOperator_subset_leftHalfPlane`
* `Papers.arxiv_2212_07110.imag_mem_resolventSet_beamOperator`,
  `Papers.arxiv_2212_07110.disjoint_spectrum_imagAxis_beamOperator`

## Source correspondence

* `main.tex` (`arXiv:2212.07110v1`):
  * §3 Lemma 3.2 (`\label{operA}`, L502–559):
    * Compact-resolvent Riesz-Schauder point-spectrum reduction and dissipativity half-plane bound
      (L507–513): `exists_eigenstate_of_mem_spectrum_beamOperator`,
      `re_le_zero_of_mem_spectrum_beamOperator`.
    * Explicit two-parameter left-clamped beam mode family and fourth-order right-endpoint Cauchy
      uniqueness on `(0, ℓ₀)` (L535–557): `clampedModeAlpha`, `clampedModeBeta`, `clampedBeamMode`,
      `clampedBeamMode_zero`, `deriv_clampedBeamMode_zero`, `iteratedDeriv_four_clampedBeamMode`,
      `eq_zero_of_d4_eq_smul_and_right_cauchy_zero`, `clampedBeamMode_eq_zero_of_right_cauchy_zero`.
    * Absence of purely imaginary eigenvalues and strict left-half-plane spectral containment
      (L502–559): `not_eigenstate_imag_beamOperator`, `spectrum_beamOperator_subset_leftHalfPlane`,
      `imag_mem_resolventSet_beamOperator`, `imag_mul_mem_resolventSet_beamOperator`,
      `disjoint_spectrum_imagAxis_beamOperator`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_07110

open Filter MeasureTheory Set Sobolev TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

/-! ### 1. Point-Spectrum Reduction from Compact Inverse and Left-Half-Plane Bound -/

/-- Every spectral point `z ∈ σ(𝒜)` of the beam generator is an eigenvalue of `𝒜`. -/
theorem exists_eigenstate_of_mem_spectrum_beamOperator {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    {z : ℂ} (hz : z ∈ (beamOperator ℓ₀ ℓ hℓ₀ hℓ).spectrum) :
    ∃ u : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain,
      (u : BeamState ℓ₀ ℓ hℓ₀ hℓ) ≠ 0 ∧
      z • (u : BeamState ℓ₀ ℓ hℓ₀ hℓ) - beamOperator ℓ₀ ℓ hℓ₀ hℓ u = 0 := by
  rw [LinearPMap.mem_spectrum_iff] at hz
  have h0 : (0 : ℂ) ∈ (beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolventSet :=
    zero_mem_resolventSet_beamOperator hℓ₀ hℓ
  have hz0 : z ≠ 0 := by rintro rfl; exact hz h0
  let μ : ℂ := (-z)⁻¹
  have hμ : μ ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hz0)
  have hμ_spec : μ ∈ _root_.spectrum ℂ ((beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolvent 0) := by
    by_contra hnot
    have hmem := (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff h0 hμ).mp hnot
    have hinv : (0 : ℂ) - μ⁻¹ = z := by simp [μ]
    rw [hinv] at hmem; exact hz hmem
  have hcomp : IsCompactOperator ((beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolvent 0) := by
    rw [resolvent_zero_beamOperator]; exact (isCompactOperator_beamOperatorInv hℓ₀ hℓ).neg
  have heig : Module.End.HasEigenvalue
      (((beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolvent 0 :
        BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] BeamState ℓ₀ ℓ hℓ₀ hℓ) :
        Module.End ℂ (BeamState ℓ₀ ℓ hℓ₀ hℓ)) μ := by
    rcases hcomp.hasEigenvalue_or_mem_resolventSet hμ with hE | hR
    · exact hE
    · exact absurd hR hμ_spec
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
  have hx_eq : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolvent 0 x = μ • x :=
    Module.End.mem_genEigenspace_one.mp hx_mem
  rw [resolvent_zero_beamOperator, FunLike.coe_neg, Pi.neg_apply] at hx_eq
  have hinv_x : beamOperatorInv ℓ₀ ℓ hℓ₀ hℓ x = z⁻¹ • x := by
    have h1 := neg_eq_iff_eq_neg.mp hx_eq
    rw [h1, ← neg_smul]; congr 1; simp [μ]
  refine ⟨⟨beamOperatorInv ℓ₀ ℓ hℓ₀ hℓ x, beamOperatorInv_mem_domain hℓ₀ hℓ x⟩, ?_, ?_⟩
  · dsimp only; rw [hinv_x]
    exact smul_ne_zero (inv_ne_zero hz0) hx_ne
  · rw [beamOperator_beamOperatorInv]
    dsimp only; rw [hinv_x, smul_smul, mul_inv_cancel₀ hz0, one_smul, sub_self]

/-- Every spectral point `z ∈ σ(𝒜)` satisfies `Re z ≤ 0`. -/
theorem re_le_zero_of_mem_spectrum_beamOperator {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    {z : ℂ} (hz : z ∈ (beamOperator ℓ₀ ℓ hℓ₀ hℓ).spectrum) : z.re ≤ 0 := by
  obtain ⟨u, hu_ne, hu_eq⟩ := exists_eigenstate_of_mem_spectrum_beamOperator hℓ₀ hℓ hz
  have hAu : beamOperator ℓ₀ ℓ hℓ₀ hℓ u = z • (u : BeamState ℓ₀ ℓ hℓ₀ hℓ) :=
    (sub_eq_zero.mp hu_eq).symm
  have hdiss := re_inner_beamOperator_self_nonpos u
  rw [hAu, inner_smul_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hdiss
  have hdiss' : z.re * ‖(u : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 ≤ 0 := by simpa [sq] using hdiss
  have hpos : 0 < ‖(u : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  nlinarith

/-! ### 2. Explicit Two-Parameter Left-Clamped Beam Mode Family -/

/-- Coefficient `α = -(a₁ + a₂ + i (a₁ - a₂)) / 2` enforcing left-clamped boundary conditions. -/
def clampedModeAlpha (a₁ a₂ : ℂ) : ℂ :=
  -((a₁ + a₂ + Complex.I * (a₁ - a₂)) / 2)

/-- Coefficient `β = -(a₁ + a₂ - i (a₁ - a₂)) / 2` enforcing left-clamped boundary conditions. -/
def clampedModeBeta (a₁ a₂ : ℂ) : ℂ :=
  -((a₁ + a₂ - Complex.I * (a₁ - a₂)) / 2)

/-- Explicit two-parameter solution `v(x) = a₁ e^{i s x} + a₂ e^{-i s x} + α e^{s x} + β e^{-s x}`
with `s = √|λ|` of the fourth-order beam mode equation `v'''' = λ² v` with `v(0) = v'(0) = 0`. -/
def clampedBeamMode (lam : ℝ) (a₁ a₂ : ℂ) (x : ℝ) : ℂ :=
  let s : ℂ := (Real.sqrt |lam| : ℂ)
  a₁ * Complex.exp (Complex.I * s * x) +
    a₂ * Complex.exp (-Complex.I * s * x) +
    clampedModeAlpha a₁ a₂ * Complex.exp (s * x) +
    clampedModeBeta a₁ a₂ * Complex.exp (-s * x)

private lemma hasDerivAt_const_mul_cexp (a w : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * Complex.exp (w * (t : ℂ)))
      ((a * w) * Complex.exp (w * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ w * (t : ℂ)) w x := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul w
  exact (((Complex.hasDerivAt_exp (w * (x : ℂ))).comp x hlin).const_mul a).congr_deriv (by ring)

private lemma contDiff_clampedBeamMode (lam : ℝ) (a₁ a₂ : ℂ) :
    ContDiff ℝ 4 (clampedBeamMode lam a₁ a₂) := by
  have hterm : ∀ (a w : ℂ), ContDiff ℝ 4 (fun t : ℝ ↦ a * Complex.exp (w * (t : ℂ))) := fun a w ↦
    contDiff_const.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff))
  unfold clampedBeamMode
  have h1 := (hterm a₁ (Complex.I * (Real.sqrt |lam| : ℂ))).add
    (hterm a₂ (-Complex.I * (Real.sqrt |lam| : ℂ)))
  have h2 := (hterm (clampedModeAlpha a₁ a₂) (Real.sqrt |lam| : ℂ)).add
    (hterm (clampedModeBeta a₁ a₂) (-(Real.sqrt |lam| : ℂ)))
  simpa only [mul_assoc, neg_mul, add_assoc] using h1.add h2

private lemma hasDerivAt_clampedBeamMode (lam : ℝ) (a₁ a₂ : ℂ) (x : ℝ) :
    HasDerivAt (clampedBeamMode lam a₁ a₂)
      (let s : ℂ := (Real.sqrt |lam| : ℂ)
       (a₁ * (Complex.I * s)) * Complex.exp ((Complex.I * s) * x) +
         (a₂ * (-Complex.I * s)) * Complex.exp ((-Complex.I * s) * x) +
         (clampedModeAlpha a₁ a₂ * s) * Complex.exp (s * x) +
         (clampedModeBeta a₁ a₂ * (-s)) * Complex.exp ((-s) * x)) x := by
  let s : ℂ := (Real.sqrt |lam| : ℂ)
  have h1 := (hasDerivAt_const_mul_cexp a₁ (Complex.I * s) x).add
    (hasDerivAt_const_mul_cexp a₂ (-Complex.I * s) x)
  have h2 := (hasDerivAt_const_mul_cexp (clampedModeAlpha a₁ a₂) s x).add
    (hasDerivAt_const_mul_cexp (clampedModeBeta a₁ a₂) (-s) x)
  exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    simp only [clampedBeamMode, s, Pi.add_apply]; ring_nf) |>.congr_deriv (by dsimp only [s]; ring)

/-- Left-clamped displacement condition `v(0) = 0` for `clampedBeamMode`. -/
@[simp] theorem clampedBeamMode_zero (lam : ℝ) (a₁ a₂ : ℂ) :
    clampedBeamMode lam a₁ a₂ 0 = 0 := by
  dsimp only [clampedBeamMode, clampedModeAlpha, clampedModeBeta]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; ring

/-- Left-clamped slope condition `v'(0) = 0` for `clampedBeamMode`. -/
@[simp] theorem deriv_clampedBeamMode_zero (lam : ℝ) (a₁ a₂ : ℂ) :
    deriv (clampedBeamMode lam a₁ a₂) 0 = 0 := by
  rw [(hasDerivAt_clampedBeamMode lam a₁ a₂ 0).deriv]
  dsimp only [clampedModeAlpha, clampedModeBeta]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; ring

/-- Exact fourth-order beam mode ODE `v''''(x) = λ² v(x)` for `clampedBeamMode`. -/
theorem iteratedDeriv_four_clampedBeamMode (lam : ℝ) (a₁ a₂ : ℂ) (x : ℝ) :
    iteratedDeriv 4 (clampedBeamMode lam a₁ a₂) x =
      (lam ^ 2 : ℂ) * clampedBeamMode lam a₁ a₂ x := by
  let s : ℂ := (Real.sqrt |lam| : ℂ)
  have hfun : clampedBeamMode lam a₁ a₂ = fun t : ℝ ↦
      a₁ * Complex.exp ((Complex.I * s) * (t : ℂ)) +
        (a₂ * Complex.exp ((-Complex.I * s) * (t : ℂ)) +
          (clampedModeAlpha a₁ a₂ * Complex.exp (s * (t : ℂ)) +
            clampedModeBeta a₁ a₂ * Complex.exp ((-s) * (t : ℂ)))) := by
    ext t; dsimp only [clampedBeamMode, s]; ring_nf
  have hd_sum : ∀ (b₁ w₁ b₂ w₂ b₃ w₃ b₄ w₄ : ℂ),
      deriv (fun t : ℝ ↦ b₁ * Complex.exp (w₁ * t) + (b₂ * Complex.exp (w₂ * t) +
        (b₃ * Complex.exp (w₃ * t) + b₄ * Complex.exp (w₄ * t)))) =
      fun t : ℝ ↦ (b₁ * w₁) * Complex.exp (w₁ * t) + ((b₂ * w₂) * Complex.exp (w₂ * t) +
        ((b₃ * w₃) * Complex.exp (w₃ * t) + (b₄ * w₄) * Complex.exp (w₄ * t))) := by
    intro b₁ w₁ b₂ w₂ b₃ w₃ b₄ w₄; ext t
    exact (((hasDerivAt_const_mul_cexp b₁ w₁ t).add
      ((hasDerivAt_const_mul_cexp b₂ w₂ t).add
        ((hasDerivAt_const_mul_cexp b₃ w₃ t).add
          (hasDerivAt_const_mul_cexp b₄ w₄ t))))).deriv
  have hs4 : s ^ 4 = (lam ^ 2 : ℂ) := by
    have hreal : Real.sqrt |lam| ^ 4 = lam ^ 2 := by
      calc Real.sqrt |lam| ^ 4 = (Real.sqrt |lam| ^ 2) ^ 2 := by ring
        _ = |lam| ^ 2 := by rw [Real.sq_sqrt (abs_nonneg lam)]
        _ = lam ^ 2 := sq_abs lam
    dsimp only [s]; exact_mod_cast hreal
  have hI4 : (Complex.I * s) ^ 4 = (lam ^ 2 : ℂ) := by
    rw [mul_pow, Complex.I_pow_four, one_mul, hs4]
  have hmI4 : (-Complex.I * s) ^ 4 = (lam ^ 2 : ℂ) := by
    calc (-Complex.I * s) ^ 4 = (-1 : ℂ) ^ 4 * (Complex.I * s) ^ 4 := by ring
      _ = (lam ^ 2 : ℂ) := by rw [show (-1 : ℂ) ^ 4 = 1 by norm_num, one_mul, hI4]
  have hms4 : (-s) ^ 4 = (lam ^ 2 : ℂ) := by calc (-s) ^ 4 = s ^ 4 := by ring
    _ = (lam ^ 2 : ℂ) := hs4
  rw [hfun]; simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd_sum]
  dsimp only [clampedBeamMode, s]
  linear_combination (a₁ * Complex.exp ((Complex.I * s) * x)) * hI4 +
    (a₂ * Complex.exp ((-Complex.I * s) * x)) * hmI4 +
    (clampedModeAlpha a₁ a₂ * Complex.exp (s * x)) * hs4 +
    (clampedModeBeta a₁ a₂ * Complex.exp ((-s) * x)) * hms4

/-! ### 3. Fourth-Order Right-Endpoint Cauchy Uniqueness on `(0, ℓ₀)` -/

private lemma eq_zero_of_le_pow_div_factorial {a M R : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hbound : ∀ k : ℕ, a ≤ M * (R ^ k / (k.factorial : ℝ))) : a = 0 := by
  let N : ℕ := ⌊2 * R⌋₊ + 1
  have h2R : 2 * R < (N : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (2 * R)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have htail : ∀ k : ℕ, R ^ (N + k) / ((N + k).factorial : ℝ) ≤
      (R ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (N : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N (k + 1)
      have hpos : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) := lt_of_lt_of_le hNpos hstep
      have hdiv : R / ((N + k + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hpos]; linarith
      have hfac : R ^ (N + (k + 1)) / ((N + (k + 1)).factorial : ℝ) =
          (R ^ (N + k) / ((N + k).factorial : ℝ)) * (R / ((N + k + 1 : ℕ) : ℝ)) := by
        rw [← add_assoc, pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
      rw [hfac, pow_succ]
      exact (mul_le_mul ih hdiv (by positivity) (by positivity)).trans_eq (by ring)
  let C : ℝ := M * (R ^ N / (N.factorial : ℝ))
  have hlim : Tendsto (fun k : ℕ ↦ C * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  have hle : a ≤ 0 := ge_of_tendsto' hlim fun k ↦
    (hbound (N + k)).trans
      ((mul_le_mul_of_nonneg_left (htail k) hM).trans_eq (by simp only [C]; ring))
  exact le_antisymm hle ha

private lemma norm_eval_le_of_right_zero {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀)
    (v₄ : HkOpen1D (intervalOpens 0 ℓ₀) 4) {j : ℕ} (hj : j < 4)
    (hr : hkIterEvalL hℓ₀ hj (rightEndpt hℓ₀) v₄ = 0)
    (g : C(Set.Icc 0 ℓ₀, ℂ))
    (hae : (hkIterDerivL (intervalOpens 0 ℓ₀) (j + 1) 4 hj v₄ : ℝ → ℂ)
        =ᵐ[volume.restrict (Set.Ioo 0 ℓ₀)]
      fun t ↦ g (Set.projIcc 0 ℓ₀ hℓ₀.le t))
    {B : ℝ} (n : ℕ) (hg : ∀ t : Set.Icc 0 ℓ₀, ‖g t‖ ≤ B * (ℓ₀ - t.1) ^ n) :
    ∀ x : Set.Icc 0 ℓ₀, ‖hkIterRepL hℓ₀ hj v₄ x‖ ≤ (B / (n + 1 : ℝ)) * (ℓ₀ - x.1) ^ (n + 1) := by
  intro x
  have hftc := hkIterEvalL_sub_eq_intervalIntegral hℓ₀ hj x (rightEndpt hℓ₀) v₄
  rw [hr, zero_sub, hkIterEvalL_def, coe_rightEndpt] at hftc
  have hnorm_eq : ‖hkIterRepL hℓ₀ hj v₄ x‖ =
      ‖∫ s in x.1..ℓ₀, hkIterDerivL (intervalOpens 0 ℓ₀) (j + 1) 4 hj v₄ s‖ := by
    rw [← norm_neg, hftc]
  have hae_bound : ∀ᵐ s ∂volume.restrict (Set.Ioc x.1 ℓ₀),
      ‖(hkIterDerivL (intervalOpens 0 ℓ₀) (j + 1) 4 hj v₄ : ℝ → ℂ) s‖ ≤
        B * (ℓ₀ - s) ^ (n : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae, volume.ae_ne ℓ₀] with s hs hne hsI
    have hsIoo : s ∈ Set.Ioo 0 ℓ₀ := ⟨lt_of_le_of_lt x.2.1 hsI.1, lt_of_le_of_ne hsI.2 hne⟩
    have hproj : (Set.projIcc 0 ℓ₀ hℓ₀.le s).1 = s :=
      congrArg Subtype.val (Set.projIcc_of_mem hℓ₀.le ⟨hsIoo.1.le, hsIoo.2.le⟩)
    rw [hs hsIoo, Real.rpow_natCast]
    simpa only [hproj] using hg (Set.projIcc 0 ℓ₀ hℓ₀.le s)
  have hu : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hint := TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_left
    hu x.2.2 hae_bound
  rw [hnorm_eq]
  refine hint.trans_eq ?_
  rw [← Nat.cast_add_one, Real.rpow_natCast]; push_cast; ring

/-- Fourth-order Cauchy uniqueness at `x = ℓ₀` on `H⁴(0, ℓ₀)`: if `v'''' = c v` in `L²(0, ℓ₀)` and
`v(ℓ₀) = v'(ℓ₀) = v''(ℓ₀) = v'''(ℓ₀) = 0`, then `v = 0`. -/
theorem eq_zero_of_d4_eq_smul_and_right_cauchy_zero {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (c : ℂ)
    (v₄ : HkOpen1D (intervalOpens 0 ℓ₀) 4)
    (hd4 : hkIterDerivL (intervalOpens 0 ℓ₀) 4 4 le_rfl v₄ =
      c • hkValueL (intervalOpens 0 ℓ₀) 4 v₄)
    (hr0 : hkIterEvalL hℓ₀ (by omega : 0 < 4) (rightEndpt hℓ₀) v₄ = 0)
    (hr1 : hkIterEvalL hℓ₀ (by omega : 1 < 4) (rightEndpt hℓ₀) v₄ = 0)
    (hr2 : hkIterEvalL hℓ₀ (by omega : 2 < 4) (rightEndpt hℓ₀) v₄ = 0)
    (hr3 : hkIterEvalL hℓ₀ (by omega : 3 < 4) (rightEndpt hℓ₀) v₄ = 0) : v₄ = 0 := by
  let f₀ : C(Set.Icc 0 ℓ₀, ℂ) := hkIterRepL hℓ₀ (by omega : 0 < 4) v₄
  have hae3 : (hkIterDerivL (intervalOpens 0 ℓ₀) 4 4 le_rfl v₄ : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Ioo 0 ℓ₀)]
      fun t ↦ (c • f₀) (Set.projIcc 0 ℓ₀ hℓ₀.le t) := by
    have hsmul : ((c • hkValueL (intervalOpens 0 ℓ₀) 4 v₄ :
        Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀))) : ℝ → ℂ)
        =ᵐ[volume.restrict (Set.Ioo 0 ℓ₀)]
        c • (hkValueL (intervalOpens 0 ℓ₀) 4 v₄ : ℝ → ℂ) := by
      simpa only [coe_intervalOpens] using Lp.coeFn_smul c (hkValueL (intervalOpens 0 ℓ₀) 4 v₄)
    have hrep0 := hkIterDerivL_ae_eq_hkIterRepL hℓ₀ (by omega : 0 < 4) v₄
    rw [hkIterDerivL_zero] at hrep0
    rw [hd4]
    filter_upwards [hsmul, hrep0] with t ht1 ht2
    rw [ht1, Pi.smul_apply, ht2, ContinuousMap.smul_apply]
  have hind : ∀ k : ℕ, ∀ x : Set.Icc 0 ℓ₀,
      ‖f₀ x‖ ≤ (‖f₀‖ * (‖c‖ ^ k / (k.factorial : ℝ))) * (ℓ₀ - x.1) ^ (4 * k) := by
    intro k; induction k with
    | zero =>
      intro x; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, mul_zero]
      exact f₀.norm_coe_le_norm x
    | succ k ih =>
      set B : ℝ := ‖f₀‖ * (‖c‖ ^ k / (k.factorial : ℝ))
      have hB : 0 ≤ B := by positivity
      have hb3 := norm_eval_le_of_right_zero hℓ₀ v₄ (by omega : 3 < 4) hr3 (c • f₀) hae3 (4 * k)
        fun t ↦ by
          rw [ContinuousMap.smul_apply, norm_smul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (ih t) (norm_nonneg c)
      have hb2 := norm_eval_le_of_right_zero hℓ₀ v₄ (by omega : 2 < 4) hr2
        (hkIterRepL hℓ₀ (by omega : 3 < 4) v₄)
        (hkIterDerivL_ae_eq_hkIterRepL hℓ₀ (by omega : 3 < 4) v₄) (4 * k + 1) hb3
      have hb1 := norm_eval_le_of_right_zero hℓ₀ v₄ (by omega : 1 < 4) hr1
        (hkIterRepL hℓ₀ (by omega : 2 < 4) v₄)
        (hkIterDerivL_ae_eq_hkIterRepL hℓ₀ (by omega : 2 < 4) v₄) (4 * k + 2) hb2
      have hb0 := norm_eval_le_of_right_zero hℓ₀ v₄ (by omega : 0 < 4) hr0
        (hkIterRepL hℓ₀ (by omega : 1 < 4) v₄)
        (hkIterDerivL_ae_eq_hkIterRepL hℓ₀ (by omega : 1 < 4) v₄) (4 * k + 3) hb1
      intro x
      have hx_raw := hb0 x
      have hden_ge : (k + 1 : ℝ) ≤ (4 * k + 1 : ℝ) * ((4 * k + 2 : ℝ) *
          ((4 * k + 3 : ℝ) * (4 * k + 4 : ℝ))) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have h123 : (1 : ℝ) ≤ (4 * k + 1 : ℝ) * ((4 * k + 2 : ℝ) * (4 * k + 3 : ℝ)) :=
          one_le_mul_of_one_le_of_one_le (by linarith)
            (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
        have h4 : (k + 1 : ℝ) ≤ (4 * k + 4 : ℝ) := by linarith
        calc (k + 1 : ℝ) = 1 * (k + 1 : ℝ) := (one_mul _).symm
          _ ≤ ((4 * k + 1 : ℝ) * ((4 * k + 2 : ℝ) * (4 * k + 3 : ℝ))) * (4 * k + 4 : ℝ) :=
            mul_le_mul h123 h4 (by positivity) (by positivity)
          _ = (4 * k + 1 : ℝ) * ((4 * k + 2 : ℝ) * ((4 * k + 3 : ℝ) * (4 * k + 4 : ℝ))) := by ring
      have hcoeff : ((((‖c‖ * B) / (4 * k + 1 : ℝ)) / (4 * k + 2 : ℝ)) / (4 * k + 3 : ℝ)) /
          (4 * k + 4 : ℝ) ≤ ‖f₀‖ * (‖c‖ ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        rw [div_div, div_div, div_div]
        have h1 : (‖c‖ * B) / ((4 * k + 1 : ℝ) * ((4 * k + 2 : ℝ) *
            ((4 * k + 3 : ℝ) * (4 * k + 4 : ℝ)))) ≤ (‖c‖ * B) / (k + 1 : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg c) hB) (by positivity) hden_ge
        refine h1.trans_eq ?_
        dsimp only [B]
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, ← div_div,
          show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; rfl]
        ring
      have hpow_nonneg : 0 ≤ (ℓ₀ - x.1) ^ (4 * (k + 1)) :=
        pow_nonneg (sub_nonneg.mpr x.2.2) _
      have hexp : 4 * k + 3 + 1 = 4 * (k + 1) := by omega
      change ‖f₀ x‖ ≤ _ at hx_raw
      rw [show ((4 * k : ℕ) : ℝ) + 1 = 4 * k + 1 by push_cast; ring,
          show ((4 * k + 1 : ℕ) : ℝ) + 1 = 4 * k + 2 by push_cast; ring,
          show ((4 * k + 2 : ℕ) : ℝ) + 1 = 4 * k + 3 by push_cast; ring,
          show ((4 * k + 3 : ℕ) : ℝ) + 1 = 4 * k + 4 by push_cast; ring, hexp] at hx_raw
      exact hx_raw.trans (mul_le_mul_of_nonneg_right hcoeff hpow_nonneg)
  have hf0_zero : ∀ x : Set.Icc 0 ℓ₀, f₀ x = 0 := fun x ↦ norm_eq_zero.mp <|
    eq_zero_of_le_pow_div_factorial (norm_nonneg _) (norm_nonneg f₀)
      (mul_nonneg (norm_nonneg c) (pow_nonneg (sub_nonneg.mpr x.2.2) 4))
      fun k ↦ (hind k x).trans_eq (by rw [pow_mul, mul_pow]; ring)
  have hval0 : hkValueL (intervalOpens 0 ℓ₀) 4 v₄ = 0 := by
    rw [Lp.ext_iff]
    have hrep0 := hkIterDerivL_ae_eq_hkIterRepL hℓ₀ (by omega : 0 < 4) v₄
    rw [hkIterDerivL_zero] at hrep0
    have hrep0' : (hkValueL (intervalOpens 0 ℓ₀) 4 v₄ : ℝ → ℂ)
        =ᵐ[volume.restrict (intervalOpens 0 ℓ₀)] fun _ ↦ 0 := by
      filter_upwards [hrep0] with t ht; rw [ht]; exact hf0_zero _
    exact hrep0'.trans (Lp.coeFn_zero ℂ 2 _).symm
  exact hkValueL_injective (intervalOpens 0 ℓ₀) 4 (hval0.trans (map_zero _).symm)

/-- Any explicit left-clamped beam mode `clampedBeamMode lam a₁ a₂` whose value and first three
derivatives vanish at `x = ℓ₀` vanishes identically on `[0, ℓ₀]`. -/
theorem clampedBeamMode_eq_zero_of_right_cauchy_zero {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (lam : ℝ)
    (a₁ a₂ : ℂ)
    (hr0 : clampedBeamMode lam a₁ a₂ ℓ₀ = 0)
    (hr1 : deriv (clampedBeamMode lam a₁ a₂) ℓ₀ = 0)
    (hr2 : iteratedDeriv 2 (clampedBeamMode lam a₁ a₂) ℓ₀ = 0)
    (hr3 : iteratedDeriv 3 (clampedBeamMode lam a₁ a₂) ℓ₀ = 0)
    {x : ℝ} (hx : x ∈ Set.Icc 0 ℓ₀) : clampedBeamMode lam a₁ a₂ x = 0 := by
  let v₄ := hkOfContDiff hℓ₀ 4 (clampedBeamMode lam a₁ a₂) (contDiff_clampedBeamMode lam a₁ a₂)
  have hd4 : hkIterDerivL (intervalOpens 0 ℓ₀) 4 4 le_rfl v₄ =
      (lam ^ 2 : ℂ) • hkValueL (intervalOpens 0 ℓ₀) 4 v₄ := by
    rw [Lp.ext_iff]
    have hae4 := hkIterDerivL_hkOfContDiff_ae hℓ₀ (j := 4) le_rfl (clampedBeamMode lam a₁ a₂)
      (contDiff_clampedBeamMode lam a₁ a₂)
    have hae0 := hkIterDerivL_hkOfContDiff_ae hℓ₀ (j := 0) (by omega) (clampedBeamMode lam a₁ a₂)
      (contDiff_clampedBeamMode lam a₁ a₂)
    rw [hkIterDerivL_zero] at hae0
    filter_upwards [hae4, hae0, Lp.coeFn_smul (lam ^ 2 : ℂ) (hkValueL (intervalOpens 0 ℓ₀) 4 v₄)]
      with t ht4 ht0 hsm
    rw [ht4, hsm, Pi.smul_apply, ht0, iteratedDeriv_zero, smul_eq_mul]
    exact iteratedDeriv_four_clampedBeamMode lam a₁ a₂ t
  have hv4 : v₄ = 0 := eq_zero_of_d4_eq_smul_and_right_cauchy_zero hℓ₀ (lam ^ 2 : ℂ) v₄ hd4
    (by simp only [v₄, hkIterEvalL_hkOfContDiff, coe_rightEndpt, iteratedDeriv_zero, hr0])
    (by simp only [v₄, hkIterEvalL_hkOfContDiff, coe_rightEndpt, iteratedDeriv_one, hr1])
    (by simp only [v₄, hkIterEvalL_hkOfContDiff, coe_rightEndpt, hr2])
    (by simp only [v₄, hkIterEvalL_hkOfContDiff, coe_rightEndpt, hr3])
  have hev : hkIterEvalL hℓ₀ (by omega : 0 < 4) ⟨x, hx⟩ v₄ = clampedBeamMode lam a₁ a₂ x := by
    simp only [v₄, hkIterEvalL_hkOfContDiff, iteratedDeriv_zero]
  rw [hv4, map_zero] at hev; exact hev.symm

/-! ### 4. Exclusion of Purely Imaginary Eigenvalues and Spectral Location -/

/-- No point `i λ` (`λ ∈ ℝ`) on the imaginary axis is an eigenvalue of `𝒜`. -/
theorem not_eigenstate_imag_beamOperator {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (u : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain)
    (hu : ((lam : ℂ) * Complex.I) • (u : BeamState ℓ₀ ℓ hℓ₀ hℓ) -
      beamOperator ℓ₀ ℓ hℓ₀ hℓ u = 0) : u = 0 := by
  by_cases hlam : lam = 0
  · subst hlam; simp only [Complex.ofReal_zero, zero_mul, zero_smul, zero_sub, neg_eq_zero] at hu
    exact (beamOperator_bijective hℓ₀ hℓ).1 (hu.trans (beamOperator ℓ₀ ℓ hℓ₀ hℓ).map_zero.symm)
  · have hAu : beamOperator ℓ₀ ℓ hℓ₀ hℓ u =
        ((lam : ℂ) * Complex.I) • (u : BeamState ℓ₀ ℓ hℓ₀ hℓ) := (sub_eq_zero.mp hu).symm
    have hdiss := re_inner_beamOperator_self u
    have him_re : (⟪((lam : ℂ) * Complex.I) • (u : BeamState ℓ₀ ℓ hℓ₀ hℓ),
        (u : BeamState ℓ₀ ℓ hℓ₀ hℓ)⟫_ℂ).re = 0 := by
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp [sq]
    rw [hAu, him_re] at hdiss
    have hWx : hkIterDerivL (intervalOpens ℓ₀ ℓ) 1 2 (by omega) (domainW2 u).val = 0 :=
      norm_eq_zero.mp (eq_zero_of_pow_eq_zero (neg_eq_zero.mp hdiss.symm))
    have hd1W : hkDerivL (intervalOpens ℓ₀ ℓ) 1 (domainW2 u).val = 0 := by
      rw [hkIterDerivL_succ_apply, hkIterDerivL_zero] at hWx
      exact hkValueL_injective (intervalOpens ℓ₀ ℓ) 1 (hWx.trans (map_zero _).symm)
    have hW2 : domainW2 u = 0 := by
      apply norm_eq_zero.mp
      rw [H2Right.norm_def, hkIterDerivL_succ_apply, hd1W, map_zero, norm_zero]
    have hwVel : (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).wVel = 0 := by
      rw [← domainW2_spec u, hW2, H2Right.zero_val, map_zero]
    have hlamI_ne : (lam : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam) Complex.I_ne_zero
    have hw : (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).w = 0 := by
      have hcomp := congrArg BeamState.w hAu
      rw [beamOperator_w, BeamState.smul_w, hW2] at hcomp
      exact (smul_eq_zero.mp hcomp.symm).resolve_left hlamI_ne
    have hw4 : domainW4 u = 0 := hkLowerOrderLeL_injective (intervalOpens ℓ₀ ℓ) 2 4 (by omega) <| by
      rw [domainW4_spec, hw, H2Right.zero_val, map_zero]
    have hr0 : hkIterEvalL hℓ₀ (by omega : 0 < 4) (rightEndpt hℓ₀) (domainV4 u) = 0 := by
      rw [domain_trans_val, hw4, map_zero]
    have hr1 : hkIterEvalL hℓ₀ (by omega : 1 < 4) (rightEndpt hℓ₀) (domainV4 u) = 0 := by
      rw [domain_trans_d1, hw4, map_zero]
    have hr2 : hkIterEvalL hℓ₀ (by omega : 2 < 4) (rightEndpt hℓ₀) (domainV4 u) = 0 := by
      rw [domain_trans_d2, hw4, map_zero]
    have hr3 : hkIterEvalL hℓ₀ (by omega : 3 < 4) (rightEndpt hℓ₀) (domainV4 u) = 0 := by
      rw [domain_trans_d3, hw4, hW2, map_zero, map_zero, sub_zero]
    have hV2 : domainV2 u = ((lam : ℂ) * Complex.I) • (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).v := by
      have hcomp := congrArg BeamState.v hAu
      rwa [beamOperator_v, BeamState.smul_v] at hcomp
    have hvVel_eq : (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).vVel =
        ((lam : ℂ) * Complex.I) • hkValueL (intervalOpens 0 ℓ₀) 4 (domainV4 u) := by
      have hv_val : hkValueL (intervalOpens 0 ℓ₀) 2 (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.val =
          hkValueL (intervalOpens 0 ℓ₀) 4 (domainV4 u) := by
        rw [← domainV4_spec u, ← hkIterDerivL_zero (intervalOpens 0 ℓ₀) 2 (by omega),
          hkIterDerivL_hkLowerOrderLeL, hkIterDerivL_zero]
      rw [← domainV2_spec u, hV2, H2Left.smul_val, map_smul, hv_val]
    have hd4 : hkIterDerivL (intervalOpens 0 ℓ₀) 4 4 le_rfl (domainV4 u) =
        (lam ^ 2 : ℂ) • hkValueL (intervalOpens 0 ℓ₀) 4 (domainV4 u) := by
      have hcomp := congrArg BeamState.vVel hAu
      rw [beamOperator_vVel, BeamState.smul_vVel, hvVel_eq, smul_smul, neg_eq_iff_eq_neg,
        ← neg_smul] at hcomp
      refine hcomp.trans ?_
      congr 1; calc -(((lam : ℂ) * Complex.I) * ((lam : ℂ) * Complex.I))
        _ = -((lam : ℂ) ^ 2 * Complex.I ^ 2) := by ring
        _ = (lam ^ 2 : ℂ) := by rw [Complex.I_sq]; ring
    have hv4 : domainV4 u = 0 :=
      eq_zero_of_d4_eq_smul_and_right_cauchy_zero hℓ₀ (lam ^ 2 : ℂ) (domainV4 u) hd4 hr0 hr1 hr2 hr3
    have hv : (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).v = 0 := H2Left.ext <| by
      rw [← domainV4_spec u, hv4, map_zero, H2Left.zero_val]
    have hvVel : (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).vVel = 0 := by rw [hvVel_eq, hv4, map_zero, smul_zero]
    exact Subtype.ext (BeamState.ext hv hvVel hw hwVel)

/-- Every spectral point of `𝒜` lies strictly in the open left half-plane:
`σ(𝒜) ⊆ {z ∈ ℂ | Re z < 0}`. -/
theorem spectrum_beamOperator_subset_leftHalfPlane {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∀ z ∈ (beamOperator ℓ₀ ℓ hℓ₀ hℓ).spectrum, z.re < 0 := by
  intro z hz
  have hle := re_le_zero_of_mem_spectrum_beamOperator hℓ₀ hℓ hz
  refine lt_of_le_of_ne hle fun hre0 ↦ ?_
  obtain ⟨u, hu_ne, hu_eq⟩ := exists_eigenstate_of_mem_spectrum_beamOperator hℓ₀ hℓ hz
  have hz_eq : z = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre0]
  rw [hz_eq] at hu_eq
  exact hu_ne (congrArg Subtype.val (not_eigenstate_imag_beamOperator hℓ₀ hℓ z.im u hu_eq))

/-- Every point `(lam : ℂ) * i` on the imaginary axis belongs to the resolvent set `ρ(𝒜)`. -/
theorem imag_mem_resolventSet_beamOperator {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ) :
    (lam : ℂ) * Complex.I ∈ (beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolventSet := by
  by_contra hnot
  have hlt := spectrum_beamOperator_subset_leftHalfPlane hℓ₀ hℓ ((lam : ℂ) * Complex.I)
    ((LinearPMap.mem_spectrum_iff _ _).mpr hnot)
  have hre : ((lam : ℂ) * Complex.I).re = 0 := by simp
  linarith

/-- Symmetric form: `i * (lam : ℂ)` belongs to the resolvent set `ρ(𝒜)` for all `lam : ℝ`. -/
theorem imag_mul_mem_resolventSet_beamOperator {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ) :
    Complex.I * (lam : ℂ) ∈ (beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolventSet := by
  rw [mul_comm]; exact imag_mem_resolventSet_beamOperator hℓ₀ hℓ lam

/-- The spectrum `σ(𝒜)` is disjoint from the imaginary axis `i ℝ`. -/
theorem disjoint_spectrum_imagAxis_beamOperator {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    Disjoint (beamOperator ℓ₀ ℓ hℓ₀ hℓ).spectrum
      (Set.range fun lam : ℝ ↦ (lam : ℂ) * Complex.I) := by
  rw [Set.disjoint_iff]
  rintro z ⟨hz, lam, rfl⟩
  exact ((LinearPMap.mem_spectrum_iff _ _).mp hz) (imag_mem_resolventSet_beamOperator hℓ₀ hℓ lam)

end Papers.arxiv_2212_07110
end
