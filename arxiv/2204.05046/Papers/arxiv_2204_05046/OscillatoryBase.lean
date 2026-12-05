module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reuben Wheeler, "Root structures of
   polynomials with sparse exponents", arXiv:2204.05046, https://arxiv.org/abs/2204.05046.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.PhongStein.ComplexPolynomialCluster
public import PaperLib.Analysis.HarmonicAnalysis.PhongStein.PolynomialCluster
public import Papers.arxiv_2204_05046.HeightProcedure
public import Papers.arxiv_2204_05046.OscillatorySharpness
public import Papers.arxiv_2204_05046.SingleTierClustering

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.Polynomial

/-!
# Base Oscillatory Integral Bounds, Cluster Construction, and Errata Counterexamples

Formalization under standard Lean axioms of the oscillatory integral infrastructure and base
estimates from Reuben Wheeler, *Root structures of polynomials with sparse exponents*,
`arXiv:2204.05046`:

1. Sparse oscillatory phase polynomials (, `main.tex:142--144, 167`),
   derivatives, and real/complex dilation identities.
2. Recall of the Phong--Stein polynomial cluster bound (, `main.tex:150--153`)
   on finite intervals and for improper integrals.
3. Reusable tier-based cluster product construction (`main.tex:993--1009, 1012--1014`) yielding
   explicit `phongSteinClusterRadius` bounds for both `thm:oscIntEst` and refined estimates.
4. Hickman--Wright oscillatory integral bounds in the `k_1 ≥ L` regime (,
   `main.tex:145--148`, and complex analogue , `main.tex:165--169`).
5. Erratum 2 counterexample (`erratum_oscIntEstFine_unrescaled`) showing that the literal
   unrescaled hypothesis `max_j |y_j|^{1/k_j} = |y_m|^{1/k_m}` in `thm:oscIntEstFine` fails
   without prior rescaling to `max_j |y_j| = 1`.
6. Final proposition (`main.tex:1018--1031`): Erratum 3 counterexample
   (`erratum_finalProp_without_leading_dominance`) showing necessity of leading-term dominance,
   together with the sharp repaired estimate (`oscIntEst_large_x`).
-/

public section

namespace Papers.arxiv_2204_05046

open Finset Polynomial Filter MeasureTheory
open scoped Topology ContDiff

noncomputable section

private lemma rpow_pow_nat {x : ℝ} (hx : 0 ≤ x) (y : ℝ) (n : ℕ) :
    (x ^ y) ^ n = x ^ (y * (n : ℝ)) := by
  rw [← Real.rpow_natCast (x ^ y), ← Real.rpow_mul hx]

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma tendsto_finset_sum_nhds {ι α : Type*} {E : Type*}
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] {l : Filter α}
    (s : Finset ι) {f : ι → α → E} {g : ι → E}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma one_le_k_last {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ} (hk : StrictMono k) :
    1 ≤ k (Fin.last L) := by
  have hlt := hk (Fin.lt_def.mpr (by change 0 < L; omega) : (0 : Fin (L + 1)) < Fin.last L); omega

/-! ### 1. Sparse Oscillatory Phase Polynomials and Scaling -/

section SparsePhase

/-- Real sparse oscillatory phase polynomial (, `main.tex:142--144`):
`Φ(t) = ∑ j, (c j / (k j + 1)) * t ^ (k j + 1)`. When `k 0 = 0`, the `j = 0` term is `c 0 * t`. -/
def sparsePhaseReal {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin (L + 1), C (c j / ((k j + 1 : ℕ) : ℝ)) * X ^ (k j + 1)

theorem sparsePhaseReal_def {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ) :
    sparsePhaseReal k c =
      ∑ j : Fin (L + 1), C (c j / ((k j + 1 : ℕ) : ℝ)) * X ^ (k j + 1) := by rfl

@[simp] theorem eval_sparsePhaseReal {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ) (t : ℝ) :
    (sparsePhaseReal k c).eval t =
      ∑ j : Fin (L + 1), c j / ((k j + 1 : ℕ) : ℝ) * t ^ (k j + 1) := by
  simp [sparsePhaseReal_def, Polynomial.eval_finsetSum]

theorem eval_sparsePhaseReal_zero {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ) :
    (sparsePhaseReal k c).eval 0 = 0 := by simp [eval_sparsePhaseReal]

@[simp] theorem derivative_sparsePhaseReal {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ) :
    (sparsePhaseReal k c).derivative = sparsePolyReal k c := by
  rw [sparsePhaseReal_def, sparsePolyReal_def, Polynomial.derivative_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_X_pow, ← mul_assoc, ← C_mul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), Nat.add_sub_cancel]

theorem natDegree_derivative_sparsePhaseReal {L : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) {c : Fin (L + 1) → ℝ} (hcL : c (Fin.last L) ≠ 0) :
    (sparsePhaseReal k c).derivative.natDegree = k (Fin.last L) := by
  rw [derivative_sparsePhaseReal, natDegree_sparsePolyReal hk hcL]

theorem leadingCoeff_derivative_sparsePhaseReal {L : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) {c : Fin (L + 1) → ℝ} (hcL : c (Fin.last L) ≠ 0) :
    (sparsePhaseReal k c).derivative.leadingCoeff = c (Fin.last L) := by
  rw [Polynomial.leadingCoeff, natDegree_derivative_sparsePhaseReal hk hcL,
    derivative_sparsePhaseReal, coeff_sparsePolyReal_apply hk]

theorem eval_sparsePhaseReal_div {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    (sparsePhaseReal k c).eval (t / σ) =
      (sparsePhaseReal k (fun j ↦ c j / σ ^ (k j + 1))).eval t := by
  simp only [eval_sparsePhaseReal]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [div_pow]; field_simp [hσ, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k j))]

theorem eval_sparsePhaseReal_mul {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ) (R s : ℝ) :
    (sparsePhaseReal k c).eval (R * s) =
      (sparsePhaseReal k (fun j ↦ c j * R ^ (k j + 1))).eval s := by
  simp only [eval_sparsePhaseReal]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring

/-- Complex sparse oscillatory phase polynomial (`main.tex:167`):
`Φ(z) = ∑ j, (c j / (k j + 1)) * z ^ (k j + 1)`. -/
def sparsePhaseComplex {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ) : ℂ[X] :=
  ∑ j : Fin (L + 1), C (c j / ((k j + 1 : ℕ) : ℂ)) * X ^ (k j + 1)

theorem sparsePhaseComplex_def {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ) :
    sparsePhaseComplex k c =
      ∑ j : Fin (L + 1), C (c j / ((k j + 1 : ℕ) : ℂ)) * X ^ (k j + 1) := by rfl

@[simp] theorem eval_sparsePhaseComplex {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ)
    (w : ℂ) :
    (sparsePhaseComplex k c).eval w =
      ∑ j : Fin (L + 1), c j / ((k j + 1 : ℕ) : ℂ) * w ^ (k j + 1) := by
  simp [sparsePhaseComplex_def, Polynomial.eval_finsetSum]

theorem eval_sparsePhaseComplex_zero {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ) :
    (sparsePhaseComplex k c).eval 0 = 0 := by simp [eval_sparsePhaseComplex]

@[simp] theorem derivative_sparsePhaseComplex {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ) :
    (sparsePhaseComplex k c).derivative = sparsePoly k c := by
  rw [sparsePhaseComplex_def, sparsePoly_def, Polynomial.derivative_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_X_pow, ← mul_assoc, ← C_mul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), Nat.add_sub_cancel]

theorem natDegree_derivative_sparsePhaseComplex {L : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) ≠ 0) :
    (sparsePhaseComplex k c).derivative.natDegree = k (Fin.last L) := by
  rw [derivative_sparsePhaseComplex, natDegree_sparsePoly hk hcL]

theorem leadingCoeff_derivative_sparsePhaseComplex {L : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) ≠ 0) :
    (sparsePhaseComplex k c).derivative.leadingCoeff = c (Fin.last L) := by
  rw [derivative_sparsePhaseComplex, leadingCoeff_sparsePoly hk hcL]

theorem map_ofReal_sparsePhaseReal {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ) :
    (sparsePhaseReal k c).map Complex.ofRealHom = sparsePhaseComplex k (fun j ↦ (c j : ℂ)) := by
  simp [sparsePhaseReal_def, sparsePhaseComplex_def, Polynomial.map_sum]

theorem eval_sparsePhaseComplex_div {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) (w : ℂ) :
    (sparsePhaseComplex k c).eval (w / (σ : ℂ)) =
      (sparsePhaseComplex k (fun j ↦ c j / ((σ : ℂ) ^ (k j + 1)))).eval w := by
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  simp only [eval_sparsePhaseComplex]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [div_pow]; field_simp [hσC, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k j))]

theorem complexOscPhase_sparsePhaseComplex_smul_inv {L : ℕ} (k : Fin (L + 1) → ℕ)
    (c : Fin (L + 1) → ℂ) {σ : ℝ} (hσ : σ ≠ 0) (w : ℂ) :
    complexOscPhase (sparsePhaseComplex k c) (σ⁻¹ • w) =
      complexOscPhase (sparsePhaseComplex k (fun j ↦ c j / ((σ : ℂ) ^ (k j + 1)))) w := by
  have hsmul : σ⁻¹ • w = w / (σ : ℂ) := by
    rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
  simp only [complexOscPhase_apply, hsmul, eval_sparsePhaseComplex_div k c hσ]

/-- Real interval oscillatory integral change of variables `s = σ * t` (`main.tex:987--989`). -/
theorem norm_intervalIntegral_exp_I_sparsePhaseReal_rescale {L : ℕ}
    (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ) {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ))‖ =
      σ⁻¹ * ‖∫ s in (σ * a)..(σ * b),
        Complex.exp (Complex.I *
          (((sparsePhaseReal k (fun j ↦ c j / σ ^ (k j + 1))).eval s : ℝ) : ℂ))‖ := by
  let Φ' : ℝ[X] := sparsePhaseReal k (fun j ↦ c j / σ ^ (k j + 1))
  have hpt : (fun t : ℝ ↦ Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ))) =
      fun t : ℝ ↦ Complex.exp (Complex.I * (((Φ'.eval (σ * t) : ℝ) : ℂ))) := funext fun t ↦ by
    have h1 := eval_sparsePhaseReal_div k c hσ.ne' (σ * t)
    rw [mul_div_cancel_left₀ t hσ.ne'] at h1; rw [h1]
  rw [hpt, intervalIntegral.integral_comp_mul_left
    (f := fun s : ℝ ↦ Complex.exp (Complex.I * (((Φ'.eval s : ℝ) : ℂ)))) hσ.ne',
    norm_smul, Real.norm_of_nonneg (inv_pos.mpr hσ).le]

/-- Improper oscillatory integral change of variables `t = R * s` for `R > 0`. -/
theorem tendsto_improper_integral_exp_I_comp_mul_left {Φ Ψ : ℝ[X]} {R : ℝ} (hR : 0 < R)
    (heq : ∀ s : ℝ, Φ.eval (R * s) = Ψ.eval s) {J : ℂ}
    (hJ : Filter.Tendsto
      (fun p : ℝ × ℝ ↦ ∫ s in p.1..p.2, Complex.exp (Complex.I * ((Ψ.eval s : ℝ) : ℂ)))
      (Filter.atBot ×ˢ Filter.atTop) (𝓝 J)) :
    Filter.Tendsto
      (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ)))
      (Filter.atBot ×ˢ Filter.atTop) (𝓝 ((R : ℂ) * J)) := by
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  have hmap : Filter.Tendsto (fun p : ℝ × ℝ ↦ (R⁻¹ * p.1, R⁻¹ * p.2))
      (Filter.atBot ×ˢ Filter.atTop) (Filter.atBot ×ˢ Filter.atTop) :=
    Filter.Tendsto.prodMk
      ((Filter.Tendsto.const_mul_atBot hRi Filter.tendsto_id).comp Filter.tendsto_fst)
      ((Filter.Tendsto.const_mul_atTop hRi Filter.tendsto_id).comp Filter.tendsto_snd)
  refine ((hJ.comp hmap).const_mul (R : ℂ)).congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  have h1 : (fun s : ℝ ↦ Complex.exp (Complex.I * ((Ψ.eval s : ℝ) : ℂ))) =
      fun s : ℝ ↦ Complex.exp (Complex.I * ((Φ.eval (R * s) : ℝ) : ℂ)) :=
    funext fun s ↦ by rw [heq s]
  rw [h1, intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ ↦ Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ))) hR.ne',
    mul_inv_cancel_left₀ hR.ne', mul_inv_cancel_left₀ hR.ne', Complex.real_smul, Complex.ofReal_inv,
    ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne'), one_mul]

/-- Complex 2D oscillatory integral scaling under `w ↦ σ⁻¹ • w` (`σ > 0`). -/
theorem norm_integral_exp_I_complexOscPhase_sparsePhaseComplex_rescale {L : ℕ}
    (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ) {σ : ℝ} (hσ : 0 < σ) (φ : ℂ → ℂ) :
    ‖∫ w : ℂ, Complex.exp (Complex.I * (complexOscPhase (sparsePhaseComplex k c) w : ℂ)) * φ w‖ =
      (σ ^ 2)⁻¹ * ‖∫ w : ℂ,
        Complex.exp (Complex.I *
          (complexOscPhase (sparsePhaseComplex k (fun j ↦ c j / ((σ : ℂ) ^ (k j + 1)))) w : ℂ)) *
          φ (σ⁻¹ • w)‖ := by
  let F : ℂ → ℂ := fun w ↦
    Complex.exp (Complex.I * (complexOscPhase (sparsePhaseComplex k c) w : ℂ)) * φ w
  have hcomp := MeasureTheory.Measure.integral_comp_smul volume F σ⁻¹
  rw [Complex.finrank_real_complex, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg σ)] at hcomp
  have hpt : (fun w : ℂ ↦ F (σ⁻¹ • w)) = fun w : ℂ ↦
      Complex.exp (Complex.I *
        (complexOscPhase (sparsePhaseComplex k (fun j ↦ c j / ((σ : ℂ) ^ (k j + 1)))) w : ℂ)) *
        φ (σ⁻¹ • w) := funext fun w ↦ by
    dsimp only [F]; rw [complexOscPhase_sparsePhaseComplex_smul_inv k c hσ.ne' w]
  rw [hpt] at hcomp
  have hnorm := congrArg (fun z : ℂ ↦ (σ ^ 2)⁻¹ * ‖z‖) hcomp
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg σ), ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne'), one_mul] at hnorm
  exact hnorm.symm

theorem contDiff_comp_smul_inv {φ : ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (σ : ℝ) :
    ContDiff ℝ 2 (fun w : ℂ ↦ φ (σ⁻¹ • w)) :=
  hφ.comp ((contDiff_id (𝕜 := ℝ)).const_smul σ⁻¹)

theorem hasCompactSupport_comp_smul_inv {φ : ℂ → ℂ} (hsupp : HasCompactSupport φ)
    {σ : ℝ} (hσ : 0 < σ) : HasCompactSupport (fun w : ℂ ↦ φ (σ⁻¹ • w)) :=
  hsupp.comp_homeomorph (Homeomorph.smulOfNeZero σ⁻¹ (inv_ne_zero hσ.ne'))

/-- Dominant coefficient scale `σ = max_{1 ≤ j ≤ L} |c j|^{1/(k j + 1)}` for real phases. -/
def oscScaleReal {L : ℕ} (hL : 1 ≤ L) (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin L)).sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun j ↦
    |c j.succ| ^ (1 / ((k j.succ + 1 : ℕ) : ℝ))

theorem oscScaleReal_def {L : ℕ} (hL : 1 ≤ L) (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ) :
    oscScaleReal hL k c = (Finset.univ : Finset (Fin L)).sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
      fun j ↦ |c j.succ| ^ (1 / ((k j.succ + 1 : ℕ) : ℝ)) := by rfl

/-- Dominant coefficient scale `σ = max_{1 ≤ j ≤ L} ‖c j‖^{1/(k j + 1)}` for complex phases. -/
def oscScaleComplex {L : ℕ} (hL : 1 ≤ L) (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ) : ℝ :=
  (Finset.univ : Finset (Fin L)).sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun j ↦
    ‖c j.succ‖ ^ (1 / ((k j.succ + 1 : ℕ) : ℝ))

theorem oscScaleComplex_def {L : ℕ} (hL : 1 ≤ L) (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ) :
    oscScaleComplex hL k c = (Finset.univ : Finset (Fin L)).sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
      fun j ↦ ‖c j.succ‖ ^ (1 / ((k j.succ + 1 : ℕ) : ℝ)) := by rfl

theorem oscScaleReal_eq_oscScaleComplex {L : ℕ} (hL : 1 ≤ L) (k : Fin (L + 1) → ℕ)
    (c : Fin (L + 1) → ℝ) : oscScaleReal hL k c = oscScaleComplex hL k (fun j ↦ (c j : ℂ)) := by
  simp [oscScaleReal_def, oscScaleComplex_def, Complex.norm_real]

theorem rpow_le_oscScaleComplex {L : ℕ} (hL : 1 ≤ L) (k : Fin (L + 1) → ℕ)
    (c : Fin (L + 1) → ℂ) (j : Fin L) :
    ‖c j.succ‖ ^ (1 / ((k j.succ + 1 : ℕ) : ℝ)) ≤ oscScaleComplex hL k c :=
  Finset.le_sup' (f := fun i : Fin L ↦ ‖c i.succ‖ ^ (1 / ((k i.succ + 1 : ℕ) : ℝ)))
    (Finset.mem_univ j)

theorem oscScaleComplex_pos {L : ℕ} (hL : 1 ≤ L) (k : Fin (L + 1) → ℕ)
    {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) ≠ 0) : 0 < oscScaleComplex hL k c := by
  have hle := rpow_le_oscScaleComplex hL k c ⟨L - 1, by omega⟩
  rw [show (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L from Fin.ext (by simp; omega)] at hle
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hcL) _).trans_le hle

theorem oscScaleReal_pos {L : ℕ} (hL : 1 ≤ L) (k : Fin (L + 1) → ℕ)
    {c : Fin (L + 1) → ℝ} (hcL : c (Fin.last L) ≠ 0) : 0 < oscScaleReal hL k c := by
  rw [oscScaleReal_eq_oscScaleComplex]
  exact oscScaleComplex_pos hL k (Complex.ofReal_ne_zero.mpr hcL)

theorem norm_rescaled_le_one {L : ℕ} (hL : 1 ≤ L) (k : Fin (L + 1) → ℕ)
    {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) ≠ 0) (j : Fin L) :
    ‖c j.succ / ((oscScaleComplex hL k c : ℂ) ^ (k j.succ + 1))‖ ≤ 1 := by
  have hσ : 0 < oscScaleComplex hL k c := oscScaleComplex_pos hL k hcL
  rw [norm_div, norm_pow, Complex.norm_of_nonneg hσ.le]
  refine (div_le_one (pow_pos hσ _)).mpr ?_
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _)
    (rpow_le_oscScaleComplex hL k c j) (k j.succ + 1)
  rwa [rpow_pow_nat (norm_nonneg _),
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), Real.rpow_one] at hpow

theorem exists_norm_rescaled_eq_one {L : ℕ} (hL : 1 ≤ L) (k : Fin (L + 1) → ℕ)
    {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) ≠ 0) :
    ∃ m : Fin L, ‖c m.succ / ((oscScaleComplex hL k c : ℂ) ^ (k m.succ + 1))‖ = 1 := by
  have hσ : 0 < oscScaleComplex hL k c := oscScaleComplex_pos hL k hcL
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hL⟩, Finset.mem_univ _⟩ :
    (Finset.univ : Finset (Fin L)).Nonempty)
    (fun i : Fin L ↦ ‖c i.succ‖ ^ (1 / ((k i.succ + 1 : ℕ) : ℝ)))
  rw [← oscScaleComplex_def hL k c] at hm
  refine ⟨m, ?_⟩
  rw [norm_div, norm_pow, Complex.norm_of_nonneg hσ.le]
  have h1 := congrArg (fun x : ℝ ↦ x ^ (k m.succ + 1)) hm
  rw [rpow_pow_nat (norm_nonneg _),
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), Real.rpow_one] at h1
  rw [← h1, div_self (pow_ne_zero _ hσ.ne')]

theorem inv_oscScaleReal_le {L : ℕ} (hL : 1 ≤ L) (k : Fin (L + 1) → ℕ)
    {c : Fin (L + 1) → ℝ} {j : Fin (L + 1)} (hj1 : 1 ≤ j.1) (hcj : c j ≠ 0) :
    (oscScaleReal hL k c)⁻¹ ≤ |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) := by
  have hj_eq : j = (⟨j.1 - 1, by omega⟩ : Fin L).succ := Fin.ext (by simp; omega)
  have hle : |c j| ^ (1 / ((k j + 1 : ℕ) : ℝ)) ≤ oscScaleReal hL k c := by
    rw [oscScaleReal_eq_oscScaleComplex]
    simpa [← hj_eq, Complex.norm_real] using
      rpow_le_oscScaleComplex hL k (fun i ↦ (c i : ℂ)) ⟨j.1 - 1, by omega⟩
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos (abs_pos.mpr hcj) _) hle
  rwa [← Real.rpow_neg (abs_nonneg _), ← neg_div] at hinv

theorem inv_sq_oscScaleComplex_le {L : ℕ} (hL : 1 ≤ L) (k : Fin (L + 1) → ℕ)
    {c : Fin (L + 1) → ℂ} {j : Fin (L + 1)} (hj1 : 1 ≤ j.1) (hcj : c j ≠ 0) :
    (oscScaleComplex hL k c ^ 2)⁻¹ ≤ ‖c j‖ ^ (-(2 : ℝ) / ((k j + 1 : ℕ) : ℝ)) := by
  have hj_eq : j = (⟨j.1 - 1, by omega⟩ : Fin L).succ := Fin.ext (by simp; omega)
  have hle : ‖c j‖ ^ (1 / ((k j + 1 : ℕ) : ℝ)) ≤ oscScaleComplex hL k c := by
    simpa [← hj_eq] using rpow_le_oscScaleComplex hL k c ⟨j.1 - 1, by omega⟩
  have hpos : 0 < ‖c j‖ ^ (1 / ((k j + 1 : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hcj) _
  refine (inv_anti₀ (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hle 2)).trans_eq ?_
  rw [rpow_pow_nat (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]; congr 1; push_cast; ring

end SparsePhase

/-! ### 2. Recall of the Phong--Stein Cluster Bound -/

section StePhoRecall

/-- Finite-interval Phong--Stein cluster bound (, `main.tex:150--153`) for a
real sparse phase polynomial `sparsePhaseReal k c`. -/
theorem stePho_interval {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) {c : Fin (L + 1) → ℝ} (hcL : c (Fin.last L) ≠ 0)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePolyReal k c) z)
    (a b : ℝ) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ))‖ ≤
      phongSteinClusterConst (k (Fin.last L)) *
        phongSteinClusterRadius (c (Fin.last L) : ℂ) z := by
  have h := norm_integral_exp_I_polynomial_le_cluster (one_le_k_last hL hk)
    (natDegree_derivative_sparsePhaseReal hk hcL) (by rwa [derivative_sparsePhaseReal]) a b
  rwa [leadingCoeff_derivative_sparsePhaseReal hk hcL] at h

/-- Improper-integral Phong--Stein cluster bound (, `main.tex:150--153`) for a
real sparse phase polynomial `sparsePhaseReal k c`. -/
theorem stePho_improper {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) {c : Fin (L + 1) → ℝ} (hcL : c (Fin.last L) ≠ 0)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePolyReal k c) z) :
    ∃ I : ℂ,
      Filter.Tendsto
        (fun p : ℝ × ℝ ↦
          ∫ t in p.1..p.2, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ)))
        (Filter.atBot ×ˢ Filter.atTop) (𝓝 I) ∧
      ‖I‖ ≤ phongSteinClusterConst (k (Fin.last L)) *
        phongSteinClusterRadius (c (Fin.last L) : ℂ) z := by
  have h := exists_improper_integral_exp_I_polynomial (one_le_k_last hL hk)
    (natDegree_derivative_sparsePhaseReal hk hcL) (by rwa [derivative_sparsePhaseReal])
  rwa [leadingCoeff_derivative_sparsePhaseReal hk hcL] at h

end StePhoRecall

/-! ### 3. Reusable Tier-Based Cluster Product Construction -/

section ClusterConstruction

private lemma filter_lt_eq_image_castLE {K D : ℕ} (hD : D ≤ K) :
    (Finset.univ : Finset (Fin K)).filter (fun u ↦ u.1 < D) =
      (Finset.univ : Finset (Fin D)).image (Fin.castLE hD) := by
  ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun hu ↦ ⟨⟨u.1, hu⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.isLt⟩

private lemma prod_filter_lt_eq_fin_prod {K D : ℕ} (hD : D ≤ K) (f : Fin K → ℝ) :
    ∏ u ∈ (Finset.univ : Finset (Fin K)).filter (fun u ↦ u.1 < D), f u =
      ∏ t : Fin D, f (Fin.castLE hD t) := by
  rw [filter_lt_eq_image_castLE hD, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective hD h)]

private lemma card_filter_lt_fin {K D : ℕ} (hD : D ≤ K) :
    ((Finset.univ : Finset (Fin K)).filter (fun u ↦ u.1 < D)).card = D := by
  rw [filter_lt_eq_image_castLE hD, Finset.card_image_of_injective _ (Fin.castLE_injective hD),
    Finset.card_fin]

/-- Reusable cluster product construction (`main.tex:993--1009, 1012--1014`):
under a tier regime with between-tier separation factor `2`, if all roots in small tiers
(`r.1 ≥ s₁`) fit among the `d` smallest roots and every root `z i` in a large tier (`r.1 < s₁`)
has at most `d` roots in `B(z i, ε * ‖z i‖)`, then every root index `j` belongs to a `d`-cluster
`C` whose exterior distance product dominates the product of the `K - d` largest root norms. -/
theorem exists_cluster_prod_ge_of_tier_bound {L s : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {z : Fin (k (Fin.last L)) → ℂ}
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep)
    (hroot_sep : ∀ r₁ r₂ : Fin s, r₁ < r₂ →
      ∀ i₁ ∈ tierRootIdxSet k l r₁, ∀ i₂ ∈ tierRootIdxSet k l r₂, 2 * ‖z i₂‖ ≤ ‖z i₁‖)
    {d : ℕ} (hd1 : 1 ≤ d) (hdK : d ≤ k (Fin.last L))
    {s₁ : ℕ} (hs₁ : s₁ ≤ s) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hsmall : k (Fin.last L) - d ≤ cumGapDeg k (tierPrefix l ⟨s₁, Nat.lt_succ_of_le hs₁⟩))
    (hlarge : ∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r,
      (Finset.univ.filter fun u ↦ dist (z u) (z i) < ε * ‖z i‖).card ≤ d)
    (j : Fin (k (Fin.last L))) :
    ∃ C : Finset (Fin (k (Fin.last L))),
      j ∈ C ∧ C.card = d ∧
      (ε / M_in) ^ (k (Fin.last L) - d) *
          (∏ r : Fin (k (Fin.last L) - d), ‖z (Fin.castLE (Nat.sub_le _ _) r)‖) ≤
        ∏ u ∈ Finset.univ \ C, ‖z j - z u‖ := by
  classical
  let K := k (Fin.last L)
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
  have hratio_pos : 0 < ε / M_in := div_pos hε_pos hMin_pos
  have hratio_le : ε / M_in ≤ 1 / 2 := (div_le_self hε_pos.le hreg.one_le_in).trans hε_le
  obtain ⟨r, hrj⟩ := exists_tierRootIdxSet hk0 hreg j
  set D_prev := cumGapDeg k (tierPrefix l r.castSucc)
  have hD_prev_le : D_prev ≤ K := cumGapDeg_le_last k _
  have hj_ge : D_prev ≤ j.1 := ((mem_tierRootIdxSet_iff k l r j).mp hrj).1
  have hhigher_diff : ∀ u : Fin K, u.1 < D_prev → (1 / 2 : ℝ) * ‖z u‖ ≤ ‖z j - z u‖ := by
    intro u hu
    obtain ⟨r', hr'lt, hr'u⟩ := exists_tier_of_lt_cumGapDeg k l r.castSucc hu
    have hsep := hroot_sep r' r hr'lt u hr'u j hrj
    have htri : ‖z u‖ - ‖z j‖ ≤ ‖z j - z u‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le (z u) (z j)
    linarith
  by_cases hcase : K - d ≤ D_prev
  · let C : Finset (Fin K) := Finset.univ.filter fun u ↦ K - d ≤ u.1
    have hcompl : Finset.univ \ C = Finset.univ.filter fun u : Fin K ↦ u.1 < K - d := by
      ext u; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, C, Finset.mem_filter, not_le]
    have hcard_compl : (Finset.univ \ C).card = K - d := by
      rw [hcompl]; exact card_filter_lt_fin (Nat.sub_le K d)
    have hcardC : C.card = d := by
      have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
      rw [hcard_compl, Finset.card_fin] at hsum; omega
    refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcase.trans hj_ge⟩, hcardC, ?_⟩
    have hprod_ge : ∏ u ∈ Finset.univ \ C, ((1 / 2 : ℝ) * ‖z u‖) ≤
        ∏ u ∈ Finset.univ \ C, ‖z j - z u‖ :=
      prod_le_prod_nonneg (fun _ _ ↦ by positivity) fun u hu ↦ by
        rw [hcompl, Finset.mem_filter] at hu; exact hhigher_diff u (hu.2.trans_le hcase)
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_compl, hcompl,
      prod_filter_lt_eq_fin_prod (Nat.sub_le K d)] at hprod_ge
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hratio_pos.le hratio_le _)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans (by rwa [← hcompl] at hprod_ge)
  · push Not at hcase
    have hr_lt_s1 : r.1 < s₁ := by
      by_contra hge; push Not at hge
      have hle_pref : tierPrefix l ⟨s₁, Nat.lt_succ_of_le hs₁⟩ ≤ tierPrefix l r.castSucc :=
        tierPrefix_monotone l (Fin.mk_le_mk.mpr hge : ⟨s₁, Nat.lt_succ_of_le hs₁⟩ ≤ r.castSucc)
      have := hsmall.trans (cumGapDeg_monotone hk.monotone hle_pref); omega
    let H : Finset (Fin K) := higherTierIdxSet k l r
    let Lset : Finset (Fin K) := Finset.univ \ H
    let B : Finset (Fin K) := Finset.univ.filter fun u ↦ dist (z u) (z j) < ε * ‖z j‖
    let B' : Finset (Fin K) := insert j B
    have hB_sub : B ⊆ Lset := fun u hu ↦ by
      simp only [Lset, Finset.mem_sdiff, Finset.mem_univ, true_and, H, mem_higherTierIdxSet_iff,
        not_lt]
      by_contra hlt; push Not at hlt
      have hdist : (1 / 2 : ℝ) * ‖z u‖ ≤ dist (z u) (z j) := by
        rw [dist_eq_norm, norm_sub_rev]; exact hhigher_diff u hlt
      obtain ⟨r', hr'lt, hr'u⟩ := exists_tier_of_lt_cumGapDeg k l r.castSucc hlt
      have hsep := hroot_sep r' r hr'lt u hr'u j hrj
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      linarith [mul_le_mul_of_nonneg_right hε_le (norm_nonneg (z j)), norm_nonneg (z j)]
    have hB'_sub : B' ⊆ Lset := Finset.insert_subset_iff.mpr
      ⟨by simp only [Lset, Finset.mem_sdiff, Finset.mem_univ, true_and, H,
        mem_higherTierIdxSet_iff, not_lt]; exact hj_ge, hB_sub⟩
    have hB'_card : B'.card ≤ d := by
      by_cases hzj : ‖z j‖ = 0
      · have hBe : B = ∅ := by
          ext u; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hzj, mul_zero,
            Finset.notMem_empty, iff_false, not_lt]; exact dist_nonneg
        simpa [B', hBe] using hd1
      · have hjB : j ∈ B := by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, dist_self]
          exact mul_pos hε_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzj))
        dsimp only [B']; rw [Finset.insert_eq_of_mem hjB]; exact hlarge r hr_lt_s1 j hrj
    have hcardH : H.card = D_prev := card_higherTierIdxSet k l r
    have hcardLset : Lset.card = K - D_prev := by
      rw [show Lset = Finset.univ \ H from rfl,
        Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_fin, hcardH]
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq
      (show d - B'.card ≤ (Lset \ B').card by
        rw [Finset.card_sdiff_of_subset hB'_sub, hcardLset]; omega)
    let C : Finset (Fin K) := B' ∪ E
    have hdisj_B'E : Disjoint B' E :=
      Finset.disjoint_of_subset_right hE_sub Finset.disjoint_sdiff
    have hC_sub_Lset : C ⊆ Lset :=
      Finset.union_subset hB'_sub (hE_sub.trans Finset.sdiff_subset)
    have hC_card : C.card = d := by
      rw [Finset.card_union_of_disjoint hdisj_B'E, hE_card]; omega
    refine ⟨C, Finset.mem_union_left E (Finset.mem_insert_self j B), hC_card, ?_⟩
    have hcompl_eq : Finset.univ \ C = H ∪ (Lset \ C) := by
      ext u; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Lset]
      by_cases huH : u ∈ H
      · have huC : u ∉ C := fun h ↦ by have := hC_sub_Lset h; simp [Lset, huH] at this
        simp [huH, huC]
      · simp [huH]
    have hdisj_HL : Disjoint H (Lset \ C) :=
      Finset.disjoint_of_subset_right Finset.sdiff_subset (by simp [Lset, Finset.disjoint_sdiff])
    have hcard_tail : (Lset \ C).card = (K - d) - D_prev := by
      rw [Finset.card_sdiff_of_subset hC_sub_Lset, hcardLset, hC_card]; omega
    have hH_prod : (1 / 2 : ℝ) ^ D_prev * ∏ t : Fin D_prev, ‖z (Fin.castLE hD_prev_le t)‖ ≤
        ∏ u ∈ H, ‖z j - z u‖ := by
      have h1 : ∏ u ∈ H, ((1 / 2 : ℝ) * ‖z u‖) ≤ ∏ u ∈ H, ‖z j - z u‖ :=
        prod_le_prod_nonneg (fun _ _ ↦ by positivity) fun u hu ↦
          hhigher_diff u ((mem_higherTierIdxSet_iff k l r u).mp hu)
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcardH] at h1
      have hH_eq : ∏ u ∈ H, ‖z u‖ = ∏ t : Fin D_prev, ‖z (Fin.castLE hD_prev_le t)‖ := by
        rw [show H = Finset.univ.filter fun u : Fin K ↦ u.1 < D_prev from
          higherTierIdxSet_def k l r, prod_filter_lt_eq_fin_prod hD_prev_le]
      rwa [hH_eq] at h1
    have href_le : tierRefHeight k z l r ≤ M_in * ‖z j‖ := (hreg.within_tier r j hrj).1
    have htail_prod :
        ((ε / M_in) * tierRefHeight k z l r) ^ ((K - d) - D_prev) ≤
          ∏ u ∈ Lset \ C, ‖z j - z u‖ := by
      have h1 : ∏ _u ∈ Lset \ C, ((ε / M_in) * tierRefHeight k z l r) ≤
          ∏ u ∈ Lset \ C, ‖z j - z u‖ :=
        prod_le_prod_nonneg
          (fun _ _ ↦ mul_nonneg hratio_pos.le (tierRefHeight_nonneg k z l r)) fun u hu ↦ by
            have huB : u ∉ B := fun h ↦
              (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left E (Finset.mem_insert_of_mem h))
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at huB
            rw [dist_eq_norm, norm_sub_rev] at huB
            have hle1 : (ε / M_in) * tierRefHeight k z l r ≤ ε * ‖z j‖ := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hMin_pos]
              linarith [mul_le_mul_of_nonneg_left href_le hε_pos.le]
            exact hle1.trans huB
      rwa [Finset.prod_const, hcard_tail] at h1
    have hpref_lt : tierPrefix l r.castSucc + 1 ≤ L := by
      have h1 := tierPrefix_succ l r
      have h2 := tierPrefix_monotone l (Fin.le_last r.succ)
      rw [tierPrefix_last, hreg.sum_l] at h2; have := hreg.l_pos r; omega
    have hrem_le :
        ∏ t ∈ (Finset.univ : Finset (Fin (K - d))).filter (fun t ↦ D_prev ≤ t.1),
            ‖z (Fin.castLE (Nat.sub_le K d) t)‖ ≤
          tierRefHeight k z l r ^ ((K - d) - D_prev) := by
      have hcard_rem :
          ((Finset.univ : Finset (Fin (K - d))).filter (fun t ↦ D_prev ≤ t.1)).card =
            (K - d) - D_prev := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (K - d)))) (p := fun t ↦ t.1 < D_prev)
        have hlt_c := card_filter_lt_fin (by omega : D_prev ≤ K - d)
        have hneg : (Finset.univ : Finset (Fin (K - d))).filter (fun t ↦ ¬t.1 < D_prev) =
            (Finset.univ : Finset (Fin (K - d))).filter (fun t ↦ D_prev ≤ t.1) := by
          ext t; simp [not_lt]
        rw [hneg, hlt_c, Finset.card_fin] at hpart; omega
      exact (prod_le_prod_nonneg (g := fun _ ↦ tierRefHeight k z l r) (fun _ _ ↦ norm_nonneg _)
        fun t ht ↦ by
          rw [Finset.mem_filter] at ht; rw [tierRefHeight_def]
          exact norm_root_le_refHeight_of_ge hk hanti (by omega) hpref_lt
            (i := Fin.castLE (Nat.sub_le K d) t) (by simpa [D_prev] using ht.2)).trans_eq
        (by rw [Finset.prod_const, hcard_rem])
    have hsplit_top :
        ∏ t : Fin (K - d), ‖z (Fin.castLE (Nat.sub_le K d) t)‖ =
          (∏ t : Fin D_prev, ‖z (Fin.castLE hD_prev_le t)‖) *
            ∏ t ∈ (Finset.univ : Finset (Fin (K - d))).filter (fun t ↦ D_prev ≤ t.1),
              ‖z (Fin.castLE (Nat.sub_le K d) t)‖ := by
      rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
        (p := fun t : Fin (K - d) ↦ t.1 < D_prev)]
      congr 1
      · rw [prod_filter_lt_eq_fin_prod (by omega : D_prev ≤ K - d)]; rfl
      · exact Finset.prod_congr (by ext t; simp [not_lt]) fun _ _ ↦ rfl
    rw [hcompl_eq, Finset.prod_union hdisj_HL]
    have hpow_split : (ε / M_in) ^ (K - d) =
        (ε / M_in) ^ D_prev * (ε / M_in) ^ ((K - d) - D_prev) := by
      rw [← pow_add, Nat.add_sub_of_le hcase.le]
    have h1_le : (ε / M_in) ^ D_prev * ∏ t : Fin D_prev, ‖z (Fin.castLE hD_prev_le t)‖ ≤
        ∏ u ∈ H, ‖z j - z u‖ :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hratio_pos.le hratio_le D_prev)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans hH_prod
    have h2_le : (ε / M_in) ^ ((K - d) - D_prev) *
        ∏ t ∈ (Finset.univ : Finset (Fin (K - d))).filter (fun t ↦ D_prev ≤ t.1),
          ‖z (Fin.castLE (Nat.sub_le K d) t)‖ ≤
        ∏ u ∈ Lset \ C, ‖z j - z u‖ :=
      ((mul_le_mul_of_nonneg_left hrem_le (pow_nonneg hratio_pos.le _)).trans_eq
        (mul_pow _ _ _).symm).trans htail_prod
    calc (ε / M_in) ^ (K - d) * ∏ r : Fin (K - d), ‖z (Fin.castLE (Nat.sub_le K d) r)‖
        = ((ε / M_in) ^ D_prev * ∏ t : Fin D_prev, ‖z (Fin.castLE hD_prev_le t)‖) *
            ((ε / M_in) ^ ((K - d) - D_prev) *
              ∏ t ∈ (Finset.univ : Finset (Fin (K - d))).filter (fun t ↦ D_prev ≤ t.1),
                ‖z (Fin.castLE (Nat.sub_le K d) t)‖) := by rw [hpow_split, hsplit_top]; ring
      _ ≤ (∏ u ∈ H, ‖z j - z u‖) * (∏ u ∈ Lset \ C, ‖z j - z u‖) :=
          mul_le_mul h1_le h2_le
            (mul_nonneg (pow_nonneg hratio_pos.le _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Vieta top-root-product upper bound:
`‖c m' / c (Fin.last L)‖ ≤ binom(k_L, k_L - k m') * ∏_{r < k_L - k m'} ‖z r‖`. -/
theorem norm_esymmNeg_le_prod_top {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) ≠ 0) {z : Fin (k (Fin.last L)) → ℂ}
    (hz : IsRootEnumeration (sparsePoly k c) z) (hanti : Antitone fun i ↦ ‖z i‖)
    (m' : Fin (L + 1)) :
    ‖c m' / c (Fin.last L)‖ ≤
      ((k (Fin.last L)).choose (k (Fin.last L) - k m') : ℝ) *
        ∏ r : Fin (k (Fin.last L) - k m'), ‖z (Fin.castLE (Nat.sub_le _ _) r)‖ := by
  rw [← esymmNeg_sparsePoly_eq_div hk hcL hz m']
  exact norm_esymmNeg_le_of_antitone hanti (Nat.sub_le _ _)

/-- Explicit `phongSteinClusterRadius` upper bound from a tier-regime clustering bound
(`main.tex:993--1009, 1012--1014`). Reusable for both `thm:oscIntEst` and `thm:oscIntEstFine`
(real and complex). -/
theorem phongSteinClusterRadius_le_of_tier_bound {L s : ℕ}
    {k : Fin (L + 1) → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0)
    {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) ≠ 0)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep)
    (hroot_sep : ∀ r₁ r₂ : Fin s, r₁ < r₂ →
      ∀ i₁ ∈ tierRootIdxSet k l r₁, ∀ i₂ ∈ tierRootIdxSet k l r₂, 2 * ‖z i₂‖ ≤ ‖z i₁‖)
    {m' : Fin (L + 1)} (hm' : 1 ≤ m'.1) {s₁ : ℕ} (hs₁ : s₁ ≤ s)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hsmall : k (Fin.last L) - k m' ≤ cumGapDeg k (tierPrefix l ⟨s₁, Nat.lt_succ_of_le hs₁⟩))
    (hlarge : ∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r,
      (Finset.univ.filter fun u ↦ dist (z u) (z i) < ε * ‖z i‖).card ≤ k m')
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : γ ≤ ‖c m'‖) :
    phongSteinClusterRadius (c (Fin.last L)) z ≤
      max 1 ((2 * M_in / ε) ^ k (Fin.last L) / γ) := by
  let K := k (Fin.last L)
  have hkm'_pos : 1 ≤ k m' := by
    have h0lt : (0 : Fin (L + 1)) < m' := Fin.lt_def.mpr (by change 0 < m'.1; omega)
    have := hk h0lt; omega
  have hkm'_le : k m' ≤ K := hk.monotone (Fin.le_last m')
  let M : ℝ := max 1 ((2 * M_in / ε) ^ K / γ)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
  refine phongSteinClusterRadius_le_of_bound (lt_of_lt_of_le hkm'_pos hkm'_le)
    (c (Fin.last L)) z (zero_lt_one.trans_le hM1) fun j ↦ ?_
  obtain ⟨C, hjC, _, hprod⟩ := exists_cluster_prod_ge_of_tier_bound hk hk0 hanti hreg hroot_sep
    hkm'_pos hkm'_le hs₁ hε_pos hε_le hsmall hlarge j
  refine ⟨C, hjC, ?_⟩
  have hvieta := norm_esymmNeg_le_prod_top hk hcL hz hanti m'; rw [norm_div] at hvieta
  have hch_pos : (0 : ℝ) < (K.choose (K - k m') : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le K (k m')))
  have hch_le : (K.choose (K - k m') : ℝ) ≤ (2 : ℝ) ^ K := by
    exact_mod_cast Nat.choose_le_two_pow K (K - k m')
  have htop_ge : ‖c m'‖ / (K.choose (K - k m') : ℝ) ≤
      ‖c (Fin.last L)‖ * ∏ r : Fin (K - k m'), ‖z (Fin.castLE (Nat.sub_le K (k m')) r)‖ := by
    rw [div_le_iff₀ hch_pos]; linarith [(div_le_iff₀ (norm_pos_iff.mpr hcL)).mp hvieta]
  have hratio_pos : 0 < ε / M_in := div_pos hε_pos hMin_pos
  have hratio_le1 : ε / M_in ≤ 1 :=
    (div_le_self hε_pos.le hreg.one_le_in).trans (hε_le.trans (by norm_num))
  have hlower : (ε / (2 * M_in)) ^ K * γ ≤
      ‖c (Fin.last L)‖ * ∏ u ∈ Finset.univ \ C, ‖z j - z u‖ := by
    have hsplit : (ε / (2 * M_in)) ^ K = (ε / M_in) ^ K * ((2 : ℝ) ^ K)⁻¹ := by
      rw [show ε / (2 * M_in) = (ε / M_in) * (2 : ℝ)⁻¹ by ring, mul_pow, inv_pow]
    calc (ε / (2 * M_in)) ^ K * γ
        = (ε / M_in) ^ K * (γ * ((2 : ℝ) ^ K)⁻¹) := by rw [hsplit]; ring
      _ ≤ (ε / M_in) ^ (K - k m') * (‖c m'‖ * (K.choose (K - k m') : ℝ)⁻¹) :=
          mul_le_mul (pow_le_pow_of_le_one hratio_pos.le hratio_le1 (Nat.sub_le K (k m')))
            (mul_le_mul hγ (inv_anti₀ hch_pos hch_le) (by positivity) (norm_nonneg _))
            (by positivity) (pow_nonneg hratio_pos.le _)
      _ = (ε / M_in) ^ (K - k m') * (‖c m'‖ / (K.choose (K - k m') : ℝ)) := by
          simp only [div_eq_mul_inv]
      _ ≤ (ε / M_in) ^ (K - k m') *
            (‖c (Fin.last L)‖ *
              ∏ r : Fin (K - k m'), ‖z (Fin.castLE (Nat.sub_le K (k m')) r)‖) :=
          mul_le_mul_of_nonneg_left htop_ge (pow_nonneg hratio_pos.le _)
      _ = ‖c (Fin.last L)‖ *
            ((ε / M_in) ^ (K - k m') *
              ∏ r : Fin (K - k m'), ‖z (Fin.castLE (Nat.sub_le K (k m')) r)‖) := by ring
      _ ≤ ‖c (Fin.last L)‖ * ∏ u ∈ Finset.univ \ C, ‖z j - z u‖ :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
  have hM_le_pow : (2 * M_in / ε) ^ K / γ ≤ M ^ (C.card + 1) :=
    ((le_max_right _ _ : _ ≤ M).trans_eq (pow_one M).symm).trans
      (pow_le_pow_right₀ hM1 (Nat.succ_le_succ (Nat.zero_le _)))
  have hprod_one : ((2 * M_in / ε) ^ K / γ) * ((ε / (2 * M_in)) ^ K * γ) = 1 := by
    have h2M : 2 * M_in ≠ 0 := by positivity
    rw [div_pow, div_pow]; field_simp [hε_pos.ne', h2M, hγ_pos.ne']
  exact hprod_one.symm.trans_le
    (mul_le_mul hM_le_pow hlower (by positivity) (pow_nonneg (zero_le_one.trans hM1) _))

/-- Continuity perturbation lemma removing `c 0 ≠ 0` for real finite-interval oscillatory
integral bounds. -/
theorem norm_intervalIntegral_exp_I_sparsePhaseReal_le_of_ne_zero {L : ℕ}
    (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ) (a b B : ℝ)
    (h : ∀ c' : Fin (L + 1) → ℝ, c' 0 ≠ 0 → (∀ j : Fin (L + 1), 1 ≤ j.1 → c' j = c j) →
      ‖∫ t in a..b, Complex.exp (Complex.I * (((sparsePhaseReal k c').eval t : ℝ) : ℂ))‖ ≤ B) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ))‖ ≤ B := by
  by_cases hc0 : c 0 ≠ 0
  · exact h c hc0 fun _ _ ↦ rfl
  · push Not at hc0
    let cseq : ℕ → Fin (L + 1) → ℝ := fun n ↦ Function.update c 0 (1 / ((n : ℝ) + 1))
    have hcseq_eq : ∀ n j, 1 ≤ j.1 → cseq n j = c j := fun n j hj ↦ by
      simp [cseq, show j ≠ 0 from fun h0 ↦ by simp [h0] at hj]
    have htend : Filter.Tendsto
        (fun n ↦ ∫ t in a..b,
          Complex.exp (Complex.I * (((sparsePhaseReal k (cseq n)).eval t : ℝ) : ℂ)))
        Filter.atTop
        (𝓝 (∫ t in a..b, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ)))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (Filter.Eventually.of_forall fun n ↦ (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp
            (sparsePhaseReal k (cseq n)).continuous))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ _ ↦ by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
        intervalIntegrable_const (Filter.Eventually.of_forall fun t _ ↦ ?_)
      refine Complex.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_))
      simp only [eval_sparsePhaseReal]
      refine tendsto_finset_sum_nhds Finset.univ fun j _ ↦ ?_
      by_cases hj : j = 0
      · subst hj
        simpa [cseq, hc0] using
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const _).mul_const _
      · simp only [hcseq_eq _ j (Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0))]
        exact tendsto_const_nhds
    exact le_of_tendsto htend.norm (Filter.Eventually.of_forall fun n ↦
      h (cseq n) (by simp only [cseq, Function.update_self]; positivity) (hcseq_eq n))

/-- Continuity perturbation lemma removing `c 0 ≠ 0` for complex 2D oscillatory integral bounds. -/
theorem norm_integral_exp_I_complexOscPhase_le_of_ne_zero {L : ℕ}
    (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ) {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) (B : ℝ)
    (h : ∀ c' : Fin (L + 1) → ℂ, c' 0 ≠ 0 → (∀ j : Fin (L + 1), 1 ≤ j.1 → c' j = c j) →
      ‖∫ w : ℂ, Complex.exp (Complex.I * (complexOscPhase (sparsePhaseComplex k c') w : ℂ)) *
          φ w‖ ≤ B) :
    ‖∫ w : ℂ, Complex.exp (Complex.I * (complexOscPhase (sparsePhaseComplex k c) w : ℂ)) *
        φ w‖ ≤ B := by
  by_cases hc0 : c 0 ≠ 0
  · exact h c hc0 fun _ _ ↦ rfl
  · push Not at hc0
    let cseq : ℕ → Fin (L + 1) → ℂ := fun n ↦
      Function.update c 0 (((1 / ((n : ℝ) + 1) : ℝ) : ℂ))
    have hcseq_eq : ∀ n j, 1 ≤ j.1 → cseq n j = c j := fun n j hj ↦ by
      simp [cseq, show j ≠ 0 from fun h0 ↦ by simp [h0] at hj]
    have hcont_phase : ∀ c' : Fin (L + 1) → ℂ,
        Continuous (fun w : ℂ ↦ complexOscPhase (sparsePhaseComplex k c') w) := fun c' ↦ by
      simp only [complexOscPhase_apply]
      exact (Complex.continuous_re.comp (sparsePhaseComplex k c').continuous).add
        (Complex.continuous_im.comp (sparsePhaseComplex k c').continuous)
    have htend : Filter.Tendsto
        (fun n ↦ ∫ w : ℂ,
          Complex.exp (Complex.I * (complexOscPhase (sparsePhaseComplex k (cseq n)) w : ℂ)) * φ w)
        Filter.atTop
        (𝓝 (∫ w : ℂ,
          Complex.exp (Complex.I * (complexOscPhase (sparsePhaseComplex k c) w : ℂ)) * φ w)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun w ↦ ‖φ w‖)
        (fun n ↦ ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (hcont_phase (cseq n))))).mul
          hφ.continuous).aestronglyMeasurable)
        ((hφ.continuous.norm).integrable_of_hasCompactSupport hsupp.norm)
        (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
          rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
        (Filter.Eventually.of_forall fun w ↦ ?_)
      refine (Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_))).mul tendsto_const_nhds
      simp only [complexOscPhase_apply]
      have hev_tend : Filter.Tendsto (fun n ↦ (sparsePhaseComplex k (cseq n)).eval w)
          Filter.atTop (𝓝 ((sparsePhaseComplex k c).eval w)) := by
        simp only [eval_sparsePhaseComplex]
        refine tendsto_finset_sum_nhds Finset.univ fun j _ ↦ ?_
        by_cases hj : j = 0
        · subst hj
          have h0 := Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          simpa [cseq, hc0] using (h0.div_const _).mul_const _
        · simp only [hcseq_eq _ j (Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0))]
          exact tendsto_const_nhds
      exact (Complex.continuous_re.continuousAt.tendsto.comp hev_tend).add
        (Complex.continuous_im.continuousAt.tendsto.comp hev_tend)
    exact le_of_tendsto htend.norm (Filter.Eventually.of_forall fun n ↦
      h (cseq n) (by simp only [cseq, Function.update_self, Complex.ofReal_ne_zero]; positivity)
        (hcseq_eq n))

end ClusterConstruction

/-! ### 4. Hickman--Wright Oscillatory Integral Estimates (`k_1 ≥ L`) -/

section OscIntEstBase

private lemma phongSteinClusterRadius_rescaled_le_of_k1_ge_L {L : ℕ} (hL : 1 ≤ L)
    {k : Fin (L + 1) → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0)
    (hk1 : L ≤ k ⟨1, by omega⟩) :
    ∃ R > 0, ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) ≠ 0 →
      ∀ {z : Fin (k (Fin.last L)) → ℂ},
        IsRootEnumeration
          (sparsePoly k (fun j ↦ c j / ((oscScaleComplex hL k c : ℂ) ^ (k j + 1)))) z →
        Antitone (fun i ↦ ‖z i‖) →
        phongSteinClusterRadius
          (c (Fin.last L) / ((oscScaleComplex hL k c : ℂ) ^ (k (Fin.last L) + 1))) z ≤ R := by
  obtain ⟨M_in, _, ε, hε_pos, htier⟩ := tierStruc hL hk hk0 (S := 2) (by norm_num)
  set ε' := min ε (1 / 2); have hε'_pos : 0 < ε' := lt_min hε_pos (by norm_num)
  set R : ℝ := max 1 ((2 * M_in / ε') ^ k (Fin.last L) / 1)
  refine ⟨R, zero_lt_one.trans_le (le_max_left _ _), fun {c} hc0 hcL {z} hz hanti ↦ ?_⟩
  set σ := oscScaleComplex hL k c; have hσ_pos : 0 < σ := oscScaleComplex_pos hL k hcL
  let c' : Fin (L + 1) → ℂ := fun j ↦ c j / ((σ : ℂ) ^ (k j + 1))
  have hc'0 : c' 0 ≠ 0 := div_ne_zero hc0 (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'))
  have hc'L : c' (Fin.last L) ≠ 0 :=
    div_ne_zero hcL (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'))
  obtain ⟨m, hm_norm⟩ := exists_norm_rescaled_eq_one hL k hcL
  obtain ⟨s, l, _, _, _, _, hreg_Min, hroot_sep, hl_bd, hball⟩ := htier hc'0 hc'L hz hanti
  have hkm_ge_L : L ≤ k m.succ :=
    hk1.trans (hk.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_succ (Nat.zero_le m.1))))
  have hsmall : k (Fin.last L) - k m.succ ≤
      cumGapDeg k (tierPrefix l ⟨s, Nat.lt_succ_self s⟩) := by
    rw [show (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) = Fin.last s from Fin.ext rfl,
      tierPrefix_last, hreg_Min.sum_l, cumGapDeg_last hk0]
    exact Nat.sub_le _ _
  have hlarge : ∀ r : Fin s, r.1 < s → ∀ i ∈ tierRootIdxSet k l r,
      (Finset.univ.filter fun u ↦ dist (z u) (z i) < ε' * ‖z i‖).card ≤ k m.succ := fun r _ i hi ↦
    ((Finset.card_le_card fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))).trans
      (hball r i hi)).trans ((hl_bd r).2.trans hkm_ge_L)
  exact phongSteinClusterRadius_le_of_tier_bound hk hk0 hc'L hz hanti hreg_Min hroot_sep
    (m' := m.succ) (Nat.succ_le_succ (Nat.zero_le _)) le_rfl hε'_pos (min_le_right _ _) hsmall
    hlarge zero_lt_one (by simpa [c'] using hm_norm.ge)

/-- **Theorem `thm:oscIntEst` (`main.tex:145--148`)**: uniform finite-interval and improper
oscillatory integral estimate in the `k_1 ≥ L` regime. -/
theorem oscIntEst {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) (hk1 : L ≤ k ⟨1, by omega⟩) :
    ∃ C > 0, ∀ {c : Fin (L + 1) → ℝ}, c (Fin.last L) ≠ 0 →
      (∀ a b : ℝ, ∀ j : Fin (L + 1), 1 ≤ j.1 → c j ≠ 0 →
        ‖∫ t in a..b, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ))‖ ≤
          C * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ))) ∧
      (∃ I : ℂ,
        Filter.Tendsto
          (fun p : ℝ × ℝ ↦
            ∫ t in p.1..p.2, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ)))
          (Filter.atBot ×ˢ Filter.atTop) (𝓝 I) ∧
        ∀ j : Fin (L + 1), 1 ≤ j.1 → c j ≠ 0 →
          ‖I‖ ≤ C * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ))) := by
  have hkL : 1 ≤ k (Fin.last L) := one_le_k_last hL hk
  obtain ⟨R, hR_pos, hR⟩ := phongSteinClusterRadius_rescaled_le_of_k1_ge_L hL hk hk0 hk1
  set C : ℝ := phongSteinClusterConst (k (Fin.last L)) * R
  have hC_pos : 0 < C := mul_pos (phongSteinClusterConst_pos hkL) hR_pos
  refine ⟨C, hC_pos, fun {c} hcL ↦ ?_⟩
  have hfin : ∀ a b : ℝ, ∀ j : Fin (L + 1), 1 ≤ j.1 → c j ≠ 0 →
      ‖∫ t in a..b, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ))‖ ≤
        C * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) := fun a b j hj1 hcj ↦ by
    refine norm_intervalIntegral_exp_I_sparsePhaseReal_le_of_ne_zero k c a b _ fun c' hc'0 hce ↦ ?_
    have hc'L : c' (Fin.last L) ≠ 0 := by have := hce (Fin.last L) (by simpa using hL); rwa [this]
    have hc'j : c' j = c j := hce j hj1
    set σ := oscScaleReal hL k c'; have hσ_pos : 0 < σ := oscScaleReal_pos hL k hc'L
    let c'' : Fin (L + 1) → ℝ := fun i ↦ c' i / σ ^ (k i + 1)
    have hc''L : c'' (Fin.last L) ≠ 0 := div_ne_zero hc'L (pow_ne_zero _ hσ_pos.ne')
    obtain ⟨z, hzC, hanti⟩ := exists_sorted_isRootEnumeration_sparsePoly hk
      (c := fun i ↦ (c'' i : ℂ)) (Complex.ofReal_ne_zero.mpr hc''L)
    have hste := stePho_interval hL hk hc''L
      ((isRootEnumeration_sparsePolyReal_iff k c'' z).mpr hzC) (σ * a) (σ * b)
    have hrad : phongSteinClusterRadius (c'' (Fin.last L) : ℂ) z ≤ R := by
      have hσeq : σ = oscScaleComplex hL k (fun i ↦ (c' i : ℂ)) :=
        oscScaleReal_eq_oscScaleComplex hL k c'
      have hfun : (fun i ↦ (c'' i : ℂ)) = fun i ↦
          (c' i : ℂ) / ((oscScaleComplex hL k (fun i ↦ (c' i : ℂ)) : ℂ) ^ (k i + 1)) :=
        funext fun i ↦ by dsimp only [c'']; rw [hσeq]; push_cast; rfl
      have hres := hR (c := fun i ↦ (c' i : ℂ)) (Complex.ofReal_ne_zero.mpr hc'0)
        (Complex.ofReal_ne_zero.mpr hc'L) (by rwa [← hfun]) hanti
      have hcl : (c'' (Fin.last L) : ℂ) = (c' (Fin.last L) : ℂ) /
          ((oscScaleComplex hL k (fun i ↦ (c' i : ℂ)) : ℂ) ^ (k (Fin.last L) + 1)) := by
        dsimp only [c'']; rw [hσeq]; push_cast; rfl
      rwa [hcl]
    rw [norm_intervalIntegral_exp_I_sparsePhaseReal_rescale k c' hσ_pos a b]
    calc σ⁻¹ * ‖∫ s in (σ * a)..(σ * b),
            Complex.exp (Complex.I * (((sparsePhaseReal k c'').eval s : ℝ) : ℂ))‖
        ≤ σ⁻¹ * C := mul_le_mul_of_nonneg_left
            (hste.trans (mul_le_mul_of_nonneg_left hrad (phongSteinClusterConst_nonneg _)))
            (inv_pos.mpr hσ_pos).le
      _ = C * σ⁻¹ := mul_comm _ _
      _ ≤ C * |c' j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (inv_oscScaleReal_le hL k hj1 (hc'j.symm ▸ hcj)) hC_pos.le
      _ = C * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) := by rw [hc'j]
  refine ⟨hfin, ?_⟩
  obtain ⟨z, hzC, _⟩ := exists_sorted_isRootEnumeration_sparsePoly hk
    (c := fun i ↦ (c i : ℂ)) (Complex.ofReal_ne_zero.mpr hcL)
  obtain ⟨I, hI, _⟩ := stePho_improper hL hk hcL
    ((isRootEnumeration_sparsePolyReal_iff k c z).mpr hzC)
  exact ⟨I, hI, fun j hj1 hcj ↦ le_of_tendsto hI.norm
    (Filter.Eventually.of_forall fun p ↦ hfin p.1 p.2 j hj1 hcj)⟩

/-- **Complex oscillatory integral estimate in the `k_1 ≥ L` regime (,
`main.tex:165--169`)**: for `φ ∈ C_c^2(ℂ; ℂ)` and `k_1 ≥ L`,
`‖∫_ℂ exp(i (Re Φ + Im Φ)) φ‖ ≤ C * complexBumpNorm φ * ‖c j‖ ^ (-2 / (k j + 1))`. -/
theorem compOscIntEst {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) (hk1 : L ≤ k ⟨1, by omega⟩) :
    ∃ C > 0, ∀ {c : Fin (L + 1) → ℂ}, c (Fin.last L) ≠ 0 →
      ∀ {φ : ℂ → ℂ}, ContDiff ℝ 2 φ → HasCompactSupport φ →
        ∀ j : Fin (L + 1), 1 ≤ j.1 → c j ≠ 0 →
          ‖∫ w : ℂ, Complex.exp (Complex.I * (complexOscPhase (sparsePhaseComplex k c) w : ℂ)) *
              φ w‖ ≤
            C * complexBumpNorm φ * ‖c j‖ ^ (-(2 : ℝ) / ((k j + 1 : ℕ) : ℝ)) := by
  have hkL : 1 ≤ k (Fin.last L) := one_le_k_last hL hk
  obtain ⟨R, hR_pos, hR⟩ := phongSteinClusterRadius_rescaled_le_of_k1_ge_L hL hk hk0 hk1
  set C : ℝ := phongSteinComplexClusterConst (k (Fin.last L)) * R ^ 2
  have hC_pos : 0 < C := mul_pos (phongSteinComplexClusterConst_pos hkL) (pow_pos hR_pos 2)
  refine ⟨C, hC_pos, fun {c} hcL {φ} hφ hsupp j hj1 hcj ↦ ?_⟩
  refine norm_integral_exp_I_complexOscPhase_le_of_ne_zero k c hφ hsupp _ fun c' hc'0 hce ↦ ?_
  have hc'L : c' (Fin.last L) ≠ 0 := by have := hce (Fin.last L) (by simpa using hL); rwa [this]
  have hc'j : c' j = c j := hce j hj1
  set σ := oscScaleComplex hL k c'; have hσ_pos : 0 < σ := oscScaleComplex_pos hL k hc'L
  let c'' : Fin (L + 1) → ℂ := fun i ↦ c' i / ((σ : ℂ) ^ (k i + 1))
  have hc''L : c'' (Fin.last L) ≠ 0 :=
    div_ne_zero hc'L (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'))
  obtain ⟨z, hz, hanti⟩ := exists_sorted_isRootEnumeration_sparsePoly hk hc''L
  have hclust := norm_integral_exp_I_complexOscPhase_complex_polynomial_le_cluster hkL
    (natDegree_derivative_sparsePhaseComplex hk hc''L) (by rwa [derivative_sparsePhaseComplex])
    (contDiff_comp_smul_inv hφ σ) (hasCompactSupport_comp_smul_inv hsupp hσ_pos)
  rw [leadingCoeff_derivative_sparsePhaseComplex hk hc''L,
    complexBumpNorm_comp_smul_inv φ hσ_pos] at hclust
  have hscaled :
      ‖∫ w : ℂ, Complex.exp (Complex.I * (complexOscPhase (sparsePhaseComplex k c'') w : ℂ)) *
          φ (σ⁻¹ • w)‖ ≤ C * complexBumpNorm φ :=
    hclust.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (phongSteinClusterRadius_nonneg _ _) (hR hc'0 hc'L hz hanti) 2)
      (phongSteinComplexClusterConst_nonneg _)) (complexBumpNorm_nonneg φ))
  rw [norm_integral_exp_I_complexOscPhase_sparsePhaseComplex_rescale k c' hσ_pos φ]
  calc (σ ^ 2)⁻¹ *
        ‖∫ w : ℂ, Complex.exp (Complex.I * (complexOscPhase (sparsePhaseComplex k c'') w : ℂ)) *
            φ (σ⁻¹ • w)‖
      ≤ (σ ^ 2)⁻¹ * (C * complexBumpNorm φ) := mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = C * complexBumpNorm φ * (σ ^ 2)⁻¹ := by ring
    _ ≤ C * complexBumpNorm φ * ‖c' j‖ ^ (-(2 : ℝ) / ((k j + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (inv_sq_oscScaleComplex_le hL k hj1 (hc'j.symm ▸ hcj))
          (mul_nonneg hC_pos.le (complexBumpNorm_nonneg φ))
    _ = C * complexBumpNorm φ * ‖c j‖ ^ (-(2 : ℝ) / ((k j + 1 : ℕ) : ℝ)) := by rw [hc'j]

end OscIntEstBase

/-! ### 5. Erratum 2 Counterexample (`thm:oscIntEstFine`, Unrescaled Hypothesis) -/

section ErratumOscIntEstFine

/-- **Erratum 2 counterexample (`main.tex:157--161`, `thm:oscIntEstFine`)**:
For `L = 3`, `k = ![0, 2, 4, 6]` (`1 < k_1 < k_2 < k_3`), and `m = 3` (`k_3 = 6 ≥ L - m + 1 = 1`),
the literal unrescaled hypothesis `max_{1 ≤ j ≤ 3} |y_j|^{1/k_j} = |y_3|^{1/k_3}` fails to imply
`|I(x, y)| ≤ C * min_{1 ≤ j ≤ 3} |y_j|^{-1/(k_j + 1)}` for any constant `C : ℝ`. -/
theorem erratum_oscIntEstFine_unrescaled :
    let k : Fin 4 → ℕ := ![0, 2, 4, 6]
    StrictMono k ∧ k 0 = 0 ∧ 1 < k ⟨1, by decide⟩ ∧
    3 - 3 + 1 ≤ k (Fin.last 3) ∧
    ∀ C : ℝ, ∃ c : Fin 4 → ℝ,
      (∀ j : Fin 4, c j ≠ 0) ∧
      (∀ j : Fin 4, 1 ≤ j.1 →
        |c j| ^ (1 / (k j : ℝ)) ≤ |c (Fin.last 3)| ^ (1 / (k (Fin.last 3) : ℝ))) ∧
      ∃ I : ℂ,
        Filter.Tendsto
          (fun p : ℝ × ℝ ↦
            ∫ t in p.1..p.2, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ)))
          (Filter.atBot ×ˢ Filter.atTop) (𝓝 I) ∧
        C * (oscScaleReal (by decide : 1 ≤ 3) k c)⁻¹ < ‖I‖ ∧
        C * ((Finset.univ : Finset (Fin 3)).inf' ⟨0, Finset.mem_univ _⟩ fun j ↦
          |c j.succ| ^ (-(1 : ℝ) / ((k j.succ + 1 : ℕ) : ℝ))) < ‖I‖ := by
  intro k
  have hk_mono : StrictMono k := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [k]
  refine ⟨hk_mono, rfl, by decide, by decide, fun C ↦ ?_⟩
  obtain ⟨c_lb, hc_lb, lam₀, _, hpos_reg, _, hlb⟩ :=
    oscIntSharpEx_lower_bound (k := 2) (l := 3) (by decide) (by decide)
  obtain ⟨lam, hlam_reg, hlam_ge⟩ := exists_mem_sharpOscRegion_ge (k := 2) (l := 3) (by decide)
    lam₀ (max 27 ((max C 0 / c_lb) ^ 12 + 1))
  have hlam_pos : 0 < lam := hpos_reg lam hlam_reg
  have hlam27 : 27 ≤ lam := (le_max_left _ _).trans hlam_ge
  let c : Fin 4 → ℝ := ![-1 / lam, 3 / lam ^ 5, -3 / lam ^ 9, 1 / lam ^ 13]
  have hc_all : ∀ j : Fin 4, c j ≠ 0 := fun j ↦ by
    fin_cases j
    · change -1 / lam ≠ 0; positivity
    · change 3 / lam ^ 5 ≠ 0; positivity
    · change -3 / lam ^ 9 ≠ 0; positivity
    · change 1 / lam ^ 13 ≠ 0; positivity
  have hmax : ∀ j : Fin 4, 1 ≤ j.1 →
      |c j| ^ (1 / (k j : ℝ)) ≤ |c (Fin.last 3)| ^ (1 / (k (Fin.last 3) : ℝ)) := fun j hj1 ↦ by
    fin_cases j
    · simp at hj1
    · change |3 / lam ^ 5| ^ (1 / (2 : ℝ)) ≤ |1 / lam ^ 13| ^ (1 / (6 : ℝ))
      rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      refine le_of_pow_le_pow_left₀ (by decide : (6 : ℕ) ≠ 0) (by positivity) ?_
      rw [rpow_pow_nat (by positivity), rpow_pow_nat (by positivity)]; norm_num
      rw [show (3 / lam ^ 5) ^ 3 = 27 / lam ^ 15 by ring, ← one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : 27 ≤ lam ^ 2 := by nlinarith
      nlinarith [pow_pos hlam_pos 13]
    · change |-3 / lam ^ 9| ^ (1 / (4 : ℝ)) ≤ |1 / lam ^ 13| ^ (1 / (6 : ℝ))
      rw [show |-3 / lam ^ 9| = 3 / lam ^ 9 by rw [neg_div, abs_neg, abs_of_pos (by positivity)],
        abs_of_pos (by positivity)]
      refine le_of_pow_le_pow_left₀ (by decide : (12 : ℕ) ≠ 0) (by positivity) ?_
      rw [rpow_pow_nat (by positivity), rpow_pow_nat (by positivity)]; norm_num
      rw [show (3 / lam ^ 9) ^ 3 = 27 / lam ^ 27 by ring,
        show ((lam ^ 13) ^ 2)⁻¹ = 1 / lam ^ 26 by rw [← pow_mul, one_div],
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hlam_pos 26]
    · exact le_rfl
  have heval_eq : ∀ s : ℝ,
      (sparsePhaseReal k c).eval (lam ^ 2 * s) = (sharpOscPhase 2 3 lam).eval s := fun s ↦ by
    rw [eval_sparsePhaseReal, sharpOscPhase_def]
    change ∑ j : Fin 4, c j / ((k j + 1 : ℕ) : ℝ) * (lam ^ 2 * s) ^ (k j + 1) = _
    rw [Fin.sum_univ_four]
    simp only [k, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    norm_num [Nat.choose]; field_simp [hlam_pos.ne']
  obtain ⟨I_sharp, hI_sharp, hI_lb⟩ := hlb lam hlam_reg
  refine ⟨c, hc_all, hmax, ((lam ^ 2 : ℝ) : ℂ) * I_sharp,
    tendsto_improper_integral_exp_I_comp_mul_left (pow_pos hlam_pos 2) heval_eq hI_sharp, ?_⟩
  set inf_val := (Finset.univ : Finset (Fin 3)).inf' ⟨0, Finset.mem_univ _⟩ fun j ↦
    |c j.succ| ^ (-(1 : ℝ) / ((k j.succ + 1 : ℕ) : ℝ))
  have hinf_pos : 0 < inf_val := (Finset.lt_inf'_iff _).mpr fun j _ ↦
    Real.rpow_pos_of_pos (abs_pos.mpr (hc_all j.succ)) _
  have hsc_pos : 0 < oscScaleReal (by decide : 1 ≤ 3) k c :=
    oscScaleReal_pos (by decide : 1 ≤ 3) k (hc_all (Fin.last 3))
  have hinv_le_inf : (oscScaleReal (by decide : 1 ≤ 3) k c)⁻¹ ≤ inf_val :=
    Finset.le_inf' _ _ fun j _ ↦
      inv_oscScaleReal_le (by decide : 1 ≤ 3) k (Nat.succ_pos j.1) (hc_all j.succ)
  have hI_norm_lb : c_lb * lam ^ ((7 : ℝ) / 4) ≤ ‖((lam ^ 2 : ℝ) : ℂ) * I_sharp‖ := by
    rw [norm_mul, Complex.norm_of_nonneg (sq_nonneg lam)]
    calc c_lb * lam ^ ((7 : ℝ) / 4)
        = lam ^ 2 * (c_lb * lam ^ (-(1 : ℝ) / ((3 + 1 : ℕ) : ℝ))) := by
          rw [show (lam : ℝ) ^ 2 = lam ^ (2 : ℝ) by norm_cast, mul_comm (lam ^ (2 : ℝ)),
            mul_assoc, ← Real.rpow_add hlam_pos]; congr 2; norm_num
      _ ≤ lam ^ 2 * ‖I_sharp‖ := mul_le_mul_of_nonneg_left hI_lb (sq_nonneg lam)
  have hinf_le_1 : inf_val ≤ lam ^ ((5 : ℝ) / 3) := by
    refine (Finset.inf'_le (f := fun j : Fin 3 ↦
      |c j.succ| ^ (-(1 : ℝ) / ((k j.succ + 1 : ℕ) : ℝ))) (Finset.mem_univ (0 : Fin 3))).trans ?_
    change |3 / lam ^ 5| ^ (-(1 : ℝ) / ((2 + 1 : ℕ) : ℝ)) ≤ lam ^ ((5 : ℝ) / 3)
    rw [abs_of_pos (by positivity)]
    have hgt : (1 : ℝ) / lam ^ 5 ≤ 3 / lam ^ 5 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hgt
      (by norm_num : -(1 : ℝ) / ((2 + 1 : ℕ) : ℝ) ≤ 0)).trans_eq ?_
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le,
      ← Real.rpow_neg hlam_pos.le]; congr 1; norm_num
  have hstrict : C * inf_val < c_lb * lam ^ ((7 : ℝ) / 4) := by
    by_cases hC : C ≤ 0
    · linarith [mul_nonpos_of_nonpos_of_nonneg hC hinf_pos.le,
        mul_pos hc_lb (Real.rpow_pos_of_pos hlam_pos ((7 : ℝ) / 4))]
    · push Not at hC
      have hlam_gt : (C / c_lb) ^ 12 < lam := by
        have h1 : (max C 0 / c_lb) ^ 12 + 1 ≤ lam := (le_max_right _ _).trans hlam_ge
        rw [max_eq_left hC.le] at h1; linarith
      have hC_lt : C / c_lb < lam ^ ((1 : ℝ) / 12) := lt_of_pow_lt_pow_left₀ 12
        (Real.rpow_nonneg hlam_pos.le _) (by
          rw [rpow_pow_nat hlam_pos.le]
          simpa [show ((1 : ℝ) / 12) * (12 : ℕ) = 1 by norm_num] using hlam_gt)
      have hC_mul : C < c_lb * lam ^ ((1 : ℝ) / 12) := by linarith [(div_lt_iff₀ hc_lb).mp hC_lt]
      calc C * inf_val
          ≤ C * lam ^ ((5 : ℝ) / 3) := mul_le_mul_of_nonneg_left hinf_le_1 hC.le
        _ < (c_lb * lam ^ ((1 : ℝ) / 12)) * lam ^ ((5 : ℝ) / 3) :=
            mul_lt_mul_of_pos_right hC_mul (Real.rpow_pos_of_pos hlam_pos _)
        _ = c_lb * lam ^ ((7 : ℝ) / 4) := by
            rw [mul_assoc, ← Real.rpow_add hlam_pos]; congr 2; norm_num
  have hstrict_sc : C * (oscScaleReal (by decide : 1 ≤ 3) k c)⁻¹ < c_lb * lam ^ ((7 : ℝ) / 4) := by
    by_cases hC : C ≤ 0
    · linarith [mul_nonpos_of_nonpos_of_nonneg hC (inv_pos.mpr hsc_pos).le,
        mul_pos hc_lb (Real.rpow_pos_of_pos hlam_pos ((7 : ℝ) / 4))]
    · push Not at hC
      exact (mul_le_mul_of_nonneg_left hinv_le_inf hC.le).trans_lt hstrict
  exact ⟨hstrict_sc.trans_le hI_norm_lb, hstrict.trans_le hI_norm_lb⟩

end ErratumOscIntEstFine

/-! ### 6. Final Proposition (`main.tex:1018--1031`): Erratum 3 and Sharp Repair -/

section FinalProposition

/-- **Erratum 3 counterexample (`main.tex:1018--1031`, final proposition)**:
Without leading-term dominance, taking `|c 0| ≥ M * max_{1 ≤ j ≤ L} |c j|^{1/(k j + 1)}` with
arbitrarily large `M` does NOT force `|I(x, y)| ≤ ε * min_{1 ≤ j ≤ L} |c j|^{-1/(k j + 1)}` for
small `ε`: for `k = ![0, 2, 4]`, there is a fixed `c_lb > 0` independent of `M` such that every
`M > 0` admits `c` with all `c j ≠ 0`, `M * max_j |c j|^{1/(k j + 1)} ≤ |c 0|`, and
`c_lb * (oscScaleReal _ k c)⁻¹ ≤ ‖I‖` (and `c_lb * min_j |c j|^{-1/(k j + 1)} ≤ ‖I‖`). -/
theorem erratum_finalProp_without_leading_dominance :
    let k : Fin 3 → ℕ := ![0, 2, 4]
    StrictMono k ∧ k 0 = 0 ∧ 2 ≤ k ⟨1, by decide⟩ ∧
    ∃ c_lb > 0, ∀ M : ℝ, ∃ c : Fin 3 → ℝ,
      (∀ j : Fin 3, c j ≠ 0) ∧
      M * oscScaleReal (by decide : 1 ≤ 2) k c ≤ |c 0| ∧
      ∃ I : ℂ,
        Filter.Tendsto
          (fun p : ℝ × ℝ ↦
            ∫ t in p.1..p.2, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ)))
          (Filter.atBot ×ˢ Filter.atTop) (𝓝 I) ∧
        c_lb * (oscScaleReal (by decide : 1 ≤ 2) k c)⁻¹ ≤ ‖I‖ ∧
        c_lb * ((Finset.univ : Finset (Fin 2)).inf' ⟨0, Finset.mem_univ _⟩ fun j ↦
          |c j.succ| ^ (-(1 : ℝ) / ((k j.succ + 1 : ℕ) : ℝ))) ≤ ‖I‖ := by
  intro k
  have hk_mono : StrictMono k := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [k]
  obtain ⟨c_lb, hc_lb, lam₀, _, hpos_reg, _, hlb⟩ :=
    oscIntSharpEx_lower_bound (k := 2) (l := 2) (by decide) (by decide)
  refine ⟨hk_mono, rfl, by decide, c_lb, hc_lb, fun M ↦ ?_⟩
  obtain ⟨lam, hlam_reg, hlam_ge⟩ :=
    exists_mem_sharpOscRegion_ge (k := 2) (l := 2) (by decide) lam₀ ((max (2 * M) 1) ^ 3)
  have hlam_pos : 0 < lam := hpos_reg lam hlam_reg
  let R : ℝ := (2 * lam) ^ ((1 : ℝ) / 3); have hR_pos : 0 < R :=
    Real.rpow_pos_of_pos (by positivity) _
  have hR3 : R ^ 3 = 2 * lam := by dsimp only [R]; rw [rpow_pow_nat (by positivity)]; norm_num
  have hR_ge : max (2 * M) 1 ≤ R :=
    le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) hR_pos.le (by rw [hR3]; linarith)
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR_ge
  let c : Fin 3 → ℝ := ![R ^ 2 / 2, -1, 1 / (2 * R ^ 2)]
  have hc_all : ∀ j : Fin 3, c j ≠ 0 := fun j ↦ by
    fin_cases j
    · change R ^ 2 / 2 ≠ 0; positivity
    · change (-1 : ℝ) ≠ 0; norm_num
    · change 1 / (2 * R ^ 2) ≠ 0; positivity
  have hscale_eq : oscScaleReal (by decide : 1 ≤ 2) k c = 1 := by
    refine le_antisymm ?_ ?_
    · rw [oscScaleReal_def]; refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j
      · change |(-1 : ℝ)| ^ (1 / ((2 + 1 : ℕ) : ℝ)) ≤ 1; simp
      · change |1 / (2 * R ^ 2)| ^ (1 / ((4 + 1 : ℕ) : ℝ)) ≤ 1
        rw [abs_of_pos (by positivity)]
        exact Real.rpow_le_one (by positivity)
          (div_le_one_of_le₀ (by nlinarith) (by positivity)) (by positivity)
    · rw [oscScaleReal_def]
      refine le_trans ?_ (Finset.le_sup' (f := fun j : Fin 2 ↦
        |c j.succ| ^ (1 / ((k j.succ + 1 : ℕ) : ℝ))) (Finset.mem_univ (0 : Fin 2)))
      change (1 : ℝ) ≤ |(-1 : ℝ)| ^ (1 / ((2 + 1 : ℕ) : ℝ)); simp
  have hc0_ge : M * oscScaleReal (by decide : 1 ≤ 2) k c ≤ |c 0| := by
    rw [hscale_eq, mul_one]; change M ≤ |R ^ 2 / 2|; rw [abs_of_pos (by positivity)]
    have h2M : 2 * M ≤ R := (le_max_left _ _).trans hR_ge; nlinarith
  have heval_eq : ∀ s : ℝ,
      (sparsePhaseReal k c).eval (R * s) = (sharpOscPhase 2 2 lam).eval s := fun s ↦ by
    rw [eval_sparsePhaseReal, sharpOscPhase_def]
    change ∑ j : Fin 3, c j / ((k j + 1 : ℕ) : ℝ) * (R * s) ^ (k j + 1) = _
    rw [Fin.sum_univ_three]
    simp only [k, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    norm_num [Nat.choose]; rw [show lam = R ^ 3 / 2 by linarith [hR3]]; field_simp [hR_pos.ne']
  obtain ⟨I_sharp, hI_sharp, hI_lb⟩ := hlb lam hlam_reg
  refine ⟨c, hc_all, hc0_ge, (R : ℂ) * I_sharp,
    tendsto_improper_integral_exp_I_comp_mul_left hR_pos heval_eq hI_sharp, ?_⟩
  have hinf_le1 : ((Finset.univ : Finset (Fin 2)).inf' ⟨0, Finset.mem_univ _⟩ fun j ↦
      |c j.succ| ^ (-(1 : ℝ) / ((k j.succ + 1 : ℕ) : ℝ))) ≤ 1 :=
    (Finset.inf'_le (f := fun j : Fin 2 ↦
      |c j.succ| ^ (-(1 : ℝ) / ((k j.succ + 1 : ℕ) : ℝ))) (Finset.mem_univ (0 : Fin 2))).trans_eq
      (by change |(-1 : ℝ)| ^ (-(1 : ℝ) / ((2 + 1 : ℕ) : ℝ)) = 1; simp)
  have hI_norm_ge : c_lb ≤ ‖(R : ℂ) * I_sharp‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hR_pos.le]
    calc c_lb
        ≤ c_lb * (2 : ℝ) ^ ((1 : ℝ) / 3) :=
          le_mul_of_one_le_right hc_lb.le (Real.one_le_rpow (by norm_num) (by positivity))
      _ = R * (c_lb * lam ^ (-(1 : ℝ) / ((2 + 1 : ℕ) : ℝ))) := by
          dsimp only [R]; rw [Real.mul_rpow (by norm_num) hlam_pos.le]
          have hcanc : lam ^ ((1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / ((2 + 1 : ℕ) : ℝ)) = 1 := by
            rw [← Real.rpow_add hlam_pos]; norm_num
          calc c_lb * (2 : ℝ) ^ ((1 : ℝ) / 3)
              = (2 : ℝ) ^ ((1 : ℝ) / 3) * c_lb *
                  (lam ^ ((1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / ((2 + 1 : ℕ) : ℝ))) := by
                rw [hcanc, mul_one]; ring
            _ = _ := by ring
      _ ≤ R * ‖I_sharp‖ := mul_le_mul_of_nonneg_left hI_lb hR_pos.le
  refine ⟨?_, (mul_le_of_le_one_right hc_lb.le hinf_le1).trans hI_norm_ge⟩
  rw [hscale_eq, inv_one, mul_one]; exact hI_norm_ge

private lemma derivative_finset_prod_X_sub_C {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → ℂ) :
    (∏ l ∈ s, (X - C (z l))).derivative = ∑ u ∈ s, ∏ l ∈ s.erase u, (X - C (z l)) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih,
      Finset.mul_sum, Finset.sum_insert hat, Finset.erase_insert hat]
    congr 1; refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hua : u ≠ a := fun h ↦ hat (h ▸ hu)
    have he : (insert a t).erase u = insert a (t.erase u) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hxu, h⟩ ↦ h.elim (fun hxa ↦ Or.inl hxa) (fun hxt ↦ Or.inr ⟨hxu, hxt⟩),
        fun h ↦ h.elim (fun hxa ↦ ⟨hxa ▸ hua.symm, Or.inl hxa⟩) fun ⟨hxu, hxt⟩ ↦ ⟨hxu, Or.inr hxt⟩⟩
    rw [he, Finset.prod_insert (fun h ↦ hat (Finset.mem_of_mem_erase h))]

private lemma poly_eq_C_mul_prod_of_isRootEnumeration {P : ℂ[X]} {K : ℕ}
    (hdeg : P.natDegree = K) {z : Fin K → ℂ} (hz : IsRootEnumeration P z) :
    P = C P.leadingCoeff * ∏ l : Fin K, (X - C (z l)) := by
  have h := hz.eq_C_mul_prod_X_sub_C (by
    change (P.map (RingHom.id ℂ)).natDegree ≤ Fintype.card (Fin K)
    rw [Polynomial.map_id, hdeg, Fintype.card_fin])
  change P.map (RingHom.id ℂ) =
    C (P.map (RingHom.id ℂ)).leadingCoeff * ∏ l : Fin K, (X - C (z l)) at h
  rwa [Polynomial.map_id] at h

private lemma norm_derivative_eval_eq_prod_erase {P : ℂ[X]} {K : ℕ}
    (hdeg : P.natDegree = K) {z : Fin K → ℂ} (hz : IsRootEnumeration P z) (i : Fin K) :
    ‖P.derivative.eval (z i)‖ =
      ‖P.leadingCoeff‖ * ∏ l ∈ Finset.univ \ {i}, ‖z i - z l‖ := by
  have hderiv : P.derivative =
      C P.leadingCoeff * ∑ u : Fin K, ∏ l ∈ Finset.univ.erase u, (X - C (z l)) := by
    conv_lhs => rw [poly_eq_C_mul_prod_of_isRootEnumeration hdeg hz]
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      derivative_finset_prod_X_sub_C]
  have heval : P.derivative.eval (z i) =
      P.leadingCoeff * ∏ l ∈ Finset.univ.erase i, (z i - z l) := by
    rw [hderiv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    congr 1; rw [Finset.sum_eq_single i]
    · simp [Polynomial.eval_prod]
    · intro u _ hui; rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hui.symm, Finset.mem_univ i⟩) (by simp)
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [heval, norm_mul, norm_prod, Finset.sdiff_singleton_eq_erase]

private lemma derivative_sparsePoly_eval {L : ℕ} (k : Fin (L + 1) → ℕ)
    (c : Fin (L + 1) → ℂ) (w : ℂ) :
    (sparsePoly k c).derivative.eval w =
      ∑ j : Fin (L + 1), c j * (k j : ℂ) * w ^ (k j - 1) := by
  rw [sparsePoly_def, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_X_pow]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring

/-- **Sharp repaired final proposition (`main.tex:1018--1031`)**:
Under leading-term dominance `c₀ * oscScaleReal hL k c ≤ |c (Fin.last L)| ^ (1 / (k_L + 1))`
(with `c₀ > 0` and `2 ≤ k (Fin.last L)`), for every `ε > 0` there exists `M > 0` depending only on
`k, c₀, ε` such that whenever `M * oscScaleReal hL k c ≤ |c 0|`, both the finite-interval and
improper oscillatory integrals are bounded by `ε * |c j| ^ (-1 / (k j + 1))` for all `1 ≤ j ≤ L`
with `c j ≠ 0`. -/
theorem oscIntEst_large_x {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) (hkL2 : 2 ≤ k (Fin.last L))
    {c₀ ε : ℝ} (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∃ M > 0, ∀ {c : Fin (L + 1) → ℝ}, c (Fin.last L) ≠ 0 →
      c₀ * oscScaleReal hL k c ≤
        |c (Fin.last L)| ^ (1 / ((k (Fin.last L) + 1 : ℕ) : ℝ)) →
      M * oscScaleReal hL k c ≤ |c 0| →
      (∀ a b : ℝ, ∀ j : Fin (L + 1), 1 ≤ j.1 → c j ≠ 0 →
        ‖∫ t in a..b, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ))‖ ≤
          ε * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ))) ∧
      (∃ I : ℂ,
        Filter.Tendsto
          (fun p : ℝ × ℝ ↦
            ∫ t in p.1..p.2, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ)))
          (Filter.atBot ×ˢ Filter.atTop) (𝓝 I) ∧
        ∀ j : Fin (L + 1), 1 ≤ j.1 → c j ≠ 0 →
          ‖I‖ ≤ ε * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ))) := by
  let K := k (Fin.last L)
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  set a₀ : ℝ := c₀ ^ (K + 1); have ha₀_pos : 0 < a₀ := pow_pos hc₀ _
  set C_K : ℝ := phongSteinClusterConst K; have hCK_pos : 0 < C_K := phongSteinClusterConst_pos hK1
  set R₀ : ℝ := max 1 (max (2 * (L : ℝ) / a₀) (2 * (C_K / ε) ^ 2 / (a₀ * (K : ℝ))))
  have hR₀1 : 1 ≤ R₀ := le_max_left _ _
  set M : ℝ := max ((L : ℝ) + 1) ((L : ℝ) * R₀ ^ K)
  refine ⟨M, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {c} hcL hdom hx_big ↦ ?_⟩
  set σ := oscScaleReal hL k c; have hσ_pos : 0 < σ := oscScaleReal_pos hL k hcL
  let c' : Fin (L + 1) → ℝ := fun i ↦ c i / σ ^ (k i + 1)
  have hc'L : c' (Fin.last L) ≠ 0 := div_ne_zero hcL (pow_ne_zero _ hσ_pos.ne')
  have hc'_le1 : ∀ j : Fin L, |c' j.succ| ≤ 1 := fun j ↦ by
    have h1 := norm_rescaled_le_one hL k (c := fun i ↦ (c i : ℂ))
      (Complex.ofReal_ne_zero.mpr hcL) j
    have hσeq : σ = oscScaleComplex hL k (fun i ↦ (c i : ℂ)) :=
      oscScaleReal_eq_oscScaleComplex hL k c
    rw [norm_div, norm_pow, Complex.norm_real, ← hσeq, Complex.norm_of_nonneg hσ_pos.le] at h1
    dsimp only [c']; rwa [abs_div, abs_of_pos (pow_pos hσ_pos _)]
  have ha₀_le : a₀ ≤ |c' (Fin.last L)| := by
    have hpow := pow_le_pow_left₀ (by positivity) hdom (K + 1)
    rw [mul_pow, rpow_pow_nat (abs_nonneg _),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), Real.rpow_one] at hpow
    dsimp only [c', a₀]; rw [abs_div, abs_of_pos (pow_pos hσ_pos _)]
    exact (le_div_iff₀ (pow_pos hσ_pos _)).mpr hpow
  have hM_le_c'0 : M ≤ |c' 0| := by
    dsimp only [c']; rw [hk0, zero_add, pow_one, abs_div, abs_of_pos hσ_pos]
    exact (le_div_iff₀ hσ_pos).mpr hx_big
  let P : ℂ[X] := sparsePoly k (fun i ↦ (c' i : ℂ))
  obtain ⟨z, hzC, _⟩ := exists_sorted_isRootEnumeration_sparsePoly hk
    (c := fun i ↦ (c' i : ℂ)) (Complex.ofReal_ne_zero.mpr hc'L)
  have hzR : IsRootEnumeration (sparsePolyReal k c') z :=
    (isRootEnumeration_sparsePolyReal_iff k c' z).mpr hzC
  have hP_deg : P.natDegree = K :=
    natDegree_sparsePoly hk (c := fun i ↦ (c' i : ℂ)) (Complex.ofReal_ne_zero.mpr hc'L)
  have hP_fac := poly_eq_C_mul_prod_of_isRootEnumeration hP_deg hzC
  have hroot_lb : ∀ i : Fin K, R₀ ≤ ‖z i‖ := fun i ↦ by
    have hroot : P.eval (z i) = 0 := by
      rw [hP_fac, Polynomial.eval_mul, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
    rw [eval_sparsePoly, Fin.sum_univ_succ, hk0, pow_zero, mul_one] at hroot
    have hc'0_eq := eq_neg_of_add_eq_zero_left hroot
    have hsum_ge : M ≤ ∑ j : Fin L, ‖z i‖ ^ k j.succ :=
      calc M ≤ |c' 0| := hM_le_c'0
        _ = ‖(c' 0 : ℂ)‖ := (Complex.norm_real _).symm
        _ = ‖∑ j : Fin L, (c' j.succ : ℂ) * z i ^ k j.succ‖ := by rw [hc'0_eq, norm_neg]
        _ ≤ ∑ j : Fin L, ‖(c' j.succ : ℂ) * z i ^ k j.succ‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin L, ‖z i‖ ^ k j.succ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, norm_pow, Complex.norm_real]
            exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hc'_le1 j)
    have hz1 : 1 ≤ ‖z i‖ := by
      by_contra hlt; push Not at hlt
      have hleL : ∑ j : Fin L, ‖z i‖ ^ k j.succ ≤ (L : ℝ) :=
        (Finset.sum_le_sum fun j _ ↦ pow_le_one₀ (norm_nonneg _) hlt.le).trans_eq (by simp)
      linarith [le_max_left ((L : ℝ) + 1) ((L : ℝ) * R₀ ^ K)]
    have hle_LK : ∑ j : Fin L, ‖z i‖ ^ k j.succ ≤ (L : ℝ) * ‖z i‖ ^ K :=
      (Finset.sum_le_sum fun j _ ↦
        pow_le_pow_right₀ hz1 (hk.monotone (Fin.le_last _))).trans_eq (by simp [K])
    exact le_of_pow_le_pow_left₀ (by omega : K ≠ 0) (norm_nonneg _)
      (le_of_mul_le_mul_left (((le_max_right _ _).trans hsum_ge).trans hle_LK) hL_pos)
  have hderiv_lb : ∀ i : Fin K, (C_K / ε) ^ 2 ≤ ‖P.derivative.eval (z i)‖ := fun i ↦ by
    have hzi_R₀ : R₀ ≤ ‖z i‖ := hroot_lb i
    have hzi1 : 1 ≤ ‖z i‖ := hR₀1.trans hzi_R₀
    rw [derivative_sparsePoly_eval, Fin.sum_univ_castSucc]
    have hlead_term : a₀ * (K : ℝ) * ‖z i‖ ^ (K - 1) ≤
        ‖(c' (Fin.last L) : ℂ) * (k (Fin.last L) : ℂ) * z i ^ (k (Fin.last L) - 1)‖ := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ha₀_le hK_pos.le) (pow_nonneg (norm_nonneg _) _)
    have htail_term :
        ‖∑ j : Fin L, (c' j.castSucc : ℂ) * (k j.castSucc : ℂ) * z i ^ (k j.castSucc - 1)‖ ≤
          (L : ℝ) * (K : ℝ) * ‖z i‖ ^ (K - 2) :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ (K : ℝ) * ‖z i‖ ^ (K - 2))
        fun j _ ↦ by
          by_cases hj0 : j.1 = 0
          · rw [show j.castSucc = 0 from Fin.ext (by simpa using hj0), hk0]
            simp only [CharP.cast_eq_zero, mul_zero, zero_tsub, pow_zero, mul_one, norm_zero]
            positivity
          · obtain ⟨m, hm⟩ : ∃ m : Fin L, j.castSucc = m.succ :=
              ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast]
            have hk_lt : k j.castSucc < K := hk (Fin.castSucc_lt_last j)
            calc |c' j.castSucc| * (k j.castSucc : ℝ) * ‖z i‖ ^ (k j.castSucc - 1)
                ≤ 1 * (K : ℝ) * ‖z i‖ ^ (K - 2) :=
                  mul_le_mul (mul_le_mul (hm ▸ hc'_le1 m) (by exact_mod_cast hk_lt.le)
                    (Nat.cast_nonneg _) zero_le_one)
                    (pow_le_pow_right₀ hzi1 (by omega)) (pow_nonneg (norm_nonneg _) _)
                    (by positivity)
              _ = (K : ℝ) * ‖z i‖ ^ (K - 2) := by rw [one_mul]).trans_eq (by simp [mul_assoc])
    have htri :
        ‖(c' (Fin.last L) : ℂ) * (k (Fin.last L) : ℂ) * z i ^ (k (Fin.last L) - 1)‖ -
          ‖∑ j : Fin L, (c' j.castSucc : ℂ) * (k j.castSucc : ℂ) * z i ^ (k j.castSucc - 1)‖ ≤
          ‖(∑ j : Fin L, (c' j.castSucc : ℂ) * (k j.castSucc : ℂ) * z i ^ (k j.castSucc - 1)) +
            (c' (Fin.last L) : ℂ) * (k (Fin.last L) : ℂ) * z i ^ (k (Fin.last L) - 1)‖ := by
      simpa [sub_neg_eq_add, add_comm, norm_neg] using norm_sub_norm_le
        ((c' (Fin.last L) : ℂ) * (k (Fin.last L) : ℂ) * z i ^ (k (Fin.last L) - 1))
        (-(∑ j : Fin L, (c' j.castSucc : ℂ) * (k j.castSucc : ℂ) * z i ^ (k j.castSucc - 1)))
    have hsplit_pow : ‖z i‖ ^ (K - 1) = ‖z i‖ ^ (K - 2) * ‖z i‖ := by
      rw [← pow_succ, show K - 2 + 1 = K - 1 by omega]
    have hL_le : (L : ℝ) ≤ (a₀ / 2) * ‖z i‖ := by
      have h0 : 2 * (L : ℝ) / a₀ ≤ ‖z i‖ :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hzi_R₀
      linarith [(div_le_iff₀ ha₀_pos).mp h0]
    have hpow_ge_R₀ : R₀ ≤ ‖z i‖ ^ (K - 1) :=
      (hzi_R₀.trans_eq (pow_one _).symm).trans (pow_le_pow_right₀ hzi1 (by omega))
    have hfinal : (C_K / ε) ^ 2 ≤ (a₀ * (K : ℝ) / 2) * R₀ := by
      have h0 : 2 * (C_K / ε) ^ 2 / (a₀ * (K : ℝ)) ≤ R₀ :=
        (le_max_right _ _).trans (le_max_right _ _)
      linarith [(div_le_iff₀ (mul_pos ha₀_pos hK_pos)).mp h0]
    calc (C_K / ε) ^ 2
        ≤ (a₀ * (K : ℝ) / 2) * R₀ := hfinal
      _ ≤ (a₀ * (K : ℝ) / 2) * ‖z i‖ ^ (K - 1) :=
          mul_le_mul_of_nonneg_left hpow_ge_R₀ (by positivity)
      _ = (K : ℝ) * ‖z i‖ ^ (K - 2) * ((a₀ / 2) * ‖z i‖) := by rw [hsplit_pow]; ring
      _ ≤ (K : ℝ) * ‖z i‖ ^ (K - 2) * (a₀ * ‖z i‖ - (L : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = a₀ * (K : ℝ) * ‖z i‖ ^ (K - 1) - (L : ℝ) * (K : ℝ) * ‖z i‖ ^ (K - 2) := by
          rw [hsplit_pow]; ring
      _ ≤ _ := by linarith
  have hscaled_fin : ∀ a' b' : ℝ,
      ‖∫ s in a'..b', Complex.exp (Complex.I * (((sparsePhaseReal k c').eval s : ℝ) : ℂ))‖ ≤
        ε := fun a' b' ↦ by
    have hbound := norm_integral_exp_I_polynomial_le_cluster_of_bound hK1
      (natDegree_derivative_sparsePhaseReal hk hc'L) (by rwa [derivative_sparsePhaseReal])
      (div_pos hε hCK_pos) (fun i ↦ ⟨{i}, Finset.mem_singleton_self i, ?_⟩) a' b'
    · rwa [mul_div_cancel₀ _ hCK_pos.ne'] at hbound
    · rw [Finset.card_singleton, leadingCoeff_derivative_sparsePhaseReal hk hc'L]
      have hprod := norm_derivative_eval_eq_prod_erase hP_deg hzC i
      rw [leadingCoeff_sparsePoly hk (c := fun i ↦ (c' i : ℂ))
        (Complex.ofReal_ne_zero.mpr hc'L), Complex.norm_real, Real.norm_eq_abs] at hprod
      rw [← hprod, show (1 + 1 : ℕ) = 2 by rfl]
      have h1 := mul_le_mul_of_nonneg_left (hderiv_lb i) (sq_nonneg (ε / C_K))
      have hmul1 : (ε / C_K) ^ 2 * (C_K / ε) ^ 2 = 1 := by
        rw [← mul_pow]; field_simp [hε.ne', hCK_pos.ne']
      linarith
  have hfin : ∀ a b : ℝ, ∀ j : Fin (L + 1), 1 ≤ j.1 → c j ≠ 0 →
      ‖∫ t in a..b, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ))‖ ≤
        ε * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) := fun a b j hj1 hcj ↦ by
    rw [norm_intervalIntegral_exp_I_sparsePhaseReal_rescale k c hσ_pos a b]
    calc σ⁻¹ * ‖∫ s in (σ * a)..(σ * b),
            Complex.exp (Complex.I * (((sparsePhaseReal k c').eval s : ℝ) : ℂ))‖
        ≤ σ⁻¹ * ε := mul_le_mul_of_nonneg_left (hscaled_fin (σ * a) (σ * b)) (by positivity)
      _ = ε * σ⁻¹ := mul_comm _ _
      _ ≤ ε * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (inv_oscScaleReal_le hL k hj1 hcj) hε.le
  refine ⟨hfin, ?_⟩
  obtain ⟨z0, hz0C, _⟩ := exists_sorted_isRootEnumeration_sparsePoly hk
    (c := fun i ↦ (c i : ℂ)) (Complex.ofReal_ne_zero.mpr hcL)
  obtain ⟨I, hI, _⟩ := stePho_improper hL hk hcL
    ((isRootEnumeration_sparsePolyReal_iff k c z0).mpr hz0C)
  exact ⟨I, hI, fun j hj1 hcj ↦ le_of_tendsto hI.norm
    (Filter.Eventually.of_forall fun p ↦ hfin p.1 p.2 j hj1 hcj)⟩

end FinalProposition

end

end Papers.arxiv_2204_05046
