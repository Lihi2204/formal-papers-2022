module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Janin Jäger, Yuan Xu,
   "$$\ell ^1$$-summability and Fourier series of B-splines with respect to their knots",
   arXiv:2208.02167 (arXiv:2208.02167v1), https://arxiv.org/abs/2208.02167, DOI:
   https://doi.org/10.1007/s00209-024-03440-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Papers.arxiv_2208_02167.TorusFourier

import PaperLib.Algebra.LinearRecurrence.Closure
import PaperLib.Algebra.LinearRecurrence.SkolemMahlerLech
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Bochner.LocallyCompactGroup

/-!
# Positive Definite and Strictly Positive Definite Functions on $\mathbb{T}^d$

This module formalizes positive definite (`IsPosDefOnTorus`) and strictly positive
definite (`IsStrictlyPosDefOnTorus`) real-valued functions on the $d$-dimensional
torus $\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$, proves their nodal-matrix equivalences and
the Bochner-type Fourier characterization on $\mathbb{T}^d$ (together with a counterexample showing
that $\mathbb{Z}^d$ cannot be narrowed to the nonnegative orthant $\mathbb{N}_0^d$), and proves the
complete Fourier index-set characterization of strictly positive definite continuous
$\ell^1$-invariant functions on $\mathbb{T}^d$ via the one-dimensional Skolem--Mahler--Lech theorem.

## Main declarations

* `IsPosDefOnTorus`, `IsStrictlyPosDefOnTorus`,
  `isPosDefOnTorus_iff_posSemidef_matrix`,
  `isStrictlyPosDefOnTorus_iff_posDef_matrix`: positive definite and strictly
  positive definite kernels on $\mathbb{T}^d$ and their nodal matrix characterizations.
* `isPosDefOnTorus_iff_forall_fourierCoeff_nonneg`,
  `isPosDefOnTorus_iff_forall_fourierCoeff_real_nonneg`,
  `IsPosDefOnTorus.summable_fourierCoeffReal_re`,
  `IsPosDefOnTorus.hasSum_fourier_re`,
  `IsPosDefOnTorus.tsum_fourierCoeffReal_re`,
  `posDefOnTorus_nonneg_orthant_counterexample`: Bochner Fourier characterization of
  continuous positive definite functions on $\mathbb{T}^d$ and orthant counterexample.
* `L1SpdfCond`, `l1SpdfCond_iff_pos`,
  `eq_zero_of_expPoly_vanishes_on_l1Invariant_condition`,
  `isStrictlyPosDefOnTorus_iff_of_isL1Invariant`: Skolem--Mahler--Lech uniqueness
  for exponential polynomials and the $\ell^1$-invariant SPDF Fourier characterization.

## Source correspondence

* `main.tex` (Section 4, lines 825–857, 903–947):
  - Positive definite and strictly positive definite definitions (lines 825–830):
    `IsPosDefOnTorus`, `IsStrictlyPosDefOnTorus`,
    `isPosDefOnTorus_iff_posSemidef_matrix`,
    `isStrictlyPosDefOnTorus_iff_posDef_matrix`.
  - Fourier characterization of continuous PDFs on $\mathbb{T}^d$ (lines 836–839):
    `isPosDefOnTorus_iff_forall_fourierCoeff_nonneg`,
    `isPosDefOnTorus_iff_forall_fourierCoeff_real_nonneg`,
    `posDefOnTorus_nonneg_orthant_counterexample`.
  - Arithmetic-progression Fourier condition for $\ell^1$-invariant SPDFs (lines 913–947):
    `L1SpdfCond`, `l1SpdfCond_iff_pos`,
    `isStrictlyPosDefOnTorus_iff_of_isL1Invariant`.

-/

public section

open ComplexConjugate Filter Finset MeasureTheory Set Topology
open scoped ComplexOrder ENNReal Real

namespace Papers.arxiv_2208_02167

private local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Positive definite functions and Bochner's theorem on $\mathbb{T}^d$ -/

/-- Every Fourier character `torusChar α` is positive definite on `Torus d`. -/
theorem isPositiveDefiniteSub_torusChar {d : ℕ} (α : Fin d → ℤ) :
    TauCeti.IsPositiveDefiniteSub (torusChar α) := by
  refine TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg.mpr fun n c v ↦ ?_
  have hrew : ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * torusChar α (v i - v j) =
      (∑ i : Fin n, c i * torusChar α (v i)) * conj (∑ i : Fin n, c i * torusChar α (v i)) := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, torusChar_apply_sub]; ring
  rw [hrew, Complex.mul_conj, Complex.nonneg_iff]
  exact ⟨by simpa using Complex.normSq_nonneg _, by simp⟩

/-- A real-valued function $f : \mathbb{T}^d \to \mathbb{R}$ is **positive definite** on
$\mathbb{T}^d$ if its complex lift $\theta \mapsto (f(\theta) : \mathbb{C})$ is positive definite
in the sense of `TauCeti.IsPositiveDefiniteSub`. -/
@[expose]
def IsPosDefOnTorus {d : ℕ} (f : Torus d → ℝ) : Prop :=
  TauCeti.IsPositiveDefiniteSub fun θ ↦ (f θ : ℂ)

/-- Definitional characterization of `IsPosDefOnTorus`. -/
@[grind =]
theorem isPosDefOnTorus_iff {d : ℕ} (f : Torus d → ℝ) :
    IsPosDefOnTorus f ↔ TauCeti.IsPositiveDefiniteSub fun θ ↦ (f θ : ℂ) := by rfl

/-- A real-valued function $f : \mathbb{T}^d \to \mathbb{R}$ is **strictly positive definite** on
$\mathbb{T}^d$ if its complex lift $\theta \mapsto (f(\theta) : \mathbb{C})$ is strictly positive
definite in the sense of `TauCeti.IsStrictlyPositiveDefiniteSub`. -/
@[expose]
def IsStrictlyPosDefOnTorus {d : ℕ} (f : Torus d → ℝ) : Prop :=
  TauCeti.IsStrictlyPositiveDefiniteSub fun θ ↦ (f θ : ℂ)

/-- Definitional characterization of `IsStrictlyPosDefOnTorus`. -/
@[grind =]
theorem isStrictlyPosDefOnTorus_iff {d : ℕ} (f : Torus d → ℝ) :
    IsStrictlyPosDefOnTorus f ↔ TauCeti.IsStrictlyPositiveDefiniteSub fun θ ↦ (f θ : ℂ) := by rfl

/-- Every positive definite real-valued function on `Torus d` is even: $f(-\theta) = f(\theta)$. -/
theorem IsPosDefOnTorus.map_neg {d : ℕ} {f : Torus d → ℝ} (hf : IsPosDefOnTorus f) (θ : Torus d) :
    f (-θ) = f θ := by
  have h := TauCeti.IsPositiveDefiniteSub.map_neg hf θ
  rw [Complex.conj_ofReal] at h
  exact Complex.ofReal_injective h

/-- Equivalence between `IsPosDefOnTorus` and the real symmetric positive semidefinite nodal
matrix condition on finite sets of pairwise distinct points in `Torus d`. -/
theorem isPosDefOnTorus_iff_posSemidef_matrix {d : ℕ} {f : Torus d → ℝ} :
    IsPosDefOnTorus f ↔
      ∀ (N : ℕ) (x : Fin N → Torus d), Function.Injective x →
        (Matrix.of fun i j : Fin N ↦ f (x i - x j)).PosSemidef := by
  constructor
  · intro hf N x _
    have hpsdC := (TauCeti.isPositiveDefiniteSub_iff_posSemidef.mp hf).submatrix x
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsdC ⊢
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      rw [← hf.map_neg (x j - x i), neg_sub]
    · have h := hpsdC.2 (fun i ↦ (v i : ℂ))
      have heq : star (fun i ↦ (v i : ℂ)) ⬝ᵥ
          (Matrix.submatrix (fun a b : Torus d ↦ (f (a - b) : ℂ)) x x).mulVec (fun i ↦ (v i : ℂ)) =
          ((star v ⬝ᵥ (Matrix.of fun i j : Fin N ↦ f (x i - x j)).mulVec v : ℝ) : ℂ) := by
        simp [dotProduct, Matrix.mulVec, Matrix.submatrix, Complex.ofReal_sum,
          Complex.ofReal_mul]
      rw [heq, Complex.nonneg_iff] at h; simpa using h.1
  · intro hmat
    have heven (θ : Torus d) : f (-θ) = f θ := by
      by_cases hθ : θ = 0
      · subst hθ; simp
      · have hinj : Function.Injective ![0, θ] := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;>
            first | rfl | exact absurd hij.symm hθ | exact absurd hij hθ
        have h1 := congrFun (congrFun (hmat 2 ![0, θ] hinj).1 0) 1
        simpa [Matrix.conjTranspose_apply] using h1.symm
    refine TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg.mpr fun n c v ↦ ?_
    classical
    let S : Finset (Torus d) := Finset.univ.image v
    let e := S.equivFin
    let x : Fin S.card → Torus d := fun k ↦ (e.symm k).1
    have hx : Function.Injective x := fun k₁ k₂ h ↦ e.symm.injective (Subtype.ext h)
    let w : Fin S.card → ℂ := fun k ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ v i = x k), c i
    have hfib (g : Fin n → ℂ) : ∑ i : Fin n, g i =
        ∑ k : Fin S.card, ∑ i ∈ Finset.univ.filter (fun i ↦ v i = x k), g i := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun i ↦ e ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
      exact ⟨fun h ↦ congrArg Subtype.val (e.eq_symm_apply.mpr h),
        fun h ↦ e.eq_symm_apply.mp (Subtype.ext h)⟩
    have hgroup : ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * (f (v i - v j) : ℂ) =
        ∑ k : Fin S.card, ∑ l : Fin S.card, w k * conj (w l) * (f (x k - x l) : ℂ) := by
      rw [hfib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm, hfib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [w, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
    rw [hgroup, Complex.nonneg_iff]
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hmat S.card x hx)).2
    have hre : (∑ k : Fin S.card, ∑ l : Fin S.card, w k * conj (w l) * (f (x k - x l) : ℂ)).re =
        (star (fun k ↦ (w k).re) ⬝ᵥ
          (Matrix.of fun k l : Fin S.card ↦ f (x k - x l)).mulVec (fun k ↦ (w k).re)) +
        (star (fun k ↦ (w k).im) ⬝ᵥ
          (Matrix.of fun k l : Fin S.card ↦ f (x k - x l)).mulVec (fun k ↦ (w k).im)) := by
      simp only [Complex.re_sum, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
        star_trivial, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      simp [Complex.mul_re, Complex.mul_im]; ring
    have him :
        (∑ k : Fin S.card, ∑ l : Fin S.card, w k * conj (w l) * (f (x k - x l) : ℂ)).im = 0 := by
      refine Complex.conj_eq_iff_im.mp ?_
      simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        Complex.conj_ofReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← heven (x l - x k), neg_sub]; ring
    exact ⟨by rw [hre]; exact add_nonneg (hpsd _) (hpsd _), him.symm⟩

/-- Equivalence between `IsStrictlyPosDefOnTorus` and the real symmetric positive definite nodal
matrix condition on finite sets of pairwise distinct points in `Torus d`. -/
theorem isStrictlyPosDefOnTorus_iff_posDef_matrix {d : ℕ} {f : Torus d → ℝ} :
    IsStrictlyPosDefOnTorus f ↔
      (∀ θ : Torus d, f (-θ) = f θ) ∧
      ∀ (N : ℕ) (x : Fin N → Torus d), Function.Injective x →
        (Matrix.of fun i j : Fin N ↦ f (x i - x j)).PosDef := by
  have hofR : Matrix.IsStrictlyPosDef (fun a b : Torus d ↦ (f (a - b) : ℂ)) ↔
      Matrix.IsStrictlyPosDef (fun a b : Torus d ↦ f (a - b)) :=
    Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ) (M := fun a b : Torus d ↦ f (a - b))
  rw [isStrictlyPosDefOnTorus_iff, TauCeti.isStrictlyPositiveDefiniteSub_iff, hofR,
    Matrix.isStrictlyPosDef_iff]
  refine and_congr_left fun _ ↦ ⟨fun hH θ ↦ ?_, fun heven ↦ ?_⟩
  · have h := congrFun (congrFun hH 0) θ; simpa [Matrix.conjTranspose_apply] using h.symm
  · ext a b; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [← heven (b - a), neg_sub]

private lemma fourierCoeffReal_nonneg_of_isPosDefOnTorus {d : ℕ} {f : Torus d → ℝ}
    (hf : Continuous f) (hpd : IsPosDefOnTorus f) (α : Fin d → ℤ) :
    0 ≤ torusFourierCoeffReal f α := by
  let _ : MeasurableSpace (PontryaginDual (Multiplicative (Torus d))) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative (Torus d))) := ⟨rfl⟩
  obtain ⟨μ, _, hμ⟩ :=
    hpd.exists_pontryaginMeasureTransform_eq_of_continuousAt
      (Complex.continuous_ofReal.comp hf).continuousAt
  rw [torusFourierCoeffReal_def]
  have hrew : (fun θ : Torus d ↦ torusChar (-α) θ * (f θ : ℂ)) =
      fun θ ↦ ∫ χ, torusChar (-α) θ * (χ (Multiplicative.ofAdd θ) : ℂ) ∂μ.toMeasure := by
    funext θ
    rw [← congrFun hμ θ, FiniteMeasure.pontryaginMeasureTransform_apply, ← integral_const_mul]
  rw [hrew]
  have hint_prod : Integrable
      (Function.uncurry fun (θ : Torus d) (χ : PontryaginDual (Multiplicative (Torus d))) ↦
        torusChar (-α) θ * (χ (Multiplicative.ofAdd θ) : ℂ))
      ((torusMeasure d).prod μ.toMeasure) := by
    have hcont : Continuous fun p : Torus d × PontryaginDual (Multiplicative (Torus d)) ↦
        torusChar (-α) p.1 * (p.2 (Multiplicative.ofAdd p.1) : ℂ) :=
      ((torusChar (-α)).continuous.comp continuous_fst).mul <|
        continuous_subtype_val.comp <|
          (continuous_eval (F := Multiplicative (Torus d) →ₜ* Circle)).comp
            (continuous_snd.prodMk (continuous_ofAdd.comp continuous_fst))
    exact Integrable.of_bound hcont.aestronglyMeasurable 1 (.of_forall fun p ↦ by
      simp [Function.uncurry])
  rw [MeasureTheory.integral_integral_swap hint_prod]
  refine MeasureTheory.integral_nonneg
    (f := fun χ : PontryaginDual (Multiplicative (Torus d)) ↦
      ∫ θ, torusChar (-α) θ * (χ (Multiplicative.ofAdd θ) : ℂ) ∂torusMeasure d) fun χ ↦ ?_
  change (0 : ℂ) ≤ ∫ θ, torusChar (-α) θ * (χ (Multiplicative.ofAdd θ) : ℂ) ∂torusMeasure d
  let ψ : Torus d → ℂ := fun θ ↦ torusChar (-α) θ * (χ (Multiplicative.ofAdd θ) : ℂ)
  by_cases hall : ∀ θ : Torus d, ψ θ = 1
  · have : ∫ θ, ψ θ ∂torusMeasure d = 1 := by simp [hall]
    rw [this]; exact zero_le_one
  · push Not at hall
    obtain ⟨θ₀, hθ₀⟩ := hall
    have htrans : ∫ θ, ψ θ ∂torusMeasure d = ψ θ₀ * ∫ θ, ψ θ ∂torusMeasure d := by
      calc ∫ θ, ψ θ ∂torusMeasure d
          = ∫ θ, ψ (θ₀ + θ) ∂torusMeasure d :=
              (MeasureTheory.integral_add_left_eq_self ψ (μ := torusMeasure d) θ₀).symm
        _ = ∫ θ, ψ θ₀ * ψ θ ∂torusMeasure d := integral_congr_ae (.of_forall fun θ ↦ by
              simp only [ψ, torusChar_apply_add, ofAdd_add, map_mul, Circle.coe_mul]; ring)
        _ = ψ θ₀ * ∫ θ, ψ θ ∂torusMeasure d := integral_const_mul _ _
    have hmul0 : (1 - ψ θ₀) * ∫ θ, ψ θ ∂torusMeasure d = 0 := by linear_combination htrans
    have hI0 : ∫ θ, ψ θ ∂torusMeasure d = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr (Ne.symm hθ₀))
    rw [hI0]

private lemma summable_fourierCoeffReal_of_nonneg {d : ℕ} {f : Torus d → ℝ} (hf : Continuous f)
    (hnn : ∀ α : Fin d → ℤ, 0 ≤ torusFourierCoeffReal f α) :
    Summable (fun α : Fin d → ℤ ↦ (torusFourierCoeffReal f α).re) := by
  have hre_nn (α : Fin d → ℤ) : 0 ≤ (torusFourierCoeffReal f α).re :=
    (Complex.nonneg_iff.mp (hnn α)).1
  obtain ⟨M, _, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : Torus d, ‖(f θ : ℂ)‖ ≤ M := by
    obtain ⟨θ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_norm.comp (Complex.continuous_ofReal.comp hf)).continuousOn
    exact ⟨‖(f θ₀ : ℂ)‖, norm_nonneg _, fun θ ↦ hmax (Set.mem_univ θ)⟩
  have hcoeff_bd (α : Fin d → ℤ) : ‖torusFourierCoeffReal f α‖ ≤ M := by
    calc ‖torusFourierCoeffReal f α‖
        ≤ ∫ θ, ‖torusChar (-α) θ * (f θ : ℂ)‖ ∂torusMeasure d := norm_integral_le_integral_norm _
      _ ≤ ∫ _θ, M ∂torusMeasure d := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (.of_forall fun θ ↦ by simpa [norm_mul] using hM θ)
      _ = M := by simp
  refine summable_of_sum_le (c := f 0) hre_nn fun F ↦ ?_
  have hle_r : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      ∑ α ∈ F, r ^ l1Norm α * (torusFourierCoeffReal f α).re ≤
        ∫ θ, poissonProd d r θ * f θ ∂torusMeasure d := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)]
      with r hr hr1
    have hr0 : 0 ≤ r := hr.1.le
    have hsum_r : Summable (fun α : Fin d → ℤ ↦ r ^ l1Norm α) := (hasSum_poisson_pi d hr0 hr1 0).2
    have hP_neg (θ : Torus d) :
        HasSum (fun α : Fin d → ℤ ↦ ((r : ℂ) ^ l1Norm α) * torusChar (-α) θ * (f θ : ℂ))
          ((poissonProd d r θ * f θ : ℝ) : ℂ) := by
      have h := ((hasSum_poisson_pi d hr0 hr1 (-θ)).1).mul_right (f θ : ℂ)
      rw [show poissonProd d r (-θ) = poissonProd d r θ by simp [poissonProd_def],
        ← Complex.ofReal_mul] at h
      exact h.congr_fun fun α ↦ by rw [torusChar_apply_neg, torusChar_neg]
    have hint_eq : ((∫ θ, poissonProd d r θ * f θ ∂torusMeasure d : ℝ) : ℂ) =
        ∑' α : Fin d → ℤ, ((r : ℂ) ^ l1Norm α) * torusFourierCoeffReal f α := by
      rw [← integral_complex_ofReal, show (fun θ ↦ ((poissonProd d r θ * f θ : ℝ) : ℂ)) =
        fun θ ↦ ∑' α : Fin d → ℤ, ((r : ℂ) ^ l1Norm α) * torusChar (-α) θ * (f θ : ℂ) from
          funext fun θ ↦ (hP_neg θ).tsum_eq.symm]
      have hint_term (α : Fin d → ℤ) : Integrable
          (fun θ : Torus d ↦ ((r : ℂ) ^ l1Norm α) * torusChar (-α) θ * (f θ : ℂ))
          (torusMeasure d) :=
        (((continuous_const.mul (torusChar (-α)).continuous).mul
          (Complex.continuous_ofReal.comp hf)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      have hsum_norm : Summable fun α : Fin d → ℤ ↦
          ∫ θ, ‖((r : ℂ) ^ l1Norm α) * torusChar (-α) θ * (f θ : ℂ)‖ ∂torusMeasure d :=
        Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun α ↦
          (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
            (.of_forall fun θ ↦ by
              simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg hr0, norm_torusChar_apply, mul_one]
              exact mul_le_mul_of_nonneg_left (by simpa using hM θ) (pow_nonneg hr0 _))).trans
            (by simp))
          (hsum_r.mul_right M)
      rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_term hsum_norm]
      exact tsum_congr fun α ↦ by
        rw [torusFourierCoeffReal_def, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    have hsumC :
        Summable (fun α : Fin d → ℤ ↦ ((r : ℂ) ^ l1Norm α) * torusFourierCoeffReal f α) :=
      Summable.of_norm_bounded (hsum_r.mul_right M) fun α ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
        exact mul_le_mul_of_nonneg_left (hcoeff_bd α) (pow_nonneg hr0 _)
    have hre_eq : ∫ θ, poissonProd d r θ * f θ ∂torusMeasure d =
        ∑' α : Fin d → ℤ, r ^ l1Norm α * (torusFourierCoeffReal f α).re := by
      have hre_c := congrArg Complex.re hint_eq
      rw [Complex.ofReal_re, Complex.re_tsum hsumC] at hre_c
      rw [hre_c]
      refine tsum_congr fun α ↦ ?_
      rw [show ((r : ℂ) ^ l1Norm α) = ((r ^ l1Norm α : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre_eq]
    have hsum_coeff :
        Summable (fun α : Fin d → ℤ ↦ r ^ l1Norm α * (torusFourierCoeffReal f α).re) :=
      Summable.of_nonneg_of_le (fun α ↦ mul_nonneg (pow_nonneg hr0 _) (hre_nn α))
        (fun α ↦ mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hcoeff_bd α))
          (pow_nonneg hr0 _)) (hsum_r.mul_right M)
    exact hsum_coeff.sum_le_tsum F (fun α _ ↦ mul_nonneg (pow_nonneg hr0 _) (hre_nn α))
  have hlhs : Tendsto (fun r : ℝ ↦ ∑ α ∈ F, r ^ l1Norm α * (torusFourierCoeffReal f α).re)
      (𝓝[<] 1) (𝓝 (∑ α ∈ F, (torusFourierCoeffReal f α).re)) := by
    have hcont :
        Continuous fun r : ℝ ↦ ∑ α ∈ F, r ^ l1Norm α * (torusFourierCoeffReal f α).re := by
      fun_prop
    simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlhs (tendsto_integral_poissonProd_mul hf) hle_r

private lemma summable_torusFourierCoeff_ofReal_of_nonneg {d : ℕ} {f : Torus d → ℝ}
    (hf : Continuous f) (hnn : ∀ α : Fin d → ℤ, 0 ≤ torusFourierCoeffReal f α) :
    Summable (torusFourierCoeff fun θ ↦ (f θ : ℂ)) := by
  have heq : torusFourierCoeff (fun θ ↦ (f θ : ℂ)) =
      fun α ↦ ((torusFourierCoeffReal f α).re : ℂ) := funext fun α ↦ by
    change torusFourierCoeffReal f α = ((torusFourierCoeffReal f α).re : ℂ)
    exact Complex.ext rfl (by simpa using ((Complex.nonneg_iff.mp (hnn α)).2).symm)
  rw [heq]
  exact Complex.summable_ofReal.mpr (summable_fourierCoeffReal_of_nonneg hf hnn)

/-- Bochner characterization of continuous positive definite functions on $\mathbb{T}^d$: a
continuous function $f : \mathbb{T}^d \to \mathbb{R}$ is positive definite if and only if all of
its Fourier coefficients $\hat{f}_\alpha$ ($\alpha \in \mathbb{Z}^d$) are nonnegative in the
`ComplexOrder` partial order (i.e. real and nonnegative). -/
theorem isPosDefOnTorus_iff_forall_fourierCoeff_nonneg {d : ℕ} {f : Torus d → ℝ}
    (hf : Continuous f) :
    IsPosDefOnTorus f ↔ ∀ α : Fin d → ℤ, 0 ≤ torusFourierCoeffReal f α := by
  refine ⟨fourierCoeffReal_nonneg_of_isPosDefOnTorus hf, fun hnn ↦ ?_⟩
  have hsumC := summable_torusFourierCoeff_ofReal_of_nonneg hf hnn
  have hfC : Continuous fun θ : Torus d ↦ (f θ : ℂ) := Complex.continuous_ofReal.comp hf
  refine TauCeti.IsPositiveDefiniteSub.of_tendsto (l := (atTop : Filter (Finset (Fin d → ℤ))))
    (.of_forall fun _ ↦ TauCeti.IsPositiveDefiniteSub.sum fun α _ ↦
      (isPositiveDefiniteSub_torusChar α).const_mul (hnn α))
    fun θ ↦ hasSum_torusFourier_of_summable hfC hsumC θ

/-- Real-and-imaginary-part form of the Bochner characterization of continuous positive definite
functions on $\mathbb{T}^d$. -/
theorem isPosDefOnTorus_iff_forall_fourierCoeff_real_nonneg {d : ℕ} {f : Torus d → ℝ}
    (hf : Continuous f) :
    IsPosDefOnTorus f ↔
      ∀ α : Fin d → ℤ, (torusFourierCoeffReal f α).im = 0 ∧
        0 ≤ (torusFourierCoeffReal f α).re := by
  rw [isPosDefOnTorus_iff_forall_fourierCoeff_nonneg hf]
  exact forall_congr' fun α ↦ by
    rw [Complex.nonneg_iff]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm⟩⟩

/-- A continuous positive definite function on `Torus d` has summable real Fourier coefficients. -/
theorem IsPosDefOnTorus.summable_fourierCoeffReal_re {d : ℕ} {f : Torus d → ℝ}
    (hf : Continuous f) (hpd : IsPosDefOnTorus f) :
    Summable (fun α : Fin d → ℤ ↦ (torusFourierCoeffReal f α).re) :=
  summable_fourierCoeffReal_of_nonneg hf
    ((isPosDefOnTorus_iff_forall_fourierCoeff_nonneg hf).mp hpd)

/-- Pointwise Fourier series representation for a continuous positive definite function on
`Torus d`. -/
theorem IsPosDefOnTorus.hasSum_fourier_re {d : ℕ} {f : Torus d → ℝ}
    (hf : Continuous f) (hpd : IsPosDefOnTorus f) (θ : Torus d) :
    HasSum (fun α : Fin d → ℤ ↦ (torusFourierCoeffReal f α).re * (torusChar α θ).re) (f θ) := by
  have hnn := (isPosDefOnTorus_iff_forall_fourierCoeff_nonneg hf).mp hpd
  have hsumC := summable_torusFourierCoeff_ofReal_of_nonneg hf hnn
  have hfC : Continuous fun θ : Torus d ↦ (f θ : ℂ) := Complex.continuous_ofReal.comp hf
  have hre : HasSum (fun α : Fin d → ℤ ↦ (torusFourierCoeffReal f α * torusChar α θ).re) (f θ) := by
    have h := Complex.hasSum_re (hasSum_torusFourier_of_summable hfC hsumC θ)
    rw [Complex.ofReal_re] at h
    exact h
  refine hre.congr_fun fun α ↦ ?_
  rw [Complex.mul_re, ((Complex.nonneg_iff.mp (hnn α)).2).symm, zero_mul, sub_zero]

/-- Trace identity $\sum_{\alpha \in \mathbb{Z}^d} \mathrm{Re}(\hat{f}_\alpha) = f(0)$ for a
continuous positive definite function on `Torus d`. -/
theorem IsPosDefOnTorus.tsum_fourierCoeffReal_re {d : ℕ} {f : Torus d → ℝ}
    (hf : Continuous f) (hpd : IsPosDefOnTorus f) :
    ∑' α : Fin d → ℤ, (torusFourierCoeffReal f α).re = f 0 := by
  simpa using (hpd.hasSum_fourier_re hf 0).tsum_eq

/-- Counterexample showing that nonnegativity of Fourier coefficients on the nonnegative orthant
$\mathbb{N}_0^d$ alone does not imply positive definiteness on $\mathbb{T}^d$. -/
theorem posDefOnTorus_nonneg_orthant_counterexample :
    ∃ f : Torus 2 → ℝ, Continuous f ∧
      (∀ α : Fin 2 → ℤ, (∀ i, 0 ≤ α i) → 0 ≤ torusFourierCoeffReal f α) ∧
      ¬ IsPosDefOnTorus f := by
  let f : Torus 2 → ℝ := fun θ ↦ -2 * cosCircle (θ 0 - θ 1)
  have hf_eq (θ : Torus 2) : (f θ : ℂ) = -(torusChar ![1, -1] θ + torusChar ![-1, 1] θ) := by
    have h1 : torusChar ![1, -1] θ = fourier (T := 2 * Real.pi) 1 (θ 0 - θ 1) := by
      rw [torusChar_apply, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      generalize θ 0 = x; generalize θ 1 = y
      induction x using QuotientAddGroup.induction_on with
      | H s =>
        induction y using QuotientAddGroup.induction_on with
        | H t =>
          rw [← QuotientAddGroup.mk_sub, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
            ← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : torusChar ![-1, 1] θ = fourier (T := 2 * Real.pi) (-1) (θ 0 - θ 1) := by
      rw [show (![-1, 1] : Fin 2 → ℤ) = -![1, -1] by ext i; fin_cases i <;> decide,
        torusChar_neg, h1, ← fourier_neg]
    rw [h1, h2, fourier_one_add_neg_one]; simp [f]
  refine ⟨f, by unfold f; fun_prop, fun α hα ↦ ?_, fun hpd ↦ ?_⟩
  · have hcoeff : torusFourierCoeffReal f α =
        -(torusFourierCoeff (fun θ ↦ torusChar ![1, -1] θ) α +
          torusFourierCoeff (fun θ ↦ torusChar ![-1, 1] θ) α) := by
      rw [torusFourierCoeffReal_def, torusFourierCoeff_def, torusFourierCoeff_def]
      simp_rw [hf_eq, smul_eq_mul, mul_neg, mul_add]
      have hi1 : Integrable (fun θ : Torus 2 ↦ torusChar (-α) θ * torusChar ![1, -1] θ)
          (torusMeasure 2) :=
        ((torusChar (-α)).continuous.mul
          (torusChar ![1, -1]).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun θ : Torus 2 ↦ torusChar (-α) θ * torusChar ![-1, 1] θ)
          (torusMeasure 2) :=
        ((torusChar (-α)).continuous.mul
          (torusChar ![-1, 1]).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_neg, integral_add hi1 hi2]
    rw [hcoeff, torusFourierCoeff_torusChar, torusFourierCoeff_torusChar]
    have hne1 : α ≠ ![1, -1] := fun h ↦ by have := hα 1; rw [h] at this; norm_num at this
    have hne2 : α ≠ ![-1, 1] := fun h ↦ by have := hα 0; rw [h] at this; norm_num at this
    simp [hne1, hne2]
  · have h0 := hpd.map_zero_re_nonneg; simp only [f, Pi.zero_apply, sub_self, cosCircle_zero,
      mul_one, Complex.ofReal_re] at h0; linarith

/-! ### 2. Skolem--Mahler--Lech bridge and $\ell^1$-invariant SPDF characterization -/

/-- The index-set condition characterizing strict positive definiteness for continuous
$\ell^1$-invariant positive definite functions on $\mathbb{T}^d$. -/
@[expose]
def L1SpdfCond (S : Set ℕ) : Prop :=
  ∀ n l : ℕ, n < l → ∃ m : ℕ, n + m * l ∈ S ∨ (l - n) + m * l ∈ S

/-- Definitional characterization of `L1SpdfCond`. -/
@[grind =]
theorem l1SpdfCond_iff (S : Set ℕ) :
    L1SpdfCond S ↔ ∀ n l : ℕ, n < l → ∃ m : ℕ, n + m * l ∈ S ∨ (l - n) + m * l ∈ S := by rfl

/-- Equivalence between `L1SpdfCond` (with $0 \le n < l$, $m \in \mathbb{N}_0$) and its
positive-integer variant ($1 \le n < l$, $m \ge 1$). -/
theorem l1SpdfCond_iff_pos (S : Set ℕ) :
    L1SpdfCond S ↔
      ∀ n l : ℕ, 1 ≤ n → n < l → ∃ m : ℕ, 1 ≤ m ∧ (n + m * l ∈ S ∨ (l - n) + m * l ∈ S) := by
  have h1 {n l k : ℕ} : n + (3 * k + 1) * l = (n + l) + k * (3 * l) := by ring
  have h2 {n l k : ℕ} (hnl : n < l) :
      (l - n) + (3 * k + 1) * l = (3 * l - (n + l)) + k * (3 * l) := by
    zify [hnl.le, show n + l ≤ 3 * l by omega]; ring
  constructor
  · intro hS n l _ hnl
    obtain ⟨k, hk | hk⟩ := hS (n + l) (3 * l) (by omega)
    · exact ⟨3 * k + 1, by omega, Or.inl (h1.symm ▸ hk)⟩
    · exact ⟨3 * k + 1, by omega, Or.inr ((h2 hnl).symm ▸ hk)⟩
  · intro hS n l hnl
    obtain ⟨k, _, hk | hk⟩ := hS (n + l) (3 * l) (by omega) (by omega)
    · exact ⟨3 * k + 1, Or.inl (h1.symm ▸ hk)⟩
    · exact ⟨3 * k + 1, Or.inr ((h2 hnl).symm ▸ hk)⟩

private lemma exists_ge_of_l1SpdfCond {S : Set ℕ} (hS : L1SpdfCond S) {n l : ℕ} (hnl : n < l)
    (T : ℕ) : ∃ m : ℕ, T ≤ m ∧ (n + m * l ∈ S ∨ (l - n) + m * l ∈ S) := by
  obtain ⟨k, hk | hk⟩ := hS (n + (T + 1) * l) ((2 * T + 3) * l) (by nlinarith)
  · refine ⟨T + 1 + k * (2 * T + 3), by omega, Or.inl ?_⟩
    convert hk using 1; ring
  · refine ⟨T + 1 + k * (2 * T + 3), by omega, Or.inr ?_⟩
    convert hk using 1
    zify [hnl.le, show n + (T + 1) * l ≤ (2 * T + 3) * l by nlinarith]; ring

private lemma sum_eq_zero_of_forall_sum_mul_pow_eq_zero {N : ℕ} (a z : Fin N → ℂ) (K : ℕ)
    (hz : ∀ j : Fin N, z j ≠ 0) (hvan : ∀ s : ℕ, ∑ j : Fin N, a j * (z j) ^ (K + s) = 0) :
    ∑ j : Fin N, a j = 0 := by
  classical
  have hpoly (P : Polynomial ℂ) : ∑ j : Fin N, a j * (z j) ^ K * P.eval (z j) = 0 := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib, hp, hq, add_zero]
    | monomial s c =>
      simp only [Polynomial.eval_monomial]
      have : ∑ j : Fin N, a j * (z j) ^ K * (c * (z j) ^ s) =
          c * ∑ j : Fin N, a j * (z j) ^ (K + s) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
      rw [this, hvan s, mul_zero]
  let S : Finset ℂ := Finset.univ.image z
  rw [← Finset.sum_fiberwise_of_maps_to (g := z)
    (fun j _ ↦ Finset.mem_image_of_mem z (Finset.mem_univ j))]
  refine Finset.sum_eq_zero fun ζ hζ ↦ ?_
  let Q : Polynomial ℂ := ∏ w ∈ S.erase ζ, (Polynomial.X - Polynomial.C w)
  have hQ_eval : Q.eval ζ ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    exact fun w hw ↦ by
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact (Finset.mem_erase.mp hw).1.symm
  have hζ_ne : ζ ≠ 0 := by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hζ; exact hz j
  have hsumQ := hpoly Q
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ z j = ζ)] at hsumQ
  have hrest : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ z j = ζ),
      a j * (z j) ^ K * Q.eval (z j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
    have hQz : Q.eval (z j) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2,
          Finset.mem_image_of_mem z (Finset.mem_univ j)⟩) (by simp)
    rw [hQz, mul_zero]
  rw [hrest, add_zero] at hsumQ
  have hfac :
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ z j = ζ), a j * (z j) ^ K * Q.eval (z j) =
      (∑ j ∈ Finset.univ.filter (fun j ↦ z j = ζ), a j) * (ζ ^ K * Q.eval ζ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]; ring
  rw [hfac] at hsumQ
  exact (mul_eq_zero.mp hsumQ).resolve_right (mul_ne_zero (pow_ne_zero K hζ_ne) hQ_eval)

private lemma isCFinite_sum_mul_pow {N : ℕ} (a r : Fin N → ℂ) :
    LinearRecurrence.IsCFinite (fun k : ℕ ↦ ∑ j : Fin N, a j * (r j) ^ k) := by
  have hsum : (∑ j : Fin N, fun k : ℕ ↦ a j * (r j) ^ k) ∈
      LinearRecurrence.cFiniteSubalgebra ℂ :=
    Subalgebra.sum_mem _ fun j _ ↦ by
      rw [LinearRecurrence.mem_cFiniteSubalgebra_iff]
      exact LinearRecurrence.IsSolution.isCFinite (E := ⟨1, ![r j]⟩) fun k ↦ by
        simp [pow_succ]; ring
  have hcf := LinearRecurrence.mem_cFiniteSubalgebra_iff.mp hsum
  have hfun : (∑ j : Fin N, fun k : ℕ ↦ a j * (r j) ^ k) =
      fun k : ℕ ↦ ∑ j : Fin N, a j * (r j) ^ k :=
    funext fun k ↦ Finset.sum_apply k Finset.univ _
  rwa [hfun] at hcf

private lemma expPoly_vanishes_nat_of_l1SpdfCond {d : ℕ} (hd : 1 ≤ d) {S : Set ℕ}
    (hS : L1SpdfCond S) {N : ℕ} {x : Fin N → Torus d} {c : Fin N → ℂ}
    (hvan : ∀ α : Fin d → ℤ, l1Norm α ∈ S → ∑ j : Fin N, c j * torusChar α (x j) = 0)
    (v : Fin d → ℕ) :
    ∑ j : Fin N, c j * torusChar (fun i ↦ (v i : ℤ)) (x j) = 0 := by
  let w : Fin d → ℕ := fun i ↦ v i + 1
  let n : ℕ := ∑ i : Fin d, v i
  let l : ℕ := ∑ i : Fin d, w i
  have hl : l = n + d := by simp [l, w, n, Finset.sum_add_distrib]
  have hnl : n < l := by omega
  let a : Fin N → ℂ := fun j ↦ c j * torusChar (fun i ↦ (v i : ℤ)) (x j)
  let r : Fin N → ℂ := fun j ↦ torusChar (fun i ↦ (w i : ℤ)) (x j)
  have hr_ne (j : Fin N) : r j ≠ 0 := torusChar_apply_ne_zero _ _
  have hr_inv (j : Fin N) : (r j)⁻¹ = torusChar (fun i ↦ -(w i : ℤ)) (x j) := by
    have hmul : r j * torusChar (fun i ↦ -(w i : ℤ)) (x j) = 1 := by
      dsimp only [r]; rw [← torusChar_add, show (fun i : Fin d ↦ (w i : ℤ)) +
        (fun i : Fin d ↦ -(w i : ℤ)) = 0 from funext fun _ ↦ by simp, torusChar_zero]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  let Upos : ℕ → ℂ := fun k ↦ ∑ j : Fin N, a j * (r j) ^ k
  let Uneg : ℕ → ℂ := fun k ↦ ∑ j : Fin N, (a j * (r j)⁻¹) * ((r j)⁻¹) ^ k
  have hUpos_zero (k : ℕ) (hk : n + k * l ∈ S) : Upos k = 0 := by
    have heq :
        Upos k = ∑ j : Fin N, c j * torusChar (fun i ↦ (v i : ℤ) + (k : ℤ) * (w i : ℤ)) (x j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [a, r]; rw [mul_assoc, ← torusChar_nsmul, ← torusChar_add]
        exact congrArg (c j * ·) (congrArg (fun β ↦ torusChar β (x j)) (funext fun i ↦ by
          simp [nsmul_eq_mul]))
    rw [heq]; refine hvan _ ?_
    have hnorm : l1Norm (fun i : Fin d ↦ (v i : ℤ) + (k : ℤ) * (w i : ℤ)) = n + k * l := by
      rw [l1Norm_def]
      have ht (i : Fin d) : ((v i : ℤ) + (k : ℤ) * (w i : ℤ)).natAbs = v i + k * w i := by
        exact_mod_cast Int.natAbs_natCast (v i + k * w i)
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    rwa [hnorm]
  have hUneg_zero (k : ℕ) (hk : (l - n) + k * l ∈ S) : Uneg k = 0 := by
    have heq : Uneg k =
        ∑ j : Fin N, c j * torusChar (fun i ↦ (v i : ℤ) - ((k + 1 : ℕ) : ℤ) * (w i : ℤ)) (x j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [a]; rw [hr_inv j, mul_assoc, mul_assoc, ← pow_succ', ← torusChar_nsmul,
          ← torusChar_add]
        exact congrArg (c j * ·) (congrArg (fun β ↦ torusChar β (x j)) (funext fun i ↦ by
          simp only [Pi.add_apply, Pi.smul_apply]; push_cast; ring))
    rw [heq]; refine hvan _ ?_
    have hnorm : l1Norm (fun i : Fin d ↦ (v i : ℤ) - ((k + 1 : ℕ) : ℤ) * (w i : ℤ)) =
        (l - n) + k * l := by
      rw [l1Norm_def]
      have ht (i : Fin d) : ((v i : ℤ) - ((k + 1 : ℕ) : ℤ) * (w i : ℤ)).natAbs = 1 + k * w i := by
        rw [show (v i : ℤ) - ((k + 1 : ℕ) : ℤ) * (w i : ℤ) = -(((1 + k * w i : ℕ) : ℤ)) by
          simp only [w]; push_cast; ring, Int.natAbs_neg, Int.natAbs_natCast]
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      change d + k * l = (l - n) + k * l; omega
    rwa [hnorm]
  obtain ⟨M₁, N₁, hM₁, hD₁⟩ := (isCFinite_sum_mul_pow a r).exists_common_modulus_dichotomy
  obtain ⟨M₂, N₂, hM₂, hD₂⟩ :=
    (isCFinite_sum_mul_pow (fun j ↦ a j * (r j)⁻¹)
      (fun j ↦ (r j)⁻¹)).exists_common_modulus_dichotomy
  let M : ℕ := M₁ * M₂
  have hM : 0 < M := Nat.mul_pos hM₁ hM₂
  obtain ⟨t, ht, hcase1 | hcase2⟩ := exists_ge_of_l1SpdfCond hS (n := n) (l := M * l)
    (lt_of_lt_of_le hnl (Nat.le_mul_of_pos_left l hM)) (max N₁ N₂ + 1)
  · have h0 : Upos (M * t) = 0 :=
      hUpos_zero (M * t) (by rwa [show n + (M * t) * l = n + t * (M * l) by ring])
    rcases hD₁ 0 hM₁ with hall | hnone
    · refine sum_eq_zero_of_forall_sum_mul_pow_eq_zero a (fun j ↦ (r j) ^ M₁) N₁
        (fun j ↦ pow_ne_zero M₁ (hr_ne j)) fun s ↦ ?_
      have hUs := hall (N₁ + s) (by nlinarith)
      rw [zero_add] at hUs
      refine (Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul]).trans hUs
    · exfalso
      have hne := hnone (M₂ * t)
        (by have : N₁ ≤ max N₁ N₂ := le_max_left _ _; dsimp only [M] at *; nlinarith)
      rw [show 0 + M₁ * (M₂ * t) = M * t by simp [M, mul_assoc]] at hne
      exact hne h0
  · let k₀ : ℕ := (M - 1) + M * t
    have hk₀_mem : (l - n) + k₀ * l ∈ S := by
      have heq : (l - n) + k₀ * l = (M * l - n) + t * (M * l) := by
        have h3 : (l - n) + (M - 1) * l = M * l - n := by
          zify [hnl.le, le_trans hnl.le (Nat.le_mul_of_pos_left l hM), hM]; ring
        calc (l - n) + ((M - 1) + M * t) * l = ((l - n) + (M - 1) * l) + t * (M * l) := by ring
          _ = (M * l - n) + t * (M * l) := by rw [h3]
      rwa [heq]
    have h0 : Uneg k₀ = 0 := hUneg_zero k₀ hk₀_mem
    have hk₀_mod : k₀ = (M₂ - 1) + M₂ * ((M₁ - 1) + M₁ * t) := by
      have hM12 : 1 ≤ M₁ * M₂ := hM
      dsimp only [k₀, M]; zify [hM₁, hM₂, hM12]; ring
    rcases hD₂ (M₂ - 1) (by omega) with hall | hnone
    · refine sum_eq_zero_of_forall_sum_mul_pow_eq_zero a (fun j ↦ ((r j)⁻¹) ^ M₂) (N₂ + 1)
        (fun j ↦ pow_ne_zero M₂ (inv_ne_zero (hr_ne j))) fun s ↦ ?_
      have hUs := hall (N₂ + s) (by nlinarith)
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hUs
      rw [mul_assoc (a j) (r j)⁻¹, ← pow_succ', ← pow_mul]
      congr 2; have : M₂ - 1 + 1 = M₂ := Nat.sub_add_cancel hM₂; nlinarith
    · exfalso
      have hne := hnone ((M₁ - 1) + M₁ * t) (by
        rw [← hk₀_mod]; have : N₂ ≤ max N₁ N₂ := le_max_right _ _; dsimp only [k₀]; nlinarith)
      rw [← hk₀_mod] at hne; exact hne h0

private lemma tendsto_sum_of_tendsto {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {a : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    simp only [Finset.sum_insert hxs]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_prod_of_tendsto {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {a : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    simp only [Finset.prod_insert hxs]
    exact (hf x (Finset.mem_insert_self x s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Key uniqueness lemma for exponential polynomials on `Torus d` via the 1D Skolem--Mahler--Lech
theorem: if `S ⊆ ℕ` satisfies `L1SpdfCond S` and a finite exponential sum vanishes for all
$\alpha \in \mathbb{Z}^d$ with $|\alpha|_1 \in S$, then all coefficients vanish. -/
theorem eq_zero_of_expPoly_vanishes_on_l1Invariant_condition {d : ℕ} (hd : 1 ≤ d) {S : Set ℕ}
    (hS : L1SpdfCond S) {N : ℕ} {x : Fin N → Torus d} (hx : Function.Injective x)
    {c : Fin N → ℂ}
    (hvan : ∀ α : Fin d → ℤ, l1Norm α ∈ S → ∑ j : Fin N, c j * torusChar α (x j) = 0) :
    c = 0 := by
  have hvan_nat := expPoly_vanishes_nat_of_l1SpdfCond hd hS hvan
  funext j₀
  have hcesaro (L : ℕ) :
      ∑ j : Fin N, c j * ∏ i : Fin d,
          ((L : ℂ)⁻¹ * ∑ k ∈ Finset.range L,
            (fourier (T := 2 * Real.pi) 1 (x j i - x j₀ i)) ^ k) =
        0 := by
    let Q : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ Finset.range L
    have hzero : ((L : ℂ)⁻¹) ^ d *
        ∑ v ∈ Q, conj (torusChar (fun i ↦ (v i : ℤ)) (x j₀)) *
          ∑ j : Fin N, c j * torusChar (fun i ↦ (v i : ℤ)) (x j) = 0 := by
      simp only [hvan_nat, mul_zero, Finset.sum_const_zero]
    rw [← hzero, Finset.mul_sum]
    have hswap : ∑ v ∈ Q, ((L : ℂ)⁻¹) ^ d *
        (conj (torusChar (fun i ↦ (v i : ℤ)) (x j₀)) *
          ∑ j : Fin N, c j * torusChar (fun i ↦ (v i : ℤ)) (x j)) =
        ∑ j : Fin N, c j * (((L : ℂ)⁻¹) ^ d *
          ∑ v ∈ Q, ∏ i : Fin d, (fourier (T := 2 * Real.pi) 1 (x j i - x j₀ i)) ^ (v i)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      have hchar : conj (torusChar (fun i ↦ (v i : ℤ)) (x j₀)) *
          torusChar (fun i ↦ (v i : ℤ)) (x j) =
          ∏ i : Fin d, (fourier (T := 2 * Real.pi) 1 (x j i - x j₀ i)) ^ (v i) := by
        rw [mul_comm, ← torusChar_apply_sub, torusChar_apply]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        change fourier (T := 2 * Real.pi) (v i : ℤ) (x j i - x j₀ i) = _
        induction v i with
        | zero => simp
        | succ k ih => rw [pow_succ, ← ih, Nat.cast_add, Nat.cast_one, fourier_add]
      rw [← hchar]; ring
    rw [hswap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact Finset.prod_univ_sum (t := fun _ : Fin d ↦ Finset.range L)
      (f := fun i k ↦ (fourier (T := 2 * Real.pi) 1 (x j i - x j₀ i)) ^ k)
  have htend_factor (j : Fin N) (i : Fin d) :
      Tendsto (fun L : ℕ ↦ (L : ℂ)⁻¹ *
          ∑ k ∈ Finset.range L, (fourier (T := 2 * Real.pi) 1 (x j i - x j₀ i)) ^ k)
        atTop (𝓝 (if x j i = x j₀ i then 1 else 0)) := by
    let ζ : ℂ := fourier (T := 2 * Real.pi) 1 (x j i - x j₀ i)
    by_cases hij : x j i = x j₀ i
    · simp only [hij, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [inv_mul_cancel₀ hL0]
    · simp only [hij, ↓reduceIte]
      have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ hij <| sub_eq_zero.mp <|
        AddCircle.injective_toCircle Real.two_pi_pos.ne'
          (Subtype.ext (by simpa [ζ, fourier_one] using h1))
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hden_pos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne1)
      obtain ⟨L₀, hL₀⟩ := exists_nat_gt (2 / (ε * ‖ζ - 1‖))
      filter_upwards [Filter.eventually_ge_atTop (max L₀ 1)] with L hL
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hL
      rw [dist_zero_right, geom_sum_eq hζ_ne1, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
      have hnum : ‖ζ ^ L - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by
        have hζn : ‖ζ‖ = 1 := by simp [ζ, fourier_apply]
        rw [norm_pow, hζn, one_pow, norm_one]; norm_num)
      calc (L : ℝ)⁻¹ * (‖ζ ^ L - 1‖ / ‖ζ - 1‖) ≤ (L : ℝ)⁻¹ * (2 / ‖ζ - 1‖) := by gcongr
        _ < ε := by
          have hLgt : 2 / (ε * ‖ζ - 1‖) < (L : ℝ) :=
            lt_of_lt_of_le hL₀ (by exact_mod_cast le_trans (le_max_left _ _) hL)
          rw [div_lt_iff₀ (mul_pos hε hden_pos)] at hLgt
          rw [inv_mul_eq_div, div_lt_iff₀ hLpos, div_lt_iff₀ hden_pos]; linarith
  have htend_sum : Tendsto (fun L : ℕ ↦ ∑ j : Fin N, c j * ∏ i : Fin d,
      ((L : ℂ)⁻¹ * ∑ k ∈ Finset.range L,
        (fourier (T := 2 * Real.pi) 1 (x j i - x j₀ i)) ^ k))
      atTop (𝓝 (c j₀)) := by
    have h1 := tendsto_sum_of_tendsto Finset.univ fun j _ ↦
      (tendsto_prod_of_tendsto Finset.univ fun i _ ↦ htend_factor j i).const_mul (c j)
    have hval :
        ∑ j : Fin N, c j * ∏ i : Fin d, (if x j i = x j₀ i then (1 : ℂ) else 0) = c j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        obtain ⟨i, hi⟩ : ∃ i : Fin d, x j i ≠ x j₀ i := by
          by_contra hall; push Not at hall; exact hj (hx (funext hall))
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    rwa [hval] at h1
  exact tendsto_nhds_unique htend_sum (by simp_rw [hcesaro]; exact tendsto_const_nhds)

private lemma quadForm_eq_tsum_fourier {d : ℕ} {f : Torus d → ℝ} (hf : Continuous f)
    (hpd : IsPosDefOnTorus f) {N : ℕ} (x : Fin N → Torus d) (c : Fin N → ℂ) :
    ∑ i : Fin N, ∑ j : Fin N, conj (c i) * (f (x i - x j) : ℂ) * c j =
      ((∑' α : Fin d → ℤ, (torusFourierCoeffReal f α).re *
        ‖∑ j : Fin N, conj (c j) * torusChar α (x j)‖ ^ 2 : ℝ) : ℂ) := by
  have hnn := (isPosDefOnTorus_iff_forall_fourierCoeff_nonneg hf).mp hpd
  have hsumC := summable_torusFourierCoeff_ofReal_of_nonneg hf hnn
  have hfC : Continuous fun θ : Torus d ↦ (f θ : ℂ) := Complex.continuous_ofReal.comp hf
  have htotal : HasSum (fun α : Fin d → ℤ ↦
      ∑ i : Fin N, ∑ j : Fin N,
        conj (c i) * (torusFourierCoeffReal f α * torusChar α (x i - x j)) * c j)
      (∑ i : Fin N, ∑ j : Fin N, conj (c i) * (f (x i - x j) : ℂ) * c j) :=
    hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦
      (((hasSum_torusFourier_of_summable hfC hsumC (x i - x j)).mul_left (conj (c i))).mul_right
        (c j)).congr_fun fun α ↦ rfl
  have hfactor (α : Fin d → ℤ) :
      ∑ i : Fin N, ∑ j : Fin N,
        conj (c i) * (torusFourierCoeffReal f α * torusChar α (x i - x j)) * c j =
      (((torusFourierCoeffReal f α).re *
        ‖∑ j : Fin N, conj (c j) * torusChar α (x j)‖ ^ 2 : ℝ) : ℂ) := by
    have hcoeff : torusFourierCoeffReal f α = ((torusFourierCoeffReal f α).re : ℂ) :=
      Complex.ext rfl (by simpa using ((Complex.nonneg_iff.mp (hnn α)).2).symm)
    have hrewrite :
        ∑ i : Fin N, ∑ j : Fin N,
          conj (c i) * (torusFourierCoeffReal f α * torusChar α (x i - x j)) * c j =
        ∑ i : Fin N, ∑ j : Fin N,
          conj (c i) * (((torusFourierCoeffReal f α).re : ℂ) * torusChar α (x i - x j)) * c j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        congrArg (fun z ↦ conj (c i) * (z * torusChar α (x i - x j)) * c j) hcoeff
    rw [hrewrite, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, torusChar_apply_sub]; ring
  have htotal' := htotal.congr_fun fun α ↦ (hfactor α).symm
  have hsumR : Summable (fun α : Fin d → ℤ ↦
      (torusFourierCoeffReal f α).re * ‖∑ j : Fin N, conj (c j) * torusChar α (x j)‖ ^ 2) := by
    have h := (Complex.hasSum_re htotal').summable
    exact h.congr fun α ↦ Complex.ofReal_re _
  exact htotal'.unique (Complex.ofRealCLM.hasSum hsumR.hasSum)

/-- Characterization of strictly positive definite continuous $\ell^1$-invariant functions on
$\mathbb{T}^d$ ($d \ge 1$): $f$ is strictly positive definite if and only if it is positive
definite and for all $n < l$ there exists $m \in \mathbb{N}$ with
$\mathrm{Re}(\hat{f}_{n + ml}) > 0$ or $\mathrm{Re}(\hat{f}_{(l - n) + ml}) > 0$. -/
theorem isStrictlyPosDefOnTorus_iff_of_isL1Invariant {d : ℕ} (hd : 1 ≤ d) {f : Torus d → ℝ}
    (hf : Continuous f) (hinv : IsL1Invariant f) :
    IsStrictlyPosDefOnTorus f ↔
      IsPosDefOnTorus f ∧
      ∀ n l : ℕ, n < l →
        ∃ m : ℕ, 0 < (l1FourierCoeff f (n + m * l)).re ∨
          0 < (l1FourierCoeff f ((l - n) + m * l)).re := by
  constructor
  · intro hspd
    have hpd : IsPosDefOnTorus f := hspd.isPositiveDefiniteSub
    refine ⟨hpd, ?_⟩
    by_contra hnot; push Not at hnot
    obtain ⟨n, l, hnl, hzero_le⟩ := hnot
    have hl_pos : 0 < l := by omega
    have hnn := (isPosDefOnTorus_iff_forall_fourierCoeff_nonneg hf).mp hpd
    have hre_nn (k : ℕ) : 0 ≤ (l1FourierCoeff f k).re := by
      have := hnn (fun i ↦ if i.val = 0 then (k : ℤ) else 0)
      rw [hinv.torusFourierCoeffReal_eq hd, l1Norm_single_zero hd k] at this
      exact (Complex.nonneg_iff.mp this).1
    have hcoeff_zero (m : ℕ) :
        (l1FourierCoeff f (n + m * l)).re = 0 ∧ (l1FourierCoeff f ((l - n) + m * l)).re = 0 :=
      ⟨le_antisymm (hzero_le m).1 (hre_nn _), le_antisymm (hzero_le m).2 (hre_nn _)⟩
    let e := Fintype.equivFin (Fin d → Fin l)
    let xGrid : (Fin d → Fin l) → Torus d := fun u i ↦
      (((u i : ℕ) : ℝ) * (2 * Real.pi / (l : ℝ)) : AddCircle (2 * Real.pi))
    have hxGrid : Function.Injective xGrid := fun u v huv ↦ funext fun i ↦ by
      have hi := congrFun huv i
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hi
      obtain ⟨k, hk⟩ := hi; rw [zsmul_eq_mul] at hk
      have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl_pos.ne'
      have h2pi_ne : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
      have hdiff : ((v i : ℕ) : ℝ) - ((u i : ℕ) : ℝ) = (k : ℝ) * (l : ℝ) := by
        have h1 : -(((u i : ℕ) : ℝ) * (2 * Real.pi / (l : ℝ))) +
            ((v i : ℕ) : ℝ) * (2 * Real.pi / (l : ℝ)) = (k : ℝ) * (2 * Real.pi) := hk.symm
        field_simp [hl_ne, h2pi_ne] at h1; linarith
      have hdiffZ : ((v i : ℕ) : ℤ) - ((u i : ℕ) : ℤ) = k * (l : ℤ) := by exact_mod_cast hdiff
      have hu := (u i).isLt; have hv := (v i).isLt
      have hk0 : k = 0 := by nlinarith
      rw [hk0, zero_mul, sub_eq_zero] at hdiffZ
      exact Fin.ext (by omega)
    let γ : Fin d → ℤ := fun i ↦ if i.val = 0 then (n : ℤ) else 0
    let x : Fin (Fintype.card (Fin d → Fin l)) → Torus d := fun p ↦ xGrid (e.symm p)
    let c : Fin (Fintype.card (Fin d → Fin l)) → ℂ := fun p ↦ torusChar γ (xGrid (e.symm p))
    have hc : c ≠ 0 := fun hc0 ↦
      torusChar_apply_ne_zero γ (xGrid (fun _ ↦ ⟨0, hl_pos⟩)) <| by
        simpa [c] using congrFun hc0 (e fun _ ↦ ⟨0, hl_pos⟩)
    have hpos := (TauCeti.isStrictlyPositiveDefiniteSub_iff_sum_pos.mp hspd).2 _ x
      (hxGrid.comp e.symm.injective) c hc
    rw [quadForm_eq_tsum_fourier hf hpd x c] at hpos
    have hterm_zero (α : Fin d → ℤ) :
        (torusFourierCoeffReal f α).re *
          ‖∑ p : Fin (Fintype.card (Fin d → Fin l)), conj (c p) * torusChar α (x p)‖ ^ 2 = 0 := by
      by_cases hdvd : ∀ i : Fin d, (l : ℤ) ∣ (α i - γ i)
      · choose z hz using hdvd
        have hα_eq (i : Fin d) : α i = γ i + z i * (l : ℤ) := by linarith [hz i]
        let i₀ : Fin d := ⟨0, hd⟩
        have hrest : ∑ i ∈ Finset.univ.erase i₀, (α i).natAbs =
            (∑ i ∈ Finset.univ.erase i₀, (z i).natAbs) * l := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne0 : i.val ≠ 0 := fun h ↦
            (Finset.mem_erase.mp hi).1 (Fin.ext (by simpa [i₀] using h))
          rw [hα_eq i, show γ i = 0 by simp [γ, hne0], zero_add, Int.natAbs_mul,
            Int.natAbs_natCast]
        have hsplit : l1Norm α = (α i₀).natAbs + ∑ i ∈ Finset.univ.erase i₀, (α i).natAbs := by
          rw [l1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hα0 : α i₀ = (n : ℤ) + z i₀ * (l : ℤ) := by simpa [γ, i₀] using hα_eq i₀
        rw [hinv.torusFourierCoeffReal_eq hd]
        by_cases hz0 : 0 ≤ z i₀
        · have hnat0 : (α i₀).natAbs = n + (z i₀).natAbs * l := by
            rw [hα0, ← Int.natAbs_of_nonneg hz0]
            exact_mod_cast Int.natAbs_natCast (n + (z i₀).natAbs * l)
          have hnorm :
              l1Norm α = n + ((z i₀).natAbs + ∑ i ∈ Finset.univ.erase i₀, (z i).natAbs) * l := by
            rw [hsplit, hnat0, hrest]; ring
          rw [hnorm, (hcoeff_zero _).1, zero_mul]
        · have hneg : z i₀ < 0 := not_le.mp hz0
          let k : ℕ := (z i₀).natAbs - 1
          have hk_eq : z i₀ = -((k + 1 : ℕ) : ℤ) := by
            have h1 := Int.ofNat_natAbs_of_nonpos hneg.le
            have h2 : 1 ≤ (z i₀).natAbs := Int.natAbs_pos.mpr hneg.ne
            dsimp only [k]; omega
          have hnat0 : (α i₀).natAbs = (l - n) + k * l := by
            rw [hα0, hk_eq, show (n : ℤ) + -((k + 1 : ℕ) : ℤ) * (l : ℤ) =
              -((((l - n) + k * l : ℕ) : ℤ)) by zify [hnl.le]; ring,
              Int.natAbs_neg, Int.natAbs_natCast]
          have hnorm :
              l1Norm α = (l - n) + (k + ∑ i ∈ Finset.univ.erase i₀, (z i).natAbs) * l := by
            rw [hsplit, hnat0, hrest]; ring
          rw [hnorm, (hcoeff_zero _).2, zero_mul]
      · push Not at hdvd; obtain ⟨i, hi⟩ := hdvd
        have hsum_eq : ∑ p : Fin (Fintype.card (Fin d → Fin l)), conj (c p) * torusChar α (x p) =
            ∏ j : Fin d, ∑ k : Fin l,
              (Complex.exp (2 * Real.pi * Complex.I * ((α j - γ j : ℤ) : ℂ) / (l : ℂ))) ^
                (k : ℕ) := by
          rw [Equiv.sum_comp e.symm
            (fun u ↦ conj (torusChar γ (xGrid u)) * torusChar α (xGrid u))]
          have hrew :
              (fun u : Fin d → Fin l ↦ conj (torusChar γ (xGrid u)) * torusChar α (xGrid u)) =
              fun u ↦ ∏ j : Fin d,
                (Complex.exp (2 * Real.pi * Complex.I * ((α j - γ j : ℤ) : ℂ) / (l : ℂ))) ^
                  (u j : ℕ) := funext fun u ↦ by
            rw [← torusChar_neg, ← torusChar_add, torusChar_apply]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            simp only [xGrid, Pi.add_apply, Pi.neg_apply, fourier_coe_apply, ← Complex.exp_nat_mul]
            congr 1
            have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
            push_cast; field_simp [h2pi]; ring
          rw [hrew]
          exact (Fintype.prod_sum fun (j : Fin d) (k : Fin l) ↦
            (Complex.exp (2 * Real.pi * Complex.I * ((α j - γ j : ℤ) : ℂ) / (l : ℂ))) ^
              (k : ℕ)).symm
        let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((α i - γ i : ℤ) : ℂ) / (l : ℂ))
        have hζl : ζ ^ l = 1 := by
          rw [← Complex.exp_nat_mul]
          have hl_ne : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl_pos.ne'
          rw [show (l : ℂ) * (2 * Real.pi * Complex.I * ((α i - γ i : ℤ) : ℂ) / (l : ℂ)) =
            ((α i - γ i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hl_ne]]
          exact Complex.exp_int_mul_two_pi_mul_I (α i - γ i)
        have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ by
          obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
          have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
            mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero
          have hl_ne : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl_pos.ne'
          have h1' : ((α i - γ i : ℤ) : ℂ) / (l : ℂ) * (2 * Real.pi * Complex.I) =
              (q : ℂ) * (2 * Real.pi * Complex.I) := by convert hq using 1; ring
          have heqC : ((α i - γ i : ℤ) : ℂ) = (((l : ℤ) * q : ℤ) : ℂ) := by
            have := (div_eq_iff hl_ne).mp (mul_right_cancel₀ h2piI h1')
            rw [this]; push_cast; ring
          exact hi ⟨q, by exact_mod_cast heqC⟩
        have hfac0 : ∑ k : Fin l, ζ ^ (k : ℕ) = 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) l, geom_sum_eq hζ_ne1, hζl, sub_self,
            zero_div]
        rw [hsum_eq, Finset.prod_eq_zero (Finset.mem_univ i) hfac0, norm_zero,
          zero_pow two_ne_zero, mul_zero]
    simp_rw [hterm_zero, tsum_zero, Complex.ofReal_zero] at hpos
    exact lt_irrefl _ hpos
  · rintro ⟨hpd, hcond⟩
    rw [isStrictlyPosDefOnTorus_iff, TauCeti.isStrictlyPositiveDefiniteSub_iff_sum_pos]
    refine ⟨fun a b ↦ hpd.conj_symm b a, fun N x hx c hc ↦ ?_⟩
    rw [quadForm_eq_tsum_fourier hf hpd x c]
    have hnn := (isPosDefOnTorus_iff_forall_fourierCoeff_nonneg hf).mp hpd
    have hterm_nn (α : Fin d → ℤ) :
        0 ≤ (torusFourierCoeffReal f α).re * ‖∑ j : Fin N, conj (c j) * torusChar α (x j)‖ ^ 2 :=
      mul_nonneg (Complex.nonneg_iff.mp (hnn α)).1 (sq_nonneg _)
    have hsum_term : Summable (fun α : Fin d → ℤ ↦
        (torusFourierCoeffReal f α).re * ‖∑ j : Fin N, conj (c j) * torusChar α (x j)‖ ^ 2) :=
      Summable.of_nonneg_of_le hterm_nn
        (fun α ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sum_le _ _).trans (by simp)) 2) (Complex.nonneg_iff.mp (hnn α)).1)
        ((hpd.summable_fourierCoeffReal_re hf).mul_right ((∑ j : Fin N, ‖c j‖) ^ 2))
    have htsum_pos : 0 < ∑' α : Fin d → ℤ,
        (torusFourierCoeffReal f α).re * ‖∑ j : Fin N, conj (c j) * torusChar α (x j)‖ ^ 2 := by
      refine lt_of_le_of_ne (tsum_nonneg hterm_nn) fun hzero ↦ ?_
      have hall0 : ∀ α : Fin d → ℤ,
          (torusFourierCoeffReal f α).re *
            ‖∑ j : Fin N, conj (c j) * torusChar α (x j)‖ ^ 2 = 0 := fun α ↦
        le_antisymm (by
          have hle := hsum_term.le_tsum α fun β _ ↦ hterm_nn β
          linarith) (hterm_nn α)
      have hconj0 : (fun j : Fin N ↦ conj (c j)) = 0 :=
        eq_zero_of_expPoly_vanishes_on_l1Invariant_condition hd
          (S := {k | 0 < (l1FourierCoeff f k).re}) hcond hx fun α hα ↦ by
            have hpos_c : 0 < (torusFourierCoeffReal f α).re := by
              rw [hinv.torusFourierCoeffReal_eq hd]; exact hα
            exact norm_eq_zero.mp
              (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall0 α)).resolve_left hpos_c.ne'))
      exact hc (funext fun j ↦ by simpa using congrArg conj (congrFun hconj0 j))
    rw [Complex.pos_iff]; exact ⟨by simpa using htsum_pos, by simp⟩

end Papers.arxiv_2208_02167

end
