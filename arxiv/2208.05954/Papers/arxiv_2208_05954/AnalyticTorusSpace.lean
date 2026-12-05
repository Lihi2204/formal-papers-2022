module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Wilkening, Xinyu Zhao, "Spatially
   quasi-periodic bifurcations from periodic traveling water waves and a method for detecting
   bifurcations using signed singular values", arXiv:2208.05954 (v2),
   https://arxiv.org/abs/2208.05954v2, DOI: https://doi.org/10.1016/j.jcp.2023.111954. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Fourier.Decay

/-!
# Analytic Torus Hilbert Spaces and Linearized Water-Wave Operators

This module formalizes the analytic torus Hilbert spaces `\mathcal{V}_\sigma` and the boundedness
and Fréchet differentiability theory for the traveling water-wave residual operator `\mathcal{R}`
from Section 3 and Appendix B of Wilkening and Zhao (`arXiv:2208.05954v2`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2208_05954.AnalyticTorusFn`: the complex Hilbert space
  `\mathcal{V}_\sigma` of `2π`-biperiodic functions on `ℝ × ℝ` with exponentially weighted
  square-summable Fourier coefficients, together with `coeff`, `ofCoeff`, `singleMode`,
  `restrictRadius`, `evalR`, `evalTorus`, and strip holomorphic extension `evalC`.
* `Papers.arxiv_2208_05954.sliceSubspace`, `periodicSubspace`, `quasiPeriodicSubspace`:
  orthogonal slice decomposition `\mathcal{V}_\sigma^{(l)}`, `\mathcal{V}_\sigma^{\mathrm{per}}`,
  and `\mathcal{V}_\sigma^{\mathrm{qua}} = (\mathcal{V}_\sigma^{\mathrm{per}})^\perp`, plus
  real trigonometric basis elements `varphiMode` and `psiMode`.
* `Papers.arxiv_2208_05954.projZeroCLM`, `projCLM`, `hilbertCLM`, `dirDerivCLM`,
  `hilbertDirDerivCLM`, `dirDerivSqCLM`, `hilbertDirDerivSqCLM`: bounded linear projection,
  quasi-periodic Hilbert transform, and directional derivative operators, together with the
  repaired derivative-symbol norm-square bound `norm_sq_hilbertDirDerivCLM_le` and counterexample
  `erratum_appendixB_derivative_bound_counterexample`.

## Source correspondence

* `bifurcation.tex` `def:V:sig`, `eq:sigma:norm` (lines 1203–1235): `AnalyticTorusFn`,
  `sliceSubspace`, `periodicSubspace`, `quasiPeriodicSubspace`,
  `quasiPeriodicSubspace_eq_orthogonal`.
* `bifurcation.tex` `eq:varphi:def`: `modeLattice`, `varphiMode`, `psiMode`, `evalR_varphiMode`,
  `evalR_psiMode`.
* `bifurcation.tex` `eq:step1:list` and lines 3755–3777: `projZeroCLM`, `projCLM`, `hilbertCLM`,
  `dirDerivCLM`, `hilbertDirDerivCLM`, `dirDerivSqCLM`, `hilbertDirDerivSqCLM`,
  `norm_sq_hilbertDirDerivCLM_le`, `erratum_appendixB_derivative_bound_counterexample`.

## Formalization Notes

In `bifurcation.tex` lines 3768–3777 (`arXiv:2208.05954v2`), the squared norm bound
`‖H ∂_α η̇‖_{V_ρ}^2 ≤ B^2 ‖η̇‖_{V_{σ_1}}^2` writes the unsquared constant
`B^2 = max(1, k) / [e (σ_1 - ρ)]` instead of `B^2 = max(1, |k|)^2 / [e^2 (σ_1 - ρ)^2]`.
`erratum_appendixB_derivative_bound_counterexample` refutes the printed expression at
`k = 1 / √2`, `σ_1 = 1/10`, `ρ = 1/20`, `f = φ_{20, 0}`, and `norm_sq_hilbertDirDerivCLM_le`
proves the squared bound.
-/

public section

open Complex MeasureTheory
open scoped ComplexInnerProductSpace InnerProductSpace Real

namespace Papers.arxiv_2208_05954

private instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

theorem norm_tsum_le_of_le {ι E : Type*} [SeminormedAddCommGroup E] {f : ι → E} {g : ι → ℝ}
    (hg : Summable g) (h : ∀ i, ‖f i‖ ≤ g i) : ‖∑' i, f i‖ ≤ ∑' i, g i :=
  have hfn : Summable fun i ↦ ‖f i‖ := .of_nonneg_of_le (fun _ ↦ norm_nonneg _) h hg
  (norm_tsum_le_tsum_norm hfn).trans (Summable.tsum_le_tsum h hfn hg)

/-! ### Section 1: Analytic Torus Hilbert Space `AnalyticTorusFn` -/

/-- The Hilbert space `\mathcal{V}_\sigma` of `2π`-biperiodic functions whose Fourier
coefficients satisfy `∑' j, ‖coeff f j‖ ^ 2 * exp (2 * σ * (|j.1| + |j.2|)) < ∞`. -/
@[ext]
structure AnalyticTorusFn (σ : ℝ) where
  /-- Underlying square-summable sequence `j ↦ coeff f j * exp (σ * (|j.1| + |j.2|))`. -/
  toLp : lp (fun _ : ℤ × ℤ ↦ ℂ) 2

namespace AnalyticTorusFn

noncomputable instance instZero (σ : ℝ) : Zero (AnalyticTorusFn σ) := ⟨⟨0⟩⟩
noncomputable instance instAdd (σ : ℝ) : Add (AnalyticTorusFn σ) := ⟨fun f g ↦ ⟨f.toLp + g.toLp⟩⟩
noncomputable instance instNeg (σ : ℝ) : Neg (AnalyticTorusFn σ) := ⟨fun f ↦ ⟨-f.toLp⟩⟩
noncomputable instance instSub (σ : ℝ) : Sub (AnalyticTorusFn σ) := ⟨fun f g ↦ ⟨f.toLp - g.toLp⟩⟩
noncomputable instance instSMulComplex (σ : ℝ) : SMul ℂ (AnalyticTorusFn σ) :=
  ⟨fun c f ↦ ⟨c • f.toLp⟩⟩
noncomputable instance instSMulNat (σ : ℝ) : SMul ℕ (AnalyticTorusFn σ) := ⟨fun n f ↦ (n : ℂ) • f⟩
noncomputable instance instSMulInt (σ : ℝ) : SMul ℤ (AnalyticTorusFn σ) := ⟨fun n f ↦ (n : ℂ) • f⟩

theorem toLp_injective (σ : ℝ) :
    Function.Injective (toLp : AnalyticTorusFn σ → lp (fun _ : ℤ × ℤ ↦ ℂ) 2) :=
  fun _ _ h ↦ AnalyticTorusFn.ext h

noncomputable instance instAddCommGroup (σ : ℝ) : AddCommGroup (AnalyticTorusFn σ) :=
  (toLp_injective σ).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ by ext j; exact Nat.cast_smul_eq_nsmul ℂ _ _)
    (fun _ _ ↦ by ext j; exact Int.cast_smul_eq_zsmul ℂ _ _)

noncomputable instance instModuleComplex (σ : ℝ) : Module ℂ (AnalyticTorusFn σ) :=
  (toLp_injective σ).module ℂ ⟨⟨toLp, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Linear equivalence between `AnalyticTorusFn σ` and `\ell^2(\mathbb{Z}^2, \mathbb{C})`. -/
@[expose] noncomputable def toLpLinearEquiv (σ : ℝ) :
    AnalyticTorusFn σ ≃ₗ[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2 where
  toFun := toLp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable instance instNormedAddCommGroup (σ : ℝ) :
    NormedAddCommGroup (AnalyticTorusFn σ) :=
  NormedAddCommGroup.induced _ _ (toLpLinearEquiv σ) (toLp_injective σ)

noncomputable instance instInnerComplex (σ : ℝ) : Inner ℂ (AnalyticTorusFn σ) where
  inner f g := @inner ℂ (lp (fun _ : ℤ × ℤ ↦ ℂ) 2) _ f.toLp g.toLp

noncomputable instance instInnerProductSpaceComplex (σ : ℝ) :
    InnerProductSpace ℂ (AnalyticTorusFn σ) :=
  { instModuleComplex σ with
    norm_smul_le := fun c f ↦ norm_smul_le c f.toLp
    norm_sq_eq_re_inner := fun f ↦ (inner_self_eq_norm_sq f.toLp).symm
    conj_inner_symm := fun f g ↦ InnerProductSpace.conj_inner_symm f.toLp g.toLp
    add_left := fun f g h ↦ InnerProductSpace.add_left f.toLp g.toLp h.toLp
    smul_left := fun f g c ↦ InnerProductSpace.smul_left f.toLp g.toLp c }

private noncomputable def toLpIsometryEquiv (σ : ℝ) :
    AnalyticTorusFn σ ≃ᵢ lp (fun _ : ℤ × ℤ ↦ ℂ) 2 where
  toFun := toLp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := isometry_iff_dist_eq.mpr fun _ _ ↦ rfl

noncomputable instance instCompleteSpace (σ : ℝ) : CompleteSpace (AnalyticTorusFn σ) :=
  (toLpIsometryEquiv σ).completeSpace_iff.2 inferInstance

@[simp] theorem toLp_zero (σ : ℝ) : (0 : AnalyticTorusFn σ).toLp = 0 := rfl
@[simp] theorem toLp_add {σ : ℝ} (f g : AnalyticTorusFn σ) :
    (f + g).toLp = f.toLp + g.toLp := rfl
@[simp] theorem toLp_neg {σ : ℝ} (f : AnalyticTorusFn σ) : (-f).toLp = -f.toLp := rfl
@[simp] theorem toLp_sub {σ : ℝ} (f g : AnalyticTorusFn σ) :
    (f - g).toLp = f.toLp - g.toLp := rfl
@[simp] theorem toLp_smul {σ : ℝ} (c : ℂ) (f : AnalyticTorusFn σ) :
    (c • f).toLp = c • f.toLp := rfl
@[simp] theorem toLp_real_smul {σ : ℝ} (r : ℝ) (f : AnalyticTorusFn σ) :
    (r • f).toLp = r • f.toLp := by
  rw [← Complex.coe_smul, toLp_smul]
  exact (Complex.coe_smul r f.toLp).symm

theorem norm_def {σ : ℝ} (f : AnalyticTorusFn σ) : ‖f‖ = ‖f.toLp‖ := rfl
theorem inner_def {σ : ℝ} (f g : AnalyticTorusFn σ) : ⟪f, g⟫_ℂ = ⟪f.toLp, g.toLp⟫_ℂ := rfl

/-- The `(j.1, j.2)`-th Fourier coefficient of `f ∈ AnalyticTorusFn σ`. -/
@[expose] noncomputable def coeff {σ : ℝ} (f : AnalyticTorusFn σ) (j : ℤ × ℤ) : ℂ :=
  f.toLp j * Real.exp (-σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))

theorem coeff_def {σ : ℝ} (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    f.coeff j = f.toLp j * Real.exp (-σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := rfl

@[simp] theorem coeff_zero (σ : ℝ) (j : ℤ × ℤ) : (0 : AnalyticTorusFn σ).coeff j = 0 := by
  simp [coeff]
@[simp] theorem coeff_add {σ : ℝ} (f g : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    (f + g).coeff j = f.coeff j + g.coeff j := by simp [coeff, add_mul]
@[simp] theorem coeff_neg {σ : ℝ} (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    (-f).coeff j = -f.coeff j := by simp [coeff, neg_mul]
@[simp] theorem coeff_sub {σ : ℝ} (f g : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    (f - g).coeff j = f.coeff j - g.coeff j := by simp [coeff, sub_mul]
@[simp] theorem coeff_smul {σ : ℝ} (c : ℂ) (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    (c • f).coeff j = c * f.coeff j := by simp [coeff, mul_assoc]
@[simp] theorem coeff_real_smul {σ : ℝ} (r : ℝ) (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    (r • f).coeff j = (r : ℂ) * f.coeff j := by
  rw [← Complex.coe_smul, coeff_smul]

theorem toLp_eq_coeff_mul_exp {σ : ℝ} (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    f.toLp j = f.coeff j * Real.exp (σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by
  rw [coeff, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp

theorem ext_coeff {σ : ℝ} {f g : AnalyticTorusFn σ} (h : ∀ j, f.coeff j = g.coeff j) :
    f = g := by
  ext j; rw [toLp_eq_coeff_mul_exp f j, toLp_eq_coeff_mul_exp g j, h j]

theorem hasSum_norm_sq_coeff {σ : ℝ} (f : AnalyticTorusFn σ) :
    HasSum (fun j : ℤ × ℤ ↦
      ‖f.coeff j‖ ^ 2 * Real.exp (2 * σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) (‖f‖ ^ 2) := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) f.toLp
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  refine h1.congr_fun fun j ↦ ?_
  rw [toLp_eq_coeff_mul_exp f j, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
  congr 2; ring

theorem norm_sq_eq_tsum {σ : ℝ} (f : AnalyticTorusFn σ) :
    ‖f‖ ^ 2 = ∑' j : ℤ × ℤ,
      ‖f.coeff j‖ ^ 2 * Real.exp (2 * σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) :=
  (hasSum_norm_sq_coeff f).tsum_eq.symm

theorem hasSum_inner_coeff {σ : ℝ} (f g : AnalyticTorusFn σ) :
    HasSum (fun j : ℤ × ℤ ↦
      starRingEnd ℂ (f.coeff j) * g.coeff j *
        Real.exp (2 * σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) ⟪f, g⟫_ℂ := by
  refine (lp.hasSum_inner f.toLp g.toLp).congr_fun fun j ↦ ?_
  rw [toLp_eq_coeff_mul_exp f j, toLp_eq_coeff_mul_exp g j, RCLike.inner_apply']
  simp only [map_mul, Complex.conj_ofReal]
  have hexp : ((Real.exp (σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) : ℝ) : ℂ) *
      ((Real.exp (σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) : ℝ) : ℂ) =
      ((Real.exp (2 * σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  calc starRingEnd ℂ (f.coeff j) * g.coeff j *
        ↑(Real.exp (2 * σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)))
      = starRingEnd ℂ (f.coeff j) * g.coeff j *
          (↑(Real.exp (σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) *
            ↑(Real.exp (σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)))) := by rw [hexp]
    _ = starRingEnd ℂ (f.coeff j) * ↑(Real.exp (σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) *
          (g.coeff j * ↑(Real.exp (σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)))) := by ring

/-- Construct an element of `AnalyticTorusFn σ` from a weighted-`\ell^2` coefficient sequence. -/
@[expose] noncomputable def ofCoeff {σ : ℝ} (c : ℤ × ℤ → ℂ)
    (hc : Memℓp (fun j : ℤ × ℤ ↦ c j * Real.exp (σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) 2) :
    AnalyticTorusFn σ :=
  ⟨⟨_, hc⟩⟩

theorem ofCoeff_def {σ : ℝ} (c : ℤ × ℤ → ℂ)
    (hc : Memℓp (fun j : ℤ × ℤ ↦ c j * Real.exp (σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) 2) :
    ofCoeff c hc = ⟨⟨_, hc⟩⟩ := rfl

@[simp] theorem coeff_ofCoeff {σ : ℝ} (c : ℤ × ℤ → ℂ)
    (hc : Memℓp (fun j : ℤ × ℤ ↦ c j * Real.exp (σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) 2)
    (j : ℤ × ℤ) : (ofCoeff c hc).coeff j = c j := by
  change (c j * Real.exp (σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) *
    Real.exp (-σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) = c j
  rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp

theorem memℓp_of_summable {σ : ℝ} {c : ℤ × ℤ → ℂ}
    (hc : Summable fun j : ℤ × ℤ ↦
      ‖c j‖ ^ 2 * Real.exp (2 * σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) :
    Memℓp (fun j : ℤ × ℤ ↦ c j * Real.exp (σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine hc.congr fun j ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
  congr 2; ring

/-- Construct an element of `AnalyticTorusFn σ` from a square-summable weighted sequence. -/
@[expose] noncomputable def ofCoeffOfSummable {σ : ℝ} (c : ℤ × ℤ → ℂ)
    (hc : Summable fun j : ℤ × ℤ ↦
      ‖c j‖ ^ 2 * Real.exp (2 * σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) :
    AnalyticTorusFn σ :=
  ofCoeff c (memℓp_of_summable hc)

theorem ofCoeffOfSummable_def {σ : ℝ} (c : ℤ × ℤ → ℂ)
    (hc : Summable fun j : ℤ × ℤ ↦
      ‖c j‖ ^ 2 * Real.exp (2 * σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) :
    ofCoeffOfSummable c hc = ofCoeff c (memℓp_of_summable hc) := rfl

@[simp] theorem coeff_ofCoeffOfSummable {σ : ℝ} (c : ℤ × ℤ → ℂ)
    (hc : Summable fun j : ℤ × ℤ ↦
      ‖c j‖ ^ 2 * Real.exp (2 * σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) (j : ℤ × ℤ) :
    (ofCoeffOfSummable c hc).coeff j = c j :=
  coeff_ofCoeff c (memℓp_of_summable hc) j

/-- Single Fourier mode `c * exp (i * (j.1 * α₁ + j.2 * α₂))` in `AnalyticTorusFn σ`. -/
@[expose] noncomputable def singleMode (σ : ℝ) (j : ℤ × ℤ) (c : ℂ) : AnalyticTorusFn σ :=
  ⟨lp.single 2 j (c * Real.exp (σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)))⟩

theorem singleMode_def (σ : ℝ) (j : ℤ × ℤ) (c : ℂ) :
    singleMode σ j c = ⟨lp.single 2 j (c * Real.exp (σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)))⟩ := rfl

@[simp] theorem coeff_singleMode (σ : ℝ) (j : ℤ × ℤ) (c : ℂ) (j' : ℤ × ℤ) :
    (singleMode σ j c).coeff j' = if j' = j then c else 0 := by
  rcases eq_or_ne j' j with rfl | hne
  · simp only [singleMode, coeff, lp.single_apply_self, ↓reduceIte]
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp
  · simp [singleMode, coeff, hne]

theorem norm_singleMode (σ : ℝ) (j : ℤ × ℤ) (c : ℂ) :
    ‖singleMode σ j c‖ = ‖c‖ * Real.exp (σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by
  rw [norm_def, singleMode, lp.norm_single (by norm_num), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Single Fourier mode as a continuous linear map `ℂ →L[ℂ] AnalyticTorusFn σ`. -/
noncomputable def singleModeCLM (σ : ℝ) (j : ℤ × ℤ) : ℂ →L[ℂ] AnalyticTorusFn σ :=
  let L : ℂ →ₗ[ℂ] AnalyticTorusFn σ :=
    { toFun := singleMode σ j
      map_add' := fun a b ↦ ext_coeff fun j' ↦ by
        simp only [coeff_add, coeff_singleMode]; split_ifs <;> simp
      map_smul' := fun a b ↦ ext_coeff fun j' ↦ by
        simp only [RingHom.id_apply, coeff_smul, coeff_singleMode]; split_ifs <;> simp }
  L.mkContinuous (Real.exp (σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)))
    fun c ↦ le_of_eq ((norm_singleMode σ j c).trans (mul_comm _ _))

@[simp] theorem singleModeCLM_apply (σ : ℝ) (j : ℤ × ℤ) (c : ℂ) :
    singleModeCLM σ j c = singleMode σ j c := by
  rw [singleModeCLM]; exact LinearMap.mkContinuous_apply _ _ _ c

theorem norm_coeff_le {σ : ℝ} (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    ‖f.coeff j‖ ≤ Real.exp (-σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) * ‖f‖ := by
  rw [coeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  exact mul_le_mul_of_nonneg_left
    ((lp.norm_apply_le_norm (by norm_num) f.toLp j).trans_eq (norm_def f).symm)
    (Real.exp_pos _).le

/-- Evaluation of the `j`-th Fourier coefficient as a continuous linear functional. -/
noncomputable def coeffCLM (σ : ℝ) (j : ℤ × ℤ) : AnalyticTorusFn σ →L[ℂ] ℂ :=
  let L : AnalyticTorusFn σ →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f.coeff j
      map_add' := fun f g ↦ coeff_add f g j
      map_smul' := fun c f ↦ coeff_smul c f j }
  L.mkContinuous (Real.exp (-σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) fun f ↦ norm_coeff_le f j

@[simp] theorem coeffCLM_apply (σ : ℝ) (j : ℤ × ℤ) (f : AnalyticTorusFn σ) :
    coeffCLM σ j f = f.coeff j := by
  rw [coeffCLM]; exact LinearMap.mkContinuous_apply _ _ _ f

theorem norm_le_of_coeff_le {σ₁ σ₂ : ℝ} {f : AnalyticTorusFn σ₁} {g : AnalyticTorusFn σ₂}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ j : ℤ × ℤ, ‖g.toLp j‖ ≤ C * ‖f.toLp j‖) :
    ‖g‖ ≤ C * ‖f‖ := by
  have hsq : ‖g‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
    rw [mul_pow, norm_def g, norm_def f]
    have hg := lp.hasSum_norm (p := 2) (by norm_num) g.toLp
    have hf := (lp.hasSum_norm (p := 2) (by norm_num) f.toLp).mul_left (C ^ 2)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hg hf
    refine hasSum_le (fun j ↦ ?_) hg hf
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h j) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Continuous restriction embedding `AnalyticTorusFn σ₁ →L[ℂ] AnalyticTorusFn σ₂` when
`σ₂ ≤ σ₁`. -/
noncomputable def restrictRadius {σ₁ σ₂ : ℝ} (h : σ₂ ≤ σ₁) :
    AnalyticTorusFn σ₁ →L[ℂ] AnalyticTorusFn σ₂ :=
  let L : AnalyticTorusFn σ₁ →ₗ[ℂ] AnalyticTorusFn σ₂ :=
    { toFun := fun f ↦
        ⟨⟨fun j ↦ f.toLp j * Real.exp ((σ₂ - σ₁) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)),
          (lp.memℓp f.toLp).mono' fun j ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_of_le_one_right (norm_nonneg _)
              (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                (sub_nonpos.mpr h) (by positivity)))⟩⟩
      map_add' := fun f g ↦ by
        ext j
        simp only [AnalyticTorusFn.toLp_add, lp.coeFn_add, Pi.add_apply]
        ring
      map_smul' := fun c f ↦ by
        ext j
        simp only [AnalyticTorusFn.toLp_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  L.mkContinuous 1 fun f ↦ by
    refine norm_le_of_coeff_le zero_le_one fun j ↦ ?_
    rw [one_mul]
    change ‖f.toLp j * Real.exp ((σ₂ - σ₁) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))‖ ≤ ‖f.toLp j‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr h) (by positivity)))

theorem restrictRadius_def {σ₁ σ₂ : ℝ} (h : σ₂ ≤ σ₁) (f : AnalyticTorusFn σ₁) (j : ℤ × ℤ) :
    (restrictRadius h f).toLp j =
      f.toLp j * Real.exp ((σ₂ - σ₁) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by
  rw [restrictRadius, LinearMap.mkContinuous_apply]; rfl

@[simp] theorem coeff_restrictRadius {σ₁ σ₂ : ℝ} (h : σ₂ ≤ σ₁) (f : AnalyticTorusFn σ₁)
    (j : ℤ × ℤ) : (restrictRadius h f).coeff j = f.coeff j := by
  rw [coeff, coeff, restrictRadius_def, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3; ring

theorem norm_restrictRadius_le {σ₁ σ₂ : ℝ} (h : σ₂ ≤ σ₁) : ‖restrictRadius h‖ ≤ 1 := by
  rw [restrictRadius]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_restrictRadius_apply_le {σ₁ σ₂ : ℝ} (h : σ₂ ≤ σ₁) (f : AnalyticTorusFn σ₁) :
    ‖restrictRadius h f‖ ≤ ‖f‖ :=
  (ContinuousLinearMap.le_opNorm (restrictRadius h) f).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_restrictRadius_le h))

/-! ### Section 2: Pointwise Evaluation, Strip Holomorphicity, and Symbol Series -/

theorem summable_exp_neg_mul_abs {δ : ℝ} (hδ : 0 < δ) :
    Summable fun n : ℤ ↦ Real.exp (-δ * |(n : ℝ)|) := by
  have hnat : Summable fun n : ℕ ↦ Real.exp (-δ) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · refine hnat.congr fun n ↦ ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), ← Real.exp_nat_mul]; ring_nf
  · refine hnat.congr fun n ↦ ?_
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
      ← Real.exp_nat_mul]; ring_nf

theorem summable_strip_weight {δ : ℝ} (hδ : 0 < δ) :
    Summable fun j : ℤ × ℤ ↦ Real.exp (-δ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by
  refine ((summable_exp_neg_mul_abs hδ).mul_of_nonneg (summable_exp_neg_mul_abs hδ)
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)).congr fun j ↦ ?_
  rw [← Real.exp_add]; ring_nf

theorem mul_exp_neg_le {a x : ℝ} (ha : 0 < a) :
    x * Real.exp (-a * x) ≤ 1 / (Real.exp 1 * a) := by
  have hexp : a * x ≤ Real.exp (a * x - 1) := by linarith [Real.add_one_le_exp (a * x - 1)]
  rw [Real.exp_sub] at hexp
  rw [le_div_iff₀ (by positivity)]
  calc x * Real.exp (-a * x) * (Real.exp 1 * a)
      = (a * x * Real.exp 1) * Real.exp (-a * x) := by ring
    _ ≤ (Real.exp (a * x) / Real.exp 1 * Real.exp 1) * Real.exp (-a * x) := by gcongr
    _ = 1 := by rw [div_mul_cancel₀ _ (Real.exp_pos 1).ne', ← Real.exp_add]; simp

theorem sq_mul_exp_neg_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-a * x) ≤ 4 / (Real.exp 1 * a) ^ 2 := by
  have hsq : (x * Real.exp (-(a / 2) * x)) ^ 2 ≤ (1 / (Real.exp 1 * (a / 2))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_exp_neg_le (a := a / 2) (by positivity)) 2
  have heq1 : (x * Real.exp (-(a / 2) * x)) ^ 2 = x ^ 2 * Real.exp (-a * x) := by
    rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have heq2 : (1 / (Real.exp 1 * (a / 2))) ^ 2 = 4 / (Real.exp 1 * a) ^ 2 := by field_simp; ring
  rwa [heq1, heq2] at hsq

theorem cube_mul_exp_neg_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x ^ 3 * Real.exp (-a * x) ≤ 27 / (Real.exp 1 * a) ^ 3 := by
  have hpow : (x * Real.exp (-(a / 3) * x)) ^ 3 ≤ (1 / (Real.exp 1 * (a / 3))) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (mul_exp_neg_le (a := a / 3) (by positivity)) 3
  have heq1 : (x * Real.exp (-(a / 3) * x)) ^ 3 = x ^ 3 * Real.exp (-a * x) := by
    rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have heq2 : (1 / (Real.exp 1 * (a / 3))) ^ 3 = 27 / (Real.exp 1 * a) ^ 3 := by field_simp; ring
  rwa [heq1, heq2] at hpow

theorem summable_strip_poly_weight {δ : ℝ} (hδ : 0 < δ) :
    Summable fun j : ℤ × ℤ ↦
      (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 3 * Real.exp (-δ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by
  set C : ℝ := 4 * (1 + 27 / (Real.exp 1 * (δ / 2)) ^ 3)
  refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    ((summable_strip_weight (half_pos hδ)).mul_left C)
  have hx : 0 ≤ |(j.1 : ℝ)| + |(j.2 : ℝ)| := by positivity
  have h3 := cube_mul_exp_neg_le (a := δ / 2) (half_pos hδ) hx
  have hpoly : (1 + (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) ^ 3 ≤
      4 * (1 + (|(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 3) := by
    nlinarith [sq_nonneg (1 - (|(j.1 : ℝ)| + |(j.2 : ℝ)|))]
  have hexp1 : Real.exp (-(δ / 2) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hbound1 : (1 + (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) ^ 3 *
      Real.exp (-(δ / 2) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) ≤ C := by
    calc (1 + (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) ^ 3 *
          Real.exp (-(δ / 2) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))
        ≤ 4 * (1 + (|(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 3) *
            Real.exp (-(δ / 2) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = 4 * (Real.exp (-(δ / 2) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) +
            (|(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 3 *
              Real.exp (-(δ / 2) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) := by ring
      _ ≤ 4 * (1 + 27 / (Real.exp 1 * (δ / 2)) ^ 3) := by gcongr
      _ = C := rfl
  rw [add_assoc 1 |(j.1 : ℝ)| |(j.2 : ℝ)|]
  calc (1 + (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) ^ 3 * Real.exp (-δ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))
      = ((1 + (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) ^ 3 *
          Real.exp (-(δ / 2) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) *
          Real.exp (-(δ / 2) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by
        rw [mul_assoc]; congr 1; rw [← Real.exp_add]; congr 1; ring
    _ ≤ C * Real.exp (-(δ / 2) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) :=
        mul_le_mul_of_nonneg_right hbound1 (Real.exp_pos _).le

/-- Fourier symbol evaluation `∑' j, m j * f.coeff j * exp (i * (j.1 * z.1 + j.2 * z.2))`. -/
@[expose] noncomputable def symbolEvalC {σ : ℝ} (f : AnalyticTorusFn σ) (m : ℤ × ℤ → ℂ)
    (z : ℂ × ℂ) : ℂ :=
  ∑' j : ℤ × ℤ, m j * f.coeff j * Complex.exp (Complex.I * (j.1 * z.1 + j.2 * z.2))

theorem symbolEvalC_def {σ : ℝ} (f : AnalyticTorusFn σ) (m : ℤ × ℤ → ℂ) (z : ℂ × ℂ) :
    symbolEvalC f m z =
      ∑' j : ℤ × ℤ, m j * f.coeff j * Complex.exp (Complex.I * (j.1 * z.1 + j.2 * z.2)) := rfl

/-- Complex strip extension `evalC f (z₁, z₂)` defined for `|z₁.im| < σ` and `|z₂.im| < σ`. -/
@[expose] noncomputable def evalC {σ : ℝ} (f : AnalyticTorusFn σ) (z : ℂ × ℂ) : ℂ :=
  symbolEvalC f (fun _ ↦ 1) z

theorem evalC_def {σ : ℝ} (f : AnalyticTorusFn σ) (z : ℂ × ℂ) :
    f.evalC z = symbolEvalC f (fun _ ↦ 1) z := rfl

theorem evalC_eq_tsum {σ : ℝ} (f : AnalyticTorusFn σ) (z : ℂ × ℂ) :
    f.evalC z = ∑' j : ℤ × ℤ, f.coeff j * Complex.exp (Complex.I * (j.1 * z.1 + j.2 * z.2)) := by
  simp only [evalC, symbolEvalC, one_mul]

/-- Pointwise evaluation `evalR f (α₁, α₂)` on `ℝ × ℝ`. -/
@[expose] noncomputable def evalR {σ : ℝ} (f : AnalyticTorusFn σ) (α : ℝ × ℝ) : ℂ :=
  f.evalC ((α.1 : ℂ), (α.2 : ℂ))

theorem evalR_def {σ : ℝ} (f : AnalyticTorusFn σ) (α : ℝ × ℝ) :
    f.evalR α = f.evalC ((α.1 : ℂ), (α.2 : ℂ)) := rfl

theorem evalR_eq_tsum {σ : ℝ} (f : AnalyticTorusFn σ) (α : ℝ × ℝ) :
    f.evalR α = ∑' j : ℤ × ℤ, f.coeff j * Complex.exp (Complex.I * (j.1 * α.1 + j.2 * α.2)) :=
  evalC_eq_tsum f ((α.1 : ℂ), (α.2 : ℂ))

private theorem norm_symbolEvalC_term_le_strip {σ r M₀ : ℝ} (f : AnalyticTorusFn σ)
    (m : ℤ × ℤ → ℂ) (hm : ∀ j : ℤ × ℤ, ‖m j‖ ≤ M₀ * (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 2)
    {z : ℂ × ℂ} (hz₁ : |z.1.im| ≤ r) (hz₂ : |z.2.im| ≤ r) (j : ℤ × ℤ) :
    ‖m j * f.coeff j * Complex.exp (Complex.I * (j.1 * z.1 + j.2 * z.2))‖ ≤
      M₀ * (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 2 * ‖f‖ *
        Real.exp (-(σ - r) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by
  rw [norm_mul, norm_mul, Complex.norm_exp, AnalyticTorusFn.coeff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have him : (Complex.I * ((j.1 : ℂ) * z.1 + (j.2 : ℂ) * z.2)).re =
      -(j.1 * z.1.im + j.2 * z.2.im) := by
    simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
      Complex.add_re, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      add_zero, sub_zero]
  rw [him]
  have h1 : -(j.1 * z.1.im) ≤ |(j.1 : ℝ)| * r :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz₁ (abs_nonneg _))
  have h2 : -(j.2 * z.2.im) ≤ |(j.2 : ℝ)| * r :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz₂ (abs_nonneg _))
  have hexp : Real.exp (-σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) *
      Real.exp (-(j.1 * z.1.im + j.2 * z.2.im)) ≤
      Real.exp (-(σ - r) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hfj : ‖f.toLp j‖ ≤ ‖f‖ :=
    (lp.norm_apply_le_norm (by norm_num) f.toLp j).trans_eq (norm_def f).symm
  have hm0 : 0 ≤ M₀ * (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 2 :=
    (norm_nonneg (m j)).trans (hm j)
  have hmj : ‖m j‖ * ‖f.toLp j‖ ≤ M₀ * (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 2 * ‖f‖ :=
    mul_le_mul (hm j) hfj (norm_nonneg _) hm0
  have hexp_pos : 0 ≤ Real.exp (-σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) *
      Real.exp (-(j.1 * z.1.im + j.2 * z.2.im)) :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  calc ‖m j‖ * (‖f.toLp j‖ * Real.exp (-σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) *
        Real.exp (-(j.1 * z.1.im + j.2 * z.2.im))
      = (‖m j‖ * ‖f.toLp j‖) * (Real.exp (-σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) *
          Real.exp (-(j.1 * z.1.im + j.2 * z.2.im))) := by ring
    _ ≤ (M₀ * (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 2 * ‖f‖) *
          Real.exp (-(σ - r) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) :=
        mul_le_mul hmj hexp hexp_pos (mul_nonneg hm0 (norm_nonneg f))

private theorem norm_symbolEvalC_term_le_cube {σ r M₀ : ℝ} (f : AnalyticTorusFn σ)
    (m : ℤ × ℤ → ℂ) (hm : ∀ j : ℤ × ℤ, ‖m j‖ ≤ M₀ * (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 2)
    {z : ℂ × ℂ} (hz₁ : |z.1.im| ≤ r) (hz₂ : |z.2.im| ≤ r) (j : ℤ × ℤ) :
    ‖m j * f.coeff j * Complex.exp (Complex.I * (j.1 * z.1 + j.2 * z.2))‖ ≤
      (M₀ * ‖f‖) * ((1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 3 *
        Real.exp (-(σ - r) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) := by
  refine (norm_symbolEvalC_term_le_strip f m hm hz₁ hz₂ j).trans ?_
  have hM₀ : 0 ≤ M₀ := by simpa using (norm_nonneg (m (0, 0))).trans (hm (0, 0))
  have hpow : (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 2 ≤ (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 3 := by
    have : 1 ≤ 1 + |(j.1 : ℝ)| + |(j.2 : ℝ)| := by
      linarith [abs_nonneg (j.1 : ℝ), abs_nonneg (j.2 : ℝ)]
    nlinarith [sq_nonneg (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|)]
  have h1 : M₀ * (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 2 * ‖f‖ ≤
      M₀ * (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 3 * ‖f‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM₀) (norm_nonneg f)
  have hexp_pos : 0 ≤ Real.exp (-(σ - r) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := (Real.exp_pos _).le
  calc M₀ * (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 2 * ‖f‖ *
        Real.exp (-(σ - r) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))
      ≤ M₀ * (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 3 * ‖f‖ *
          Real.exp (-(σ - r) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) :=
        mul_le_mul_of_nonneg_right h1 hexp_pos
    _ = (M₀ * ‖f‖) * ((1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 3 *
          Real.exp (-(σ - r) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) := by ring

theorem summable_symbolEvalC {σ : ℝ} (f : AnalyticTorusFn σ) (m : ℤ × ℤ → ℂ) (M₀ : ℝ)
    (hm : ∀ j : ℤ × ℤ, ‖m j‖ ≤ M₀ * (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 2)
    {z : ℂ × ℂ} (hz₁ : |z.1.im| < σ) (hz₂ : |z.2.im| < σ) :
    Summable fun j : ℤ × ℤ ↦
      m j * f.coeff j * Complex.exp (Complex.I * (j.1 * z.1 + j.2 * z.2)) :=
  .of_norm_bounded ((summable_strip_poly_weight (sub_pos.mpr (max_lt hz₁ hz₂))).mul_left _)
    fun j ↦ norm_symbolEvalC_term_le_cube f m hm (le_max_left _ _) (le_max_right _ _) j

theorem norm_symbolEvalC_le {σ r : ℝ} (hr : r < σ) (f : AnalyticTorusFn σ) (m : ℤ × ℤ → ℂ)
    (M₀ : ℝ) (hm : ∀ j : ℤ × ℤ, ‖m j‖ ≤ M₀ * (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 2)
    {z : ℂ × ℂ} (hz₁ : |z.1.im| ≤ r) (hz₂ : |z.2.im| ≤ r) :
    ‖symbolEvalC f m z‖ ≤
      (M₀ * ∑' j : ℤ × ℤ, (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 3 *
        Real.exp (-(σ - r) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) * ‖f‖ := by
  have hdom := (summable_strip_poly_weight (sub_pos.mpr hr)).mul_left (M₀ * ‖f‖)
  refine (norm_tsum_le_of_le hdom (norm_symbolEvalC_term_le_cube f m hm hz₁ hz₂)).trans_eq ?_
  rw [tsum_mul_left]; ring

theorem differentiableOn_symbolEvalC {σ : ℝ} (f : AnalyticTorusFn σ) (m : ℤ × ℤ → ℂ) (M₀ : ℝ)
    (hm : ∀ j : ℤ × ℤ, ‖m j‖ ≤ M₀ * (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 2) :
    DifferentiableOn ℂ (symbolEvalC f m) {z : ℂ × ℂ | |z.1.im| < σ ∧ |z.2.im| < σ} := by
  intro z₀ hz₀
  have hmax : max |z₀.1.im| |z₀.2.im| < σ := max_lt hz₀.1 hz₀.2
  let r : ℝ := (max |z₀.1.im| |z₀.2.im| + σ) / 2
  have hr_def : r = (max |z₀.1.im| |z₀.2.im| + σ) / 2 := rfl
  have hr_lt : r < σ := by linarith [hr_def]
  have hz_lt : max |z₀.1.im| |z₀.2.im| < r := by linarith [hr_def]
  let U : Set (ℂ × ℂ) := {z : ℂ × ℂ | |z.1.im| < r ∧ |z.2.im| < r}
  have hU_open : IsOpen U :=
    (isOpen_Iio.preimage (continuous_abs.comp (Complex.continuous_im.comp continuous_fst))).inter
      (isOpen_Iio.preimage (continuous_abs.comp (Complex.continuous_im.comp continuous_snd)))
  have hS_conv : Convex ℝ {w : ℂ | |w.im| < r} := by
    intro x hx y hy a b ha hb hab
    rw [Set.mem_ofPred_eq, Complex.real_smul, Complex.real_smul, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    calc |a * x.im + b * y.im|
        ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * r + b * r := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · rw [zero_add] at hab; subst hab; simpa using hy
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
              (mul_le_mul_of_nonneg_left hy.le hb)
      _ = r := by rw [← add_mul, hab, one_mul]
  have hU_pre : IsPreconnected U := (hS_conv.prod hS_conv).isPreconnected
  have hz₀U : z₀ ∈ U := ⟨(le_max_left _ _).trans_lt hz_lt, (le_max_right _ _).trans_lt hz_lt⟩
  let F : ℤ × ℤ → ℂ × ℂ → ℂ := fun j z ↦
    m j * f.coeff j * Complex.exp (Complex.I * (j.1 * z.1 + j.2 * z.2))
  let L : ℤ × ℤ → ℂ × ℂ →L[ℂ] ℂ := fun j ↦
    (j.1 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (j.2 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ
  let F' : ℤ × ℤ → ℂ × ℂ → (ℂ × ℂ →L[ℂ] ℂ) := fun j z ↦ (F j z * Complex.I) • L j
  have hF_deriv : ∀ j z, HasFDerivAt (F j) (F' j z) z := fun j z ↦ by
    have h1 : HasFDerivAt (fun w : ℂ × ℂ ↦ (j.1 : ℂ) * w.1)
        ((j.1 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) z :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.const_mul (j.1 : ℂ)
    have h2 : HasFDerivAt (fun w : ℂ × ℂ ↦ (j.2 : ℂ) * w.2)
        ((j.2 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) z :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.const_mul (j.2 : ℂ)
    have hlin : HasFDerivAt (fun w : ℂ × ℂ ↦ Complex.I * ((j.1 : ℂ) * w.1 + (j.2 : ℂ) * w.2))
        (Complex.I • L j) z := (h1.add h2).const_mul Complex.I
    have hexp : HasFDerivAt
        (fun w : ℂ × ℂ ↦ Complex.exp (Complex.I * ((j.1 : ℂ) * w.1 + (j.2 : ℂ) * w.2)))
        (Complex.exp (Complex.I * ((j.1 : ℂ) * z.1 + (j.2 : ℂ) * z.2)) • (Complex.I • L j)) z :=
      (Complex.hasDerivAt_exp _).comp_hasFDerivAt z hlin
    refine (hexp.const_mul (m j * f.coeff j)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    dsimp only [F, F', L]; simp only [smul_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  let u : ℤ × ℤ → ℝ := fun j ↦
    (M₀ * ‖f‖) * ((1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 3 *
      Real.exp (-(σ - r) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)))
  have hu : Summable u := (summable_strip_poly_weight (sub_pos.mpr hr_lt)).mul_left _
  have hF_bound : ∀ j : ℤ × ℤ, ∀ z ∈ U, ‖F' j z‖ ≤ u j := fun j z hz ↦ by
    have hL : ‖L j‖ ≤ 1 + |(j.1 : ℝ)| + |(j.2 : ℝ)| := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (add_nonneg (add_nonneg zero_le_one (abs_nonneg _)) (abs_nonneg _)) fun v ↦ ?_
      simp only [L, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      calc ‖(j.1 : ℂ) * v.1 + (j.2 : ℂ) * v.2‖
          ≤ |(j.1 : ℝ)| * ‖v.1‖ + |(j.2 : ℝ)| * ‖v.2‖ := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
        _ ≤ |(j.1 : ℝ)| * ‖v‖ + |(j.2 : ℝ)| * ‖v‖ := by
            gcongr; exacts [norm_fst_le v, norm_snd_le v]
        _ ≤ (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) * ‖v‖ := by nlinarith [norm_nonneg v]
    dsimp only [F']
    rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
    have hFj := norm_symbolEvalC_term_le_strip f m hm hz.1.le hz.2.le j
    calc ‖F j z‖ * ‖L j‖
        ≤ (M₀ * (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 2 * ‖f‖ *
            Real.exp (-(σ - r) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) *
            (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) :=
          mul_le_mul hFj hL (norm_nonneg _)
            (mul_nonneg (mul_nonneg ((norm_nonneg (m j)).trans (hm j)) (norm_nonneg f))
              (Real.exp_pos _).le)
      _ = u j := by simp only [u]; ring
  have hf0 : Summable fun j ↦ F j z₀ :=
    summable_symbolEvalC f m M₀ hm (hz₀U.1.trans hr_lt) (hz₀U.2.trans hr_lt)
  have hmain := hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (f := F) (f' := F')
    hu hU_open hU_pre (fun j z _ ↦ hF_deriv j z) hF_bound hz₀U hf0 hz₀U
  have hF_eq : (fun z ↦ ∑' j : ℤ × ℤ, F j z) = symbolEvalC f m := rfl
  rw [hF_eq] at hmain
  exact hmain.differentiableAt.differentiableWithinAt

theorem symbolEvalC_periodic_fst {σ : ℝ} (f : AnalyticTorusFn σ) (m : ℤ × ℤ → ℂ)
    (z : ℂ × ℂ) : symbolEvalC f m (z.1 + 2 * π, z.2) = symbolEvalC f m z := by
  refine tsum_congr fun j ↦ ?_; congr 1
  have hexp : Complex.I * ((j.1 : ℂ) * (z.1 + 2 * π) + (j.2 : ℂ) * z.2) =
      Complex.I * ((j.1 : ℂ) * z.1 + (j.2 : ℂ) * z.2) + (j.1 : ℂ) * (2 * π * Complex.I) := by ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem symbolEvalC_periodic_snd {σ : ℝ} (f : AnalyticTorusFn σ) (m : ℤ × ℤ → ℂ)
    (z : ℂ × ℂ) : symbolEvalC f m (z.1, z.2 + 2 * π) = symbolEvalC f m z := by
  refine tsum_congr fun j ↦ ?_; congr 1
  have hexp : Complex.I * ((j.1 : ℂ) * z.1 + (j.2 : ℂ) * (z.2 + 2 * π)) =
      Complex.I * ((j.1 : ℂ) * z.1 + (j.2 : ℂ) * z.2) + (j.2 : ℂ) * (2 * π * Complex.I) := by ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem im_symbolEvalC_eq_zero {σ : ℝ} (f : AnalyticTorusFn σ) (m : ℤ × ℤ → ℂ)
    (hf_real : ∀ j : ℤ × ℤ, f.coeff (-j.1, -j.2) = starRingEnd ℂ (f.coeff j))
    (hm_real : ∀ j : ℤ × ℤ, m (-j.1, -j.2) = starRingEnd ℂ (m j)) (α : ℝ × ℝ) :
    (symbolEvalC f m ((α.1 : ℂ), (α.2 : ℂ))).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  rw [symbolEvalC, Complex.conj_tsum]
  have heq := (Equiv.neg (ℤ × ℤ)).tsum_eq
    (fun j : ℤ × ℤ ↦
      starRingEnd ℂ (m j * f.coeff j * Complex.exp (Complex.I * (j.1 * α.1 + j.2 * α.2))))
  rw [← heq]
  refine tsum_congr fun j ↦ ?_
  have hm' : m ((Equiv.neg (ℤ × ℤ)) j) = starRingEnd ℂ (m j) := hm_real j
  have hf' : f.coeff ((Equiv.neg (ℤ × ℤ)) j) = starRingEnd ℂ (f.coeff j) := hf_real j
  simp only [map_mul, ← Complex.exp_conj, hm', hf', starRingEnd_self_apply]
  congr 2
  simp only [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, map_add, map_mul, map_neg,
    Complex.conj_I, map_intCast, Complex.conj_ofReal]
  ring

theorem summable_evalC {σ : ℝ} (f : AnalyticTorusFn σ) {z : ℂ × ℂ}
    (hz₁ : |z.1.im| < σ) (hz₂ : |z.2.im| < σ) :
    Summable fun j : ℤ × ℤ ↦ f.coeff j * Complex.exp (Complex.I * (j.1 * z.1 + j.2 * z.2)) := by
  simpa [symbolEvalC] using summable_symbolEvalC f (fun _ ↦ 1) 1
    (fun j ↦ by rw [norm_one, one_mul]; nlinarith [abs_nonneg (j.1 : ℝ), abs_nonneg (j.2 : ℝ)])
    hz₁ hz₂

theorem summable_evalR {σ : ℝ} (hσ : 0 < σ) (f : AnalyticTorusFn σ) (α : ℝ × ℝ) :
    Summable fun j : ℤ × ℤ ↦ f.coeff j * Complex.exp (Complex.I * (j.1 * α.1 + j.2 * α.2)) :=
  summable_evalC f (z := ((α.1 : ℂ), (α.2 : ℂ)))
    (by simpa [Complex.ofReal_im] using hσ) (by simpa [Complex.ofReal_im] using hσ)

@[simp] theorem evalC_zero {σ : ℝ} (z : ℂ × ℂ) : (0 : AnalyticTorusFn σ).evalC z = 0 := by
  simp [evalC, symbolEvalC]
@[simp] theorem evalR_zero {σ : ℝ} (α : ℝ × ℝ) : (0 : AnalyticTorusFn σ).evalR α = 0 := by
  simp [evalR]

theorem evalC_add {σ : ℝ} (f g : AnalyticTorusFn σ) {z : ℂ × ℂ}
    (hz₁ : |z.1.im| < σ) (hz₂ : |z.2.im| < σ) :
    (f + g).evalC z = f.evalC z + g.evalC z := by
  simp only [evalC, symbolEvalC, one_mul, coeff_add, add_mul]
  exact (summable_evalC f hz₁ hz₂).tsum_add (summable_evalC g hz₁ hz₂)

theorem evalR_add {σ : ℝ} (hσ : 0 < σ) (f g : AnalyticTorusFn σ) (α : ℝ × ℝ) :
    (f + g).evalR α = f.evalR α + g.evalR α :=
  evalC_add f g (z := ((α.1 : ℂ), (α.2 : ℂ)))
    (by simpa [Complex.ofReal_im] using hσ) (by simpa [Complex.ofReal_im] using hσ)

theorem evalC_smul {σ : ℝ} (c : ℂ) (f : AnalyticTorusFn σ) (z : ℂ × ℂ) :
    (c • f).evalC z = c * f.evalC z := by
  simp only [evalC, symbolEvalC, one_mul, coeff_smul, mul_assoc, tsum_mul_left]

theorem evalR_smul {σ : ℝ} (c : ℂ) (f : AnalyticTorusFn σ) (α : ℝ × ℝ) :
    (c • f).evalR α = c * f.evalR α := evalC_smul c f _

theorem evalC_sub {σ : ℝ} (f g : AnalyticTorusFn σ) {z : ℂ × ℂ}
    (hz₁ : |z.1.im| < σ) (hz₂ : |z.2.im| < σ) :
    (f - g).evalC z = f.evalC z - g.evalC z := by
  have h1 := evalC_add (f - g) g hz₁ hz₂; rw [sub_add_cancel] at h1
  exact eq_sub_of_add_eq h1.symm

theorem evalR_sub {σ : ℝ} (hσ : 0 < σ) (f g : AnalyticTorusFn σ) (α : ℝ × ℝ) :
    (f - g).evalR α = f.evalR α - g.evalR α :=
  evalC_sub f g (z := ((α.1 : ℂ), (α.2 : ℂ)))
    (by simpa [Complex.ofReal_im] using hσ) (by simpa [Complex.ofReal_im] using hσ)

@[simp] theorem evalC_singleMode (σ : ℝ) (j : ℤ × ℤ) (c : ℂ) (z : ℂ × ℂ) :
    (singleMode σ j c).evalC z = c * Complex.exp (Complex.I * (j.1 * z.1 + j.2 * z.2)) := by
  rw [evalC, symbolEvalC, tsum_eq_single j] <;> simp_all

@[simp] theorem evalR_singleMode (σ : ℝ) (j : ℤ × ℤ) (c : ℂ) (α : ℝ × ℝ) :
    (singleMode σ j c).evalR α = c * Complex.exp (Complex.I * (j.1 * α.1 + j.2 * α.2)) :=
  evalC_singleMode σ j c _

@[simp] theorem evalC_restrictRadius {σ₁ σ₂ : ℝ} (h : σ₂ ≤ σ₁) (f : AnalyticTorusFn σ₁)
    (z : ℂ × ℂ) : (restrictRadius h f).evalC z = f.evalC z := by simp [evalC, symbolEvalC]

@[simp] theorem evalR_restrictRadius {σ₁ σ₂ : ℝ} (h : σ₂ ≤ σ₁) (f : AnalyticTorusFn σ₁)
    (α : ℝ × ℝ) : (restrictRadius h f).evalR α = f.evalR α := by simp [evalR]

theorem evalC_periodic_fst {σ : ℝ} (f : AnalyticTorusFn σ) (z : ℂ × ℂ) :
    f.evalC (z.1 + 2 * π, z.2) = f.evalC z := symbolEvalC_periodic_fst f (fun _ ↦ 1) z

theorem evalC_periodic_snd {σ : ℝ} (f : AnalyticTorusFn σ) (z : ℂ × ℂ) :
    f.evalC (z.1, z.2 + 2 * π) = f.evalC z := symbolEvalC_periodic_snd f (fun _ ↦ 1) z

theorem evalR_periodic_fst {σ : ℝ} (f : AnalyticTorusFn σ) (α : ℝ × ℝ) :
    f.evalR (α.1 + 2 * π, α.2) = f.evalR α := by
  simpa [evalR] using evalC_periodic_fst f ((α.1 : ℂ), (α.2 : ℂ))

theorem evalR_periodic_snd {σ : ℝ} (f : AnalyticTorusFn σ) (α : ℝ × ℝ) :
    f.evalR (α.1, α.2 + 2 * π) = f.evalR α := by
  simpa [evalR] using evalC_periodic_snd f ((α.1 : ℂ), (α.2 : ℂ))

theorem evalR_rel {σ : ℝ} (f : AnalyticTorusFn σ) (α₁ α₂ β₁ β₂ : ℝ)
    (h₁ : (α₁ : AddCircle (2 * π)) = β₁) (h₂ : (α₂ : AddCircle (2 * π)) = β₂) :
    f.evalR (α₁, α₂) = f.evalR (β₁, β₂) := by
  rw [QuotientAddGroup.eq] at h₁ h₂
  obtain ⟨m₁, hm₁⟩ := h₁; obtain ⟨m₂, hm₂⟩ := h₂
  have e₁ : β₁ = α₁ + m₁ * (2 * π) := by
    have : -α₁ + β₁ = m₁ • (2 * π) := hm₁.symm; rw [zsmul_eq_mul] at this; linarith
  have e₂ : β₂ = α₂ + m₂ * (2 * π) := by
    have : -α₂ + β₂ = m₂ • (2 * π) := hm₂.symm; rw [zsmul_eq_mul] at this; linarith
  rw [e₁, e₂]
  refine tsum_congr fun j ↦ ?_; congr 1
  have hexp : Complex.I * ((j.1 : ℂ) * ((α₁ + m₁ * (2 * π) : ℝ) : ℂ) +
      (j.2 : ℂ) * ((α₂ + m₂ * (2 * π) : ℝ) : ℂ)) =
      Complex.I * ((j.1 : ℂ) * α₁ + (j.2 : ℂ) * α₂) +
      ((j.1 * m₁ + j.2 * m₂ : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Pointwise evaluation on the quotient torus `AddCircle (2 * π) × AddCircle (2 * π)`. -/
@[expose] noncomputable def evalTorus {σ : ℝ} (f : AnalyticTorusFn σ) :
    AddCircle (2 * π) × AddCircle (2 * π) → ℂ :=
  fun x ↦ Quotient.lift₂ (fun α₁ α₂ : ℝ ↦ f.evalR (α₁, α₂))
    (fun α₁ α₂ β₁ β₂ h₁ h₂ ↦
      evalR_rel f α₁ α₂ β₁ β₂ (Quotient.sound h₁) (Quotient.sound h₂)) x.1 x.2

@[simp] theorem evalTorus_coe {σ : ℝ} (f : AnalyticTorusFn σ) (α₁ α₂ : ℝ) :
    f.evalTorus (α₁, α₂) = f.evalR (α₁, α₂) := rfl

theorem differentiableOn_evalC {σ : ℝ} (f : AnalyticTorusFn σ) :
    DifferentiableOn ℂ f.evalC {z : ℂ × ℂ | |z.1.im| < σ ∧ |z.2.im| < σ} :=
  differentiableOn_symbolEvalC f (fun _ ↦ 1) 1
    (fun j ↦ by rw [norm_one, one_mul]; nlinarith [abs_nonneg (j.1 : ℝ), abs_nonneg (j.2 : ℝ)])

theorem continuous_evalR {σ : ℝ} (hσ : 0 < σ) (f : AnalyticTorusFn σ) : Continuous f.evalR :=
  (differentiableOn_evalC f).continuousOn.comp_continuous
    ((Complex.continuous_ofReal.comp continuous_fst).prodMk
      (Complex.continuous_ofReal.comp continuous_snd))
    fun _ ↦ ⟨by simpa using hσ, by simpa using hσ⟩

theorem continuous_evalTorus {σ : ℝ} (hσ : 0 < σ) (f : AnalyticTorusFn σ) :
    Continuous f.evalTorus := by
  rw [← (QuotientAddGroup.isOpenQuotientMap_mk.prodMap
    QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff]
  exact continuous_evalR hσ f

theorem evalR_im_eq_zero_of_coeff_neg_eq_conj {σ : ℝ} (f : AnalyticTorusFn σ)
    (hreal : ∀ j : ℤ × ℤ, f.coeff (-j.1, -j.2) = starRingEnd ℂ (f.coeff j)) (α : ℝ × ℝ) :
    (f.evalR α).im = 0 :=
  im_symbolEvalC_eq_zero f (fun _ ↦ 1) hreal (fun _ ↦ (map_one (starRingEnd ℂ)).symm) α

private theorem intervalIntegral_cexp_int_mul (n : ℤ) :
    (∫ x in (0 : ℝ)..2 * π, Complex.exp (Complex.I * n * x)) = if n = 0 then 2 * π else 0 := by
  split_ifs with hn
  · subst hn
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
  · have hne : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * n * t) / (Complex.I * n))
          (Complex.exp (Complex.I * n * x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (n : ℂ) * (t : ℂ)) (Complex.I * n) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (n : ℂ))
      refine ((Complex.hasDerivAt_exp _).comp x h1 |>.div_const (Complex.I * n)).congr_deriv ?_
      exact mul_div_cancel_right₀ _ hne
    have hcont : Continuous fun t : ℝ ↦ Complex.exp (Complex.I * n * t) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hexp : Complex.I * (n : ℂ) * ((2 * π : ℝ) : ℂ) = (n : ℂ) * (2 * π * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    simp

private theorem fourier_orthogonality_1d {c : ℤ → ℂ} (hc : Summable fun n : ℤ ↦ ‖c n‖) (m : ℤ) :
    (2 * π : ℂ)⁻¹ * ∫ x in (0 : ℝ)..2 * π,
      Complex.exp (-Complex.I * m * x) *
        (∑' n : ℤ, c n * Complex.exp (Complex.I * n * x)) = c m := by
  let g : ℤ → ℝ → ℂ := fun n x ↦
    Complex.exp (-Complex.I * m * x) * (c n * Complex.exp (Complex.I * n * x))
  have hg_bound : ∀ n : ℤ, ∀ x : ℝ, ‖g n x‖ ≤ ‖c n‖ := fun n x ↦ by
    simp only [g, norm_mul]
    have h1 : ‖Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have h2 : ‖Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [h1, h2, one_mul, mul_one]
  have h_lim : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) (2 * π) →
      HasSum (fun n : ℤ ↦ g n x)
        (Complex.exp (-Complex.I * m * x) * ∑' n : ℤ, c n * Complex.exp (Complex.I * n * x)) :=
    ae_of_all _ fun x _ ↦ by
      have hcx : Summable fun n : ℤ ↦ c n * Complex.exp (Complex.I * n * x) :=
        (hc.congr fun n ↦ by
          rw [norm_mul, show ‖Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))‖ = 1 by
            rw [Complex.norm_exp]; simp [Complex.mul_re], mul_one]).of_norm
      exact hcx.hasSum.mul_left (Complex.exp (-Complex.I * m * x))
  have htsum_int := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n (_ : ℝ) ↦ ‖c n‖)
    (fun n ↦ (by fun_prop : Continuous (g n)).aestronglyMeasurable)
    (fun n ↦ ae_of_all _ fun x _ ↦ hg_bound n x)
    (ae_of_all _ fun _ _ ↦ hc)
    intervalIntegrable_const
    h_lim
  rw [← htsum_int.tsum_eq]
  have hterm : ∀ n : ℤ, ∫ x in (0 : ℝ)..2 * π, g n x =
      if n = m then (2 * π : ℂ) * c m else 0 := fun n ↦ by
    have hg_eq : (fun x : ℝ ↦ g n x) = fun x : ℝ ↦
        c n * Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * x) := by
      ext x; simp only [g]
      rw [← mul_assoc, mul_comm (Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ))),
        mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hg_eq, intervalIntegral.integral_const_mul, intervalIntegral_cexp_int_mul (n - m)]
    rcases eq_or_ne n m with rfl | hne
    · simp [mul_comm]
    · simp [sub_ne_zero.mpr hne, hne]
  simp_rw [hterm, tsum_ite_eq]
  have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  field_simp

theorem coeff_eq_integral_evalR {σ : ℝ} (hσ : 0 < σ) (f : AnalyticTorusFn σ) (m : ℤ × ℤ) :
    f.coeff m = (2 * π : ℂ)⁻¹ * ∫ α₂ in (0 : ℝ)..2 * π,
      Complex.exp (-Complex.I * m.2 * α₂) * ((2 * π : ℂ)⁻¹ * ∫ α₁ in (0 : ℝ)..2 * π,
        Complex.exp (-Complex.I * m.1 * α₁) * f.evalR (α₁, α₂)) := by
  have hsw : Summable fun j : ℤ × ℤ ↦ Real.exp (-σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) * ‖f‖ :=
    (summable_strip_weight hσ).mul_right ‖f‖
  have hnorm_sum : Summable fun j : ℤ × ℤ ↦ ‖f.coeff j‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ norm_coeff_le f j) hsw
  have hinner (α₂ : ℝ) : (2 * π : ℂ)⁻¹ * ∫ α₁ in (0 : ℝ)..2 * π,
      Complex.exp (-Complex.I * m.1 * α₁) * f.evalR (α₁, α₂) =
      ∑' j₂ : ℤ, f.coeff (m.1, j₂) * Complex.exp (Complex.I * j₂ * α₂) := by
    have heq_sum (α₁ : ℝ) : f.evalR (α₁, α₂) =
        ∑' j₁ : ℤ, (∑' j₂ : ℤ, f.coeff (j₁, j₂) * Complex.exp (Complex.I * j₂ * α₂)) *
          Complex.exp (Complex.I * j₁ * α₁) := by
      rw [evalR, evalC, symbolEvalC]
      simp only [one_mul]
      have hs : Summable fun j : ℤ × ℤ ↦
          f.coeff j * Complex.exp (Complex.I * (j.1 * α₁ + j.2 * α₂)) :=
        summable_evalR hσ f (α₁, α₂)
      rw [hs.tsum_prod]
      refine tsum_congr fun j₁ ↦ ?_
      rw [← tsum_mul_right]
      refine tsum_congr fun j₂ ↦ ?_
      rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    simp_rw [heq_sum]
    refine fourier_orthogonality_1d (c := fun j₁ : ℤ ↦
      ∑' j₂ : ℤ, f.coeff (j₁, j₂) * Complex.exp (Complex.I * j₂ * α₂)) ?_ m.1
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j₁ ↦ ?_)
      (hnorm_sum.hasSum.prod_fiberwise fun j₁ ↦ (hnorm_sum.prod_factor j₁).hasSum).summable
    refine norm_tsum_le_of_le (hnorm_sum.prod_factor j₁) fun j₂ ↦ ?_
    rw [norm_mul]
    have hn : ‖Complex.exp (Complex.I * (j₂ : ℂ) * (α₂ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hn, mul_one]
  simp_rw [hinner]
  have hcol : Summable fun j₂ : ℤ ↦ ‖f.coeff (m.1, j₂)‖ :=
    hnorm_sum.comp_injective fun a b hab ↦ (Prod.ext_iff.mp hab).2
  exact (fourier_orthogonality_1d (c := fun j₂ : ℤ ↦ f.coeff (m.1, j₂)) hcol m.2).symm

theorem evalR_injective {σ : ℝ} (hσ : 0 < σ) :
    Function.Injective (evalR : AnalyticTorusFn σ → ℝ × ℝ → ℂ) := by
  intro f g hfg; refine ext_coeff fun m ↦ ?_
  rw [coeff_eq_integral_evalR hσ f m, coeff_eq_integral_evalR hσ g m, hfg]

end AnalyticTorusFn

/-! ### Section 3: Orthogonal Subspaces and Real Trigonometric Basis -/

/-- Slice subspace `\mathcal{V}_\sigma^{(l)}` of modes `(j_1, l)`. -/
@[expose] def sliceSubspace (σ : ℝ) (l : ℤ) : Submodule ℂ (AnalyticTorusFn σ) where
  carrier := {f | ∀ j₁ j₂ : ℤ, j₂ ≠ l → f.coeff (j₁, j₂) = 0}
  zero_mem' _ _ _ := AnalyticTorusFn.coeff_zero σ _
  add_mem' hf hg j₁ j₂ hj := by simp [hf j₁ j₂ hj, hg j₁ j₂ hj]
  smul_mem' c f hf j₁ j₂ hj := by simp [hf j₁ j₂ hj]

@[simp] theorem mem_sliceSubspace_iff {σ : ℝ} {l : ℤ} {f : AnalyticTorusFn σ} :
    f ∈ sliceSubspace σ l ↔ ∀ j₁ j₂ : ℤ, j₂ ≠ l → f.coeff (j₁, j₂) = 0 := Iff.rfl

/-- Periodic subspace `\mathcal{V}_\sigma^{\mathrm{per}} = \mathcal{V}_\sigma^{(0)}`. -/
@[expose] def periodicSubspace (σ : ℝ) : Submodule ℂ (AnalyticTorusFn σ) :=
  sliceSubspace σ 0

theorem periodicSubspace_def (σ : ℝ) : periodicSubspace σ = sliceSubspace σ 0 := rfl

@[simp] theorem mem_periodicSubspace_iff {σ : ℝ} {f : AnalyticTorusFn σ} :
    f ∈ periodicSubspace σ ↔ ∀ j₁ j₂ : ℤ, j₂ ≠ 0 → f.coeff (j₁, j₂) = 0 := Iff.rfl

/-- Quasi-periodic subspace `\mathcal{V}_\sigma^{\mathrm{qua}}` with vanishing `j_2 = 0` modes. -/
@[expose] def quasiPeriodicSubspace (σ : ℝ) : Submodule ℂ (AnalyticTorusFn σ) where
  carrier := {f | ∀ j₁ : ℤ, f.coeff (j₁, 0) = 0}
  zero_mem' _ := AnalyticTorusFn.coeff_zero σ _
  add_mem' hf hg j₁ := by simp [hf j₁, hg j₁]
  smul_mem' c f hf j₁ := by simp [hf j₁]

@[simp] theorem mem_quasiPeriodicSubspace_iff {σ : ℝ} {f : AnalyticTorusFn σ} :
    f ∈ quasiPeriodicSubspace σ ↔ ∀ j₁ : ℤ, f.coeff (j₁, 0) = 0 := Iff.rfl

theorem sliceSubspace_ortho {σ : ℝ} {l₁ l₂ : ℤ} (h : l₁ ≠ l₂) :
    sliceSubspace σ l₁ ⟂ sliceSubspace σ l₂ := by
  intro f hf g hg
  rw [mem_sliceSubspace_iff] at hf hg
  refine (AnalyticTorusFn.hasSum_inner_coeff g f).unique
    (hasSum_zero.congr_fun fun ⟨j₁, j₂⟩ ↦ ?_)
  rcases eq_or_ne j₂ l₁ with rfl | hj₁
  · simp [hg j₁ j₂ h]
  · simp [hf j₁ j₂ hj₁]

theorem quasiPeriodicSubspace_eq_orthogonal (σ : ℝ) :
    quasiPeriodicSubspace σ = (periodicSubspace σ)ᗮ := by
  ext f
  rw [mem_quasiPeriodicSubspace_iff, Submodule.mem_orthogonal]
  constructor
  · intro hf g hg
    rw [mem_periodicSubspace_iff] at hg
    refine (AnalyticTorusFn.hasSum_inner_coeff g f).unique
      (hasSum_zero.congr_fun fun ⟨j₁, j₂⟩ ↦ ?_)
    rcases eq_or_ne j₂ 0 with rfl | hj₂
    · simp [hf j₁]
    · simp [hg j₁ j₂ hj₂]
  · intro hf j₁
    have hg_mem : AnalyticTorusFn.singleMode σ (j₁, 0) 1 ∈ periodicSubspace σ := by
      intro i₁ i₂ hi₂; simp [hi₂]
    have h0 : ⟪AnalyticTorusFn.singleMode σ (j₁, 0) 1, f⟫_ℂ = 0 := hf _ hg_mem
    have hsum := AnalyticTorusFn.hasSum_inner_coeff (AnalyticTorusFn.singleMode σ (j₁, 0) 1) f
    have hsingle : HasSum (fun j : ℤ × ℤ ↦
        starRingEnd ℂ ((AnalyticTorusFn.singleMode σ (j₁, 0) 1).coeff j) * f.coeff j *
          Real.exp (2 * σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)))
        (f.coeff (j₁, 0) * Real.exp (2 * σ * (|(j₁ : ℝ)| + |(0 : ℝ)|))) := by
      have hs := hasSum_single (α := ℂ)
        (f := fun j : ℤ × ℤ ↦
          starRingEnd ℂ ((AnalyticTorusFn.singleMode σ (j₁, 0) 1).coeff j) * f.coeff j *
            Real.exp (2 * σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)))
        ((j₁, 0) : ℤ × ℤ) fun j hj ↦ by simp [hj]
      simpa using hs
    have heq : f.coeff (j₁, 0) * Real.exp (2 * σ * (|(j₁ : ℝ)| + |(0 : ℝ)|)) = 0 :=
      (hsingle.unique hsum).trans h0
    exact (mul_eq_zero.mp heq).resolve_right
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

theorem symbolEvalC_eq_of_mem_periodicSubspace {σ : ℝ} {η : AnalyticTorusFn σ}
    (hη : η ∈ periodicSubspace σ) (m : ℤ × ℤ → ℂ) (z₁ z₂ : ℂ) :
    AnalyticTorusFn.symbolEvalC η m (z₁, z₂) = AnalyticTorusFn.symbolEvalC η m (z₁, 0) := by
  rw [mem_periodicSubspace_iff] at hη
  refine tsum_congr fun ⟨j₁, j₂⟩ ↦ ?_
  rcases eq_or_ne j₂ 0 with rfl | hj₂
  · simp
  · simp [hη j₁ j₂ hj₂]

theorem evalC_eq_of_mem_periodicSubspace {σ : ℝ} {η : AnalyticTorusFn σ}
    (hη : η ∈ periodicSubspace σ) (z₁ z₂ : ℂ) :
    η.evalC (z₁, z₂) = η.evalC (z₁, 0) :=
  symbolEvalC_eq_of_mem_periodicSubspace hη (fun _ ↦ 1) z₁ z₂

theorem evalR_eq_of_mem_periodicSubspace {σ : ℝ} {η : AnalyticTorusFn σ}
    (hη : η ∈ periodicSubspace σ) (α₁ α₂ : ℝ) :
    η.evalR (α₁, α₂) = η.evalR (α₁, 0) :=
  evalC_eq_of_mem_periodicSubspace hη α₁ α₂

/-- Half-lattice `\Lambda = \{(l_1, l_2) \in \mathbb{Z}^2 : l_2 > 0 \text{ or } l_2 = 0 < l_1\}`. -/
def modeLattice : Set (ℤ × ℤ) :=
  {l : ℤ × ℤ | 0 < l.2 ∨ (l.2 = 0 ∧ 0 < l.1)}

theorem modeLattice_def :
    modeLattice = {l : ℤ × ℤ | 0 < l.2 ∨ (l.2 = 0 ∧ 0 < l.1)} := by
  rw [modeLattice]

@[simp] theorem mem_modeLattice_iff {l : ℤ × ℤ} :
    l ∈ modeLattice ↔ 0 < l.2 ∨ (l.2 = 0 ∧ 0 < l.1) := by
  rw [modeLattice_def]; rfl

/-- Cosine basis element `\varphi_l` (`\varphi_{0,0} = 1`, `\varphi_l = 2 \cos(l \cdot \alpha)`). -/
@[expose] noncomputable def varphiMode (σ : ℝ) (l : ℤ × ℤ) : AnalyticTorusFn σ :=
  if l = (0, 0) then AnalyticTorusFn.singleMode σ (0, 0) 1
  else AnalyticTorusFn.singleMode σ l 1 + AnalyticTorusFn.singleMode σ (-l) 1

theorem varphiMode_def (σ : ℝ) (l : ℤ × ℤ) :
    varphiMode σ l =
      if l = (0, 0) then AnalyticTorusFn.singleMode σ (0, 0) 1
      else AnalyticTorusFn.singleMode σ l 1 + AnalyticTorusFn.singleMode σ (-l) 1 := rfl

@[simp] theorem coeff_varphiMode (σ : ℝ) (l j : ℤ × ℤ) :
    (varphiMode σ l).coeff j =
      if l = (0, 0) then (if j = (0, 0) then 1 else 0)
      else (if j = l then 1 else 0) + (if j = -l then 1 else 0) := by
  by_cases hl : l = (0, 0) <;> simp [varphiMode, hl]

/-- Sine basis element `\psi_l(\alpha) = -2 \sin(l \cdot \alpha)`. -/
@[expose] noncomputable def psiMode (σ : ℝ) (l : ℤ × ℤ) : AnalyticTorusFn σ :=
  AnalyticTorusFn.singleMode σ l Complex.I + AnalyticTorusFn.singleMode σ (-l) (-Complex.I)

theorem psiMode_def (σ : ℝ) (l : ℤ × ℤ) :
    psiMode σ l =
      AnalyticTorusFn.singleMode σ l Complex.I +
        AnalyticTorusFn.singleMode σ (-l) (-Complex.I) := rfl

@[simp] theorem coeff_psiMode (σ : ℝ) (l j : ℤ × ℤ) :
    (psiMode σ l).coeff j =
      (if j = l then Complex.I else 0) + (if j = -l then -Complex.I else 0) := by
  simp [psiMode]

theorem evalR_varphiMode (σ : ℝ) (hσ : 0 < σ) (l : ℤ × ℤ) (α : ℝ × ℝ) :
    (varphiMode σ l).evalR α =
      if l = (0, 0) then 1 else 2 * Real.cos (l.1 * α.1 + l.2 * α.2) := by
  split_ifs with hl
  · subst hl; simp [varphiMode]
  · simp only [varphiMode, hl, ↓reduceIte, AnalyticTorusFn.evalR_add hσ,
      AnalyticTorusFn.evalR_singleMode, one_mul, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    have h1 : Complex.I * ((-((l.1 : ℤ) : ℂ)) * α.1 + (-((l.2 : ℤ) : ℂ)) * α.2) =
        -((l.1 * α.1 + l.2 * α.2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : Complex.I * ((l.1 : ℂ) * α.1 + (l.2 : ℂ) * α.2) =
        ((l.1 * α.1 + l.2 * α.2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h2, h1, ← Complex.two_cos, ← Complex.ofReal_cos]
    push_cast; ring

theorem evalR_psiMode (σ : ℝ) (hσ : 0 < σ) (l : ℤ × ℤ) (α : ℝ × ℝ) :
    (psiMode σ l).evalR α = -2 * Real.sin (l.1 * α.1 + l.2 * α.2) := by
  simp only [psiMode, AnalyticTorusFn.evalR_add hσ, AnalyticTorusFn.evalR_singleMode,
    Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  set θ : ℝ := l.1 * α.1 + l.2 * α.2
  have h1 : Complex.I * ((-((l.1 : ℤ) : ℂ)) * α.1 + (-((l.2 : ℤ) : ℂ)) * α.2) =
      ((-θ : ℝ) : ℂ) * Complex.I := by simp only [θ]; push_cast; ring
  have h2 : Complex.I * ((l.1 : ℂ) * α.1 + (l.2 : ℂ) * α.2) =
      (θ : ℂ) * Complex.I := by simp only [θ]; push_cast; ring
  rw [h2, h1, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination 2 * Complex.sin (θ : ℂ) * hI2

/-! ### Section 4: Bounded Linear Operators and Appendix B Derivative Bound -/

private noncomputable def diagMultiplierCLM {σ₁ σ₂ : ℝ} (m : ℤ × ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ j : ℤ × ℤ,
      ‖m j‖ * Real.exp ((σ₂ - σ₁) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) ≤ C) :
    AnalyticTorusFn σ₁ →L[ℂ] AnalyticTorusFn σ₂ :=
  let L : AnalyticTorusFn σ₁ →ₗ[ℂ] AnalyticTorusFn σ₂ :=
    { toFun := fun f ↦
        ⟨⟨fun j ↦ (m j * Real.exp ((σ₂ - σ₁) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) * f.toLp j,
          (lp.memℓp f.toLp).const_smul C |>.mono' fun j ↦ by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
              Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
            exact mul_le_mul_of_nonneg_right (hm j) (norm_nonneg _)⟩⟩
      map_add' := fun f g ↦ by
        ext j
        simp only [AnalyticTorusFn.toLp_add, lp.coeFn_add, Pi.add_apply]
        ring
      map_smul' := fun c f ↦ by
        ext j
        simp only [AnalyticTorusFn.toLp_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  L.mkContinuous C fun f ↦ by
    refine AnalyticTorusFn.norm_le_of_coeff_le hC fun j ↦ ?_
    change ‖(m j * Real.exp ((σ₂ - σ₁) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) * f.toLp j‖ ≤
      C * ‖f.toLp j‖
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hm j) (norm_nonneg _)

private theorem norm_diagMultiplierCLM_le {σ₁ σ₂ : ℝ} (m : ℤ × ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ j : ℤ × ℤ,
      ‖m j‖ * Real.exp ((σ₂ - σ₁) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) ≤ C) :
    ‖diagMultiplierCLM m C hC hm‖ ≤ C := by
  rw [diagMultiplierCLM]
  exact LinearMap.mkContinuous_norm_le _ hC _

private theorem coeff_diagMultiplierCLM {σ₁ σ₂ : ℝ} (m : ℤ × ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ j : ℤ × ℤ,
      ‖m j‖ * Real.exp ((σ₂ - σ₁) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) ≤ C)
    (f : AnalyticTorusFn σ₁) (j : ℤ × ℤ) :
    (diagMultiplierCLM m C hC hm f).coeff j = m j * f.coeff j := by
  have h1 : (diagMultiplierCLM m C hC hm f).toLp j =
      (m j * Real.exp ((σ₂ - σ₁) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) * f.toLp j := rfl
  rw [AnalyticTorusFn.coeff, h1, AnalyticTorusFn.coeff]
  have hexp : Real.exp ((σ₂ - σ₁) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) *
      Real.exp (-σ₂ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) =
      Real.exp (-σ₁ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by rw [← Real.exp_add]; congr 1; ring
  calc m j * ↑(Real.exp ((σ₂ - σ₁) * (|↑j.1| + |↑j.2|))) * f.toLp j *
        ↑(Real.exp (-σ₂ * (|↑j.1| + |↑j.2|)))
      = m j * (f.toLp j * ↑(Real.exp ((σ₂ - σ₁) * (|↑j.1| + |↑j.2|)) *
          Real.exp (-σ₂ * (|↑j.1| + |↑j.2|)))) := by push_cast; ring
    _ = m j * (f.toLp j * ↑(Real.exp (-σ₁ * (|↑j.1| + |↑j.2|)))) := by rw [hexp]

/-- Zero-mode projection `P_0` on `AnalyticTorusFn σ`. -/
noncomputable def projZeroCLM (σ : ℝ) : AnalyticTorusFn σ →L[ℂ] AnalyticTorusFn σ :=
  diagMultiplierCLM (fun j ↦ if j = (0, 0) then 1 else 0) 1 zero_le_one fun j ↦ by
    simp only [sub_self, zero_mul, Real.exp_zero, mul_one]; split_ifs <;> simp

@[simp] theorem coeff_projZeroCLM (σ : ℝ) (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    (projZeroCLM σ f).coeff j = if j = (0, 0) then f.coeff (0, 0) else 0 := by
  rw [projZeroCLM, coeff_diagMultiplierCLM]
  split_ifs with hj <;> simp [hj]

theorem norm_projZeroCLM_le (σ : ℝ) : ‖projZeroCLM σ‖ ≤ 1 :=
  norm_diagMultiplierCLM_le _ 1 zero_le_one _

/-- Mean-zero projection `P = \mathrm{id} - P_0` on `AnalyticTorusFn σ`. -/
noncomputable def projCLM (σ : ℝ) : AnalyticTorusFn σ →L[ℂ] AnalyticTorusFn σ :=
  ContinuousLinearMap.id ℂ (AnalyticTorusFn σ) - projZeroCLM σ

theorem projCLM_def (σ : ℝ) :
    projCLM σ = ContinuousLinearMap.id ℂ (AnalyticTorusFn σ) - projZeroCLM σ := by
  rw [projCLM]

theorem projCLM_apply (σ : ℝ) (f : AnalyticTorusFn σ) :
    projCLM σ f = f - projZeroCLM σ f := by
  rw [projCLM_def, sub_apply, ContinuousLinearMap.id_apply]

@[simp] theorem coeff_projCLM (σ : ℝ) (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    (projCLM σ f).coeff j = if j = (0, 0) then 0 else f.coeff j := by
  simp only [projCLM, sub_apply, ContinuousLinearMap.id_apply,
    AnalyticTorusFn.coeff_sub, coeff_projZeroCLM]
  split_ifs with hj <;> simp [hj]

theorem norm_projCLM_apply_le (σ : ℝ) (f : AnalyticTorusFn σ) :
    ‖projCLM σ f‖ ≤ ‖f‖ := by
  refine (AnalyticTorusFn.norm_le_of_coeff_le zero_le_one fun j ↦ ?_).trans_eq (one_mul _)
  rw [one_mul, AnalyticTorusFn.toLp_eq_coeff_mul_exp, AnalyticTorusFn.toLp_eq_coeff_mul_exp,
    coeff_projCLM]
  split_ifs
  · simp
  · exact le_rfl

theorem norm_projCLM_le (σ : ℝ) : ‖projCLM σ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun f ↦ (norm_projCLM_apply_le σ f).trans_eq (one_mul _).symm

/-- Directional Hilbert transform `H` with symbol `-i \mathrm{sgn}(j_1 + k j_2)`. -/
noncomputable def hilbertCLM (σ k : ℝ) : AnalyticTorusFn σ →L[ℂ] AnalyticTorusFn σ :=
  diagMultiplierCLM (fun j ↦ -Complex.I * ((SignType.sign ((j.1 : ℝ) + k * (j.2 : ℝ)) : ℝ) : ℂ))
    1 zero_le_one fun j ↦ by
      simp only [sub_self, zero_mul, Real.exp_zero, mul_one, norm_mul, norm_neg, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs]
      rcases lt_trichotomy ((j.1 : ℝ) + k * (j.2 : ℝ)) 0 with h | h | h
      · rw [sign_neg h]; simp
      · rw [h, sign_zero]; simp
      · rw [sign_pos h]; simp

@[simp] theorem coeff_hilbertCLM (σ k : ℝ) (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    (hilbertCLM σ k f).coeff j =
      -Complex.I * ((SignType.sign ((j.1 : ℝ) + k * (j.2 : ℝ)) : ℝ) : ℂ) * f.coeff j :=
  coeff_diagMultiplierCLM _ _ _ _ f j

theorem norm_hilbertCLM_le (σ k : ℝ) : ‖hilbertCLM σ k‖ ≤ 1 :=
  norm_diagMultiplierCLM_le _ 1 zero_le_one _

private theorem abs_freq_le_max_mul (k : ℝ) (j : ℤ × ℤ) :
    |(j.1 : ℝ) + k * (j.2 : ℝ)| ≤ max 1 |k| * (|(j.1 : ℝ)| + |(j.2 : ℝ)|) := by
  calc |(j.1 : ℝ) + k * (j.2 : ℝ)|
      ≤ |(j.1 : ℝ)| + |k * (j.2 : ℝ)| := abs_add_le _ _
    _ = 1 * |(j.1 : ℝ)| + |k| * |(j.2 : ℝ)| := by rw [one_mul, abs_mul]
    _ ≤ max 1 |k| * |(j.1 : ℝ)| + max 1 |k| * |(j.2 : ℝ)| := by
        gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = max 1 |k| * (|(j.1 : ℝ)| + |(j.2 : ℝ)|) := by ring

private theorem norm_firstOrder_symbol_le {σ₁ ρ : ℝ} (h : ρ < σ₁) (k : ℝ) (j : ℤ × ℤ) :
    |(j.1 : ℝ) + k * (j.2 : ℝ)| * Real.exp ((ρ - σ₁) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) ≤
      max 1 |k| / (Real.exp 1 * (σ₁ - ρ)) := by
  set x : ℝ := |(j.1 : ℝ)| + |(j.2 : ℝ)|
  have h1 := AnalyticTorusFn.mul_exp_neg_le (x := x) (sub_pos.mpr h)
  calc |(j.1 : ℝ) + k * (j.2 : ℝ)| * Real.exp ((ρ - σ₁) * x)
      ≤ (max 1 |k| * x) * Real.exp (-(σ₁ - ρ) * x) := by
        rw [show ρ - σ₁ = -(σ₁ - ρ) by ring]
        exact mul_le_mul_of_nonneg_right (abs_freq_le_max_mul k j) (Real.exp_pos _).le
    _ = max 1 |k| * (x * Real.exp (-(σ₁ - ρ) * x)) := by ring
    _ ≤ max 1 |k| * (1 / (Real.exp 1 * (σ₁ - ρ))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = max 1 |k| / (Real.exp 1 * (σ₁ - ρ)) := by ring

private theorem norm_secondOrder_symbol_le {σ₁ ρ : ℝ} (h : ρ < σ₁) (k : ℝ) (j : ℤ × ℤ) :
    |(j.1 : ℝ) + k * (j.2 : ℝ)| ^ 2 * Real.exp ((ρ - σ₁) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) ≤
      4 * max 1 |k| ^ 2 / (Real.exp 1 * (σ₁ - ρ)) ^ 2 := by
  set x : ℝ := |(j.1 : ℝ)| + |(j.2 : ℝ)|
  have h2 := AnalyticTorusFn.sq_mul_exp_neg_le (sub_pos.mpr h) (show 0 ≤ x by positivity)
  have hsq : |(j.1 : ℝ) + k * (j.2 : ℝ)| ^ 2 ≤ (max 1 |k| * x) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_freq_le_max_mul k j) 2
  calc |(j.1 : ℝ) + k * (j.2 : ℝ)| ^ 2 * Real.exp ((ρ - σ₁) * x)
      ≤ (max 1 |k| * x) ^ 2 * Real.exp (-(σ₁ - ρ) * x) := by
        rw [show ρ - σ₁ = -(σ₁ - ρ) by ring]
        exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = max 1 |k| ^ 2 * (x ^ 2 * Real.exp (-(σ₁ - ρ) * x)) := by ring
    _ ≤ max 1 |k| ^ 2 * (4 / (Real.exp 1 * (σ₁ - ρ)) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 4 * max 1 |k| ^ 2 / (Real.exp 1 * (σ₁ - ρ)) ^ 2 := by ring

/-- Directional derivative `\partial_\alpha = \partial_{\alpha_1} + k \partial_{\alpha_2}`
from `AnalyticTorusFn σ₁` to `AnalyticTorusFn ρ` for `ρ < σ₁`. -/
noncomputable def dirDerivCLM {σ₁ ρ : ℝ} (h : ρ < σ₁) (k : ℝ) :
    AnalyticTorusFn σ₁ →L[ℂ] AnalyticTorusFn ρ :=
  diagMultiplierCLM (fun j ↦ Complex.I * (((j.1 : ℝ) + k * (j.2 : ℝ) : ℝ) : ℂ))
    (max 1 |k| / (Real.exp 1 * (σ₁ - ρ))) (by positivity) fun j ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real ((j.1 : ℝ) + k * (j.2 : ℝ)),
        Real.norm_eq_abs]
      exact norm_firstOrder_symbol_le h k j

@[simp] theorem coeff_dirDerivCLM {σ₁ ρ : ℝ} (h : ρ < σ₁) (k : ℝ) (f : AnalyticTorusFn σ₁)
    (j : ℤ × ℤ) :
    (dirDerivCLM h k f).coeff j = Complex.I * ((j.1 : ℝ) + k * (j.2 : ℝ)) * f.coeff j := by
  rw [dirDerivCLM, coeff_diagMultiplierCLM]; push_cast; ring

theorem norm_dirDerivCLM_le {σ₁ ρ : ℝ} (h : ρ < σ₁) (k : ℝ) :
    ‖dirDerivCLM h k‖ ≤ max 1 |k| / (Real.exp 1 * (σ₁ - ρ)) :=
  norm_diagMultiplierCLM_le _ (max 1 |k| / (Real.exp 1 * (σ₁ - ρ))) (by positivity) _

/-- Composition `H \partial_\alpha` with symbol `|j_1 + k j_2|` from `AnalyticTorusFn σ₁` to
`AnalyticTorusFn ρ` for `ρ < σ₁`. -/
noncomputable def hilbertDirDerivCLM {σ₁ ρ : ℝ} (h : ρ < σ₁) (k : ℝ) :
    AnalyticTorusFn σ₁ →L[ℂ] AnalyticTorusFn ρ :=
  diagMultiplierCLM (fun j ↦ ((|(j.1 : ℝ) + k * (j.2 : ℝ)| : ℝ) : ℂ))
    (max 1 |k| / (Real.exp 1 * (σ₁ - ρ))) (by positivity) fun j ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_abs]
      exact norm_firstOrder_symbol_le h k j

@[simp] theorem coeff_hilbertDirDerivCLM {σ₁ ρ : ℝ} (h : ρ < σ₁) (k : ℝ)
    (f : AnalyticTorusFn σ₁) (j : ℤ × ℤ) :
    (hilbertDirDerivCLM h k f).coeff j =
      ((|(j.1 : ℝ) + k * (j.2 : ℝ)| : ℝ) : ℂ) * f.coeff j :=
  coeff_diagMultiplierCLM _ _ _ _ f j

theorem norm_hilbertDirDerivCLM_le {σ₁ ρ : ℝ} (h : ρ < σ₁) (k : ℝ) :
    ‖hilbertDirDerivCLM h k‖ ≤ max 1 |k| / (Real.exp 1 * (σ₁ - ρ)) :=
  norm_diagMultiplierCLM_le _ (max 1 |k| / (Real.exp 1 * (σ₁ - ρ))) (by positivity) _

/-- Second directional derivative `\partial_\alpha^2` with symbol `-(j_1 + k j_2)^2` from
`AnalyticTorusFn σ₁` to `AnalyticTorusFn ρ` for `ρ < σ₁`. -/
noncomputable def dirDerivSqCLM {σ₁ ρ : ℝ} (h : ρ < σ₁) (k : ℝ) :
    AnalyticTorusFn σ₁ →L[ℂ] AnalyticTorusFn ρ :=
  diagMultiplierCLM (fun j ↦ -((((j.1 : ℝ) + k * (j.2 : ℝ) : ℝ) : ℂ) ^ 2))
    (4 * max 1 |k| ^ 2 / (Real.exp 1 * (σ₁ - ρ)) ^ 2) (by positivity) fun j ↦ by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_neg, abs_pow]
      exact norm_secondOrder_symbol_le h k j

@[simp] theorem coeff_dirDerivSqCLM {σ₁ ρ : ℝ} (h : ρ < σ₁) (k : ℝ) (f : AnalyticTorusFn σ₁)
    (j : ℤ × ℤ) :
    (dirDerivSqCLM h k f).coeff j = -(((j.1 : ℝ) + k * (j.2 : ℝ)) : ℂ) ^ 2 * f.coeff j := by
  rw [dirDerivSqCLM, coeff_diagMultiplierCLM]; push_cast; ring

theorem norm_dirDerivSqCLM_le {σ₁ ρ : ℝ} (h : ρ < σ₁) (k : ℝ) :
    ‖dirDerivSqCLM h k‖ ≤ 4 * max 1 |k| ^ 2 / (Real.exp 1 * (σ₁ - ρ)) ^ 2 :=
  norm_diagMultiplierCLM_le _ (4 * max 1 |k| ^ 2 / (Real.exp 1 * (σ₁ - ρ)) ^ 2) (by positivity) _

/-- Composition `H \partial_\alpha^2` with symbol `i (j_1 + k j_2) |j_1 + k j_2|` from
`AnalyticTorusFn σ₁` to `AnalyticTorusFn ρ` for `ρ < σ₁`. -/
noncomputable def hilbertDirDerivSqCLM {σ₁ ρ : ℝ} (h : ρ < σ₁) (k : ℝ) :
    AnalyticTorusFn σ₁ →L[ℂ] AnalyticTorusFn ρ :=
  diagMultiplierCLM
    (fun j ↦ Complex.I * (((j.1 : ℝ) + k * (j.2 : ℝ) : ℝ) : ℂ) *
      ((|(j.1 : ℝ) + k * (j.2 : ℝ)| : ℝ) : ℂ))
    (4 * max 1 |k| ^ 2 / (Real.exp 1 * (σ₁ - ρ)) ^ 2) (by positivity) fun j ↦ by
      rw [mul_assoc, ← Complex.ofReal_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_abs, ← sq]
      exact norm_secondOrder_symbol_le h k j

@[simp] theorem coeff_hilbertDirDerivSqCLM {σ₁ ρ : ℝ} (h : ρ < σ₁) (k : ℝ)
    (f : AnalyticTorusFn σ₁) (j : ℤ × ℤ) :
    (hilbertDirDerivSqCLM h k f).coeff j =
      Complex.I * ((j.1 : ℝ) + k * (j.2 : ℝ)) *
        ((|(j.1 : ℝ) + k * (j.2 : ℝ)| : ℝ) : ℂ) * f.coeff j := by
  rw [hilbertDirDerivSqCLM, coeff_diagMultiplierCLM]; push_cast; ring

theorem norm_hilbertDirDerivSqCLM_le {σ₁ ρ : ℝ} (h : ρ < σ₁) (k : ℝ) :
    ‖hilbertDirDerivSqCLM h k‖ ≤ 4 * max 1 |k| ^ 2 / (Real.exp 1 * (σ₁ - ρ)) ^ 2 :=
  norm_diagMultiplierCLM_le _ (4 * max 1 |k| ^ 2 / (Real.exp 1 * (σ₁ - ρ)) ^ 2) (by positivity) _

/-- Squared operator norm bound for `H \partial_\alpha` from `\mathcal{V}_{\sigma_1}` to
`\mathcal{V}_\rho`:
`‖H \partial_\alpha f‖_\rho^2 \le (\max(1, |k|)^2 / [e (\sigma_1 - \rho)]^2) ‖f‖_{\sigma_1}^2`. -/
theorem norm_sq_hilbertDirDerivCLM_le {σ₁ ρ : ℝ} (h : ρ < σ₁) (k : ℝ)
    (f : AnalyticTorusFn σ₁) :
    ‖hilbertDirDerivCLM h k f‖ ^ 2 ≤
      (max 1 |k| ^ 2 / (Real.exp 1 * (σ₁ - ρ)) ^ 2) * ‖f‖ ^ 2 := by
  have hmax_sq : max (1 : ℝ) (|k| ^ 2) = (max 1 |k|) ^ 2 := by
    rcases le_total 1 |k| with hk | hk
    · rw [max_eq_right hk, max_eq_right (by nlinarith)]
    · rw [max_eq_left hk, max_eq_left (by nlinarith [abs_nonneg k]), one_pow]
  have hop : ‖hilbertDirDerivCLM h k f‖ ≤ (max 1 |k| / (Real.exp 1 * (σ₁ - ρ))) * ‖f‖ :=
    (ContinuousLinearMap.le_opNorm (hilbertDirDerivCLM h k) f).trans
      (mul_le_mul_of_nonneg_right (norm_hilbertDirDerivCLM_le h k) (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq ?_
  rw [mul_pow, div_pow, ← hmax_sq]

/-- Counterexample refuting the unsquared factor `\max(1, k) / [e(\sigma_1 - \rho)]` in the squared
`H \partial_\alpha` norm inequality at the positive irrational frequency ratio `k = 1 / \sqrt{2}`,
`\sigma_1 = 1/10`, `\rho = 1/20`, and the real-valued, even, zero-mean periodic function
`f = \varphi_{20, 0}` (`f(\alpha) = 2 \cos(20 \alpha_1)`). -/
theorem erratum_appendixB_derivative_bound_counterexample :
    let σ₁ : ℝ := 1 / 10
    let ρ : ℝ := 1 / 20
    let k : ℝ := 1 / Real.sqrt 2
    let h : ρ < σ₁ := by norm_num
    let f : AnalyticTorusFn σ₁ := varphiMode σ₁ (20, 0)
    Irrational k ∧ 0 < k ∧ 0 < ρ ∧
      (∀ α : ℝ × ℝ, (f.evalR α).im = 0) ∧
      (∀ α : ℝ × ℝ, f.evalR (-α) = f.evalR α) ∧
      f.coeff (0, 0) = 0 ∧ f ∈ periodicSubspace σ₁ ∧ f ≠ 0 ∧
      ‖hilbertDirDerivCLM h k f‖ ^ 2 > (max 1 k / (Real.exp 1 * (σ₁ - ρ))) * ‖f‖ ^ 2 := by
  intro σ₁ ρ k h f
  have hσ₁_pos : 0 < σ₁ := by norm_num [σ₁]
  have hk_irr : Irrational k := by
    rw [show k = (Real.sqrt 2)⁻¹ by simp [k]]
    exact irrational_sqrt_two.inv
  have hk_pos : 0 < k := by positivity
  have hρ_pos : 0 < ρ := by norm_num [ρ]
  have heval (α : ℝ × ℝ) : f.evalR α = 2 * Real.cos (20 * α.1) := by
    rw [show f = varphiMode σ₁ (20, 0) from rfl, evalR_varphiMode σ₁ hσ₁_pos (20, 0) α]
    simp only [show ((20, 0) : ℤ × ℤ) ≠ (0, 0) by decide, ↓reduceIte]
    norm_num
  have hreal (α : ℝ × ℝ) : (f.evalR α).im = 0 := by
    rw [heval α, show (2 : ℂ) * ↑(Real.cos (20 * α.1)) =
      ((2 * Real.cos (20 * α.1) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]
  have heven (α : ℝ × ℝ) : f.evalR (-α) = f.evalR α := by
    rw [heval (-α), heval α]
    simp [Prod.fst_neg, mul_neg, Real.cos_neg]
  have hmean : f.coeff (0, 0) = 0 := by simp [f]
  have hper : f ∈ periodicSubspace σ₁ := by
    intro j₁ j₂ hj₂
    simp [f, Prod.ext_iff, hj₂]
  have hne : f ≠ 0 := by
    intro h0
    have h1 : f.coeff (20, 0) = 0 := by rw [h0]; simp
    simp [f] at h1
  have hnorm_f : ‖f‖ ^ 2 = 2 * Real.exp 4 := by
    rw [AnalyticTorusFn.norm_sq_eq_tsum,
      tsum_eq_sum (s := ({(20, 0), (-20, 0)} : Finset (ℤ × ℤ)))]
    · rw [Finset.sum_pair (by decide)]
      simp only [f, coeff_varphiMode, show ((20, 0) : ℤ × ℤ) ≠ (0, 0) by decide, ↓reduceIte,
        show -((20, 0) : ℤ × ℤ) = (-20, 0) by decide,
        show ((20, 0) : ℤ × ℤ) ≠ (-20, 0) by decide,
        show ((-20, 0) : ℤ × ℤ) ≠ (20, 0) by decide,
        add_zero, zero_add, norm_one, one_pow, one_mul]
      have h1 : 2 * σ₁ * (|((20 : ℤ) : ℝ)| + |((0 : ℤ) : ℝ)|) = 4 := by norm_num [σ₁]
      have h2 : 2 * σ₁ * (|((-20 : ℤ) : ℝ)| + |((0 : ℤ) : ℝ)|) = 4 := by norm_num [σ₁]
      rw [h1, h2]; ring
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [f, hj.1, hj.2]
  have hnorm_df : ‖hilbertDirDerivCLM h k f‖ ^ 2 = 800 * Real.exp 2 := by
    rw [AnalyticTorusFn.norm_sq_eq_tsum,
      tsum_eq_sum (s := ({(20, 0), (-20, 0)} : Finset (ℤ × ℤ)))]
    · rw [Finset.sum_pair (by decide)]
      simp only [coeff_hilbertDirDerivCLM, f, coeff_varphiMode,
        show ((20, 0) : ℤ × ℤ) ≠ (0, 0) by decide, ↓reduceIte,
        show -((20, 0) : ℤ × ℤ) = (-20, 0) by decide,
        show ((20, 0) : ℤ × ℤ) ≠ (-20, 0) by decide,
        show ((-20, 0) : ℤ × ℤ) ≠ (20, 0) by decide,
        add_zero, zero_add, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_abs]
      have ha1 : |((20 : ℤ) : ℝ) + k * ((0 : ℤ) : ℝ)| = 20 := by norm_num
      have ha2 : |((-20 : ℤ) : ℝ) + k * ((0 : ℤ) : ℝ)| = 20 := by norm_num
      have he1 : 2 * ρ * (|((20 : ℤ) : ℝ)| + |((0 : ℤ) : ℝ)|) = 2 := by norm_num [ρ]
      have he2 : 2 * ρ * (|((-20 : ℤ) : ℝ)| + |((0 : ℤ) : ℝ)|) = 2 := by norm_num [ρ]
      rw [ha1, ha2, he1, he2]; ring
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [coeff_hilbertDirDerivCLM, f, hj.1, hj.2]
  refine ⟨hk_irr, hk_pos, hρ_pos, hreal, heven, hmean, hper, hne, ?_⟩
  rw [hnorm_df, hnorm_f]
  have hk_le_one : k ≤ 1 := by
    rw [show k = 1 / Real.sqrt 2 from rfl, div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hrhs : (max 1 k / (Real.exp 1 * (σ₁ - ρ))) * (2 * Real.exp 4) = 40 * Real.exp 3 := by
    have hmax1 : max (1 : ℝ) k = 1 := max_eq_left hk_le_one
    have hdiff : σ₁ - ρ = 1 / 20 := by norm_num [σ₁, ρ]
    have hexp4 : Real.exp 4 = Real.exp 1 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
    rw [hmax1, hdiff, hexp4]
    have hexp1_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp
    ring
  rw [hrhs]
  have hexp1_lt : Real.exp 1 < 20 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [hexp3]
  have hexp2_pos : 0 < Real.exp 2 := Real.exp_pos 2
  nlinarith

end Papers.arxiv_2208_05954
