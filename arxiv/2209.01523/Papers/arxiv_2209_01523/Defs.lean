module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Holroyd, Nalini Joshi, "On the
   Perturbed Second Painlev\'{e} Equation", arXiv:2209.01523, https://arxiv.org/abs/2209.01523,
   DOI: https://doi.org/10.1088/1751-8121/acb115. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Analysis.Asymptotics.PoincareScale
public import PaperLib.Analysis.Asymptotics.SectorDerivative
public import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.Germ.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Perturbed Second Painlevé Equation: Core Definitions and Generalized Airy Functions

Core definitions and foundational properties for Holroyd and Joshi (`arXiv:2209.01523v1`), *On the
Perturbed Second Painlevé Equation*, under standard Lean axioms (`arXiv:2209.01523v1`, Sections
2–4 and Appendix A, `main.tex:132-515`).
-/

public section
open Filter Finset Set
open scoped Topology BigOperators ContDiff
namespace Papers.arxiv_2209_01523

/-- Complex-analytic solution predicate for $\mathrm{P}_{\mathrm{II}}(\mu)$ on an open set $U$. -/
@[nolint defsWithUnderscore]
def IsComplexPainleveIIMuOn (μ : ℕ) (y : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ DifferentiableOn ℂ y U ∧ ∀ z ∈ U, deriv (deriv y) z = 2 * y z ^ 3 + z ^ μ * y z
theorem isComplexPainleveIIMuOn_def : IsComplexPainleveIIMuOn = fun (μ : ℕ) y U ↦ IsOpen U ∧
    DifferentiableOn ℂ y U ∧ ∀ z ∈ U, deriv (deriv y) z = 2 * y z ^ 3 + z ^ μ * y z := by rfl
@[simp] theorem isComplexPainleveIIMuOn_iff (μ : ℕ) (y : ℂ → ℂ) (U : Set ℂ) :
    IsComplexPainleveIIMuOn μ y U ↔ IsOpen U ∧ DifferentiableOn ℂ y U ∧
      ∀ z ∈ U, deriv (deriv y) z = 2 * y z ^ 3 + z ^ μ * y z := by rfl
/-- Real $C^2$ solution predicate for $\mathrm{P}_{\mathrm{II}}(\mu)$ on an open set $J$. -/
@[nolint defsWithUnderscore]
def IsRealPainleveIIMuOn (μ : ℕ) (y : ℝ → ℝ) (J : Set ℝ) : Prop :=
  IsOpen J ∧ ContDiffOn ℝ 2 y J ∧ ∀ x ∈ J, deriv (deriv y) x = 2 * y x ^ 3 + x ^ μ * y x
theorem isRealPainleveIIMuOn_def : IsRealPainleveIIMuOn = fun (μ : ℕ) y J ↦ IsOpen J ∧
    ContDiffOn ℝ 2 y J ∧ ∀ x ∈ J, deriv (deriv y) x = 2 * y x ^ 3 + x ^ μ * y x := by rfl
@[simp] theorem isRealPainleveIIMuOn_iff (μ : ℕ) (y : ℝ → ℝ) (J : Set ℝ) :
    IsRealPainleveIIMuOn μ y J ↔ IsOpen J ∧ ContDiffOn ℝ 2 y J ∧
      ∀ x ∈ J, deriv (deriv y) x = 2 * y x ^ 3 + x ^ μ * y x := by rfl
/-- Global real $C^2$ solution predicate for $\mathrm{P}_{\mathrm{II}}(\mu)$ on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsRealPainleveIIMu (μ : ℕ) (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 y ∧ ∀ x : ℝ, deriv (deriv y) x = 2 * y x ^ 3 + x ^ μ * y x
theorem isRealPainleveIIMu_def : IsRealPainleveIIMu = fun (μ : ℕ) y ↦
    ContDiff ℝ 2 y ∧ ∀ x : ℝ, deriv (deriv y) x = 2 * y x ^ 3 + x ^ μ * y x := by rfl
@[simp] theorem isRealPainleveIIMu_iff (μ : ℕ) (y : ℝ → ℝ) : IsRealPainleveIIMu μ y ↔
    ContDiff ℝ 2 y ∧ ∀ x : ℝ, deriv (deriv y) x = 2 * y x ^ 3 + x ^ μ * y x := by rfl
theorem IsRealPainleveIIMu.isRealPainleveIIMuOn {μ : ℕ} {y : ℝ → ℝ} (hy : IsRealPainleveIIMu μ y)
    {J : Set ℝ} (hJ : IsOpen J) : IsRealPainleveIIMuOn μ y J :=
  ⟨hJ, hy.1.contDiffOn, fun x _ ↦ hy.2 x⟩
/-- Global complex-valued $C^2$ solution predicate for $\mathrm{P}_{\mathrm{II}}(\mu)$. -/
@[nolint defsWithUnderscore]
def IsComplexLinePainleveIIMu (μ : ℕ) (y : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 y ∧ ∀ x : ℝ, deriv (deriv y) x = 2 * y x ^ 3 + (x : ℂ) ^ μ * y x
theorem isComplexLinePainleveIIMu_def : IsComplexLinePainleveIIMu = fun (μ : ℕ) y ↦
    ContDiff ℝ 2 y ∧ ∀ x : ℝ, deriv (deriv y) x = 2 * y x ^ 3 + (x : ℂ) ^ μ * y x := by rfl
@[simp] theorem isComplexLinePainleveIIMu_iff (μ : ℕ) (y : ℝ → ℂ) :
    IsComplexLinePainleveIIMu μ y ↔
      ContDiff ℝ 2 y ∧ ∀ x : ℝ, deriv (deriv y) x = 2 * y x ^ 3 + (x : ℂ) ^ μ * y x := by rfl
theorem isComplexPainleveIIMuOn_zero (μ : ℕ) {U : Set ℂ} (hU : IsOpen U) :
    IsComplexPainleveIIMuOn μ 0 U := ⟨hU, differentiableOn_const 0, fun _ _ ↦ by
  simp [show deriv (0 : ℂ → ℂ) = 0 from funext fun w ↦ deriv_const w (0 : ℂ)]⟩
theorem isRealPainleveIIMuOn_zero (μ : ℕ) {J : Set ℝ} (hJ : IsOpen J) :
    IsRealPainleveIIMuOn μ 0 J := ⟨hJ, contDiffOn_const, fun _ _ ↦ by
  simp [show deriv (0 : ℝ → ℝ) = 0 from funext fun t ↦ deriv_const t (0 : ℝ)]⟩
theorem isRealPainleveIIMu_zero (μ : ℕ) : IsRealPainleveIIMu μ 0 := ⟨contDiff_const, fun _ ↦ by
  simp [show deriv (0 : ℝ → ℝ) = 0 from funext fun t ↦ deriv_const t (0 : ℝ)]⟩
theorem isComplexLinePainleveIIMu_zero (μ : ℕ) : IsComplexLinePainleveIIMu μ 0 :=
  ⟨contDiff_const, fun _ ↦ by
    simp [show deriv (0 : ℝ → ℂ) = 0 from funext fun t ↦ deriv_const t (0 : ℂ)]⟩
theorem IsComplexPainleveIIMuOn.neg {μ : ℕ} {y : ℂ → ℂ} {U : Set ℂ}
    (hy : IsComplexPainleveIIMuOn μ y U) : IsComplexPainleveIIMuOn μ (-y) U := ⟨hy.1, hy.2.1.neg,
  fun z hz ↦ by rw [show deriv (-y) = -deriv y from funext fun _ ↦ deriv.neg, deriv.neg,
    hy.2.2 z hz, Pi.neg_apply]; ring⟩
theorem IsRealPainleveIIMuOn.neg {μ : ℕ} {y : ℝ → ℝ} {J : Set ℝ}
    (hy : IsRealPainleveIIMuOn μ y J) : IsRealPainleveIIMuOn μ (-y) J := ⟨hy.1, hy.2.1.neg,
  fun x hx ↦ by rw [show deriv (-y) = -deriv y from funext fun _ ↦ deriv.neg, deriv.neg,
    hy.2.2 x hx, Pi.neg_apply]; ring⟩
theorem IsRealPainleveIIMu.neg {μ : ℕ} {y : ℝ → ℝ} (hy : IsRealPainleveIIMu μ y) :
    IsRealPainleveIIMu μ (-y) := ⟨hy.1.neg, fun x ↦ by
  rw [show deriv (-y) = -deriv y from funext fun _ ↦ deriv.neg, deriv.neg, hy.2 x, Pi.neg_apply]
  ring⟩
theorem IsComplexLinePainleveIIMu.neg {μ : ℕ} {y : ℝ → ℂ} (hy : IsComplexLinePainleveIIMu μ y) :
    IsComplexLinePainleveIIMu μ (-y) := ⟨hy.1.neg, fun x ↦ by
  rw [show deriv (-y) = -deriv y from funext fun _ ↦ deriv.neg, deriv.neg, hy.2 x, Pi.neg_apply]
  ring⟩
private lemma deriv_deriv_ofReal_of_contDiff {y : ℝ → ℝ} (hcd : ContDiff ℝ 2 y) (x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ (y t : ℂ))) x = Complex.ofReal (deriv (deriv y) x) := by
  have hd1 : deriv (fun t : ℝ ↦ (y t : ℂ)) = fun t : ℝ ↦ Complex.ofReal (deriv y t) :=
    funext fun t ↦ ((hcd.differentiable (by decide)) t).hasDerivAt.ofReal_comp.deriv
  have hcd1 := (contDiffOn_univ.mpr hcd).deriv_of_isOpen isOpen_univ (m := 1) (by norm_num)
  have hd2 := (contDiffOn_univ.mp hcd1).differentiable (by decide) x
  rw [hd1, hd2.hasDerivAt.ofReal_comp.deriv]
theorem isComplexLinePainleveIIMu_ofReal_iff (μ : ℕ) (y : ℝ → ℝ) :
    IsComplexLinePainleveIIMu μ (fun x ↦ (y x : ℂ)) ↔ IsRealPainleveIIMu μ y := by
  rw [isComplexLinePainleveIIMu_iff, isRealPainleveIIMu_iff]; constructor
  · rintro ⟨hcd, hode⟩
    have hcdR : ContDiff ℝ 2 y := by
      simpa [Function.comp_def] using Complex.reCLM.contDiff.comp hcd
    exact ⟨hcdR, fun x ↦ by
      exact_mod_cast (deriv_deriv_ofReal_of_contDiff hcdR x).symm.trans (hode x)⟩
  · rintro ⟨hcd, hode⟩; refine ⟨Complex.ofRealCLM.contDiff.comp hcd, fun x ↦ ?_⟩
    rw [deriv_deriv_ofReal_of_contDiff hcd x, hode x]; push_cast; ring
/-- Discrete rotational symmetry factor $\zeta_{\mu,n} = \exp(-2\pi\mathrm{i} n / (\mu + 2))$. -/
@[nolint defsWithUnderscore]
noncomputable def painleveSymmetryFactor (μ : ℕ) (n : ℤ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ)) / ((μ : ℂ) + 2))
theorem painleveSymmetryFactor_def : painleveSymmetryFactor = fun (μ : ℕ) (n : ℤ) ↦
    Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ)) / ((μ : ℂ) + 2)) := by rfl
@[simp] theorem painleveSymmetryFactor_apply (μ : ℕ) (n : ℤ) : painleveSymmetryFactor μ n =
    Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ)) / ((μ : ℂ) + 2)) := by rfl
theorem painleveSymmetryFactor_ne_zero (μ : ℕ) (n : ℤ) : painleveSymmetryFactor μ n ≠ 0 :=
  Complex.exp_ne_zero _
theorem painleveSymmetryFactor_pow (μ : ℕ) (n : ℤ) :
    painleveSymmetryFactor μ n ^ (μ + 2) = 1 := by
  rw [painleveSymmetryFactor_apply, ← Complex.exp_nat_mul]
  have hden : ((μ : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (μ : ℝ) + 2).ne'
  rw [show ((μ + 2 : ℕ) : ℂ) * (-(2 * Real.pi * Complex.I * (n : ℂ)) / ((μ : ℂ) + 2)) =
    ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hden],
    Complex.exp_int_mul_two_pi_mul_I]
/-- Rotated Painlevé function $Y_n(x) = \zeta_{\mu, n} Y(\zeta_{\mu, n} x)$. -/
@[nolint defsWithUnderscore]
noncomputable def rotatedPainleveSol (μ : ℕ) (n : ℤ) (Y : ℂ → ℂ) (x : ℂ) : ℂ :=
  painleveSymmetryFactor μ n * Y (painleveSymmetryFactor μ n * x)
theorem rotatedPainleveSol_def (μ : ℕ) (n : ℤ) (Y : ℂ → ℂ) : rotatedPainleveSol μ n Y =
    fun x ↦ painleveSymmetryFactor μ n * Y (painleveSymmetryFactor μ n * x) := by rfl
@[simp] theorem rotatedPainleveSol_apply (μ : ℕ) (n : ℤ) (Y : ℂ → ℂ) (x : ℂ) :
    rotatedPainleveSol μ n Y x =
      painleveSymmetryFactor μ n * Y (painleveSymmetryFactor μ n * x) := by rfl
theorem IsComplexPainleveIIMuOn.rotated (μ : ℕ) (n : ℤ) {Y : ℂ → ℂ} {U : Set ℂ}
    (hY : IsComplexPainleveIIMuOn μ Y U) : IsComplexPainleveIIMuOn μ (rotatedPainleveSol μ n Y)
      {x : ℂ | painleveSymmetryFactor μ n * x ∈ U} := by
  rcases hY with ⟨hU, hdiff, hode⟩; set ζ := painleveSymmetryFactor μ n
  have hV : IsOpen {x : ℂ | ζ * x ∈ U} := hU.preimage (continuous_const.mul continuous_id)
  have hmul : ∀ x : ℂ, HasDerivAt (fun t : ℂ ↦ ζ * t) ζ x := fun x ↦ by
    simpa using (hasDerivAt_id x).const_mul ζ
  have hd1 : ∀ x, ζ * x ∈ U → HasDerivAt (rotatedPainleveSol μ n Y) (ζ ^ 2 * deriv Y (ζ * x)) x :=
    fun x hx ↦ ((HasDerivAt.comp x ((hdiff _ hx).differentiableAt (hU.mem_nhds hx)).hasDerivAt
      (hmul x)).const_mul ζ).congr_deriv (by ring)
  refine ⟨hV, fun x hx ↦ (hd1 x hx).differentiableAt.differentiableWithinAt, fun x hx ↦ ?_⟩
  have hd1_ev : deriv (rotatedPainleveSol μ n Y) =ᶠ[𝓝 x] fun t ↦ ζ ^ 2 * deriv Y (ζ * t) := by
    filter_upwards [hV.mem_nhds hx] with t ht using (hd1 t ht).deriv
  have hd2 : HasDerivAt (fun t ↦ ζ ^ 2 * deriv Y (ζ * t)) (ζ ^ 3 * deriv (deriv Y) (ζ * x)) x :=
    ((HasDerivAt.comp x (((hdiff.deriv hU) _ hx).differentiableAt (hU.mem_nhds hx)).hasDerivAt
      (hmul x)).const_mul (ζ ^ 2)).congr_deriv (by ring)
  rw [hd1_ev.deriv_eq, hd2.deriv, hode (ζ * x) hx,
    show ζ ^ 3 * (2 * Y (ζ * x) ^ 3 + (ζ * x) ^ μ * Y (ζ * x)) =
      2 * (ζ * Y (ζ * x)) ^ 3 + ζ ^ (μ + 2) * (x ^ μ * (ζ * Y (ζ * x))) by rw [mul_pow]; ring,
    painleveSymmetryFactor_pow μ n, one_mul, rotatedPainleveSol_apply]
/-- Exponent parameter $\alpha = (\mu + 2) / 2$ of the generalized Airy functions. -/
@[nolint defsWithUnderscore]
noncomputable def genAiryAlpha (μ : ℕ) : ℝ := ((μ : ℝ) + 2) / 2
theorem genAiryAlpha_def : genAiryAlpha = fun (μ : ℕ) ↦ ((μ : ℝ) + 2) / 2 := by rfl
@[simp] theorem genAiryAlpha_apply (μ : ℕ) : genAiryAlpha μ = ((μ : ℝ) + 2) / 2 := by rfl
theorem genAiryAlpha_pos (μ : ℕ) : 0 < genAiryAlpha μ := by rw [genAiryAlpha_apply]; positivity
theorem two_mul_genAiryAlpha (μ : ℕ) : 2 * genAiryAlpha μ = (μ : ℝ) + 2 := by
  rw [genAiryAlpha_apply]; ring
/-- Stretched Bessel argument $z = x^\alpha / \alpha$ for the generalized Airy functions. -/
@[nolint defsWithUnderscore]
noncomputable def genAiryArg (μ : ℕ) (x : ℝ) : ℝ := x ^ genAiryAlpha μ / genAiryAlpha μ
theorem genAiryArg_def (μ : ℕ) : genAiryArg μ = fun x ↦ x ^ genAiryAlpha μ / genAiryAlpha μ := by
  rfl
@[simp] theorem genAiryArg_apply (μ : ℕ) (x : ℝ) :
    genAiryArg μ x = x ^ genAiryAlpha μ / genAiryAlpha μ := by rfl
theorem genAiryArg_pos (μ : ℕ) {x : ℝ} (hx : 0 < x) : 0 < genAiryArg μ x :=
  div_pos (Real.rpow_pos_of_pos hx _) (genAiryAlpha_pos μ)
theorem tendsto_genAiryArg_atTop (μ : ℕ) : Tendsto (genAiryArg μ) atTop atTop :=
  (tendsto_rpow_atTop (genAiryAlpha_pos μ)).atTop_div_const (genAiryAlpha_pos μ)
/-- Bessel order $\nu = 1 / (\mu + 2) = 1 / (2 \alpha)$ of the generalized Airy functions. -/
@[nolint defsWithUnderscore]
noncomputable def genAiryOrder (μ : ℕ) : ℝ := 1 / ((μ : ℝ) + 2)
theorem genAiryOrder_def : genAiryOrder = fun (μ : ℕ) ↦ 1 / ((μ : ℝ) + 2) := by rfl
@[simp] theorem genAiryOrder_apply (μ : ℕ) : genAiryOrder μ = 1 / ((μ : ℝ) + 2) := by rfl
theorem one_div_two_mul_genAiryAlpha (μ : ℕ) : 1 / (2 * genAiryAlpha μ) = 1 / ((μ : ℝ) + 2) := by
  rw [two_mul_genAiryAlpha]
theorem genAiryOrder_eq_inv_two_mul_alpha (μ : ℕ) :
    genAiryOrder μ = 1 / (2 * genAiryAlpha μ) := by rw [genAiryOrder_apply, two_mul_genAiryAlpha]
theorem genAiryOrder_pos (μ : ℕ) : 0 < genAiryOrder μ := by rw [genAiryOrder_apply]; positivity
/-- Decaying generalized Airy function $f_\mu(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def genAiryF (μ : ℕ) (x : ℝ) : ℝ := Real.sqrt (2 * x / (Real.pi * genAiryAlpha μ)) *
    Real.besselK (1 / (2 * genAiryAlpha μ)) (x ^ genAiryAlpha μ / genAiryAlpha μ)
theorem genAiryF_def (μ : ℕ) : genAiryF μ = fun x ↦
    Real.sqrt (2 * x / (Real.pi * genAiryAlpha μ)) *
      Real.besselK (1 / (2 * genAiryAlpha μ)) (x ^ genAiryAlpha μ / genAiryAlpha μ) := by rfl
@[simp] theorem genAiryF_apply (μ : ℕ) (x : ℝ) : genAiryF μ x =
    Real.sqrt (2 * x / (Real.pi * genAiryAlpha μ)) *
      Real.besselK (1 / (2 * genAiryAlpha μ)) (x ^ genAiryAlpha μ / genAiryAlpha μ) := by rfl
/-- Growing generalized Airy function $g_\mu(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def genAiryG (μ : ℕ) (x : ℝ) : ℝ := Real.sqrt (2 * Real.pi * x / genAiryAlpha μ) *
    Real.besselI (1 / (2 * genAiryAlpha μ)) (x ^ genAiryAlpha μ / genAiryAlpha μ)
theorem genAiryG_def (μ : ℕ) : genAiryG μ = fun x ↦ Real.sqrt (2 * Real.pi * x / genAiryAlpha μ) *
    Real.besselI (1 / (2 * genAiryAlpha μ)) (x ^ genAiryAlpha μ / genAiryAlpha μ) := by rfl
@[simp] theorem genAiryG_apply (μ : ℕ) (x : ℝ) : genAiryG μ x =
    Real.sqrt (2 * Real.pi * x / genAiryAlpha μ) *
      Real.besselI (1 / (2 * genAiryAlpha μ)) (x ^ genAiryAlpha μ / genAiryAlpha μ) := by rfl
private lemma hasDerivAt_genAiryArg (μ : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (genAiryArg μ) (x ^ (genAiryAlpha μ - 1)) x :=
  ((Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := genAiryAlpha μ)).div_const _).congr_deriv
    (mul_div_cancel_left₀ _ (genAiryAlpha_pos μ).ne')
private lemma contDiffOn_genAiryArg (μ : ℕ) : ContDiffOn ℝ ∞ (genAiryArg μ) (Set.Ioi 0) :=
  (ContDiffOn.rpow_const_of_ne contDiffOn_id (fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')).div_const _
private lemma contDiffOn_besselI_Ioi (ν : ℝ) : ContDiffOn ℝ ∞ (Real.besselI ν) (Set.Ioi 0) :=
  ContDiffOn.congr (fun x hx ↦ (Complex.reCLM.contDiff.contDiffAt.comp x
    ((((Complex.analyticAt_besselI (ν : ℂ) (Or.inl (by simpa using Set.mem_Ioi.mp hx))).contDiffAt
      |>.of_le le_top).restrict_scalars ℝ).comp x
        Complex.ofRealCLM.contDiff.contDiffAt)).contDiffWithinAt)
    (fun x _ ↦ (Complex.besselI_ofReal_re ν x).symm)
private lemma genAiryF_eq_const_mul (μ : ℕ) (x : ℝ) : genAiryF μ x =
    Real.sqrt (2 / (Real.pi * genAiryAlpha μ)) *
      (Real.sqrt x * Real.besselK (genAiryOrder μ) (genAiryArg μ x)) := by
  have := genAiryAlpha_pos μ; have := Real.pi_pos
  rw [genAiryF_apply, genAiryArg_apply, genAiryOrder_eq_inv_two_mul_alpha,
    show 2 * x / (Real.pi * genAiryAlpha μ) = (2 / (Real.pi * genAiryAlpha μ)) * x by ring,
    Real.sqrt_mul (by positivity), mul_assoc]
private lemma genAiryG_eq_const_mul (μ : ℕ) (x : ℝ) : genAiryG μ x =
    Real.sqrt (2 * Real.pi / genAiryAlpha μ) *
      (Real.sqrt x * Real.besselI (genAiryOrder μ) (genAiryArg μ x)) := by
  have := genAiryAlpha_pos μ; have := Real.pi_pos
  rw [genAiryG_apply, genAiryArg_apply, genAiryOrder_eq_inv_two_mul_alpha,
    show 2 * Real.pi * x / genAiryAlpha μ = (2 * Real.pi / genAiryAlpha μ) * x by ring,
    Real.sqrt_mul (by positivity), mul_assoc]
private lemma hasDerivAt_genAiry_aux (μ : ℕ) {B B₁ : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (s : ℝ)
    (hB : HasDerivAt B (s * B₁ (genAiryArg μ x) - genAiryOrder μ / genAiryArg μ x *
      B (genAiryArg μ x)) (genAiryArg μ x)) :
    HasDerivAt (fun t ↦ Real.sqrt t * B (genAiryArg μ t))
      (s * (Real.sqrt x * x ^ (genAiryAlpha μ - 1) * B₁ (genAiryArg μ x))) x := by
  have hα := genAiryAlpha_pos μ
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
    simpa [one_div] using Real.hasDerivAt_sqrt hx.ne'
  refine (hsq.mul (HasDerivAt.comp x hB (hasDerivAt_genAiryArg μ hx))).congr_deriv ?_
  dsimp only [Function.comp_apply]
  have hcan : B (genAiryArg μ x) / (2 * Real.sqrt x) - Real.sqrt x * x ^ (genAiryAlpha μ - 1) *
      (genAiryOrder μ / genAiryArg μ x * B (genAiryArg μ x)) = 0 := by
    rw [genAiryOrder_eq_inv_two_mul_alpha, genAiryArg_apply, show x ^ genAiryAlpha μ =
      x * x ^ (genAiryAlpha μ - 1) by
        conv_lhs => rw [show genAiryAlpha μ = 1 + (genAiryAlpha μ - 1) by ring]
        rw [Real.rpow_add hx, Real.rpow_one]]
    field_simp [(Real.sqrt_pos.mpr hx).ne', hx.ne', hα.ne',
      (Real.rpow_pos_of_pos hx (genAiryAlpha μ - 1)).ne']
    rw [Real.sq_sqrt hx.le]; ring
  linear_combination hcan
theorem contDiffOn_genAiryF (μ : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (genAiryF μ) (Set.Ioi 0) := by
  have hsq : ContDiffOn ℝ ∞ (fun x ↦ Real.sqrt (2 * x / (Real.pi * genAiryAlpha μ)))
      (Set.Ioi 0) := ContDiffOn.sqrt ((contDiffOn_const.mul contDiffOn_id).div_const _) fun _ hx ↦
    by have := genAiryAlpha_pos μ; have := Set.mem_Ioi.mp hx; have := Real.pi_pos; positivity
  exact hsq.mul ((Real.contDiffOn_besselK_Ioi _).comp (contDiffOn_genAiryArg μ)
    (fun _ hx ↦ Set.mem_Ioi.mpr (genAiryArg_pos μ (Set.mem_Ioi.mp hx))))
theorem contDiffOn_genAiryG (μ : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (genAiryG μ) (Set.Ioi 0) := by
  have hsq : ContDiffOn ℝ ∞ (fun x ↦ Real.sqrt (2 * Real.pi * x / genAiryAlpha μ)) (Set.Ioi 0) :=
    ContDiffOn.sqrt ((contDiffOn_const.mul contDiffOn_id).div_const _) fun _ hx ↦ by
      have := genAiryAlpha_pos μ; have := Set.mem_Ioi.mp hx; have := Real.pi_pos; positivity
  exact hsq.mul ((contDiffOn_besselI_Ioi _).comp (contDiffOn_genAiryArg μ)
    (fun _ hx ↦ Set.mem_Ioi.mpr (genAiryArg_pos μ (Set.mem_Ioi.mp hx))))
theorem differentiableAt_genAiryF (μ : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (genAiryF μ) x :=
  ((contDiffOn_genAiryF μ).contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)
theorem differentiableAt_deriv_genAiryF (μ : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (deriv (genAiryF μ)) x :=
  (((contDiffOn_genAiryF μ).deriv_of_isOpen isOpen_Ioi (m := 1) (by simp)).contDiffAt
    (isOpen_Ioi.mem_nhds hx)).differentiableAt (by decide)
theorem differentiableAt_genAiryG (μ : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (genAiryG μ) x :=
  ((contDiffOn_genAiryG μ).contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)
theorem differentiableAt_deriv_genAiryG (μ : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (deriv (genAiryG μ)) x :=
  (((contDiffOn_genAiryG μ).deriv_of_isOpen isOpen_Ioi (m := 1) (by simp)).contDiffAt
    (isOpen_Ioi.mem_nhds hx)).differentiableAt (by decide)
theorem genAiryF_pos (μ : ℕ) {x : ℝ} (hx : 0 < x) : 0 < genAiryF μ x := by
  have := genAiryAlpha_pos μ; have := Real.pi_pos
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.besselK_pos _ (genAiryArg_pos μ hx))
theorem genAiryG_pos (μ : ℕ) {x : ℝ} (hx : 0 < x) : 0 < genAiryG μ x := by
  have := genAiryAlpha_pos μ; have := Real.pi_pos
  exact mul_pos (Real.sqrt_pos.mpr (by positivity))
    (Real.besselI_pos (by linarith [show 0 < 1 / (2 * genAiryAlpha μ) by positivity])
      (genAiryArg_pos μ hx))
theorem deriv_genAiryF_eq (μ : ℕ) {x : ℝ} (hx : 0 < x) : deriv (genAiryF μ) x =
    -Real.sqrt (2 / (Real.pi * genAiryAlpha μ)) * (Real.sqrt x * x ^ (genAiryAlpha μ - 1) *
      Real.besselK (genAiryOrder μ - 1) (genAiryArg μ x)) := by
  set ν := genAiryOrder μ; set z := genAiryArg μ x; have hz : 0 < z := genAiryArg_pos μ hx
  have hK : HasDerivAt (Real.besselK ν) ((-1) * Real.besselK (ν - 1) z - ν / z * Real.besselK ν z)
      z := (((Real.contDiffOn_besselK_Ioi ν).contDiffAt (isOpen_Ioi.mem_nhds hz)).differentiableAt
      (by simp)).hasDerivAt.congr_deriv <| by
    have h1 := Real.deriv_besselK ν hz; have h2 := Real.besselK_add_one_sub_besselK_sub_one ν hz
    field_simp [hz.ne'] at h1 h2 ⊢; linarith
  rw [funext (genAiryF_eq_const_mul μ), ((hasDerivAt_genAiry_aux μ hx (-1) hK).const_mul _).deriv]
  ring
theorem deriv_genAiryG_eq (μ : ℕ) {x : ℝ} (hx : 0 < x) : deriv (genAiryG μ) x =
    Real.sqrt (2 * Real.pi / genAiryAlpha μ) * (Real.sqrt x * x ^ (genAiryAlpha μ - 1) *
      Real.besselI (genAiryOrder μ - 1) (genAiryArg μ x)) := by
  set ν := genAiryOrder μ; set z := genAiryArg μ x; have hz : 0 < z := genAiryArg_pos μ hx
  have hI : HasDerivAt (Real.besselI ν) (1 * Real.besselI (ν - 1) z - ν / z * Real.besselI ν z)
      z := (Real.hasDerivAt_besselI ν hz.ne').congr_deriv <| by
    have h2 := Real.besselI_sub_besselI ν hz.ne'; field_simp [hz.ne'] at h2 ⊢; linarith
  rw [funext (genAiryG_eq_const_mul μ), ((hasDerivAt_genAiry_aux μ hx 1 hI).const_mul _).deriv]
  ring
theorem deriv_genAiryF_neg (μ : ℕ) {x : ℝ} (hx : 0 < x) : deriv (genAiryF μ) x < 0 := by
  rw [deriv_genAiryF_eq μ hx, neg_mul]; have := genAiryAlpha_pos μ; have := Real.pi_pos
  exact neg_lt_zero.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity))
    (mul_pos (mul_pos (Real.sqrt_pos.mpr hx) (Real.rpow_pos_of_pos hx _))
      (Real.besselK_pos _ (genAiryArg_pos μ hx))))
theorem deriv_genAiryG_pos (μ : ℕ) {x : ℝ} (hx : 0 < x) : 0 < deriv (genAiryG μ) x := by
  rw [deriv_genAiryG_eq μ hx]; have := genAiryAlpha_pos μ; have := Real.pi_pos
  exact mul_pos (Real.sqrt_pos.mpr (by positivity))
    (mul_pos (mul_pos (Real.sqrt_pos.mpr hx) (Real.rpow_pos_of_pos hx _))
      (Real.besselI_pos (by linarith [genAiryOrder_pos μ]) (genAiryArg_pos μ hx)))
private lemma hasDerivAt_genAiry_second_aux (μ : ℕ) {B B₁ : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (s : ℝ)
    (hB₁ : HasDerivAt B₁ (s * B (genAiryArg μ x) + (genAiryOrder μ - 1) / genAiryArg μ x *
      B₁ (genAiryArg μ x)) (genAiryArg μ x)) :
    HasDerivAt (fun t ↦ Real.sqrt t * t ^ (genAiryAlpha μ - 1) * B₁ (genAiryArg μ t))
      (s * (x ^ μ * (Real.sqrt x * B (genAiryArg μ x)))) x := by
  set α := genAiryAlpha μ; have hz := genAiryArg_pos μ hx; have hα := genAiryAlpha_pos μ
  have hev : (fun t ↦ t ^ (α - 1 / 2) * B₁ (genAiryArg μ t)) =ᶠ[𝓝 x]
      (fun t ↦ Real.sqrt t * t ^ (α - 1) * B₁ (genAiryArg μ t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht, show (1 : ℝ) / 2 + (α - 1) = α - 1 / 2 by ring]
  have hr : HasDerivAt (fun t : ℝ ↦ t ^ (α - 1 / 2)) ((α - 1 / 2) * x ^ (α - 3 / 2)) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := α - 1 / 2)).congr_deriv
      (by rw [show α - 1 / 2 - 1 = α - 3 / 2 by ring])
  have hprod : x ^ (α - 1 / 2) * x ^ (α - 1) = x ^ (α - 3 / 2) * (α * genAiryArg μ x) := by
    rw [genAiryArg_apply, mul_div_cancel₀ _ hα.ne', ← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1; ring
  have hpow : x ^ (α - 3 / 2) * (α * genAiryArg μ x) = x ^ μ * Real.sqrt x := by
    rw [genAiryArg_apply, mul_div_cancel₀ _ hα.ne', ← Real.rpow_add hx, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_add hx]; congr 1; dsimp only [α]
    rw [genAiryAlpha_apply]; ring
  have hmid : (α - 1 / 2) * B₁ (genAiryArg μ x) + α * genAiryArg μ x *
      (s * B (genAiryArg μ x) + (genAiryOrder μ - 1) / genAiryArg μ x * B₁ (genAiryArg μ x)) =
      s * (α * genAiryArg μ x) * B (genAiryArg μ x) := by
    rw [genAiryOrder_eq_inv_two_mul_alpha]; field_simp [hz.ne', hα.ne']; ring
  refine ((hr.mul (HasDerivAt.comp x hB₁ (hasDerivAt_genAiryArg μ hx))).congr_of_eventuallyEq
    hev.symm).congr_deriv ?_
  dsimp only [Function.comp_apply]
  have h1 : (α - 1 / 2) * x ^ (α - 3 / 2) * B₁ (genAiryArg μ x) + x ^ (α - 1 / 2) *
      ((s * B (genAiryArg μ x) + (genAiryOrder μ - 1) / genAiryArg μ x * B₁ (genAiryArg μ x)) *
        x ^ (α - 1)) = x ^ (α - 3 / 2) * ((α - 1 / 2) * B₁ (genAiryArg μ x) + α * genAiryArg μ x *
          (s * B (genAiryArg μ x) + (genAiryOrder μ - 1) / genAiryArg μ x *
            B₁ (genAiryArg μ x))) := by
    linear_combination (s * B (genAiryArg μ x) +
      (genAiryOrder μ - 1) / genAiryArg μ x * B₁ (genAiryArg μ x)) * hprod
  rw [h1, hmid, ← mul_assoc, show x ^ (α - 3 / 2) * (s * (α * genAiryArg μ x)) =
    s * (x ^ (α - 3 / 2) * (α * genAiryArg μ x)) by ring, hpow]; ring
theorem deriv_deriv_genAiryF (μ : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (genAiryF μ)) x = x ^ μ * genAiryF μ x := by
  have hz := genAiryArg_pos μ hx
  have hd1_ev : deriv (genAiryF μ) =ᶠ[𝓝 x] fun t ↦ -Real.sqrt (2 / (Real.pi * genAiryAlpha μ)) *
      (Real.sqrt t * t ^ (genAiryAlpha μ - 1) *
        Real.besselK (genAiryOrder μ - 1) (genAiryArg μ t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht using deriv_genAiryF_eq μ ht
  have hK : HasDerivAt (Real.besselK (genAiryOrder μ - 1)) ((-1) * Real.besselK (genAiryOrder μ)
      (genAiryArg μ x) + (genAiryOrder μ - 1) / genAiryArg μ x *
      Real.besselK (genAiryOrder μ - 1) (genAiryArg μ x)) (genAiryArg μ x) :=
    (((Real.contDiffOn_besselK_Ioi _).contDiffAt (isOpen_Ioi.mem_nhds hz)).differentiableAt
      (by simp)).hasDerivAt.congr_deriv <| by
        rw [Real.deriv_besselK (genAiryOrder μ - 1) hz, sub_add_cancel]; ring
  rw [hd1_ev.deriv_eq, ((hasDerivAt_genAiry_second_aux μ hx (-1) hK).const_mul _).deriv,
    genAiryF_eq_const_mul μ x]; ring
theorem deriv_deriv_genAiryG (μ : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (genAiryG μ)) x = x ^ μ * genAiryG μ x := by
  have hz := genAiryArg_pos μ hx
  have hd1_ev : deriv (genAiryG μ) =ᶠ[𝓝 x] fun t ↦ Real.sqrt (2 * Real.pi / genAiryAlpha μ) *
      (Real.sqrt t * t ^ (genAiryAlpha μ - 1) *
        Real.besselI (genAiryOrder μ - 1) (genAiryArg μ t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht using deriv_genAiryG_eq μ ht
  have hI := (Real.hasDerivAt_besselI (genAiryOrder μ - 1) hz.ne').congr_deriv
    (by rw [sub_add_cancel]; ring : _ = 1 * Real.besselI (genAiryOrder μ) (genAiryArg μ x) +
      (genAiryOrder μ - 1) / genAiryArg μ x * Real.besselI (genAiryOrder μ - 1) (genAiryArg μ x))
  rw [hd1_ev.deriv_eq, ((hasDerivAt_genAiry_second_aux μ hx 1 hI).const_mul _).deriv,
    genAiryG_eq_const_mul μ x]; ring
theorem wronskian_genAiryF_genAiryG (μ : ℕ) {x : ℝ} (hx : 0 < x) :
    genAiryF μ x * deriv (genAiryG μ) x - deriv (genAiryF μ) x * genAiryG μ x = 2 := by
  set α := genAiryAlpha μ; set ν := genAiryOrder μ; set z := genAiryArg μ x
  have hα : 0 < α := genAiryAlpha_pos μ; have hz : 0 < z := genAiryArg_pos μ hx
  have hpi := Real.pi_pos
  rw [genAiryF_eq_const_mul μ x, genAiryG_eq_const_mul μ x, deriv_genAiryF_eq μ hx,
    deriv_genAiryG_eq μ hx]
  have hc : Real.sqrt (2 / (Real.pi * α)) * Real.sqrt (2 * Real.pi / α) = 2 / α := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 / (Real.pi * α) * (2 * Real.pi / α) = (2 / α) ^ 2 by field_simp [hpi.ne', hα.ne'],
      Real.sqrt_sq (by positivity)]
  have hxr : (Real.sqrt x * Real.sqrt x) * x ^ (α - 1) = α * z := by
    rw [Real.mul_self_sqrt hx.le]; change x * x ^ (α - 1) = α * (x ^ α / α)
    rw [← show x ^ α = x * x ^ (α - 1) by
      conv_lhs => rw [show α = 1 + (α - 1) by ring]
      rw [Real.rpow_add hx, Real.rpow_one]]; field_simp [hα.ne']
  have hKI : Real.besselK ν z * Real.besselI (ν - 1) z +
      Real.besselK (ν - 1) z * Real.besselI ν z = 1 / z := by
    have hw := Real.besselI_mul_besselK_add_one_add (ν - 1) hz
    rw [sub_add_cancel] at hw; linarith
  rw [show (Real.sqrt (2 / (Real.pi * α)) * (Real.sqrt x * Real.besselK ν z)) *
      (Real.sqrt (2 * Real.pi / α) * (Real.sqrt x * x ^ (α - 1) * Real.besselI (ν - 1) z)) -
      (-Real.sqrt (2 / (Real.pi * α)) * (Real.sqrt x * x ^ (α - 1) * Real.besselK (ν - 1) z)) *
      (Real.sqrt (2 * Real.pi / α) * (Real.sqrt x * Real.besselI ν z)) =
      (Real.sqrt (2 / (Real.pi * α)) * Real.sqrt (2 * Real.pi / α)) *
        ((Real.sqrt x * Real.sqrt x) * x ^ (α - 1)) * (Real.besselK ν z * Real.besselI (ν - 1) z +
          Real.besselK (ν - 1) z * Real.besselI ν z) by ring, hc, hxr, hKI]
  field_simp [hα.ne', hz.ne']
theorem genAiryF_one_eq_airyAi {x : ℝ} (hx : 0 < x) :
    genAiryF 1 x = 2 * Real.sqrt Real.pi * Real.airyAi x := by
  have hpi := Real.pi_pos
  rw [genAiryF_apply, show genAiryAlpha 1 = 3 / 2 by rw [genAiryAlpha_apply]; norm_num,
    Real.airyAi_eq_besselK hx]
  have hpref : Real.sqrt (2 * x / (Real.pi * (3 / 2))) =
      2 * Real.sqrt Real.pi * ((1 / Real.pi) * Real.sqrt (x / 3)) := by
    rw [show 2 * x / (Real.pi * (3 / 2)) = (4 / Real.pi) * (x / 3) by field_simp [hpi.ne']; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num) Real.pi,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp [hpi.ne', (Real.sqrt_pos.mpr hpi).ne']; rw [Real.sq_sqrt hpi.le]
  rw [show (1 : ℝ) / (2 * (3 / 2)) = 1 / 3 by norm_num,
    show x ^ (3 / 2 : ℝ) / (3 / 2 : ℝ) = 2 / 3 * x ^ (3 / 2 : ℝ) by ring, hpref, mul_assoc]
private lemma sqrt_two_mul_genAiryArg_div_pi (μ : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.sqrt (2 * genAiryArg μ x / Real.pi) =
      Real.sqrt (2 * x / (Real.pi * genAiryAlpha μ)) / x ^ (-(μ : ℝ) / 4) := by
  have hr_pos : 0 < x ^ (-(μ : ℝ) / 4) := Real.rpow_pos_of_pos hx _
  have := genAiryArg_pos μ hx; have := Real.pi_pos
  have hmul : genAiryArg μ x * x ^ (-(μ : ℝ) / 2) = x / genAiryAlpha μ := by
    rw [genAiryArg_apply, div_mul_eq_mul_div, ← Real.rpow_add hx,
      show genAiryAlpha μ + -(μ : ℝ) / 2 = 1 by rw [genAiryAlpha_apply]; ring, Real.rpow_one]
  rw [eq_div_iff hr_pos.ne', show x ^ (-(μ : ℝ) / 4) = Real.sqrt (x ^ (-(μ : ℝ) / 2)) by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; congr 1; ring, ← Real.sqrt_mul (by positivity)]
  congr 1; linear_combination (2 / Real.pi) * hmul
theorem tendsto_genAiryF_div_atTop (μ : ℕ) : Tendsto (fun x : ℝ ↦ genAiryF μ x /
      (x ^ (-(μ : ℝ) / 4) * Real.exp (-(2 / ((μ : ℝ) + 2)) * x ^ (((μ : ℝ) + 2) / 2))))
      atTop (𝓝 1) := by
  refine ((Real.tendsto_sqrt_mul_exp_mul_besselK (1 / (2 * genAiryAlpha μ))).comp
    (tendsto_genAiryArg_atTop μ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; dsimp only [Function.comp_apply]
  have hden : (μ : ℝ) + 2 ≠ 0 := by positivity
  rw [genAiryF_apply, ← genAiryArg_apply, show -(2 / ((μ : ℝ) + 2)) * x ^ (((μ : ℝ) + 2) / 2) =
    -genAiryArg μ x by rw [genAiryArg_apply, genAiryAlpha_apply]; field_simp [hden], Real.exp_neg,
    sqrt_two_mul_genAiryArg_div_pi μ hx]
  field_simp [(Real.rpow_pos_of_pos hx (-(μ : ℝ) / 4)).ne', (Real.exp_pos _).ne']
theorem tendsto_neg_deriv_genAiryF_div_atTop (μ : ℕ) :
    Tendsto (fun x : ℝ ↦ -deriv (genAiryF μ) x /
      (x ^ ((μ : ℝ) / 4) * Real.exp (-(2 / ((μ : ℝ) + 2)) * x ^ (((μ : ℝ) + 2) / 2))))
      atTop (𝓝 1) := by
  refine ((Real.tendsto_sqrt_mul_exp_mul_besselK (genAiryOrder μ - 1)).comp
    (tendsto_genAiryArg_atTop μ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; dsimp only [Function.comp_apply]
  have := genAiryAlpha_pos μ; have := Real.pi_pos; have hden : (μ : ℝ) + 2 ≠ 0 := by positivity
  have hsq : Real.sqrt (2 * x / (Real.pi * genAiryAlpha μ)) =
      Real.sqrt (2 / (Real.pi * genAiryAlpha μ)) * Real.sqrt x := by
    rw [show 2 * x / (Real.pi * genAiryAlpha μ) = (2 / (Real.pi * genAiryAlpha μ)) * x by ring,
      Real.sqrt_mul (by positivity)]
  have hr : x ^ (genAiryAlpha μ - 1) * x ^ (-(μ : ℝ) / 4) = x ^ ((μ : ℝ) / 4) := by
    rw [← Real.rpow_add hx]; congr 1; rw [genAiryAlpha_apply]; ring
  rw [deriv_genAiryF_eq μ hx, show -(2 / ((μ : ℝ) + 2)) * x ^ (((μ : ℝ) + 2) / 2) =
    -genAiryArg μ x by rw [genAiryArg_apply, genAiryAlpha_apply]; field_simp [hden], Real.exp_neg,
    sqrt_two_mul_genAiryArg_div_pi μ hx, hsq, ← hr]
  field_simp [(Real.rpow_pos_of_pos hx (-(μ : ℝ) / 4)).ne',
    (Real.rpow_pos_of_pos hx (genAiryAlpha μ - 1)).ne', (Real.exp_pos _).ne']
theorem tendsto_genAiryG_div_atTop (μ : ℕ) : Tendsto (fun x : ℝ ↦ genAiryG μ x /
      (x ^ (-(μ : ℝ) / 4) * Real.exp ((2 / ((μ : ℝ) + 2)) * x ^ (((μ : ℝ) + 2) / 2))))
      atTop (𝓝 1) := by
  refine ((Real.tendsto_sqrt_mul_exp_neg_mul_besselI (1 / (2 * genAiryAlpha μ))).comp
    (tendsto_genAiryArg_atTop μ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; dsimp only [Function.comp_apply]
  have hα := genAiryAlpha_pos μ; have hpi := Real.pi_pos; have := genAiryArg_pos μ hx
  have hden : (μ : ℝ) + 2 ≠ 0 := by positivity
  have hmul : Real.pi * Real.sqrt (2 * x / (Real.pi * genAiryAlpha μ)) =
      Real.sqrt (2 * Real.pi * x / genAiryAlpha μ) := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq hpi.le]
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hpi.ne', hα.ne']
  have hsq : Real.sqrt (2 * Real.pi * genAiryArg μ x) =
      Real.sqrt (2 * Real.pi * x / genAiryAlpha μ) / x ^ (-(μ : ℝ) / 4) := by
    rw [show 2 * Real.pi * genAiryArg μ x = Real.pi ^ 2 * (2 * genAiryArg μ x / Real.pi) by
      field_simp [hpi.ne'], Real.sqrt_mul (by positivity), Real.sqrt_sq hpi.le,
      sqrt_two_mul_genAiryArg_div_pi μ hx, ← mul_div_assoc, hmul]
  rw [genAiryG_apply, ← genAiryArg_apply, show (2 / ((μ : ℝ) + 2)) * x ^ (((μ : ℝ) + 2) / 2) =
    genAiryArg μ x by rw [genAiryArg_apply, genAiryAlpha_apply]; field_simp [hden], Real.exp_neg,
    hsq]
  field_simp [(Real.rpow_pos_of_pos hx (-(μ : ℝ) / 4)).ne', (Real.exp_pos _).ne']
/-- Rotated complex power branch holomorphic on $\Sigma(\theta_0, \pi)$. -/
@[nolint defsWithUnderscore]
noncomputable def sectorBranchPow (θ₀ α : ℝ) (x : ℂ) : ℂ :=
  Complex.exp (((α * θ₀ : ℝ) : ℂ) * Complex.I) *
    (x * Complex.exp (-((θ₀ : ℂ) * Complex.I))) ^ (α : ℂ)
theorem sectorBranchPow_def (θ₀ α : ℝ) : sectorBranchPow θ₀ α = fun x ↦
    Complex.exp (((α * θ₀ : ℝ) : ℂ) * Complex.I) *
      (x * Complex.exp (-((θ₀ : ℂ) * Complex.I))) ^ (α : ℂ) := by rfl
@[simp] theorem sectorBranchPow_apply (θ₀ α : ℝ) (x : ℂ) : sectorBranchPow θ₀ α x =
    Complex.exp (((α * θ₀ : ℝ) : ℂ) * Complex.I) *
      (x * Complex.exp (-((θ₀ : ℂ) * Complex.I))) ^ (α : ℂ) := by rfl
theorem sectorBranchPow_zero_left (α : ℝ) (x : ℂ) :
    sectorBranchPow 0 α x = x ^ (α : ℂ) := by simp [sectorBranchPow_apply]
theorem norm_sectorBranchPow_of_ne_zero (θ₀ α : ℝ) {x : ℂ} (hx : x ≠ 0) :
    ‖sectorBranchPow θ₀ α x‖ = ‖x‖ ^ α := by
  rw [sectorBranchPow_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_cpow_of_ne_zero (mul_ne_zero hx (Complex.exp_ne_zero _))]
  have he : ‖Complex.exp (-((θ₀ : ℂ) * Complex.I))‖ = 1 := by
    rw [show -((θ₀ : ℂ) * Complex.I) = ((-θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  simp [he]
theorem sectorBranchPow_ne_zero (θ₀ α : ℝ) {x : ℂ} (hx : x ≠ 0) : sectorBranchPow θ₀ α x ≠ 0 :=
  norm_pos_iff.mp <| by
    rw [norm_sectorBranchPow_of_ne_zero θ₀ α hx]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _
theorem hasDerivAt_sectorBranchPow {θ₀ : ℝ} (α : ℝ) {x : ℂ}
    (hx : x ∈ Complex.rotatedOpenSector θ₀ Real.pi) :
    HasDerivAt (sectorBranchPow θ₀ α) ((α : ℂ) * sectorBranchPow θ₀ (α - 1) x) x := by
  have hslit := Complex.openSector_subset_slitPlane le_rfl
    (by simpa only [neg_mul] using Complex.mul_exp_neg_mem_openSector_iff.mpr hx)
  have hlin : HasDerivAt (fun w : ℂ ↦ w * Complex.exp (-((θ₀ : ℂ) * Complex.I)))
      (Complex.exp (-((θ₀ : ℂ) * Complex.I))) x := by
    simpa only [one_mul] using
      (hasDerivAt_id' x).mul_const (Complex.exp (-((θ₀ : ℂ) * Complex.I)))
  refine ((hlin.cpow_const hslit).const_mul _).congr_deriv ?_
  rw [sectorBranchPow_apply, show (α : ℂ) - 1 = ((α - 1 : ℝ) : ℂ) by push_cast; ring]
  have hexp : Complex.exp (((α * θ₀ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-((θ₀ : ℂ) * Complex.I)) =
      Complex.exp ((((α - 1) * θ₀ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination (α : ℂ) * (x * Complex.exp (-((θ₀ : ℂ) * Complex.I))) ^ ((α - 1 : ℝ) : ℂ) *
    hexp
theorem differentiableOn_sectorBranchPow (θ₀ α : ℝ) :
    DifferentiableOn ℂ (sectorBranchPow θ₀ α) (Complex.rotatedOpenSector θ₀ Real.pi) :=
  fun _ hx ↦ (hasDerivAt_sectorBranchPow α hx).differentiableAt.differentiableWithinAt
theorem sq_sectorBranchPow_div_two (θ₀ : ℝ) (μ : ℕ) (x : ℂ) :
    sectorBranchPow θ₀ ((μ : ℝ) / 2) x ^ 2 = x ^ μ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne μ 0 with rfl | hμ
    · simp [sectorBranchPow_apply]
    · have hμ2 : (((μ : ℝ) / 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast div_ne_zero (Nat.cast_ne_zero.mpr hμ) two_ne_zero
      rw [sectorBranchPow_apply, zero_mul, Complex.zero_cpow hμ2, mul_zero, zero_pow two_ne_zero,
        zero_pow hμ]
  · set w : ℂ := x * Complex.exp (-((θ₀ : ℂ) * Complex.I))
    have hw : w ≠ 0 := mul_ne_zero hx (Complex.exp_ne_zero _)
    have hw_sq : (w ^ (((μ : ℝ) / 2 : ℝ) : ℂ)) ^ 2 = w ^ μ := by
      rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul,
        show ((2 : ℕ) : ℂ) * (Complex.log w * (((μ : ℝ) / 2 : ℝ) : ℂ)) =
          Complex.log w * (μ : ℂ) by push_cast; ring,
        ← Complex.cpow_def_of_ne_zero hw, Complex.cpow_natCast]
    have he_sq : Complex.exp ((((μ : ℝ) / 2 * θ₀ : ℝ) : ℂ) * Complex.I) ^ 2 *
        Complex.exp (-((θ₀ : ℂ) * Complex.I)) ^ μ = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
        show ((2 : ℕ) : ℂ) * ((((μ : ℝ) / 2 * θ₀ : ℝ) : ℂ) * Complex.I) +
          (μ : ℂ) * -((θ₀ : ℂ) * Complex.I) = 0 by push_cast; ring, Complex.exp_zero]
    rw [sectorBranchPow_apply, mul_pow, hw_sq]; dsimp only [w]; rw [mul_pow]
    linear_combination x ^ μ * he_sq
/-- Boutroux independent variable $z = \frac{2}{\mu + 2} x^{(\mu + 2) / 2}_{\theta_0}$. -/
@[nolint defsWithUnderscore]
noncomputable def boutrouxZ (θ₀ : ℝ) (μ : ℕ) (x : ℂ) : ℂ :=
  (2 / ((μ : ℂ) + 2)) * sectorBranchPow θ₀ (((μ : ℝ) + 2) / 2) x
theorem boutrouxZ_def (θ₀ : ℝ) (μ : ℕ) : boutrouxZ θ₀ μ = fun x ↦
    (2 / ((μ : ℂ) + 2)) * sectorBranchPow θ₀ (((μ : ℝ) + 2) / 2) x := by rfl
@[simp] theorem boutrouxZ_apply (θ₀ : ℝ) (μ : ℕ) (x : ℂ) : boutrouxZ θ₀ μ x =
    (2 / ((μ : ℂ) + 2)) * sectorBranchPow θ₀ (((μ : ℝ) + 2) / 2) x := by rfl
theorem hasDerivAt_boutrouxZ {θ₀ : ℝ} (μ : ℕ) {x : ℂ}
    (hx : x ∈ Complex.rotatedOpenSector θ₀ Real.pi) :
    HasDerivAt (boutrouxZ θ₀ μ) (sectorBranchPow θ₀ ((μ : ℝ) / 2) x) x := by
  refine ((hasDerivAt_sectorBranchPow (((μ : ℝ) + 2) / 2) hx).const_mul _).congr_deriv ?_
  have hden : ((μ : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (μ : ℝ) + 2).ne'
  rw [show ((μ : ℝ) + 2) / 2 - 1 = (μ : ℝ) / 2 by ring, ← mul_assoc,
    show (2 / ((μ : ℂ) + 2)) * ((((μ : ℝ) + 2) / 2 : ℝ) : ℂ) = 1 by push_cast; field_simp [hden],
    one_mul]
/-- Forward Boutroux transformation $y(x) = x^{\mu/2}_{\theta_0} u(z(x))$. -/
@[nolint defsWithUnderscore]
noncomputable def boutrouxYFromU (θ₀ : ℝ) (μ : ℕ) (u : ℂ → ℂ) (x : ℂ) : ℂ :=
  sectorBranchPow θ₀ ((μ : ℝ) / 2) x * u (boutrouxZ θ₀ μ x)
theorem boutrouxYFromU_def (θ₀ : ℝ) (μ : ℕ) (u : ℂ → ℂ) : boutrouxYFromU θ₀ μ u =
    fun x ↦ sectorBranchPow θ₀ ((μ : ℝ) / 2) x * u (boutrouxZ θ₀ μ x) := by rfl
@[simp] theorem boutrouxYFromU_apply (θ₀ : ℝ) (μ : ℕ) (u : ℂ → ℂ) (x : ℂ) :
    boutrouxYFromU θ₀ μ u x = sectorBranchPow θ₀ ((μ : ℝ) / 2) x * u (boutrouxZ θ₀ μ x) := by rfl
/-- Inverse Boutroux transformation recovering $u(z)$ from $y(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def boutrouxUFromY (θ₀ : ℝ) (μ : ℕ) (y : ℂ → ℂ) (z : ℂ) : ℂ :=
  let x := sectorBranchPow (((μ : ℝ) + 2) / 2 * θ₀) (2 / ((μ : ℝ) + 2)) ((((μ : ℂ) + 2) / 2) * z)
  y x / sectorBranchPow θ₀ ((μ : ℝ) / 2) x
theorem boutrouxUFromY_def (θ₀ : ℝ) (μ : ℕ) (y : ℂ → ℂ) : boutrouxUFromY θ₀ μ y = fun z ↦
    let x := sectorBranchPow (((μ : ℝ) + 2) / 2 * θ₀) (2 / ((μ : ℝ) + 2))
      ((((μ : ℂ) + 2) / 2) * z)
    y x / sectorBranchPow θ₀ ((μ : ℝ) / 2) x := by rfl
@[simp] theorem boutrouxUFromY_apply (θ₀ : ℝ) (μ : ℕ) (y : ℂ → ℂ) (z : ℂ) :
    boutrouxUFromY θ₀ μ y z = y (sectorBranchPow (((μ : ℝ) + 2) / 2 * θ₀) (2 / ((μ : ℝ) + 2))
        ((((μ : ℂ) + 2) / 2) * z)) / sectorBranchPow θ₀ ((μ : ℝ) / 2)
      (sectorBranchPow (((μ : ℝ) + 2) / 2 * θ₀) (2 / ((μ : ℝ) + 2)) ((((μ : ℂ) + 2) / 2) * z)) :=
  by rfl
/-- Holomorphic solution predicate for the Boutroux ODE on an open set $V$ avoiding $0$. -/
@[nolint defsWithUnderscore]
def IsBoutrouxSolOn (μ : ℕ) (u : ℂ → ℂ) (V : Set ℂ) : Prop :=
  IsOpen V ∧ (0 : ℂ) ∉ V ∧ DifferentiableOn ℂ u V ∧ ∀ z ∈ V, deriv (deriv u) z =
    2 * u z ^ 3 + u z - (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * (deriv u z / z) -
    ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2) * (u z / z ^ 2)
theorem isBoutrouxSolOn_def : IsBoutrouxSolOn = fun (μ : ℕ) u V ↦
    IsOpen V ∧ (0 : ℂ) ∉ V ∧ DifferentiableOn ℂ u V ∧ ∀ z ∈ V, deriv (deriv u) z =
      2 * u z ^ 3 + u z - (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * (deriv u z / z) -
      ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2) * (u z / z ^ 2) := by rfl
@[simp] theorem isBoutrouxSolOn_iff (μ : ℕ) (u : ℂ → ℂ) (V : Set ℂ) : IsBoutrouxSolOn μ u V ↔
    IsOpen V ∧ (0 : ℂ) ∉ V ∧ DifferentiableOn ℂ u V ∧ ∀ z ∈ V, deriv (deriv u) z =
      2 * u z ^ 3 + u z - (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * (deriv u z / z) -
      ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2) * (u z / z ^ 2) := by rfl
/-- Recurrence multiplier $\sigma(n)$ for the formal Boutroux series. -/
@[nolint defsWithUnderscore]
noncomputable def boutrouxSigma (μ n : ℕ) : ℂ :=
  -(2 * (n : ℂ) - 1) * ((n : ℂ) - 1) + (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * ((n : ℂ) - 1) -
    ((μ : ℂ) * ((μ : ℂ) - 2)) / (2 * ((μ : ℂ) + 2) ^ 2)
theorem boutrouxSigma_def : boutrouxSigma = fun (μ n : ℕ) ↦
    -(2 * (n : ℂ) - 1) * ((n : ℂ) - 1) + (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * ((n : ℂ) - 1) -
      ((μ : ℂ) * ((μ : ℂ) - 2)) / (2 * ((μ : ℂ) + 2) ^ 2) := by rfl
@[simp] theorem boutrouxSigma_apply (μ n : ℕ) : boutrouxSigma μ n =
    -(2 * (n : ℂ) - 1) * ((n : ℂ) - 1) + (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * ((n : ℂ) - 1) -
      ((μ : ℂ) * ((μ : ℂ) - 2)) / (2 * ((μ : ℂ) + 2) ^ 2) := by rfl
/-- Coefficients $a_n(\mu)$ of the formal Boutroux series $\sum_{n=0}^\infty a_n z^{-2n}$. -/
@[nolint defsWithUnderscore]
noncomputable def boutrouxCoeff (μ : ℕ) : ℕ → ℂ
  | 0 => Complex.I / Real.sqrt 2
  | 1 => -(Complex.I / Real.sqrt 2) * (((μ : ℂ) * ((μ : ℂ) - 2)) / (2 * ((μ : ℂ) + 2) ^ 2))
  | m + 2 =>
    let n := m + 2
    boutrouxSigma μ n * boutrouxCoeff μ (m + 1) + boutrouxCoeff μ 0 *
      ∑ k ∈ (Finset.Icc 1 (m + 1)).attach, boutrouxCoeff μ k.1 * boutrouxCoeff μ (n - k.1) +
    ∑ j ∈ (Finset.Icc 1 (m + 1)).attach, ∑ k ∈ (Finset.range (n - j.1 + 1)).attach,
      boutrouxCoeff μ j.1 * boutrouxCoeff μ k.1 * boutrouxCoeff μ (n - j.1 - k.1)
termination_by n => n
decreasing_by
  all_goals simp_wf
  all_goals
    try have := k.2
    try have := j.2
    simp_all only [Finset.mem_Icc, Finset.mem_range]
  all_goals omega
@[simp] theorem boutrouxCoeff_zero (μ : ℕ) : boutrouxCoeff μ 0 = Complex.I / Real.sqrt 2 := by
  rw [boutrouxCoeff]
@[simp] theorem boutrouxCoeff_one (μ : ℕ) : boutrouxCoeff μ 1 =
    -boutrouxCoeff μ 0 * (((μ : ℂ) * ((μ : ℂ) - 2)) / (2 * ((μ : ℂ) + 2) ^ 2)) := by
  rw [boutrouxCoeff, boutrouxCoeff]
@[simp] theorem boutrouxCoeff_of_two_le (μ : ℕ) {n : ℕ} (hn : 2 ≤ n) : boutrouxCoeff μ n =
    boutrouxSigma μ n * boutrouxCoeff μ (n - 1) + boutrouxCoeff μ 0 *
      (∑ k ∈ Finset.Icc 1 (n - 1), boutrouxCoeff μ k * boutrouxCoeff μ (n - k)) +
    ∑ j ∈ Finset.Icc 1 (n - 1), ∑ k ∈ Finset.range (n - j + 1),
      boutrouxCoeff μ j * boutrouxCoeff μ k * boutrouxCoeff μ (n - j - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m, show m + 2 - 1 = m + 1 by omega]; conv_lhs => rw [boutrouxCoeff]
  rw [Finset.sum_attach (Finset.Icc 1 (m + 1))
      (fun k ↦ boutrouxCoeff μ k * boutrouxCoeff μ (m + 2 - k)),
    (Finset.sum_congr rfl fun j _ ↦ Finset.sum_attach (Finset.range (m + 2 - j.1 + 1))
      (fun k ↦ boutrouxCoeff μ j.1 * boutrouxCoeff μ k * boutrouxCoeff μ (m + 2 - j.1 - k))).trans
      (Finset.sum_attach (Finset.Icc 1 (m + 1)) fun j ↦ ∑ k ∈ Finset.range (m + 2 - j + 1),
        boutrouxCoeff μ j * boutrouxCoeff μ k * boutrouxCoeff μ (m + 2 - j - k))]
theorem boutrouxCoeff_def (μ n : ℕ) : boutrouxCoeff μ n =
    if n = 0 then Complex.I / Real.sqrt 2
    else if n = 1 then
      -boutrouxCoeff μ 0 * (((μ : ℂ) * ((μ : ℂ) - 2)) / (2 * ((μ : ℂ) + 2) ^ 2))
    else boutrouxSigma μ n * boutrouxCoeff μ (n - 1) + boutrouxCoeff μ 0 *
        (∑ k ∈ Finset.Icc 1 (n - 1), boutrouxCoeff μ k * boutrouxCoeff μ (n - k)) +
      ∑ j ∈ Finset.Icc 1 (n - 1), ∑ k ∈ Finset.range (n - j + 1),
        boutrouxCoeff μ j * boutrouxCoeff μ k * boutrouxCoeff μ (n - j - k) := by
  rcases n with _ | _ | m
  · simp
  · simp
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    exact boutrouxCoeff_of_two_le μ (by omega)
/-- Rescaled formal series coefficients $c_n(\mu) = (\frac{\mu + 2}{2})^{2n} a_n(\mu)$. -/
@[nolint defsWithUnderscore]
noncomputable def painleveFormalCoeff (μ n : ℕ) : ℂ :=
  (((μ : ℂ) + 2) / 2) ^ (2 * n) * boutrouxCoeff μ n
theorem painleveFormalCoeff_def (μ : ℕ) :
    painleveFormalCoeff μ = fun n ↦ (((μ : ℂ) + 2) / 2) ^ (2 * n) * boutrouxCoeff μ n := by rfl
@[simp] theorem painleveFormalCoeff_apply (μ n : ℕ) :
    painleveFormalCoeff μ n = (((μ : ℂ) + 2) / 2) ^ (2 * n) * boutrouxCoeff μ n := by rfl
/-- Sectorial asymptotic scale $x^{\mu/2}_{\theta_0} / x^{(\mu+2)n}$. -/
@[nolint defsWithUnderscore]
noncomputable def painleveSectorScale (θ₀ : ℝ) (μ n : ℕ) (x : ℂ) : ℂ :=
  sectorBranchPow θ₀ ((μ : ℝ) / 2) x / x ^ ((μ + 2) * n)
theorem painleveSectorScale_def (θ₀ : ℝ) (μ : ℕ) : painleveSectorScale θ₀ μ =
    fun n x ↦ sectorBranchPow θ₀ ((μ : ℝ) / 2) x / x ^ ((μ + 2) * n) := by rfl
@[simp] theorem painleveSectorScale_apply (θ₀ : ℝ) (μ n : ℕ) (x : ℂ) :
    painleveSectorScale θ₀ μ n x =
      sectorBranchPow θ₀ ((μ : ℝ) / 2) x / x ^ ((μ + 2) * n) := by rfl
theorem painleveSectorScale_eq_mul_sectorCpowScale_of_ne_zero (θ₀ : ℝ) (μ n : ℕ) {x : ℂ}
    (hx : x ≠ 0) : painleveSectorScale θ₀ μ n x =
      Complex.exp ((((μ : ℝ) / 2 - ((μ : ℝ) + 2) * (n : ℝ)) * θ₀ : ℝ) * Complex.I) *
        Asymptotics.sectorCpowScale θ₀ ((μ : ℝ) / 2) ((μ : ℝ) + 2) n x := by
  set k := (μ + 2) * n; set w : ℂ := x * Complex.exp (-((θ₀ : ℂ) * Complex.I))
  have hw : w ≠ 0 := mul_ne_zero hx (Complex.exp_ne_zero _)
  rw [painleveSectorScale_apply, sectorBranchPow_apply, Asymptotics.sectorCpowScale_apply,
    show (((μ : ℝ) / 2 - ((μ : ℝ) + 2) * (n : ℝ) : ℝ) : ℂ) = (((μ : ℝ) / 2 : ℝ) : ℂ) - (k : ℂ) by
      push_cast [k]; ring, Complex.cpow_sub _ _ hw, Complex.cpow_natCast]
  dsimp only [w]; rw [mul_pow, ← Complex.exp_nat_mul]
  have hexp : Complex.exp ((((μ : ℝ) / 2 - ((μ : ℝ) + 2) * (n : ℝ)) * θ₀ : ℝ) * Complex.I) /
      Complex.exp ((k : ℂ) * -((θ₀ : ℂ) * Complex.I)) =
      Complex.exp ((((μ : ℝ) / 2 * θ₀ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_sub]; congr 1; push_cast [k]; ring
  change Complex.exp ((((μ : ℝ) / 2 * θ₀ : ℝ) : ℂ) * Complex.I) *
      (x * Complex.exp (-((θ₀ : ℂ) * Complex.I))) ^ (((μ : ℝ) / 2 : ℝ) : ℂ) / x ^ k = _
  rw [mul_div_assoc, ← hexp]
  field_simp [Complex.exp_ne_zero ((k : ℂ) * -((θ₀ : ℂ) * Complex.I)), pow_ne_zero k hx]
theorem painleveSectorScale_eq_mul_sectorCpowScale {θ₀ : ℝ} (μ n : ℕ) {x : ℂ}
    (hx : x ∈ Complex.rotatedOpenSector θ₀ Real.pi) : painleveSectorScale θ₀ μ n x =
      Complex.exp ((((μ : ℝ) / 2 - ((μ : ℝ) + 2) * (n : ℝ)) * θ₀ : ℝ) * Complex.I) *
        Asymptotics.sectorCpowScale θ₀ ((μ : ℝ) / 2) ((μ : ℝ) + 2) n x :=
  painleveSectorScale_eq_mul_sectorCpowScale_of_ne_zero θ₀ μ n
    (Complex.ne_zero_of_mem_rotatedOpenSector hx)
/-- Negative-real-axis branch of $\sqrt{x^\mu}$ along $x < 0$. -/
@[nolint defsWithUnderscore]
noncomputable def negAxisSqrtXMu (μ : ℕ) (x : ℝ) : ℂ := if Odd μ then
    -Complex.I * (((-x) ^ ((μ : ℝ) / 2) : ℝ) : ℂ) else (((-x) ^ ((μ : ℝ) / 2) : ℝ) : ℂ)
theorem negAxisSqrtXMu_def (μ : ℕ) : negAxisSqrtXMu μ = fun x ↦ if Odd μ then
    -Complex.I * (((-x) ^ ((μ : ℝ) / 2) : ℝ) : ℂ) else (((-x) ^ ((μ : ℝ) / 2) : ℝ) : ℂ) := by rfl
@[simp] theorem negAxisSqrtXMu_apply (μ : ℕ) (x : ℝ) : negAxisSqrtXMu μ x = if Odd μ then
    -Complex.I * (((-x) ^ ((μ : ℝ) / 2) : ℝ) : ℂ) else (((-x) ^ ((μ : ℝ) / 2) : ℝ) : ℂ) := by rfl
theorem sq_negAxisSqrtXMu (μ : ℕ) {x : ℝ} (hx : x < 0) :
    negAxisSqrtXMu μ x ^ 2 = (x : ℂ) ^ μ := by
  have hnx : 0 < -x := neg_pos.mpr hx
  have hr_sq : (((-x) ^ ((μ : ℝ) / 2) : ℝ) : ℂ) ^ 2 = ((-x : ℝ) : ℂ) ^ μ := by
    norm_cast; rw [← Real.rpow_natCast ((-x) ^ ((μ : ℝ) / 2)) 2, ← Real.rpow_mul hnx.le,
      show (μ : ℝ) / 2 * ((2 : ℕ) : ℝ) = (μ : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hneg_pow : ((-x : ℝ) : ℂ) ^ μ = (-1 : ℂ) ^ μ * (x : ℂ) ^ μ := by
    rw [Complex.ofReal_neg, ← neg_one_mul (x : ℂ), mul_pow]
  rw [negAxisSqrtXMu_apply]; split_ifs with hodd
  · rw [mul_pow, hr_sq, hneg_pow, hodd.neg_one_pow, show (-Complex.I) ^ 2 = -1 by simp]; ring
  · rw [hr_sq, hneg_pow, (Nat.not_odd_iff_even.mp hodd).neg_one_pow, one_mul]
theorem negAxisSqrtXMu_ne_zero (μ : ℕ) {x : ℝ} (hx : x < 0) : negAxisSqrtXMu μ x ≠ 0 := by
  have hr : ((-x) ^ ((μ : ℝ) / 2) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (neg_pos.mpr hx) _).ne'
  rw [negAxisSqrtXMu_apply]; split_ifs
  · exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hr)
  · exact Complex.ofReal_ne_zero.mpr hr
/-- Negative-real-axis asymptotic scale $\psi_{\mu, n}(x) = \sqrt{x^\mu}_- / x^{(\mu + 2) n}$. -/
@[nolint defsWithUnderscore]
noncomputable def negAxisScale (μ n : ℕ) (x : ℝ) : ℂ :=
  negAxisSqrtXMu μ x / (x : ℂ) ^ ((μ + 2) * n)
theorem negAxisScale_def (μ : ℕ) :
    negAxisScale μ = fun n x ↦ negAxisSqrtXMu μ x / (x : ℂ) ^ ((μ + 2) * n) := by rfl
@[simp] theorem negAxisScale_apply (μ n : ℕ) (x : ℝ) :
    negAxisScale μ n x = negAxisSqrtXMu μ x / (x : ℂ) ^ ((μ + 2) * n) := by rfl
private lemma boutrouxSigma_im (μ n : ℕ) : (boutrouxSigma μ n).im = 0 := by
  rw [show boutrouxSigma μ n = ((-(2 * (n : ℝ) - 1) * ((n : ℝ) - 1) +
      (3 * (μ : ℝ) / ((μ : ℝ) + 2)) * ((n : ℝ) - 1) -
      ((μ : ℝ) * ((μ : ℝ) - 2)) / (2 * ((μ : ℝ) + 2) ^ 2) : ℝ) : ℂ) by
    rw [boutrouxSigma_apply]; push_cast; ring, Complex.ofReal_im]
private lemma mul_three_re_eq_zero {z₁ z₂ z₃ : ℂ} (h₁ : z₁.re = 0) (h₂ : z₂.re = 0)
    (h₃ : z₃.re = 0) : (z₁ * z₂ * z₃).re = 0 := by simp [Complex.mul_re, h₁, h₂, h₃]
theorem boutrouxCoeff_re (μ n : ℕ) : (boutrouxCoeff μ n).re = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [boutrouxCoeff_zero, Complex.div_ofReal_re, Complex.I_re, zero_div]
    · rw [boutrouxCoeff_one, show (((μ : ℂ) * ((μ : ℂ) - 2)) / (2 * ((μ : ℂ) + 2) ^ 2)) =
        ((((μ : ℝ) * ((μ : ℝ) - 2)) / (2 * ((μ : ℝ) + 2) ^ 2) : ℝ) : ℂ) by push_cast; ring,
        neg_mul, Complex.neg_re, Complex.mul_re, ih 0 (by omega), Complex.ofReal_im]; ring
    · rw [boutrouxCoeff_of_two_le μ (by omega), Complex.add_re, Complex.add_re]
      have hp1 : (boutrouxSigma μ (m + 2) * boutrouxCoeff μ (m + 2 - 1)).re = 0 := by
        rw [Complex.mul_re, boutrouxSigma_im, ih (m + 2 - 1) (by omega)]; ring
      have hp2 : (boutrouxCoeff μ 0 * ∑ k ∈ Finset.Icc 1 (m + 2 - 1),
          boutrouxCoeff μ k * boutrouxCoeff μ (m + 2 - k)).re = 0 := by
        rw [Finset.mul_sum, Complex.re_sum]; refine Finset.sum_eq_zero fun k hk ↦ ?_
        have := Finset.mem_Icc.mp hk; rw [← mul_assoc]
        exact mul_three_re_eq_zero (ih 0 (by omega)) (ih k (by omega)) (ih (m + 2 - k) (by omega))
      have hp3 : (∑ j ∈ Finset.Icc 1 (m + 2 - 1), ∑ k ∈ Finset.range (m + 2 - j + 1),
          boutrouxCoeff μ j * boutrouxCoeff μ k * boutrouxCoeff μ (m + 2 - j - k)).re = 0 := by
        rw [Complex.re_sum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
        have := Finset.mem_Icc.mp hj; rw [Complex.re_sum]; refine Finset.sum_eq_zero fun k hk ↦ ?_
        have := Finset.mem_range.mp hk
        exact mul_three_re_eq_zero (ih j (by omega)) (ih k (by omega))
          (ih (m + 2 - j - k) (by omega))
      rw [hp1, hp2, hp3]; ring
theorem boutrouxCoeff_zero_im (μ : ℕ) : (boutrouxCoeff μ 0).im = 1 / Real.sqrt 2 := by
  rw [boutrouxCoeff_zero, Complex.div_ofReal_im, Complex.I_im, one_div]
theorem painleveFormalCoeff_re (μ n : ℕ) : (painleveFormalCoeff μ n).re = 0 := by
  rw [painleveFormalCoeff_apply, show (((μ : ℂ) + 2) / 2) ^ (2 * n) =
    (((((μ : ℝ) + 2) / 2) ^ (2 * n) : ℝ) : ℂ) by push_cast; ring,
    Complex.mul_re, boutrouxCoeff_re, Complex.ofReal_im]; ring
/-- Real coefficient $b_n(\mu) = \mathrm{Re}(-\mathrm{i}\, c_n(\mu)) (-1)^n$ along $x < 0$. -/
@[nolint defsWithUnderscore]
noncomputable def realNegAxisTerm (μ n : ℕ) : ℝ :=
  (painleveFormalCoeff μ n * (-Complex.I)).re * (-1 : ℝ) ^ n
theorem realNegAxisTerm_def (μ : ℕ) : realNegAxisTerm μ = fun n ↦
    (painleveFormalCoeff μ n * (-Complex.I)).re * (-1 : ℝ) ^ n := by rfl
@[simp] theorem realNegAxisTerm_apply (μ n : ℕ) : realNegAxisTerm μ n =
    (painleveFormalCoeff μ n * (-Complex.I)).re * (-1 : ℝ) ^ n := by rfl
theorem realNegAxisTerm_zero (μ : ℕ) : realNegAxisTerm μ 0 = 1 / Real.sqrt 2 := by
  rw [realNegAxisTerm_apply, painleveFormalCoeff_apply]; simp [Complex.mul_re]
theorem painleveFormalCoeff_mul_negAxisScale_of_odd {μ : ℕ} (hμ : Odd μ) (n : ℕ) {x : ℝ}
    (hx : x < 0) : painleveFormalCoeff μ n * negAxisScale μ n x =
      ((realNegAxisTerm μ n * (-x) ^ ((μ : ℝ) / 2 - ((μ : ℝ) + 2) * (n : ℝ)) : ℝ) : ℂ) := by
  have hnx : 0 < -x := neg_pos.mpr hx
  have hc_im : painleveFormalCoeff μ n * (-Complex.I) =
      (((painleveFormalCoeff μ n * (-Complex.I)).re : ℝ) : ℂ) := by
    apply Complex.ext; · simp
    · rw [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        painleveFormalCoeff_re μ n, Complex.ofReal_im]; ring
  have hx_pow : (x : ℂ) ^ ((μ + 2) * n) =
      (((-1 : ℝ) ^ n * (-x) ^ (((μ + 2) * n : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, show x ^ ((μ + 2) * n) = (-1 : ℝ) ^ n * (-x) ^ ((μ + 2) * n) by
      conv_lhs => rw [show x = (-1 : ℝ) * (-x) by ring]
      rw [mul_pow, pow_mul (-1 : ℝ), (hμ.add_even even_two).neg_one_pow], Real.rpow_natCast]
  rw [negAxisScale_apply, negAxisSqrtXMu_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hμ h), hx_pow,
    show painleveFormalCoeff μ n * (-Complex.I * (((-x) ^ ((μ : ℝ) / 2) : ℝ) : ℂ) /
      (((-1 : ℝ) ^ n * (-x) ^ (((μ + 2) * n : ℕ) : ℝ) : ℝ) : ℂ)) =
      (painleveFormalCoeff μ n * (-Complex.I)) * ((((-x) ^ ((μ : ℝ) / 2) /
        ((-1 : ℝ) ^ n * (-x) ^ (((μ + 2) * n : ℕ) : ℝ)) : ℝ) : ℂ)) by push_cast; ring,
    hc_im, realNegAxisTerm_apply, ← Complex.ofReal_mul]; congr 1
  set A := (-x) ^ ((μ : ℝ) / 2); set B := (-x) ^ (((μ + 2) * n : ℕ) : ℝ); set s := (-1 : ℝ) ^ n
  have hB : B ≠ 0 := (Real.rpow_pos_of_pos hnx _).ne'
  have hs : s ≠ 0 := pow_ne_zero n (by norm_num)
  have hs2 : s * s = 1 := by simp only [s]; rw [← mul_pow]; norm_num
  rw [show (-x) ^ ((μ : ℝ) / 2 - ((μ : ℝ) + 2) * (n : ℝ)) = A / B by
      rw [← Real.rpow_sub hnx]; congr 1; push_cast; ring,
    show A / (s * B) = s * (A / B) by
      rw [div_eq_iff (mul_ne_zero hs hB), show s * (A / B) * (s * B) = (s * s) * (A / B * B) by
        ring, hs2, one_mul, div_mul_cancel₀ _ hB]]; ring
theorem painleveFormalCoeff_mul_negAxisScale_im_of_odd {μ : ℕ} (hμ : Odd μ) (n : ℕ) {x : ℝ}
    (hx : x < 0) : (painleveFormalCoeff μ n * negAxisScale μ n x).im = 0 := by
  rw [painleveFormalCoeff_mul_negAxisScale_of_odd hμ n hx, Complex.ofReal_im]
theorem painleveFormalCoeff_zero_mul_negAxisScale_zero_re_of_odd {μ : ℕ} (hμ : Odd μ) {x : ℝ}
    (hx : x < 0) :
    (painleveFormalCoeff μ 0 * negAxisScale μ 0 x).re = (-x) ^ ((μ : ℝ) / 2) / Real.sqrt 2 := by
  rw [painleveFormalCoeff_mul_negAxisScale_of_odd hμ 0 hx, Complex.ofReal_re,
    realNegAxisTerm_zero,
    show (μ : ℝ) / 2 - ((μ : ℝ) + 2) * ((0 : ℕ) : ℝ) = (μ : ℝ) / 2 by push_cast; ring]; ring
theorem painleveFormalCoeff_zero_mul_negAxisScale_zero_of_even {μ : ℕ} (hμ : Even μ) {x : ℝ}
    (hx : x < 0) : (painleveFormalCoeff μ 0 * negAxisScale μ 0 x).re = 0 ∧
      (painleveFormalCoeff μ 0 * negAxisScale μ 0 x).im ≠ 0 := by
  rw [painleveFormalCoeff_apply, negAxisScale_apply, negAxisSqrtXMu_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hμ))]
  simp only [mul_zero, pow_zero, one_mul, div_one, boutrouxCoeff_zero]
  have hr_pos : 0 < (-x) ^ ((μ : ℝ) / 2) / Real.sqrt 2 :=
    div_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx) _) (Real.sqrt_pos.mpr (by norm_num))
  rw [show Complex.I / (Real.sqrt 2 : ℂ) * (((-x) ^ ((μ : ℝ) / 2) : ℝ) : ℂ) =
    (((-x) ^ ((μ : ℝ) / 2) / Real.sqrt 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact ⟨by simp, by simpa using hr_pos.ne'⟩
/-- *Tronquée* solution predicate of $\mathrm{P}_{\mathrm{II}}(\mu)$ on $\overline{\Sigma}$. -/
@[nolint defsWithUnderscore]
def IsTronqueeSolution (μ : ℕ) (θ₀ δ : ℝ) (y : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ R > (0 : ℝ), Complex.truncatedRotatedClosedSector θ₀ δ R ⊆ U ∧ IsComplexPainleveIIMuOn μ y U ∧
    Asymptotics.HasAllOrdersPoincareExpansion (Asymptotics.closedSectorAtInfFilter θ₀ δ)
      (painleveSectorScale θ₀ μ) y (painleveFormalCoeff μ)
theorem isTronqueeSolution_def : IsTronqueeSolution = fun (μ : ℕ) θ₀ δ y U ↦ ∃ R > (0 : ℝ),
    Complex.truncatedRotatedClosedSector θ₀ δ R ⊆ U ∧ IsComplexPainleveIIMuOn μ y U ∧
      Asymptotics.HasAllOrdersPoincareExpansion (Asymptotics.closedSectorAtInfFilter θ₀ δ)
        (painleveSectorScale θ₀ μ) y (painleveFormalCoeff μ) := by rfl
@[simp] theorem isTronqueeSolution_iff (μ : ℕ) (θ₀ δ : ℝ) (y : ℂ → ℂ) (U : Set ℂ) :
    IsTronqueeSolution μ θ₀ δ y U ↔ ∃ R > (0 : ℝ),
      Complex.truncatedRotatedClosedSector θ₀ δ R ⊆ U ∧ IsComplexPainleveIIMuOn μ y U ∧
        Asymptotics.HasAllOrdersPoincareExpansion (Asymptotics.closedSectorAtInfFilter θ₀ δ)
          (painleveSectorScale θ₀ μ) y (painleveFormalCoeff μ) := by rfl
/-- Supremum filter at infinity across closed subsectors of $|\arg x| < 2\pi / (\mu + 2)$. -/
@[nolint defsWithUnderscore]
noncomputable def tritronqueeFilter (μ : ℕ) : Filter ℂ :=
  ⨆ δ ∈ Set.Ico (0 : ℝ) (2 * Real.pi / ((μ : ℝ) + 2)), Asymptotics.closedSectorAtInfFilter 0 δ
theorem tritronqueeFilter_def : tritronqueeFilter = fun (μ : ℕ) ↦
    ⨆ δ ∈ Set.Ico (0 : ℝ) (2 * Real.pi / ((μ : ℝ) + 2)),
      Asymptotics.closedSectorAtInfFilter 0 δ := by rfl
@[simp] theorem tritronqueeFilter_apply (μ : ℕ) : tritronqueeFilter μ =
    ⨆ δ ∈ Set.Ico (0 : ℝ) (2 * Real.pi / ((μ : ℝ) + 2)),
      Asymptotics.closedSectorAtInfFilter 0 δ := by rfl
theorem tritronqueeFilter_neBot (μ : ℕ) : (tritronqueeFilter μ).NeBot := by
  have := Real.pi_pos
  exact (Asymptotics.closedSectorAtInfFilter_neBot le_rfl).mono
    (le_biSup (fun δ ↦ Asymptotics.closedSectorAtInfFilter 0 δ)
      ⟨le_rfl, div_pos (by positivity) (by positivity)⟩)
/-- *Tritronquée* solution predicate of $\mathrm{P}_{\mathrm{II}}(\mu)$ on
$|\arg x| < 2\pi / (\mu + 2)$. -/
@[nolint defsWithUnderscore]
def IsTritronqueeSolution (μ : ℕ) (Y : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsComplexPainleveIIMuOn μ Y U ∧
    ∀ δ ∈ Set.Ico (0 : ℝ) (2 * Real.pi / ((μ : ℝ) + 2)), ∃ R > (0 : ℝ),
      Complex.truncatedRotatedClosedSector 0 δ R ⊆ U ∧
        Asymptotics.HasAllOrdersPoincareExpansion (Asymptotics.closedSectorAtInfFilter 0 δ)
          (painleveSectorScale 0 μ) Y (painleveFormalCoeff μ)
theorem isTritronqueeSolution_def : IsTritronqueeSolution = fun (μ : ℕ) Y U ↦
    IsComplexPainleveIIMuOn μ Y U ∧
      ∀ δ ∈ Set.Ico (0 : ℝ) (2 * Real.pi / ((μ : ℝ) + 2)), ∃ R > (0 : ℝ),
        Complex.truncatedRotatedClosedSector 0 δ R ⊆ U ∧
          Asymptotics.HasAllOrdersPoincareExpansion (Asymptotics.closedSectorAtInfFilter 0 δ)
            (painleveSectorScale 0 μ) Y (painleveFormalCoeff μ) := by rfl
@[simp] theorem isTritronqueeSolution_iff (μ : ℕ) (Y : ℂ → ℂ) (U : Set ℂ) :
    IsTritronqueeSolution μ Y U ↔ IsComplexPainleveIIMuOn μ Y U ∧
      ∀ δ ∈ Set.Ico (0 : ℝ) (2 * Real.pi / ((μ : ℝ) + 2)), ∃ R > (0 : ℝ),
        Complex.truncatedRotatedClosedSector 0 δ R ⊆ U ∧
          Asymptotics.HasAllOrdersPoincareExpansion (Asymptotics.closedSectorAtInfFilter 0 δ)
            (painleveSectorScale 0 μ) Y (painleveFormalCoeff μ) := by rfl
theorem IsTritronqueeSolution.isTronqueeSolution {μ : ℕ} {Y : ℂ → ℂ} {U : Set ℂ}
    (hY : IsTritronqueeSolution μ Y U) {δ : ℝ}
    (hδ : δ ∈ Set.Ico (0 : ℝ) (2 * Real.pi / ((μ : ℝ) + 2))) : IsTronqueeSolution μ 0 δ Y U := by
  obtain ⟨R, hR, hsub, hexp⟩ := hY.2 δ hδ; exact ⟨R, hR, hsub, hY.1, hexp⟩
/-- Germ-level predicate for the tritronquée solution along `tritronqueeFilter μ`. -/
@[nolint defsWithUnderscore]
def IsTritronqueeGerm (μ : ℕ) (g : Filter.Germ (tritronqueeFilter μ) ℂ) : Prop :=
  ∃ Y U, IsTritronqueeSolution μ Y U ∧ (Y : Filter.Germ (tritronqueeFilter μ) ℂ) = g
theorem isTritronqueeGerm_def (μ : ℕ) : IsTritronqueeGerm μ = fun g ↦
    ∃ Y U, IsTritronqueeSolution μ Y U ∧ (Y : Filter.Germ (tritronqueeFilter μ) ℂ) = g := by rfl
@[simp] theorem isTritronqueeGerm_iff (μ : ℕ) (g : Filter.Germ (tritronqueeFilter μ) ℂ) :
    IsTritronqueeGerm μ g ↔
      ∃ Y U, IsTritronqueeSolution μ Y U ∧ (Y : Filter.Germ (tritronqueeFilter μ) ℂ) = g := by rfl
/-- Complex-line Hastings--McLeod-type solution predicate on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsHastingsMcLeodType (μ : ℕ) (y : ℝ → ℂ) : Prop :=
  IsComplexLinePainleveIIMu μ y ∧
    Asymptotics.HasAllOrdersPoincareExpansion Filter.atBot (negAxisScale μ) y
      (painleveFormalCoeff μ) ∧ ∃ k : ℝ, 0 < k ∧
      Filter.Tendsto (fun x : ℝ ↦ y x / (genAiryF μ x : ℂ)) Filter.atTop (nhds (k : ℂ))
theorem isHastingsMcLeodType_def : IsHastingsMcLeodType = fun (μ : ℕ) y ↦
    IsComplexLinePainleveIIMu μ y ∧
      Asymptotics.HasAllOrdersPoincareExpansion Filter.atBot (negAxisScale μ) y
        (painleveFormalCoeff μ) ∧ ∃ k : ℝ, 0 < k ∧
        Filter.Tendsto (fun x : ℝ ↦ y x / (genAiryF μ x : ℂ)) Filter.atTop (nhds (k : ℂ)) := by
  rfl
@[simp] theorem isHastingsMcLeodType_iff (μ : ℕ) (y : ℝ → ℂ) : IsHastingsMcLeodType μ y ↔
    IsComplexLinePainleveIIMu μ y ∧
      Asymptotics.HasAllOrdersPoincareExpansion Filter.atBot (negAxisScale μ) y
        (painleveFormalCoeff μ) ∧ ∃ k : ℝ, 0 < k ∧
        Filter.Tendsto (fun x : ℝ ↦ y x / (genAiryF μ x : ℂ)) Filter.atTop (nhds (k : ℂ)) := by
  rfl
/-- Real-valued Hastings--McLeod-type solution predicate on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsRealHastingsMcLeodType (μ : ℕ) (y : ℝ → ℝ) : Prop :=
  IsHastingsMcLeodType μ (fun x ↦ (y x : ℂ))
theorem isRealHastingsMcLeodType_def : IsRealHastingsMcLeodType = fun (μ : ℕ) y ↦
    IsHastingsMcLeodType μ (fun x ↦ (y x : ℂ)) := by rfl
@[simp] theorem isRealHastingsMcLeodType_iff (μ : ℕ) (y : ℝ → ℝ) :
    IsRealHastingsMcLeodType μ y ↔ IsHastingsMcLeodType μ (fun x ↦ (y x : ℂ)) := by rfl
/-- Hastings--McLeod energy functional $V(x) = y'(x)^2 - x^\mu y(x)^2 - y(x)^4$. -/
@[nolint defsWithUnderscore]
noncomputable def painleveEnergy (μ : ℕ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv y x ^ 2 - x ^ μ * y x ^ 2 - y x ^ 4
theorem painleveEnergy_def (μ : ℕ) (y : ℝ → ℝ) :
    painleveEnergy μ y = fun x ↦ deriv y x ^ 2 - x ^ μ * y x ^ 2 - y x ^ 4 := by rfl
@[simp] theorem painleveEnergy_apply (μ : ℕ) (y : ℝ → ℝ) (x : ℝ) :
    painleveEnergy μ y x = deriv y x ^ 2 - x ^ μ * y x ^ 2 - y x ^ 4 := by rfl
theorem hasDerivAt_painleveEnergy_on {μ : ℕ} (hμ : 1 ≤ μ) {y : ℝ → ℝ} {J : Set ℝ}
    (hy : IsRealPainleveIIMuOn μ y J) {x : ℝ} (hx : x ∈ J) :
    HasDerivAt (painleveEnergy μ y) (-(μ : ℝ) * x ^ (μ - 1) * y x ^ 2) x := by
  rcases hy with ⟨hJ, hcd, hode⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hμ
  have hy_at := ((hcd.contDiffAt (hJ.mem_nhds hx)).differentiableAt (by decide)).hasDerivAt
  have hdy_at := (((hcd.deriv_of_isOpen hJ (m := 1) (by norm_num)).contDiffAt
    (hJ.mem_nhds hx)).differentiableAt (by decide)).hasDerivAt
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 + m)) (((1 + m : ℕ) : ℝ) * x ^ m) x := by
    simpa [Nat.add_sub_cancel_left] using hasDerivAt_pow (1 + m) x
  refine (((hdy_at.pow 2).sub (hpow.mul (hy_at.pow 2))).sub (hy_at.pow 4)).congr_deriv ?_
  simp only [Pi.pow_apply, hode x hx, Nat.add_sub_cancel_left]; ring
theorem deriv_painleveEnergy_on {μ : ℕ} (hμ : 1 ≤ μ) {y : ℝ → ℝ} {J : Set ℝ}
    (hy : IsRealPainleveIIMuOn μ y J) {x : ℝ} (hx : x ∈ J) :
    deriv (painleveEnergy μ y) x = -(μ : ℝ) * x ^ (μ - 1) * y x ^ 2 :=
  (hasDerivAt_painleveEnergy_on hμ hy hx).deriv
theorem hasDerivAt_painleveEnergy {μ : ℕ} (hμ : 1 ≤ μ) {y : ℝ → ℝ}
    (hy : IsRealPainleveIIMu μ y) (x : ℝ) :
    HasDerivAt (painleveEnergy μ y) (-(μ : ℝ) * x ^ (μ - 1) * y x ^ 2) x :=
  hasDerivAt_painleveEnergy_on hμ (hy.isRealPainleveIIMuOn isOpen_univ) (mem_univ x)
theorem deriv_painleveEnergy {μ : ℕ} (hμ : 1 ≤ μ) {y : ℝ → ℝ} (hy : IsRealPainleveIIMu μ y)
    (x : ℝ) : deriv (painleveEnergy μ y) x = -(μ : ℝ) * x ^ (μ - 1) * y x ^ 2 :=
  (hasDerivAt_painleveEnergy hμ hy x).deriv
/-- Coupled steady one-dimensional two-ion electro-diffusion ODE system. -/
@[nolint defsWithUnderscore]
def IsElectroDiffusionSystem (lam : ℝ) (Apos Aneg cpos cneg E : ℝ → ℝ) : Prop :=
  Differentiable ℝ cpos ∧ Differentiable ℝ cneg ∧ ContDiff ℝ 2 E ∧
    (∀ x, deriv cpos x = E x * cpos x + Apos x) ∧ (∀ x, deriv cneg x = -E x * cneg x + Aneg x) ∧
    (∀ x, lam ^ 2 * deriv E x = cpos x - cneg x)
theorem isElectroDiffusionSystem_def : IsElectroDiffusionSystem = fun lam Apos Aneg cpos cneg E ↦
    Differentiable ℝ cpos ∧ Differentiable ℝ cneg ∧ ContDiff ℝ 2 E ∧
      (∀ x, deriv cpos x = E x * cpos x + Apos x) ∧ (∀ x, deriv cneg x = -E x * cneg x + Aneg x) ∧
      (∀ x, lam ^ 2 * deriv E x = cpos x - cneg x) := by rfl
@[simp] theorem isElectroDiffusionSystem_iff (lam : ℝ) (Apos Aneg cpos cneg E : ℝ → ℝ) :
    IsElectroDiffusionSystem lam Apos Aneg cpos cneg E ↔
      Differentiable ℝ cpos ∧ Differentiable ℝ cneg ∧ ContDiff ℝ 2 E ∧
        (∀ x, deriv cpos x = E x * cpos x + Apos x) ∧
        (∀ x, deriv cneg x = -E x * cneg x + Aneg x) ∧
        (∀ x, lam ^ 2 * deriv E x = cpos x - cneg x) := by rfl

end Papers.arxiv_2209_01523
