module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Rahul Ghosh, Christiane
   Quesne, "So (2, 1) algebra, local Fermi velocity, and position-dependent mass Dirac
   equation", arXiv:2205.02017 (v2), https://arxiv.org/abs/2205.02017, DOI:
   https://doi.org/10.1088/1751-8121/ac8588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2205_02017.Defs
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Papers.arxiv_2205_02017.AlgebraAndPDM
import TauCeti.Analysis.SpecialFunctions.Artanh

/-! # $\mathrm{so}(2, 1)$ Potential Families, Ladder States, and Constant-Mass Potentials

First integral $\omega = (F^2 - 1)/G^2$, three PCT solution families and connected-domain
classification, ladder states $\chi_0, \chi_1$ (source discrepancy disproof and sharp repair), and
constant-mass pseudoscalar potentials (`sech`, negative/positive exponentials, `csch`), Riccati
characterizations, and Dirac identification (`main-bis.tex:251-285`).
-/

public section

namespace Papers.arxiv_2205_02017

noncomputable section

private theorem soPotential_eq_of_coupledODE {M F G : ℝ → ℝ} {U : Set ℝ}
    (hODE : IsSo21CoupledODE M F G U) (s : ℝ) {x : ℝ} (hx : x ∈ U) :
    soPotential M F G s x = (1 / 4 - s ^ 2) * (1 - F x ^ 2) - 2 * s * F x * G x + G x ^ 2 := by
  have hsq : √(M x) ≠ 0 := Real.sqrt_ne_zero'.mpr (hODE.pos x hx)
  rw [soPotential_apply, hODE.deriv_F hx, hODE.deriv_G hx]; field_simp; ring

private theorem sinh_ne_zero_of_ne_zero {t : ℝ} (ht : t ≠ 0) : Real.sinh t ≠ 0 :=
  fun h ↦ ht (Real.sinh_eq_zero.mp h)

private theorem tanh_ne_zero_of_ne_zero {t : ℝ} (ht : t ≠ 0) : Real.tanh t ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_ne_zero (sinh_ne_zero_of_ne_zero ht) (Real.cosh_pos t).ne'

private theorem inv_tanh_sq_sub_one {t : ℝ} (ht : t ≠ 0) :
    (Real.tanh t)⁻¹ ^ 2 - 1 = (Real.sinh t)⁻¹ ^ 2 := by
  have hsh := sinh_ne_zero_of_ne_zero ht; have hch := (Real.cosh_pos t).ne'
  rw [Real.tanh_eq_sinh_div_cosh, inv_div]
  have := Real.cosh_sq_sub_sinh_sq t; field_simp [hsh, hch]; linarith

/-! ### First integral $\omega = (F^2 - 1) / G^2$ and three PCT solution families -/

/-- The first integral $\omega(x) = (F(x)^2 - 1) / G(x)^2$ of the $\mathrm{so}(2, 1)$ ODEs. -/
def so21Invariant (F G : ℝ → ℝ) (x : ℝ) : ℝ := (F x ^ 2 - 1) / G x ^ 2
/-- Unapplied definitional equation for `so21Invariant`. -/
theorem so21Invariant_def :
    so21Invariant = fun (F G : ℝ → ℝ) (x : ℝ) ↦ (F x ^ 2 - 1) / G x ^ 2 := by rfl
/-- Applied definitional equation for `so21Invariant`. -/
@[simp] theorem so21Invariant_apply (F G : ℝ → ℝ) (x : ℝ) :
    so21Invariant F G x = (F x ^ 2 - 1) / G x ^ 2 := by rfl

/-- Under `IsSo21CoupledODE`, `so21Invariant F G` has zero derivative wherever `G x ≠ 0`. -/
theorem hasDerivAt_so21Invariant_zero {M F G : ℝ → ℝ} {U : Set ℝ}
    (hODE : IsSo21CoupledODE M F G U) {x : ℝ} (hx : x ∈ U) (hG : G x ≠ 0) :
    HasDerivAt (so21Invariant F G) 0 x := by
  have hnum : HasDerivAt (fun t ↦ F t ^ 2 - 1) (2 * F x ^ 1 * (√(M x) * (1 - F x ^ 2))) x := by
    simpa using ((hODE.hasDerivAt_F x hx).fun_pow 2).sub_const 1
  have hden : HasDerivAt (fun t ↦ G t ^ 2) (2 * G x ^ 1 * (-√(M x) * F x * G x)) x := by
    simpa using ((hODE.hasDerivAt_G x hx).fun_pow 2)
  have hdiv := hnum.fun_div hden (pow_ne_zero 2 hG)
  rw [show (2 * F x ^ 1 * (√(M x) * (1 - F x ^ 2)) * G x ^ 2 -
      (F x ^ 2 - 1) * (2 * G x ^ 1 * (-√(M x) * F x * G x))) / (G x ^ 2) ^ 2 = 0 by
    rw [show 2 * F x ^ 1 * (√(M x) * (1 - F x ^ 2)) * G x ^ 2 -
      (F x ^ 2 - 1) * (2 * G x ^ 1 * (-√(M x) * F x * G x)) = 0 by ring, zero_div]] at hdiv
  simpa only [so21Invariant_def] using hdiv

/-- Under `IsSo21CoupledODE`, the derivative of `so21Invariant F G` vanishes where `G x ≠ 0`. -/
theorem so21Invariant_deriv_eq_zero {M F G : ℝ → ℝ} {U : Set ℝ}
    (hODE : IsSo21CoupledODE M F G U) {x : ℝ} (hx : x ∈ U) (hG : G x ≠ 0) :
    deriv (so21Invariant F G) x = 0 :=
  (hasDerivAt_so21Invariant_zero hODE hx hG).deriv

/-- On any open preconnected subset `V ⊆ U` where `G` is nonvanishing, `so21Invariant F G` is
constant. -/
theorem so21Invariant_const_on {M F G : ℝ → ℝ} {U V : Set ℝ}
    (hODE : IsSo21CoupledODE M F G U) (hVU : V ⊆ U) (hV : IsOpen V) (hVc : IsPreconnected V)
    (hG : ∀ y ∈ V, G y ≠ 0) {x y : ℝ} (hx : x ∈ V) (hy : y ∈ V) :
    so21Invariant F G x = so21Invariant F G y :=
  hV.is_const_of_deriv_eq_zero hVc
    (fun z hz ↦ (hasDerivAt_so21Invariant_zero hODE (hVU hz) (hG z hz)).differentiableAt
      |>.differentiableWithinAt)
    (fun z hz ↦ so21Invariant_deriv_eq_zero hODE (hVU hz) (hG z hz)) hx hy

/-- Family I `F` function: `F(x) = tanh(u(x) - c)`. -/
def familyIF (u : ℝ → ℝ) (c x : ℝ) : ℝ := Real.tanh (u x - c)
/-- Unapplied definitional equation for `familyIF`. -/
theorem familyIF_def : familyIF = fun (u : ℝ → ℝ) (c x : ℝ) ↦ Real.tanh (u x - c) := by rfl
/-- Applied definitional equation for `familyIF`. -/
@[simp] theorem familyIF_apply (u : ℝ → ℝ) (c x : ℝ) :
    familyIF u c x = Real.tanh (u x - c) := by rfl

/-- Family I `G` function: `G(x) = b * sech(u(x) - c)`. -/
def familyIG (u : ℝ → ℝ) (b c x : ℝ) : ℝ := b * (Real.cosh (u x - c))⁻¹
/-- Unapplied definitional equation for `familyIG`. -/
theorem familyIG_def :
    familyIG = fun (u : ℝ → ℝ) (b c x : ℝ) ↦ b * (Real.cosh (u x - c))⁻¹ := by rfl
/-- Applied definitional equation for `familyIG`. -/
@[simp] theorem familyIG_apply (u : ℝ → ℝ) (b c x : ℝ) :
    familyIG u b c x = b * (Real.cosh (u x - c))⁻¹ := by rfl

/-- Family I solves the $\mathrm{so}(2, 1)$ coupled ODE system whenever `u' = √M` and `M > 0`. -/
theorem isSo21CoupledODE_familyI {M u : ℝ → ℝ} {U : Set ℝ}
    (hM_pos : ∀ x ∈ U, 0 < M x) (hu : ∀ x ∈ U, HasDerivAt u (√(M x)) x) (b c : ℝ) :
    IsSo21CoupledODE M (familyIF u c) (familyIG u b c) U where
  pos := hM_pos
  hasDerivAt_F x hx := by
    have hc := (Real.hasDerivAt_tanh (u x - c)).comp x ((hu x hx).sub_const c)
    rw [show 1 / Real.cosh (u x - c) ^ 2 * √(M x) =
      √(M x) * (1 - Real.tanh (u x - c) ^ 2) by rw [Real.one_sub_tanh_sq]; ring] at hc
    simpa only [familyIF_def, Function.comp_def] using hc
  hasDerivAt_G x hx := by
    have hc := ((Real.hasDerivAt_inv_cosh (u x - c)).comp x ((hu x hx).sub_const c)).const_mul b
    rw [show b * (-Real.tanh (u x - c) * (Real.cosh (u x - c))⁻¹ * √(M x)) =
      -√(M x) * Real.tanh (u x - c) * (b * (Real.cosh (u x - c))⁻¹) by ring] at hc
    simpa only [familyIG_def, familyIF_def, Function.comp_def] using hc

/-- Value of the first integral for Family I: $\omega = -1/b^2 < 0$ when `b ≠ 0`. -/
theorem so21Invariant_familyI (u : ℝ → ℝ) {b : ℝ} (hb : b ≠ 0) (c x : ℝ) :
    so21Invariant (familyIF u c) (familyIG u b c) x = -(1 / b ^ 2) := by
  have hcosh := (Real.cosh_pos (u x - c)).ne'
  rw [so21Invariant_apply, familyIF_apply, familyIG_apply,
    show Real.tanh (u x - c) ^ 2 - 1 = -(1 / Real.cosh (u x - c) ^ 2) by
      linarith [Real.one_sub_tanh_sq (u x - c)]]
  field_simp [hb, hcosh]

/-- Family II `F` function: constant `F(x) = s` (with `s = ±1`). -/
def familyIIF (s : ℝ) (_ : ℝ) : ℝ := s
/-- Unapplied definitional equation for `familyIIF`. -/
theorem familyIIF_def : familyIIF = fun (s : ℝ) (_ : ℝ) ↦ s := by rfl
/-- Applied definitional equation for `familyIIF`. -/
@[simp] theorem familyIIF_apply (s x : ℝ) : familyIIF s x = s := by rfl

/-- Family II `G` function: `G(x) = b * exp(-s * u(x))`. -/
def familyIIG (u : ℝ → ℝ) (s b x : ℝ) : ℝ := b * Real.exp (-s * u x)
/-- Unapplied definitional equation for `familyIIG`. -/
theorem familyIIG_def :
    familyIIG = fun (u : ℝ → ℝ) (s b x : ℝ) ↦ b * Real.exp (-s * u x) := by rfl
/-- Applied definitional equation for `familyIIG`. -/
@[simp] theorem familyIIG_apply (u : ℝ → ℝ) (s b x : ℝ) :
    familyIIG u s b x = b * Real.exp (-s * u x) := by rfl

/-- Family II solves the $\mathrm{so}(2, 1)$ coupled ODE system when `s ^ 2 = 1`. -/
theorem isSo21CoupledODE_familyII {M u : ℝ → ℝ} {U : Set ℝ}
    (hM_pos : ∀ x ∈ U, 0 < M x) (hu : ∀ x ∈ U, HasDerivAt u (√(M x)) x)
    {s : ℝ} (hs : s ^ 2 = 1) (b : ℝ) :
    IsSo21CoupledODE M (familyIIF s) (familyIIG u s b) U where
  pos := hM_pos
  hasDerivAt_F x _ := by
    rw [familyIIF_def, show √(M x) * (1 - s ^ 2) = 0 by rw [hs]; ring]; exact hasDerivAt_const x s
  hasDerivAt_G x hx := by
    have hexp := (((hu x hx).const_mul (-s)).exp).const_mul b
    rw [show b * (Real.exp (-s * u x) * (-s * √(M x))) =
      -√(M x) * s * (b * Real.exp (-s * u x)) by ring] at hexp
    simpa only [familyIIG_def, familyIIF_def] using hexp

/-- Value of the first integral for Family II: $\omega = 0$ when `s ^ 2 = 1`. -/
theorem so21Invariant_familyII (u : ℝ → ℝ) {s : ℝ} (hs : s ^ 2 = 1) (b x : ℝ) :
    so21Invariant (familyIIF s) (familyIIG u s b) x = 0 := by
  rw [so21Invariant_apply, familyIIF_apply, hs, sub_self, zero_div]

/-- Family III `F` function: `F(x) = coth(u(x) - c) = (tanh(u(x) - c))⁻¹`. -/
def familyIIIF (u : ℝ → ℝ) (c x : ℝ) : ℝ := (Real.tanh (u x - c))⁻¹
/-- Unapplied definitional equation for `familyIIIF`. -/
theorem familyIIIF_def :
    familyIIIF = fun (u : ℝ → ℝ) (c x : ℝ) ↦ (Real.tanh (u x - c))⁻¹ := by rfl
/-- Applied definitional equation for `familyIIIF`. -/
@[simp] theorem familyIIIF_apply (u : ℝ → ℝ) (c x : ℝ) :
    familyIIIF u c x = (Real.tanh (u x - c))⁻¹ := by rfl

/-- Family III `G` function: `G(x) = b * csch(u(x) - c)`. -/
def familyIIIG (u : ℝ → ℝ) (b c x : ℝ) : ℝ := b * (Real.sinh (u x - c))⁻¹
/-- Unapplied definitional equation for `familyIIIG`. -/
theorem familyIIIG_def :
    familyIIIG = fun (u : ℝ → ℝ) (b c x : ℝ) ↦ b * (Real.sinh (u x - c))⁻¹ := by rfl
/-- Applied definitional equation for `familyIIIG`. -/
@[simp] theorem familyIIIG_apply (u : ℝ → ℝ) (b c x : ℝ) :
    familyIIIG u b c x = b * (Real.sinh (u x - c))⁻¹ := by rfl

/-- Family III solves the $\mathrm{so}(2, 1)$ coupled ODE system where `u x - c ≠ 0`. -/
theorem isSo21CoupledODE_familyIII {M u : ℝ → ℝ} {U : Set ℝ}
    (hM_pos : ∀ x ∈ U, 0 < M x) (hu : ∀ x ∈ U, HasDerivAt u (√(M x)) x)
    (b c : ℝ) (huc : ∀ x ∈ U, u x - c ≠ 0) :
    IsSo21CoupledODE M (familyIIIF u c) (familyIIIG u b c) U where
  pos := hM_pos
  hasDerivAt_F x hx := by
    have ht := huc x hx; have hsh := sinh_ne_zero_of_ne_zero ht
    have hch := (Real.cosh_pos (u x - c)).ne'
    have hc := (Real.hasDerivAt_tanh (u x - c)).comp x ((hu x hx).sub_const c)
    dsimp only [Function.comp_def] at hc
    have hinv := hc.fun_inv (tanh_ne_zero_of_ne_zero ht)
    rw [show -(1 / Real.cosh (u x - c) ^ 2 * √(M x)) / Real.tanh (u x - c) ^ 2 =
        √(M x) * (1 - (Real.tanh (u x - c))⁻¹ ^ 2) by
      have : 1 - (Real.tanh (u x - c))⁻¹ ^ 2 = -(Real.sinh (u x - c))⁻¹ ^ 2 := by
        linarith [inv_tanh_sq_sub_one ht]
      rw [this, Real.tanh_eq_sinh_div_cosh]; field_simp [hsh, hch]] at hinv
    simpa only [familyIIIF_def] using hinv
  hasDerivAt_G x hx := by
    have ht := huc x hx; have hsh := sinh_ne_zero_of_ne_zero ht
    have hch := (Real.cosh_pos (u x - c)).ne'
    have hc := (Real.hasDerivAt_sinh (u x - c)).comp x ((hu x hx).sub_const c)
    dsimp only [Function.comp_def] at hc
    have hinv := (hc.fun_inv hsh).const_mul b
    rw [show b * (-(Real.cosh (u x - c) * √(M x)) / Real.sinh (u x - c) ^ 2) =
        -√(M x) * (Real.tanh (u x - c))⁻¹ * (b * (Real.sinh (u x - c))⁻¹) by
      rw [Real.tanh_eq_sinh_div_cosh, inv_div]; field_simp [hsh, hch]] at hinv
    simpa only [familyIIIG_def, familyIIIF_def] using hinv

/-- Value of the first integral for Family III: $\omega = 1/b^2 > 0$ when `b ≠ 0` and
`u x - c ≠ 0`. -/
theorem so21Invariant_familyIII (u : ℝ → ℝ) {b : ℝ} (hb : b ≠ 0) (c x : ℝ)
    (huc : u x - c ≠ 0) :
    so21Invariant (familyIIIF u c) (familyIIIG u b c) x = 1 / b ^ 2 := by
  have hsh := sinh_ne_zero_of_ne_zero huc
  rw [so21Invariant_apply, familyIIIF_apply, familyIIIG_apply, inv_tanh_sq_sub_one huc]
  field_simp [hb, hsh]

/-! ### Nonvanishing of `G` and classification of `IsSo21CoupledODE` on connected open sets -/

private theorem eq_zero_right_of_deriv_bound {G B : ℝ → ℝ} {y r K : ℝ} (hr : 0 < r)
    (hG0 : G y = 0) (hGd : ∀ t ∈ Set.Icc y (y + r), HasDerivAt G (B t * G t) t)
    (hB : ∀ t ∈ Set.Icc y (y + r), |B t| ≤ K) {z : ℝ} (hz : z ∈ Set.Icc y (y + r)) :
    G z = 0 := by
  let g : ℝ → ℝ := fun t ↦ G t ^ 2 * Real.exp (-(2 * K) * (t - y))
  have hg_d : ∀ t ∈ Set.Icc y (y + r), HasDerivAt g
      ((2 * G t * (B t * G t) - 2 * K * G t ^ 2) * Real.exp (-(2 * K) * (t - y))) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ G s ^ 2) (2 * G t ^ 1 * (B t * G t)) t := by
      simpa using (hGd t ht).fun_pow 2
    convert h1.fun_mul (((hasDerivAt_id' t).sub_const y).const_mul (-(2 * K))).exp using 1; ring
  have hg_anti : AntitoneOn g (Set.Icc y (y + r)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc y (y + r))
      (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have := abs_le.mp (hB t (interior_subset ht))
        rw [(hg_d t (interior_subset ht)).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (G t)]) (Real.exp_pos _).le
  have h0 : g z = 0 := le_antisymm
    ((by simp [g, hG0] : g y = 0) ▸ hg_anti ⟨le_rfl, by linarith⟩ hz hz.1)
    (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_right (Real.exp_pos _).ne')

private theorem eq_zero_nhds_of_hasDerivAt_linear {M F G : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hM : ContinuousOn M U) (hODE : IsSo21CoupledODE M F G U)
    {y : ℝ} (hy : y ∈ U) (hGy : G y = 0) :
    ∃ r > 0, ∀ z ∈ Set.Icc (y - r) (y + r), G z = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
  set r := ε / 2 with hr_eq; have hr : 0 < r := half_pos hε
  have hIcc : Set.Icc (y - r) (y + r) ⊆ U := fun z hz ↦ by
    apply hball; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2, hr_eq]
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hM.sqrt.mul fun z hz ↦ (hODE.hasDerivAt_F z hz).continuousAt.continuousWithinAt).mono hIcc)
  have hbd : ∀ t ∈ Set.Icc (y - r) (y + r), |-√(M t) * F t| ≤ K := fun t ht ↦ by
    rw [neg_mul, abs_neg]; simpa [Real.norm_eq_abs] using hK t ht
  refine ⟨r, hr, fun z hz ↦ ?_⟩
  rcases le_total y z with hyz | hzy
  · exact eq_zero_right_of_deriv_bound hr hGy
      (fun t ht ↦ by simpa [mul_assoc] using hODE.hasDerivAt_G t (hIcc ⟨by linarith [ht.1], ht.2⟩))
      (fun t ht ↦ hbd t ⟨by linarith [ht.1], ht.2⟩) ⟨hyz, hz.2⟩
  · let Gr : ℝ → ℝ := fun t ↦ G (2 * y - t); let Br : ℝ → ℝ :=
    fun t ↦ √(M (2 * y - t)) * F (2 * y - t)
    have hG0' : Gr y = 0 := by dsimp only [Gr]; rw [show 2 * y - y = y by ring]; exact hGy
    have h0 := eq_zero_right_of_deriv_bound (G := Gr) (B := Br) (y := y) hr hG0'
      (fun t ht ↦ by
        have hc := (hODE.hasDerivAt_G (2 * y - t)
          (hIcc ⟨by linarith [ht.2], by linarith [ht.1]⟩)).comp t
          ((hasDerivAt_id' t).const_sub (2 * y))
        dsimp only [Function.comp_def] at hc; convert hc using 1; dsimp only [Br]; ring)
      (fun t ht ↦ by
        have h1 := hbd (2 * y - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [neg_mul, abs_neg] at h1; exact h1)
      (z := 2 * y - z) ⟨by linarith, by linarith [hz.1]⟩
    dsimp only [Gr] at h0; simpa [sub_sub_cancel] using h0

/-- On a connected open set `U` with continuous mass `M`, any solution of `IsSo21CoupledODE`
with `G x₀ ≠ 0` at a single point has `G x ≠ 0` everywhere on `U`. -/
theorem so21_G_ne_zero_of_isPreconnected {M F G : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hM : ContinuousOn M U)
    (hODE : IsSo21CoupledODE M F G U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) (hG₀ : G x₀ ≠ 0) :
    ∀ x ∈ U, G x ≠ 0 := by
  let S₀ : Set ℝ := {x ∈ U | G x = 0}; let S₁ : Set ℝ := {x ∈ U | G x ≠ 0}
  have hS₀_open : IsOpen S₀ := by
    rw [Metric.isOpen_iff]; intro y hy
    obtain ⟨r, hr, hzero⟩ := eq_zero_nhds_of_hasDerivAt_linear hU hM hODE hy.1 hy.2
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy.1
    refine ⟨min r ε, lt_min hr hε, fun z hz ↦ ⟨hball (lt_of_lt_of_le hz (min_le_right r ε)), ?_⟩⟩
    have hlt := abs_lt.mp (by
      simpa [Metric.mem_ball, Real.dist_eq] using lt_of_lt_of_le hz (min_le_left r ε))
    exact hzero z ⟨by linarith, by linarith⟩
  have hG_cont : ContinuousOn G U :=
    fun z hz ↦ (hODE.hasDerivAt_G z hz).continuousAt.continuousWithinAt
  have hS₁_open : IsOpen S₁ := hG_cont.isOpen_inter_preimage hU isOpen_ne
  intro x hx hGx
  obtain ⟨z, _, hz0, hz1⟩ := hUc S₀ S₁ hS₀_open hS₁_open
    (fun z hz ↦ by by_cases hGz : G z = 0 <;> [exact Or.inl ⟨hz, hGz⟩; exact Or.inr ⟨hz, hGz⟩])
    ⟨x, hx, ⟨hx, hGx⟩⟩ ⟨x₀, hx₀, ⟨hx₀, hG₀⟩⟩
  exact hz1.2 hz0.2

private theorem sign_const_on_isPreconnected {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hf : ContinuousOn f U)
    (hne : ∀ x ∈ U, f x ≠ 0) {x₀ : ℝ} (hx₀ : x₀ ∈ U) :
    (∀ x ∈ U, 0 < f x) ∨ (∀ x ∈ U, f x < 0) := by
  let P : Set ℝ := {x ∈ U | 0 < f x}; let N : Set ℝ := {x ∈ U | f x < 0}
  have hP : IsOpen P := hf.isOpen_inter_preimage hU isOpen_Ioi
  have hN : IsOpen N := hf.isOpen_inter_preimage hU isOpen_Iio
  have hcov : U ⊆ P ∪ N := fun z hz ↦ by
    rcases lt_or_gt_of_ne (hne z hz) with h | h <;> [exact Or.inr ⟨hz, h⟩; exact Or.inl ⟨hz, h⟩]
  rcases lt_or_gt_of_ne (hne x₀ hx₀) with hlt | hgt
  · right; intro x hx; by_contra hnot
    obtain ⟨z, _, hzP, hzN⟩ := hUc P N hP hN hcov
      ⟨x, hx, ⟨hx, lt_of_le_of_ne (not_lt.mp hnot) (hne x hx).symm⟩⟩ ⟨x₀, hx₀, ⟨hx₀, hlt⟩⟩
    linarith [hzP.2, hzN.2]
  · left; intro x hx; by_contra hnot
    obtain ⟨z, _, hzP, hzN⟩ := hUc P N hP hN hcov
      ⟨x₀, hx₀, ⟨hx₀, hgt⟩⟩ ⟨x, hx, ⟨hx, lt_of_le_of_ne (not_lt.mp hnot) (hne x hx)⟩⟩
    linarith [hzP.2, hzN.2]

private theorem artanh_sub_const_on {M u f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hu : ∀ x ∈ U, HasDerivAt u (√(M x)) x)
    (hf_sq : ∀ x ∈ U, f x ^ 2 < 1) (hf_d : ∀ x ∈ U, HasDerivAt f (√(M x) * (1 - f x ^ 2)) x) :
    ∃ c : ℝ, ∀ x ∈ U, f x = Real.tanh (u x - c) := by
  have hf_Ioo : ∀ x ∈ U, f x ∈ Set.Ioo (-1 : ℝ) 1 := fun x hx ↦ by
    have := hf_sq x hx; exact ⟨by nlinarith, by nlinarith⟩
  have hd0 : ∀ x ∈ U, HasDerivAt (fun t ↦ u t - Real.artanh (f t)) 0 x := fun x hx ↦ by
    have h2 := (hf_d x hx).artanh (hf_Ioo x hx)
    have hne : 1 - f x ^ 2 ≠ 0 := by linarith [hf_sq x hx]
    rw [show (1 - f x ^ 2)⁻¹ * (√(M x) * (1 - f x ^ 2)) = √(M x) by field_simp [hne]] at h2
    simpa using (hu x hx).fun_sub h2
  obtain ⟨c, hc⟩ := hU.exists_is_const_of_deriv_eq_zero hUc
    (fun x hx ↦ (hd0 x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hd0 x hx).deriv)
  exact ⟨c, fun x hx ↦ by
    rw [← show Real.artanh (f x) = u x - c by linarith [hc x hx], Real.tanh_artanh (hf_Ioo x hx)]⟩

private theorem exists_signed_param {G s : ℝ → ℝ} {U : Set ℝ} {bp : ℝ} (hbp : 0 < bp)
    (hG_sign : (∀ x ∈ U, 0 < G x) ∨ (∀ x ∈ U, G x < 0))
    (hs_sign : (∀ x ∈ U, 0 < s x) ∨ (∀ x ∈ U, s x < 0))
    (hG_sq : ∀ x ∈ U, G x ^ 2 = (bp * s x) ^ 2) :
    ∃ b : ℝ, b ≠ 0 ∧ b ^ 2 = bp ^ 2 ∧ ∀ x ∈ U, G x = b * s x := by
  have hmatch : ∀ b : ℝ, b ≠ 0 → b ^ 2 = bp ^ 2 → (∀ x ∈ U, 0 < G x * (b * s x)) →
      ∃ b' : ℝ, b' ≠ 0 ∧ b' ^ 2 = bp ^ 2 ∧ ∀ x ∈ U, G x = b' * s x := fun b hb hbsq hpos ↦
    ⟨b, hb, hbsq, fun x hx ↦ by
      have hsq : G x ^ 2 = (b * s x) ^ 2 := by rw [hG_sq x hx, mul_pow, ← hbsq, ← mul_pow]
      have hprod := hpos x hx
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
      · exact heq
      · exfalso; rw [heq] at hprod; have := sq_nonneg (b * s x); linarith⟩
  rcases hG_sign with hGp | hGn <;> rcases hs_sign with hsp | hsn
  · exact hmatch bp hbp.ne' rfl fun x hx ↦ mul_pos (hGp x hx) (mul_pos hbp (hsp x hx))
  · exact hmatch (-bp) (neg_ne_zero.mpr hbp.ne') (neg_sq bp) fun x hx ↦
      mul_pos (hGp x hx) (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hbp) (hsn x hx))
  · exact hmatch (-bp) (neg_ne_zero.mpr hbp.ne') (neg_sq bp) fun x hx ↦
      mul_pos_of_neg_of_neg (hGn x hx) (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hbp) (hsp x hx))
  · exact hmatch bp hbp.ne' rfl fun x hx ↦
      mul_pos_of_neg_of_neg (hGn x hx) (mul_neg_of_pos_of_neg hbp (hsn x hx))

/-- Classification of `IsSo21CoupledODE` on a connected open set `U` with PCT coordinate `u`
(`u' = √M`): if `G` is not identically zero on `U`, then `so21Invariant F G` is a constant `ω`,
and `(F, G)` belongs to Family I (`ω < 0`), Family II (`ω = 0`), or Family III (`ω > 0`). -/
theorem so21CoupledODE_classification {M u F G : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hM : ContinuousOn M U)
    (hODE : IsSo21CoupledODE M F G U) (hu : ∀ x ∈ U, HasDerivAt u (√(M x)) x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ U) (hG₀ : G x₀ ≠ 0) :
    ∃ ω : ℝ, (∀ x ∈ U, so21Invariant F G x = ω) ∧
      ((ω < 0 ∧ ∃ b c : ℝ, b ≠ 0 ∧ ω = -(1 / b ^ 2) ∧
          (∀ x ∈ U, F x ^ 2 < 1 ∧ F x = familyIF u c x ∧ G x = familyIG u b c x)) ∨
        (ω = 0 ∧ ∃ s b : ℝ, s ^ 2 = 1 ∧ b ≠ 0 ∧
          (∀ x ∈ U, F x = familyIIF s x ∧ G x = familyIIG u s b x)) ∨
        (0 < ω ∧ ∃ b c : ℝ, b ≠ 0 ∧ ω = 1 / b ^ 2 ∧
          (∀ x ∈ U, 1 < F x ^ 2 ∧ u x - c ≠ 0 ∧
            F x = familyIIIF u c x ∧ G x = familyIIIG u b c x))) := by
  have hG_ne := so21_G_ne_zero_of_isPreconnected hU hUc hM hODE hx₀ hG₀
  set ω := so21Invariant F G x₀
  have hω : ∀ x ∈ U, so21Invariant F G x = ω :=
    fun x hx ↦ so21Invariant_const_on hODE subset_rfl hU hUc hG_ne hx hx₀
  have hrel : ∀ x ∈ U, F x ^ 2 - 1 = ω * G x ^ 2 := fun x hx ↦ by
    have h := hω x hx; rwa [so21Invariant_apply, div_eq_iff (pow_ne_zero 2 (hG_ne x hx))] at h
  have hG_sign := sign_const_on_isPreconnected hU hUc
    (fun z hz ↦ (hODE.hasDerivAt_G z hz).continuousAt.continuousWithinAt) hG_ne hx₀
  refine ⟨ω, hω, ?_⟩
  rcases lt_trichotomy ω 0 with hlt | heq0 | hgt
  · left
    have hF_sq : ∀ x ∈ U, F x ^ 2 < 1 := fun x hx ↦ by
      have := sq_pos_of_ne_zero (hG_ne x hx); nlinarith [hrel x hx]
    obtain ⟨c, hc⟩ := artanh_sub_const_on hU hUc hu hF_sq hODE.hasDerivAt_F
    let bp : ℝ := (√(-ω))⁻¹
    have hbp : 0 < bp := inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hlt))
    have hωp : ω = -(1 / bp ^ 2) := by
      simp only [bp, inv_pow, one_div, inv_inv, Real.sq_sqrt (neg_pos.mpr hlt).le, neg_neg]
    have hG_sq : ∀ x ∈ U, G x ^ 2 = (bp * (Real.cosh (u x - c))⁻¹) ^ 2 := fun x hx ↦ by
      have h1 := hrel x hx; rw [hc x hx, hωp] at h1
      have h2 : Real.tanh (u x - c) ^ 2 - 1 = -((Real.cosh (u x - c))⁻¹ ^ 2) := by
        have h := Real.one_sub_tanh_sq (u x - c); rw [one_div, ← inv_pow] at h; linarith
      rw [h2] at h1
      have h3 : G x ^ 2 = bp ^ 2 * (Real.cosh (u x - c))⁻¹ ^ 2 := by
        field_simp [hbp.ne'] at h1 ⊢; linarith
      rw [h3, mul_pow]
    obtain ⟨b, hb, hbsq, hG_eq⟩ := exists_signed_param hbp hG_sign
      (Or.inl fun x _ ↦ inv_pos.mpr (Real.cosh_pos _)) hG_sq
    exact ⟨hlt, b, c, hb, by rw [hωp, hbsq], fun x hx ↦ ⟨hF_sq x hx, hc x hx, hG_eq x hx⟩⟩
  · right; left
    have hF_sq : ∀ x ∈ U, F x ^ 2 = 1 := fun x hx ↦ by
      have h := hrel x hx; rw [heq0, zero_mul] at h; linarith
    have hdF : ∀ x ∈ U, HasDerivAt F 0 x := fun x hx ↦ by
      have h := hODE.hasDerivAt_F x hx; rwa [hF_sq x hx, sub_self, mul_zero] at h
    set s := F x₀
    have hF_eq : ∀ x ∈ U, F x = familyIIF s x := fun x hx ↦
      hU.is_const_of_deriv_eq_zero hUc
        (fun z hz ↦ (hdF z hz).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hdF z hz).deriv) hx hx₀
    have hdG : ∀ x ∈ U, HasDerivAt (fun t ↦ G t * Real.exp (s * u t)) 0 x := fun x hx ↦ by
      have h1 := hODE.hasDerivAt_G x hx; rw [hF_eq x hx, familyIIF_apply] at h1
      convert h1.fun_mul ((hu x hx).const_mul s).exp using 1; ring
    obtain ⟨b, hb⟩ := hU.exists_is_const_of_deriv_eq_zero hUc
      (fun x hx ↦ (hdG x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hdG x hx).deriv)
    have hb_ne : b ≠ 0 := by rw [← hb x₀ hx₀]; exact mul_ne_zero hG₀ (Real.exp_pos _).ne'
    refine ⟨heq0, s, b, hF_sq x₀ hx₀, hb_ne, fun x hx ↦ ⟨hF_eq x hx, ?_⟩⟩
    rw [familyIIG_apply, ← hb x hx, mul_assoc, ← Real.exp_add,
      show s * u x + -s * u x = 0 by ring, Real.exp_zero, mul_one]
  · right; right
    have hF_sq : ∀ x ∈ U, 1 < F x ^ 2 := fun x hx ↦ by
      have := sq_pos_of_ne_zero (hG_ne x hx); nlinarith [hrel x hx]
    have hF_ne : ∀ x ∈ U, F x ≠ 0 := fun x hx h0 ↦ by
      have := hF_sq x hx; rw [h0] at this; norm_num at this
    have hFinv_sq : ∀ x ∈ U, (F x)⁻¹ ^ 2 < 1 := fun x hx ↦ by
      rw [inv_pow, inv_lt_one_iff₀]; exact Or.inr (hF_sq x hx)
    have hFinv_d : ∀ x ∈ U, HasDerivAt (fun t ↦ (F t)⁻¹) (√(M x) * (1 - (F x)⁻¹ ^ 2)) x :=
      fun x hx ↦ by
        convert (hODE.hasDerivAt_F x hx).fun_inv (hF_ne x hx) using 1
        field_simp [hF_ne x hx]; ring
    obtain ⟨c, hc⟩ := artanh_sub_const_on hU hUc hu hFinv_sq hFinv_d
    have huc_ne : ∀ x ∈ U, u x - c ≠ 0 := fun x hx h0 ↦ by
      have h1 : (F x)⁻¹ = 0 := by rw [hc x hx, h0, Real.tanh_zero]
      exact inv_ne_zero (hF_ne x hx) h1
    have hF_eq : ∀ x ∈ U, F x = familyIIIF u c x := fun x hx ↦ by
      rw [familyIIIF_apply, ← hc x hx, inv_inv]
    have hu_cont : ContinuousOn u U := fun z hz ↦ (hu z hz).continuousAt.continuousWithinAt
    have hsh_sign := sign_const_on_isPreconnected hU hUc
      (Real.continuous_sinh.comp_continuousOn (hu_cont.sub continuousOn_const))
      (fun x hx ↦ sinh_ne_zero_of_ne_zero (huc_ne x hx)) hx₀
    let bp : ℝ := (√ω)⁻¹
    have hbp : 0 < bp := inv_pos.mpr (Real.sqrt_pos.mpr hgt)
    have hωp : ω = 1 / bp ^ 2 := by
      simp only [bp, inv_pow, one_div, inv_inv, Real.sq_sqrt hgt.le]
    have hG_sq : ∀ x ∈ U, G x ^ 2 = (bp * (Real.sinh (u x - c))⁻¹) ^ 2 := fun x hx ↦ by
      have h1 := hrel x hx
      rw [hF_eq x hx, familyIIIF_apply, inv_tanh_sq_sub_one (huc_ne x hx), hωp] at h1
      have h2 : G x ^ 2 = bp ^ 2 * (Real.sinh (u x - c))⁻¹ ^ 2 := by
        field_simp [hbp.ne'] at h1 ⊢; linarith
      rw [h2, mul_pow]
    obtain ⟨b, hb, hbsq, hG_eq⟩ := exists_signed_param hbp hG_sign
      (hsh_sign.imp (fun h x hx ↦ inv_pos.mpr (h x hx)) (fun h x hx ↦ inv_lt_zero.mpr (h x hx)))
      hG_sq
    exact ⟨hgt, b, c, hb, by rw [hωp, hbsq], fun x hx ↦
      ⟨hF_sq x hx, huc_ne x hx, hF_eq x hx, hG_eq x hx⟩⟩

/-! ### Ladder ground state, exact raising action, source discrepancy disproof, and sharp repair -/

/-- Algebraic ladder ground state $\chi_0(x) = |G(x)|^{k - 1/2} \exp(\Phi(x))$. -/
def ladderGroundState (G Φ : ℝ → ℝ) (k x : ℝ) : ℂ :=
  ((|G x| ^ (k - 1 / 2) * Real.exp (Φ x) : ℝ) : ℂ)
/-- Unapplied definitional equation for `ladderGroundState`. -/
theorem ladderGroundState_def :
    ladderGroundState = fun (G Φ : ℝ → ℝ) (k x : ℝ) ↦
      ((|G x| ^ (k - 1 / 2) * Real.exp (Φ x) : ℝ) : ℂ) := by rfl
/-- Applied definitional equation for `ladderGroundState`. -/
@[simp] theorem ladderGroundState_apply (G Φ : ℝ → ℝ) (k x : ℝ) :
    ladderGroundState G Φ k x = ((|G x| ^ (k - 1 / 2) * Real.exp (Φ x) : ℝ) : ℂ) := by rfl

private theorem hasDerivAt_ladderGroundState {M F G Φ : ℝ → ℝ} {k x : ℝ}
    (hGx : 0 < G x) (hG : HasDerivAt G (-√(M x) * F x * G x) x)
    (hΦ : HasDerivAt Φ (√(M x) * G x) x) :
    HasDerivAt (ladderGroundState G Φ k)
      (((√(M x) * ((1 / 2 - k) * F x + G x) : ℝ) : ℂ) * ladderGroundState G Φ k x) x := by
  have hev : ladderGroundState G Φ k =ᶠ[nhds x]
      fun t ↦ ((G t ^ (k - 1 / 2) * Real.exp (Φ t) : ℝ) : ℂ) := by
    filter_upwards [hG.continuousAt.eventually (lt_mem_nhds hGx)] with t ht
    rw [ladderGroundState_apply, abs_of_pos ht]
  have hrpow : HasDerivAt (fun t ↦ G t ^ (k - 1 / 2))
      ((k - 1 / 2) * G x ^ (k - 1 / 2 - 1) * (-√(M x) * F x * G x)) x :=
    (Real.hasDerivAt_rpow_const (p := k - 1 / 2) (Or.inl hGx.ne')).comp x hG
  have hreal : HasDerivAt (fun t ↦ G t ^ (k - 1 / 2) * Real.exp (Φ t))
      ((√(M x) * ((1 / 2 - k) * F x + G x)) * (G x ^ (k - 1 / 2) * Real.exp (Φ x))) x := by
    have hpow : G x ^ (k - 1 / 2 - 1) * G x = G x ^ (k - 1 / 2) := by
      conv_rhs => rw [show k - 1 / 2 = (k - 1 / 2 - 1) + 1 by ring]
      rw [Real.rpow_add hGx, Real.rpow_one]
    have hderiv :
        (k - 1 / 2) * G x ^ (k - 1 / 2 - 1) * (-√(M x) * F x * G x) * Real.exp (Φ x) +
          G x ^ (k - 1 / 2) * (Real.exp (Φ x) * (√(M x) * G x)) =
        √(M x) * ((1 / 2 - k) * F x + G x) * (G x ^ (k - 1 / 2) * Real.exp (Φ x)) := by
      calc
        _ = -(k - 1 / 2) * √(M x) * F x * (G x ^ (k - 1 / 2 - 1) * G x) * Real.exp (Φ x) +
              G x ^ (k - 1 / 2) * (Real.exp (Φ x) * (√(M x) * G x)) := by ring
        _ = _ := by rw [hpow]; ring
    convert hrpow.fun_mul hΦ.exp using 1; exact hderiv.symm
  rw [ladderGroundState_apply, abs_of_pos hGx]
  simpa only [Complex.ofReal_mul] using hreal.ofReal_comp.congr_of_eventuallyEq hev

private theorem deriv_sepBasisState_x {M F G Φ : ℝ → ℝ} {k x : ℝ} (φ : ℝ)
    (hGx : 0 < G x) (hG : HasDerivAt G (-√(M x) * F x * G x) x)
    (hΦ : HasDerivAt Φ (√(M x) * G x) x) :
    deriv (fun u ↦ sepBasisState (ladderGroundState G Φ k) k u φ) x =
      (((√(M x) * ((1 / 2 - k) * F x + G x) : ℝ) : ℂ) * ladderGroundState G Φ k x) *
        Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) := by
  simpa only [sepBasisState_def] using
    ((hasDerivAt_ladderGroundState (k := k) hGx hG hΦ).mul_const _).deriv

private theorem deriv_sepBasisState_phi (χ : ℝ → ℂ) (k x φ : ℝ) :
    deriv (fun θ ↦ sepBasisState χ k x θ) φ =
      χ x * (Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) * (Complex.I * (k : ℂ))) := by
  have hc : HasDerivAt (fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) * (Complex.I * (k : ℂ))) φ :=
    (by simpa using (hasDerivAt_id φ).ofReal_comp.const_mul (Complex.I * (k : ℂ)) :
      HasDerivAt (fun θ : ℝ ↦ Complex.I * (k : ℂ) * (θ : ℂ)) (Complex.I * (k : ℂ)) φ).cexp
  simpa only [sepBasisState_def] using (hc.const_mul (χ x)).deriv

/-- The lowering operator annihilates the separated ground state:
$J_- (\chi_0 e^{ik\phi}) = 0$. -/
theorem soGenJMinus_ladderGroundState {M F G Φ : ℝ → ℝ} {k x : ℝ} (φ : ℝ)
    (hMx : 0 < M x) (hGx : 0 < G x)
    (hG : HasDerivAt G (-√(M x) * F x * G x) x) (hΦ : HasDerivAt Φ (√(M x) * G x) x) :
    soGenJMinus M F G (sepBasisState (ladderGroundState G Φ k) k) x φ = 0 := by
  have hcancel : (√(M x) : ℂ)⁻¹ * (√(M x) : ℂ) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hMx))
  rw [soGenJMinus_apply, deriv_sepBasisState_x φ hGx hG hΦ,
    deriv_sepBasisState_phi (ladderGroundState G Φ k) k x φ, sepBasisState_apply]
  set e1 := Complex.exp (-Complex.I * (φ : ℂ)); set e2 :=
    Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))
  set sM := (√(M x) : ℂ); set isM := (√(M x) : ℂ)⁻¹
  calc
    _ = e1 * e2 * ladderGroundState G Φ k x *
          (-(isM * sM) * ((1 / 2 - (k : ℂ)) * (F x : ℂ) + (G x : ℂ)) +
            (F x : ℂ) * (Complex.I ^ 2 * (k : ℂ) + 1 / 2) + (G x : ℂ)) := by push_cast; ring
    _ = 0 := by rw [hcancel, Complex.I_sq]; ring

/-- The ground state `ladderGroundState G Φ k` solves the inverse-square-root PDM Schr\"odinger
equation with potential `soPotential M F G k` and energy `soEnergy k`. -/
theorem soInvSqrtSchrodingerOp_ladderGroundState {M F G Φ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hODE : IsSo21CoupledODE M F G U) (hG_pos : ∀ y ∈ U, 0 < G y)
    (hΦ : ∀ y ∈ U, HasDerivAt Φ (√(M y) * G y) y) (k : ℝ) {x : ℝ} (hx : x ∈ U) :
    soInvSqrtSchrodingerOp M (soPotential M F G k) (ladderGroundState G Φ k) x =
      (soEnergy k : ℂ) * ladderGroundState G Φ k x := by
  have hev : (fun t ↦ (√(M t) : ℂ)⁻¹ * deriv (ladderGroundState G Φ k) t) =ᶠ[nhds x]
      fun t ↦ ((((1 / 2 - k) * F t + G t : ℝ) : ℂ) * ladderGroundState G Φ k t) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hne : (√(M y) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hODE.pos y hy))
    rw [(hasDerivAt_ladderGroundState (k := k) (hG_pos y hy)
      (hODE.hasDerivAt_G y hy) (hΦ y hy)).deriv]; push_cast; field_simp [hne]
  have hA : HasDerivAt (fun t ↦ (((1 / 2 - k) * F t + G t : ℝ) : ℂ))
      ((((1 / 2 - k) * (√(M x) * (1 - F x ^ 2)) + (-√(M x) * F x * G x) : ℝ) : ℂ)) x :=
    (((hODE.hasDerivAt_F x hx).const_mul (1 / 2 - k)).fun_add
      (hODE.hasDerivAt_G x hx)).ofReal_comp
  have hne : (√(M x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hODE.pos x hx))
  rw [soInvSqrtSchrodingerOp_apply, hev.deriv_eq,
    (hA.fun_mul (hasDerivAt_ladderGroundState (k := k) (hG_pos x hx)
      (hODE.hasDerivAt_G x hx) (hΦ x hx))).deriv,
    soPotential_eq_of_coupledODE hODE k hx, soEnergy_apply]
  push_cast; field_simp [hne]; ring

/-- Exact action of the raising generator $J_+$ on the separated ground state:
$J_+ (\chi_0 e^{ik\phi}) = 2 (G(x) - k F(x)) \chi_0 e^{i(k+1)\phi}$. -/
theorem soGenJPlus_ladderGroundState {M F G Φ : ℝ → ℝ} {k x : ℝ} (φ : ℝ)
    (hMx : 0 < M x) (hGx : 0 < G x)
    (hG : HasDerivAt G (-√(M x) * F x * G x) x) (hΦ : HasDerivAt Φ (√(M x) * G x) x) :
    soGenJPlus M F G (sepBasisState (ladderGroundState G Φ k) k) x φ =
      2 * ((G x - k * F x : ℝ) : ℂ) *
        sepBasisState (ladderGroundState G Φ k) (k + 1) x φ := by
  have hcancel : (√(M x) : ℂ)⁻¹ * (√(M x) : ℂ) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hMx))
  have hexp_mul :
      Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) =
        Complex.exp (Complex.I * ((k + 1 : ℝ) : ℂ) * (φ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [soGenJPlus_apply, deriv_sepBasisState_x φ hGx hG hΦ,
    deriv_sepBasisState_phi (ladderGroundState G Φ k) k x φ, sepBasisState_apply,
    sepBasisState_apply]
  set e1 := Complex.exp (Complex.I * (φ : ℂ)); set e2 := Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))
  set sM := (√(M x) : ℂ); set isM := (√(M x) : ℂ)⁻¹
  calc
    _ = (e1 * e2) * ladderGroundState G Φ k x *
          ((isM * sM) * ((1 / 2 - (k : ℂ)) * (F x : ℂ) + (G x : ℂ)) +
            (F x : ℂ) * (Complex.I ^ 2 * (k : ℂ) - 1 / 2) + (G x : ℂ)) := by push_cast; ring
    _ = 2 * ((G x - k * F x : ℝ) : ℂ) *
          (ladderGroundState G Φ k x *
            Complex.exp (Complex.I * ((k + 1 : ℝ) : ℂ) * (φ : ℂ))) := by
      rw [hexp_mul, hcancel, Complex.I_sq]; push_cast; ring

/-- The printed first excited state formula from the source paper:
$\chi_1^{\mathrm{paper}}(x) = (G(x) - (k - 1) F(x)) G(x)^{k - 3/2} \exp(\Phi(x))$. -/
def ladderFirstExcitedPaper (F G Φ : ℝ → ℝ) (k x : ℝ) : ℂ :=
  (((G x - (k - 1) * F x) * G x ^ (k - 3 / 2) * Real.exp (Φ x) : ℝ) : ℂ)
/-- Unapplied definitional equation for `ladderFirstExcitedPaper`. -/
theorem ladderFirstExcitedPaper_def :
    ladderFirstExcitedPaper = fun (F G Φ : ℝ → ℝ) (k x : ℝ) ↦
      (((G x - (k - 1) * F x) * G x ^ (k - 3 / 2) * Real.exp (Φ x) : ℝ) : ℂ) := by rfl
/-- Applied definitional equation for `ladderFirstExcitedPaper`. -/
@[simp] theorem ladderFirstExcitedPaper_apply (F G Φ : ℝ → ℝ) (k x : ℝ) :
    ladderFirstExcitedPaper F G Φ k x =
      (((G x - (k - 1) * F x) * G x ^ (k - 3 / 2) * Real.exp (Φ x) : ℝ) : ℂ) := by rfl

/-- The repaired first excited state arising from $J_+ (\chi_0 e^{ik\phi})$:
$\chi_1^{\mathrm{rep}}(x) = (G(x) - k F(x)) |G(x)|^{k - 1/2} \exp(\Phi(x))$. -/
def ladderFirstExcitedRepaired (F G Φ : ℝ → ℝ) (k x : ℝ) : ℂ :=
  (((G x - k * F x) * |G x| ^ (k - 1 / 2) * Real.exp (Φ x) : ℝ) : ℂ)
/-- Unapplied definitional equation for `ladderFirstExcitedRepaired`. -/
theorem ladderFirstExcitedRepaired_def :
    ladderFirstExcitedRepaired = fun (F G Φ : ℝ → ℝ) (k x : ℝ) ↦
      (((G x - k * F x) * |G x| ^ (k - 1 / 2) * Real.exp (Φ x) : ℝ) : ℂ) := by rfl
/-- Applied definitional equation for `ladderFirstExcitedRepaired`. -/
@[simp] theorem ladderFirstExcitedRepaired_apply (F G Φ : ℝ → ℝ) (k x : ℝ) :
    ladderFirstExcitedRepaired F G Φ k x =
      (((G x - k * F x) * |G x| ^ (k - 1 / 2) * Real.exp (Φ x) : ℝ) : ℂ) := by rfl

private theorem hasDerivAt_arcsin_tanh (x : ℝ) :
    HasDerivAt (fun t ↦ Real.arcsin (Real.tanh t)) (Real.cosh x)⁻¹ x := by
  have hsq : Real.tanh x ^ 2 < 1 := by
    have := Real.one_sub_tanh_sq x
    have : 0 < 1 / Real.cosh x ^ 2 := div_pos one_pos (sq_pos_of_pos (Real.cosh_pos x))
    linarith
  have hcomp := (Real.hasDerivAt_arcsin
    (fun h ↦ by rw [h] at hsq; norm_num at hsq)
    (fun h ↦ by rw [h] at hsq; norm_num at hsq)).comp x (Real.hasDerivAt_tanh x)
  rw [Real.sqrt_one_sub_tanh_sq] at hcomp
  rwa [show 1 / (Real.cosh x)⁻¹ * (1 / Real.cosh x ^ 2) = (Real.cosh x)⁻¹ by
    rw [div_inv_eq_mul, one_mul, one_div, sq]; field_simp [(Real.cosh_pos x).ne']] at hcomp

/-- Counterexample to the printed first excited state formula: for `M ≡ 1`, `F = tanh`,
`G = sech`, `Φ = arcsin ∘ tanh`, `k = 1 / 2`, and `s = k + 1 = 3 / 2`, `ladderFirstExcitedPaper`
fails the `s = 3 / 2` eigenvalue equation at `x = 0` (evaluating to `-3` vs `0`), and no nonzero
constant multiple solves it. -/
theorem ladderFirstExcitedPaper_not_eigenfunction :
    let M : ℝ → ℝ := fun _ ↦ 1
    let F : ℝ → ℝ := familyIF id 0
    let G : ℝ → ℝ := familyIG id 1 0
    let Φ : ℝ → ℝ := fun x ↦ Real.arcsin (Real.tanh x)
    IsSo21CoupledODE M F G Set.univ ∧
      (∀ x, HasDerivAt Φ (√(M x) * G x) x) ∧
      (∀ x, 0 < G x) ∧
      soInvSqrtSchrodingerOp M (soPotential M F G (3 / 2))
        (ladderFirstExcitedPaper F G Φ (1 / 2)) 0 ≠
        (soEnergy (1 / 2) : ℂ) * ladderFirstExcitedPaper F G Φ (1 / 2) 0 ∧
      ∀ c : ℂ, c ≠ 0 →
        soInvSqrtSchrodingerOp M (soPotential M F G (3 / 2))
          (fun t ↦ c * ladderFirstExcitedPaper F G Φ (1 / 2) t) 0 ≠
          (soEnergy (1 / 2) : ℂ) * (c * ladderFirstExcitedPaper F G Φ (1 / 2) 0) := by
  intro M F G Φ
  have hODE : IsSo21CoupledODE M F G Set.univ :=
    isSo21CoupledODE_familyI (M := M) (u := id) (U := Set.univ)
      (fun _ _ ↦ zero_lt_one) (fun x _ ↦ by simpa [M] using hasDerivAt_id x) 1 0
  have hχ_eq : ladderFirstExcitedPaper F G Φ (1 / 2) =
      fun x ↦ (((1 + (1 / 2) * Real.sinh x) * Real.exp (Φ x) : ℝ) : ℂ) := by
    ext x; rw [ladderFirstExcitedPaper_apply]
    have hpow : G x ^ ((1 / 2 : ℝ) - 3 / 2) = Real.cosh x := by
      rw [show (1 / 2 : ℝ) - 3 / 2 = -1 by norm_num, Real.rpow_neg_one]; simp [G, familyIG_apply]
    rw [hpow]; congr 1
    simp only [F, G, familyIF_apply, familyIG_apply, id_eq, sub_zero, one_mul,
      Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos x).ne']; ring
  have hd1 : ∀ x : ℝ, HasDerivAt (fun t ↦ (1 + (1 / 2) * Real.sinh t) * Real.exp (Φ t))
      (((1 / 2) * Real.cosh x + (Real.cosh x)⁻¹ + (1 / 2) * Real.tanh x) *
        Real.exp (Φ x)) x := fun x ↦ by
    have h1 := ((Real.hasDerivAt_sinh x).const_mul (1 / 2)).const_add 1
    have h2 : HasDerivAt (fun t ↦ Real.exp (Φ t)) (Real.exp (Φ x) * (Real.cosh x)⁻¹) x :=
      (hasDerivAt_arcsin_tanh x).exp
    convert h1.fun_mul h2 using 1; rw [Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]; ring
  have hd2_at0 : deriv (deriv (ladderFirstExcitedPaper F G Φ (1 / 2))) 0 = (2 : ℂ) := by
    rw [show deriv (ladderFirstExcitedPaper F G Φ (1 / 2)) =
      fun x ↦ ((((1 / 2) * Real.cosh x + (Real.cosh x)⁻¹ + (1 / 2) * Real.tanh x) *
        Real.exp (Φ x) : ℝ) : ℂ) from funext fun x ↦ by
      rw [hχ_eq]; exact (hd1 x).ofReal_comp.deriv]
    have h1 := (((Real.hasDerivAt_cosh 0).const_mul (1 / 2)).fun_add
      (Real.hasDerivAt_inv_cosh 0)).fun_add ((Real.hasDerivAt_tanh 0).const_mul (1 / 2))
    have h2 : HasDerivAt (fun t ↦ Real.exp (Φ t)) (Real.exp (Φ 0) * (Real.cosh 0)⁻¹) 0 :=
      (hasDerivAt_arcsin_tanh 0).exp
    rw [(h1.fun_mul h2).ofReal_comp.deriv, show Φ 0 = 0 by simp [Φ]]; norm_num
  have hV0 : soPotential M F G (3 / 2) 0 = -1 := by
    rw [soPotential_eq_of_coupledODE hODE (3 / 2) (Set.mem_univ 0)]
    simp [F, G, familyIF_apply, familyIG_apply]; norm_num
  have hχ0 : ladderFirstExcitedPaper F G Φ (1 / 2) 0 = 1 := by rw [hχ_eq]; simp [Φ]
  have hop0 : soInvSqrtSchrodingerOp M (soPotential M F G (3 / 2))
      (ladderFirstExcitedPaper F G Φ (1 / 2)) 0 = (-3 : ℂ) := by
    rw [soInvSqrtSchrodingerOp_apply, hV0, hχ0,
      show (fun t ↦ (√(M t) : ℂ)⁻¹ * deriv (ladderFirstExcitedPaper F G Φ (1 / 2)) t) =
        deriv (ladderFirstExcitedPaper F G Φ (1 / 2)) from funext fun t ↦ by simp [M], hd2_at0]
    simp [M]; norm_num
  have hE0 : soEnergy (1 / 2) = 0 := by rw [soEnergy_apply]; norm_num
  refine ⟨hODE, fun x ↦ by simpa [M, G, Φ, familyIG_apply] using hasDerivAt_arcsin_tanh x,
    fun x ↦ by simpa [G, familyIG_apply] using inv_pos.mpr (Real.cosh_pos x),
    by rw [hop0, hE0, hχ0]; norm_num, fun c hc ↦ ?_⟩
  have hscaled : soInvSqrtSchrodingerOp M (soPotential M F G (3 / 2))
      (fun t ↦ c * ladderFirstExcitedPaper F G Φ (1 / 2) t) 0 = (-3 : ℂ) * c := by
    have hd : deriv (fun t ↦ c * ladderFirstExcitedPaper F G Φ (1 / 2) t) =
        fun t ↦ c * deriv (ladderFirstExcitedPaper F G Φ (1 / 2)) t :=
      funext fun _ ↦ deriv_const_mul_field c
    rw [soInvSqrtSchrodingerOp_apply, hV0, hχ0, hd,
      show (fun t ↦ (√(M t) : ℂ)⁻¹ * (c * deriv (ladderFirstExcitedPaper F G Φ (1 / 2)) t)) =
        fun t ↦ c * deriv (ladderFirstExcitedPaper F G Φ (1 / 2)) t from
        funext fun t ↦ by simp [M], deriv_const_mul_field c, hd2_at0]
    simp [M]; ring
  rw [hscaled, hE0, hχ0]; simp only [Complex.ofReal_zero, zero_mul]
  exact mul_ne_zero (by norm_num) hc

/-- Generalization of the Eq. (4.6) (`main-bis.tex:269`) source discrepancy disproof to all
`k : ℝ` (including integer `k = 0 : ℕ` from Eq. (2.12) as well as `k = 1 / 2`): for `M ≡ 1`,
`F = tanh`, `G = sech`, `Φ = arcsin ∘ tanh`, and `s = k + 1`, `ladderFirstExcitedPaper` fails the
eigenvalue equation at `x = 0` with constant residual `-3`, and likewise for every nonzero complex
multiple `c`. -/
theorem ladderFirstExcitedPaper_not_eigenfunction_forall_k (k : ℝ) :
    let M : ℝ → ℝ := fun _ ↦ 1
    let F : ℝ → ℝ := familyIF id 0
    let G : ℝ → ℝ := familyIG id 1 0
    let Φ : ℝ → ℝ := fun x ↦ Real.arcsin (Real.tanh x)
    IsSo21CoupledODE M F G Set.univ ∧
      (∀ x, HasDerivAt Φ (√(M x) * G x) x) ∧
      (∀ x, 0 < G x) ∧
      soInvSqrtSchrodingerOp M (soPotential M F G (k + 1))
        (ladderFirstExcitedPaper F G Φ k) 0 -
        (soEnergy k : ℂ) * ladderFirstExcitedPaper F G Φ k 0 = (-3 : ℂ) ∧
      soInvSqrtSchrodingerOp M (soPotential M F G (k + 1))
        (ladderFirstExcitedPaper F G Φ k) 0 ≠
        (soEnergy k : ℂ) * ladderFirstExcitedPaper F G Φ k 0 ∧
      ∀ c : ℂ, c ≠ 0 →
        soInvSqrtSchrodingerOp M (soPotential M F G (k + 1))
          (fun t ↦ c * ladderFirstExcitedPaper F G Φ k t) 0 -
          (soEnergy k : ℂ) * (c * ladderFirstExcitedPaper F G Φ k 0) = (-3 : ℂ) * c ∧
        soInvSqrtSchrodingerOp M (soPotential M F G (k + 1))
          (fun t ↦ c * ladderFirstExcitedPaper F G Φ k t) 0 ≠
          (soEnergy k : ℂ) * (c * ladderFirstExcitedPaper F G Φ k 0) := by
  intro M F G Φ
  have hODE : IsSo21CoupledODE M F G Set.univ :=
    isSo21CoupledODE_familyI (M := M) (u := id) (U := Set.univ)
      (fun _ _ ↦ zero_lt_one) (fun x _ ↦ by simpa [M] using hasDerivAt_id x) 1 0
  let p : ℝ := 1 / 2 - k
  have hχ_eq : ladderFirstExcitedPaper F G Φ k = fun x ↦
      (((1 - (k - 1) * Real.sinh x) * Real.cosh x ^ p * Real.exp (Φ x) : ℝ) : ℂ) := by
    ext x; rw [ladderFirstExcitedPaper_apply]; congr 1
    have hch_pos : 0 < Real.cosh x := Real.cosh_pos x
    have hpow : G x ^ (k - 3 / 2) = Real.cosh x ^ p * Real.cosh x := by
      simp only [G, familyIG_apply, id_eq, sub_zero, one_mul]
      rw [Real.inv_rpow hch_pos.le, ← Real.rpow_neg hch_pos.le,
        show -(k - 3 / 2) = p + 1 by dsimp only [p]; ring,
        Real.rpow_add hch_pos, Real.rpow_one]
    rw [hpow]
    simp only [F, G, familyIF_apply, familyIG_apply, id_eq, sub_zero, one_mul,
      Real.tanh_eq_sinh_div_cosh]
    field_simp [hch_pos.ne']
  let A : ℝ → ℝ := fun t ↦ 1 - (k - 1) * Real.sinh t
  let B : ℝ → ℝ := fun t ↦ Real.cosh t ^ p
  let C : ℝ → ℝ := fun t ↦ Real.exp (Φ t)
  let A' : ℝ → ℝ := fun t ↦ -(k - 1) * Real.cosh t
  let B' : ℝ → ℝ := fun t ↦ p * Real.cosh t ^ (p - 1) * Real.sinh t
  let C' : ℝ → ℝ := fun t ↦ Real.exp (Φ t) * (Real.cosh t)⁻¹
  have hA : ∀ t, HasDerivAt A (A' t) t := fun t ↦ by
    convert ((Real.hasDerivAt_sinh t).const_mul (k - 1)).const_sub 1 using 1
    dsimp only [A']; ring
  have hB : ∀ t, HasDerivAt B (B' t) t := fun t ↦
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl (Real.cosh_pos t).ne')).comp t
      (Real.hasDerivAt_cosh t)
  have hC : ∀ t, HasDerivAt C (C' t) t := fun t ↦ by
    simpa [C, C'] using (hasDerivAt_arcsin_tanh t).exp
  have hd1 : ∀ t, deriv (ladderFirstExcitedPaper F G Φ k) t =
      (((A' t * B t + A t * B' t) * C t + A t * B t * C' t : ℝ) : ℂ) := fun t ↦ by
    rw [hχ_eq]
    exact (((hA t).fun_mul (hB t)).fun_mul (hC t)).ofReal_comp.deriv
  have hdA' : HasDerivAt A' 0 0 := by
    simpa [A'] using ((Real.hasDerivAt_cosh 0).const_mul (-(k - 1)))
  have hdB' : HasDerivAt B' p 0 := by
    have hr := ((Real.hasDerivAt_rpow_const (p := p - 1)
      (Or.inl (Real.cosh_pos 0).ne')).comp 0 (Real.hasDerivAt_cosh 0)).const_mul p
    have hm := hr.fun_mul (Real.hasDerivAt_sinh 0)
    simpa [B', Real.cosh_zero, Real.sinh_zero] using hm
  have hdC' : HasDerivAt C' 1 0 := by
    have hm := (hC 0).fun_mul (Real.hasDerivAt_inv_cosh 0)
    simpa [C', Φ, Real.cosh_zero, Real.tanh_zero] using hm
  have hd2_at0 : deriv (deriv (ladderFirstExcitedPaper F G Φ k)) 0 =
      ((7 / 2 - 3 * k : ℝ) : ℂ) := by
    rw [show deriv (ladderFirstExcitedPaper F G Φ k) = fun t ↦
      (((A' t * B t + A t * B' t) * C t + A t * B t * C' t : ℝ) : ℂ) from funext hd1]
    have hAB := (((hdA'.fun_mul (hB 0)).fun_add ((hA 0).fun_mul hdB')).fun_mul (hC 0)).fun_add
      (((hA 0).fun_mul (hB 0)).fun_mul hdC')
    rw [hAB.ofReal_comp.deriv]
    simp only [A, B, C, A', B', C', p, Φ, Real.sinh_zero, Real.cosh_zero, Real.tanh_zero,
      Real.arcsin_zero, Real.exp_zero, Real.one_rpow, inv_one]
    push_cast; ring
  have hV0 : soPotential M F G (k + 1) 0 = 1 / 4 - 2 * k - k ^ 2 := by
    rw [soPotential_eq_of_coupledODE hODE (k + 1) (Set.mem_univ 0)]
    simp [F, G, familyIF_apply, familyIG_apply]; ring
  have hχ0 : ladderFirstExcitedPaper F G Φ k 0 = 1 := by
    rw [hχ_eq]; simp [Φ]
  have hop0 : soInvSqrtSchrodingerOp M (soPotential M F G (k + 1))
      (ladderFirstExcitedPaper F G Φ k) 0 -
      (soEnergy k : ℂ) * ladderFirstExcitedPaper F G Φ k 0 = (-3 : ℂ) := by
    rw [soInvSqrtSchrodingerOp_apply, hV0, hχ0, soEnergy_apply,
      show (fun t ↦ (√(M t) : ℂ)⁻¹ * deriv (ladderFirstExcitedPaper F G Φ k) t) =
        deriv (ladderFirstExcitedPaper F G Φ k) from funext fun t ↦ by simp [M], hd2_at0]
    simp [M]; ring
  have hne3 : (-3 : ℂ) ≠ 0 := by norm_num
  refine ⟨hODE, fun x ↦ by simpa [M, G, Φ, familyIG_apply] using hasDerivAt_arcsin_tanh x,
    fun x ↦ by simpa [G, familyIG_apply] using inv_pos.mpr (Real.cosh_pos x),
    hop0, fun heq ↦ hne3 (by rw [← hop0, heq, sub_self]), fun c hc ↦ ?_⟩
  have hscaled : soInvSqrtSchrodingerOp M (soPotential M F G (k + 1))
      (fun t ↦ c * ladderFirstExcitedPaper F G Φ k t) 0 -
      (soEnergy k : ℂ) * (c * ladderFirstExcitedPaper F G Φ k 0) = (-3 : ℂ) * c := by
    have hd : deriv (fun t ↦ c * ladderFirstExcitedPaper F G Φ k t) =
        fun t ↦ c * deriv (ladderFirstExcitedPaper F G Φ k) t :=
      funext fun _ ↦ deriv_const_mul_field c
    rw [soInvSqrtSchrodingerOp_apply, hV0, hχ0, soEnergy_apply, hd,
      show (fun t ↦ (√(M t) : ℂ)⁻¹ * (c * deriv (ladderFirstExcitedPaper F G Φ k) t)) =
        fun t ↦ c * deriv (ladderFirstExcitedPaper F G Φ k) t from
        funext fun t ↦ by simp [M], deriv_const_mul_field c, hd2_at0]
    simp [M]; ring
  exact ⟨hscaled, fun heq ↦ mul_ne_zero hne3 hc (by rw [← hscaled, heq, sub_self])⟩

/-- Sharp repair for the first excited state: `ladderFirstExcitedRepaired F G Φ k` solves the
inverse-square-root PDM Schr\"odinger equation with potential `soPotential M F G (k + 1)` and
energy `soEnergy k`. -/
theorem soInvSqrtSchrodingerOp_ladderFirstExcitedRepaired {M F G Φ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hODE : IsSo21CoupledODE M F G U) (hG_pos : ∀ y ∈ U, 0 < G y)
    (hΦ : ∀ y ∈ U, HasDerivAt Φ (√(M y) * G y) y) (k : ℝ) {x : ℝ} (hx : x ∈ U) :
    soInvSqrtSchrodingerOp M (soPotential M F G (k + 1))
      (ladderFirstExcitedRepaired F G Φ k) x =
      (soEnergy k : ℂ) * ladderFirstExcitedRepaired F G Φ k x := by
  have hrep : ladderFirstExcitedRepaired F G Φ k =
      fun t ↦ ((G t - k * F t : ℝ) : ℂ) * ladderGroundState G Φ k t := by
    ext t; rw [ladderFirstExcitedRepaired_apply, ladderGroundState_apply]; push_cast; ring
  let Q : ℝ → ℝ := fun t ↦
    G t ^ 2 - (2 * k + 1 / 2) * F t * G t + (k ^ 2 + k / 2) * F t ^ 2 - k
  have hQd : ∀ y ∈ U, HasDerivAt (ladderFirstExcitedRepaired F G Φ k)
      ((√(M y) * Q y : ℂ) * ladderGroundState G Φ k y) y := fun y hy ↦ by
    have hP : HasDerivAt (fun t ↦ ((G t - k * F t : ℝ) : ℂ))
        (((-√(M y) * F y * G y - k * (√(M y) * (1 - F y ^ 2)) : ℝ) : ℂ)) y :=
      ((hODE.hasDerivAt_G y hy).sub ((hODE.hasDerivAt_F y hy).const_mul k)).ofReal_comp
    rw [hrep]
    convert hP.mul (hasDerivAt_ladderGroundState (k := k) (hG_pos y hy)
      (hODE.hasDerivAt_G y hy) (hΦ y hy)) using 1
    dsimp only [Q]; push_cast; ring
  have hev : (fun t ↦ (√(M t) : ℂ)⁻¹ * deriv (ladderFirstExcitedRepaired F G Φ k) t) =ᶠ[nhds x]
      fun t ↦ (Q t : ℂ) * ladderGroundState G Φ k t := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hne : (√(M y) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hODE.pos y hy))
    rw [(hQd y hy).deriv]; field_simp [hne]
  have hQ_at : HasDerivAt (fun t ↦ (Q t : ℂ))
      (((√(M x) * (-2 * F x * G x ^ 2 - (2 * k + 1 / 2) * (1 - 2 * F x ^ 2) * G x +
        (2 * k ^ 2 + k) * F x * (1 - F x ^ 2)) : ℝ) : ℂ)) x := by
    have hF := hODE.hasDerivAt_F x hx; have hG := hODE.hasDerivAt_G x hx
    have h1 : HasDerivAt (fun t ↦ G t ^ 2) (2 * G x ^ 1 * (-√(M x) * F x * G x)) x := by
      simpa using hG.fun_pow 2
    have h2 := (hF.const_mul (2 * k + 1 / 2)).fun_mul hG
    have h3 : HasDerivAt (fun t ↦ (k ^ 2 + k / 2) * F t ^ 2)
        ((k ^ 2 + k / 2) * (2 * F x ^ 1 * (√(M x) * (1 - F x ^ 2)))) x := by
      simpa using (hF.fun_pow 2).const_mul (k ^ 2 + k / 2)
    have hr : HasDerivAt Q
        (√(M x) * (-2 * F x * G x ^ 2 - (2 * k + 1 / 2) * (1 - 2 * F x ^ 2) * G x +
          (2 * k ^ 2 + k) * F x * (1 - F x ^ 2))) x := by
      convert ((h1.fun_sub h2).fun_add h3).sub_const k using 1; ring
    exact hr.ofReal_comp
  have hne : (√(M x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hODE.pos x hx))
  rw [soInvSqrtSchrodingerOp_apply, hev.deriv_eq,
    (hQ_at.fun_mul (hasDerivAt_ladderGroundState (k := k) (hG_pos x hx)
      (hODE.hasDerivAt_G x hx) (hΦ x hx))).deriv,
    soPotential_eq_of_coupledODE hODE (k + 1) hx, soEnergy_apply, hrep]
  dsimp only [Q]; push_cast; field_simp [hne]; ring

private theorem contDiffOn_of_hasDerivAt_contDiffOn {n : ℕ} {f f' : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : ∀ y ∈ U, HasDerivAt f (f' y) y) (hf' : ContDiffOn ℝ n f' U) :
    ContDiffOn ℝ (n + 1 : ℕ) f U := by
  rw [IsOpen.contDiffOn_iff hU]
  intro x hx
  rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
  let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
  refine ⟨fun y ↦ L (f' y), ⟨U, hU.mem_nhds hx, fun y hy ↦ ?_⟩, ?_⟩
  · exact (hf y hy).hasFDerivAt.congr_fderiv (by ext; simp [L])
  · exact L.contDiff.contDiffAt.comp x (hf'.contDiffAt (hU.mem_nhds hx))

private theorem contDiffOn_ladderFirstExcitedRepaired {M F G Φ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hM : ContDiffOn ℝ 1 M U) (hODE : IsSo21CoupledODE M F G U)
    (hG_pos : ∀ y ∈ U, 0 < G y) (hΦ : ∀ y ∈ U, HasDerivAt Φ (√(M y) * G y) y) (k : ℝ) :
    ContDiffOn ℝ 2 (ladderFirstExcitedRepaired F G Φ k) U := by
  have hF0 : ContDiffOn ℝ 0 F U := contDiffOn_zero.mpr
    fun y hy ↦ (hODE.hasDerivAt_F y hy).continuousAt.continuousWithinAt
  have hG0 : ContDiffOn ℝ 0 G U := contDiffOn_zero.mpr
    fun y hy ↦ (hODE.hasDerivAt_G y hy).continuousAt.continuousWithinAt
  have hsqrt0 : ContDiffOn ℝ 0 (fun y ↦ √(M y)) U := contDiffOn_zero.mpr hM.continuousOn.sqrt
  have hF1 : ContDiffOn ℝ 1 F U := contDiffOn_of_hasDerivAt_contDiffOn hU hODE.hasDerivAt_F
    (hsqrt0.mul (contDiffOn_const.sub (hF0.pow 2)))
  have hG1 : ContDiffOn ℝ 1 G U := contDiffOn_of_hasDerivAt_contDiffOn hU hODE.hasDerivAt_G
    ((hsqrt0.neg.mul hF0).mul hG0)
  have hsqrt1 : ContDiffOn ℝ 1 (fun y ↦ √(M y)) U := by
    rw [IsOpen.contDiffOn_iff hU]
    intro x hx
    exact (Real.contDiffAt_sqrt (hODE.pos x hx).ne').comp x (hM.contDiffAt (hU.mem_nhds hx))
  have hF2 : ContDiffOn ℝ 2 F U := contDiffOn_of_hasDerivAt_contDiffOn hU hODE.hasDerivAt_F
    (hsqrt1.mul (contDiffOn_const.sub (hF1.pow 2)))
  have hG2 : ContDiffOn ℝ 2 G U := contDiffOn_of_hasDerivAt_contDiffOn hU hODE.hasDerivAt_G
    ((hsqrt1.neg.mul hF1).mul hG1)
  have hΦ2 : ContDiffOn ℝ 2 Φ U := contDiffOn_of_hasDerivAt_contDiffOn hU hΦ (hsqrt1.mul hG1)
  have hrpow : ContDiffOn ℝ 2 (fun y ↦ G y ^ (k - 1 / 2)) U := by
    rw [IsOpen.contDiffOn_iff hU]
    intro x hx
    exact (Real.contDiffAt_rpow_const (Or.inl (hG_pos x hx).ne')).comp x
      (hG2.contDiffAt (hU.mem_nhds hx))
  have hreal : ContDiffOn ℝ 2
      (fun y ↦ (G y - k * F y) * G y ^ (k - 1 / 2) * Real.exp (Φ y)) U :=
    ((hG2.sub (contDiffOn_const.mul hF2)).mul hrpow).mul hΦ2.exp
  refine (Complex.ofRealCLM.contDiff.comp_contDiffOn hreal).congr fun y hy ↦ ?_
  rw [ladderFirstExcitedRepaired_apply, abs_of_pos (hG_pos y hy)]
  rfl

/-- The separated repaired first excited state `sepBasisState (ladderFirstExcitedRepaired F G Φ k)
(k + 1)` is an eigenstate of the $\mathrm{so}(2, 1)$ differential Casimir operator `soCasimirOp`
with eigenvalue `k * (k - 1)` (`main-bis.tex:265-270`). -/
theorem soCasimirOp_ladderFirstExcitedRepaired {M F G Φ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hM : ContDiffOn ℝ 1 M U) (hODE : IsSo21CoupledODE M F G U)
    (hG_pos : ∀ y ∈ U, 0 < G y) (hΦ : ∀ y ∈ U, HasDerivAt Φ (√(M y) * G y) y)
    (k : ℝ) {x : ℝ} (hx : x ∈ U) (φ : ℝ) :
    soCasimirOp M F G (sepBasisState (ladderFirstExcitedRepaired F G Φ k) (k + 1)) x φ =
      (k * (k - 1) : ℂ) *
        sepBasisState (ladderFirstExcitedRepaired F G Φ k) (k + 1) x φ :=
  (soCasimirOp_sepBasisState_iff hU hM hODE
    (contDiffOn_ladderFirstExcitedRepaired hU hM hODE hG_pos hΦ k) (k + 1) k hx φ).mpr
    (soInvSqrtSchrodingerOp_ladderFirstExcitedRepaired hU hODE hG_pos hΦ k hx)

/-! ### Constant-mass (`M = 1`, `v_f = 1`) pseudoscalar potentials and Dirac identification -/

/-- Constant-mass hyperbolic secant pseudoscalar potential `W(x) = b * sech(x - c)`. -/
def constPotSech (b c x : ℝ) : ℝ := b * (Real.cosh (x - c))⁻¹
/-- Unapplied definitional equation for `constPotSech`. -/
theorem constPotSech_def : constPotSech = fun (b c x : ℝ) ↦ b * (Real.cosh (x - c))⁻¹ := by rfl
/-- Applied definitional equation for `constPotSech`. -/
@[simp] theorem constPotSech_apply (b c x : ℝ) :
    constPotSech b c x = b * (Real.cosh (x - c))⁻¹ := by rfl

/-- Constant-mass exponential pseudoscalar potential `W(x) = b * exp(-(x - c))` (`F = 1`). -/
def constPotExp (b c x : ℝ) : ℝ := b * Real.exp (-(x - c))
/-- Unapplied definitional equation for `constPotExp`. -/
theorem constPotExp_def : constPotExp = fun (b c x : ℝ) ↦ b * Real.exp (-(x - c)) := by rfl
/-- Applied definitional equation for `constPotExp`. -/
@[simp] theorem constPotExp_apply (b c x : ℝ) :
    constPotExp b c x = b * Real.exp (-(x - c)) := by rfl

/-- Constant-mass growing exponential pseudoscalar potential `W(x) = b * exp(x - c)` (`F = -1`
branch of Eq. (4.2)). -/
def constPotExpPos (b c x : ℝ) : ℝ := b * Real.exp (x - c)
/-- Unapplied definitional equation for `constPotExpPos`. -/
theorem constPotExpPos_def :
    constPotExpPos = fun (b c x : ℝ) ↦ b * Real.exp (x - c) := by rfl
/-- Applied definitional equation for `constPotExpPos`. -/
@[simp] theorem constPotExpPos_apply (b c x : ℝ) :
    constPotExpPos b c x = b * Real.exp (x - c) := by rfl

/-- Constant-mass hyperbolic cosecant pseudoscalar potential `W(x) = b * csch(x - c)`. -/
def constPotCsch (b c x : ℝ) : ℝ := b * (Real.sinh (x - c))⁻¹
/-- Unapplied definitional equation for `constPotCsch`. -/
theorem constPotCsch_def : constPotCsch = fun (b c x : ℝ) ↦ b * (Real.sinh (x - c))⁻¹ := by rfl
/-- Applied definitional equation for `constPotCsch`. -/
@[simp] theorem constPotCsch_apply (b c x : ℝ) :
    constPotCsch b c x = b * (Real.sinh (x - c))⁻¹ := by rfl

/-- Closed form of the $\mathrm{so}(2, 1)$ potential for Family I at constant mass `M ≡ 1`. -/
theorem soPotential_constMass_familyI (b c k x : ℝ) :
    soPotential (fun _ ↦ 1) (familyIF id c) (familyIG id b c) k x =
      (1 / 4 - k ^ 2 + b ^ 2) * (Real.cosh (x - c))⁻¹ ^ 2 -
        2 * k * b * Real.tanh (x - c) * (Real.cosh (x - c))⁻¹ := by
  have hODE := isSo21CoupledODE_familyI (M := fun _ ↦ 1) (u := id) (U := Set.univ)
    (fun _ _ ↦ zero_lt_one) (fun y _ ↦ by simpa using hasDerivAt_id y) b c
  rw [soPotential_eq_of_coupledODE hODE k (Set.mem_univ x), familyIF_apply, familyIG_apply,
    id_eq, Real.one_sub_tanh_sq,
    show 1 / Real.cosh (x - c) ^ 2 = (Real.cosh (x - c))⁻¹ ^ 2 by rw [one_div, inv_pow]]
  ring

/-- Derivative of `constPotSech b c`. -/
theorem hasDerivAt_constPotSech (b c x : ℝ) :
    HasDerivAt (constPotSech b c) (-b * Real.tanh (x - c) * (Real.cosh (x - c))⁻¹) x := by
  have h1 := (Real.hasDerivAt_inv_cosh (x - c)).comp x ((hasDerivAt_id x).sub_const c)
  dsimp only [Function.comp_def, id_eq] at h1
  rw [constPotSech_def]; convert h1.const_mul b using 1; ring

/-- `constPotSech b c` solves the constant-mass Riccati equation with Family I potential at
`k = 1 / 2`. -/
theorem constPotSech_riccati_half (b c x : ℝ) :
    constPotSech b c x ^ 2 + 1 * deriv (constPotSech b c) x =
      soPotential (fun _ ↦ 1) (familyIF id c) (familyIG id b c) (1 / 2) x := by
  rw [constPotSech_apply, (hasDerivAt_constPotSech b c x).deriv,
    soPotential_constMass_familyI]; ring

/-- For `b ≠ 0`, `constPotSech b c` satisfies the constant-mass Riccati equation for Family I
everywhere on `ℝ` if and only if `k = 1 / 2`. -/
theorem constPotSech_riccati_iff {b : ℝ} (hb : b ≠ 0) (c k : ℝ) :
    (∀ x : ℝ, constPotSech b c x ^ 2 + 1 * deriv (constPotSech b c) x =
      soPotential (fun _ ↦ 1) (familyIF id c) (familyIG id b c) k x) ↔ k = 1 / 2 := by
  refine ⟨fun h ↦ ?_, fun hk x ↦ hk ▸ constPotSech_riccati_half b c x⟩
  have hc0 := h c; have hc1 := h (c + 1)
  rw [constPotSech_apply, (hasDerivAt_constPotSech b c c).deriv,
    soPotential_constMass_familyI] at hc0
  simp only [sub_self, Real.cosh_zero, inv_one, one_pow, Real.tanh_zero] at hc0
  rw [constPotSech_apply, (hasDerivAt_constPotSech b c (c + 1)).deriv,
    soPotential_constMass_familyI, add_sub_cancel_left] at hc1
  rw [show (1 / 4 - k ^ 2 + b ^ 2) = b ^ 2 by linarith] at hc1
  have hne : b * Real.tanh 1 * (Real.cosh 1)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hb (tanh_ne_zero_of_ne_zero one_ne_zero))
      (inv_ne_zero (Real.cosh_pos 1).ne')
  have h2k : 2 * k - 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hne
  linarith

/-- Closed form of the $\mathrm{so}(2, 1)$ potential for Family II (`s = 1`) at constant mass
`M ≡ 1`. -/
theorem soPotential_constMass_familyII (b c k x : ℝ) :
    soPotential (fun _ ↦ 1) (familyIIF 1) (familyIIG id 1 (b * Real.exp c)) k x =
      b ^ 2 * Real.exp (-(x - c)) ^ 2 - 2 * k * b * Real.exp (-(x - c)) := by
  have hODE := isSo21CoupledODE_familyII (M := fun _ ↦ 1) (u := id) (U := Set.univ)
    (fun _ _ ↦ zero_lt_one) (fun y _ ↦ by simpa using hasDerivAt_id y)
    (s := 1) (by norm_num) (b * Real.exp c)
  rw [soPotential_eq_of_coupledODE hODE k (Set.mem_univ x), familyIIF_apply, familyIIG_apply,
    id_eq, show b * Real.exp c * Real.exp (-1 * x) = b * Real.exp (-(x - c)) by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
  ring

/-- Derivative of `constPotExp b c`. -/
theorem hasDerivAt_constPotExp (b c x : ℝ) :
    HasDerivAt (constPotExp b c) (-b * Real.exp (-(x - c))) x := by
  have h1 : HasDerivAt (fun t ↦ Real.exp (-(t - c))) (Real.exp (-(x - c)) * -1) x :=
    (((hasDerivAt_id x).sub_const c).neg).exp
  rw [constPotExp_def]; convert h1.const_mul b using 1; ring

/-- `constPotExp b c` solves the constant-mass Riccati equation with Family II potential at
`k = 1 / 2`. -/
theorem constPotExp_riccati_half (b c x : ℝ) :
    constPotExp b c x ^ 2 + 1 * deriv (constPotExp b c) x =
      soPotential (fun _ ↦ 1) (familyIIF 1) (familyIIG id 1 (b * Real.exp c)) (1 / 2) x := by
  rw [constPotExp_apply, (hasDerivAt_constPotExp b c x).deriv, soPotential_constMass_familyII]; ring

/-- For `b ≠ 0`, `constPotExp b c` satisfies the constant-mass Riccati equation for Family II
everywhere on `ℝ` if and only if `k = 1 / 2`. -/
theorem constPotExp_riccati_iff {b : ℝ} (hb : b ≠ 0) (c k : ℝ) :
    (∀ x : ℝ, constPotExp b c x ^ 2 + 1 * deriv (constPotExp b c) x =
      soPotential (fun _ ↦ 1) (familyIIF 1) (familyIIG id 1 (b * Real.exp c)) k x) ↔
      k = 1 / 2 := by
  refine ⟨fun h ↦ ?_, fun hk x ↦ hk ▸ constPotExp_riccati_half b c x⟩
  have hc0 := h c
  rw [constPotExp_apply, (hasDerivAt_constPotExp b c c).deriv,
    soPotential_constMass_familyII] at hc0
  simp only [sub_self, neg_zero, Real.exp_zero, one_pow, mul_one] at hc0
  have h2k : 2 * k - 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hb
  linarith

/-- Derivative of `constPotExpPos b c`. -/
theorem hasDerivAt_constPotExpPos (b c x : ℝ) :
    HasDerivAt (constPotExpPos b c) (b * Real.exp (x - c)) x := by
  have h1 : HasDerivAt (fun t ↦ Real.exp (t - c)) (Real.exp (x - c) * 1) x :=
    ((hasDerivAt_id x).sub_const c).exp
  rw [constPotExpPos_def]; convert h1.const_mul b using 1; ring

/-- `constPotExpPos b c` (`F = -1` branch of Eq. (4.2)) solves the constant-mass Riccati equation
with Family II (`s = -1`) potential at `k = 1 / 2`. -/
theorem constPotExpPos_riccati_half (b c x : ℝ) :
    constPotExpPos b c x ^ 2 + 1 * deriv (constPotExpPos b c) x =
      soPotential (fun _ ↦ 1) (familyIIF (-1)) (familyIIG id (-1) (b * Real.exp (-c)))
        (1 / 2) x := by
  have hODE := isSo21CoupledODE_familyII (M := fun _ ↦ 1) (u := id) (U := Set.univ)
    (fun _ _ ↦ zero_lt_one) (fun y _ ↦ by simpa using hasDerivAt_id y)
    (s := -1) (by norm_num) (b * Real.exp (-c))
  rw [constPotExpPos_apply, (hasDerivAt_constPotExpPos b c x).deriv,
    soPotential_eq_of_coupledODE hODE (1 / 2) (Set.mem_univ x),
    familyIIF_apply, familyIIG_apply, id_eq,
    show b * Real.exp (-c) * Real.exp (-(-1 : ℝ) * x) = b * Real.exp (x - c) by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
  ring

/-- For `b ≠ 0`, `constPotExpPos b c` (`F = -1` branch of Eq. (4.2)) satisfies the constant-mass
Riccati equation for Family II (`s = -1`) everywhere on `ℝ` if and only if `k = 1 / 2`. -/
theorem constPotExpPos_riccati_iff {b : ℝ} (hb : b ≠ 0) (c k : ℝ) :
    (∀ x : ℝ, constPotExpPos b c x ^ 2 + 1 * deriv (constPotExpPos b c) x =
      soPotential (fun _ ↦ 1) (familyIIF (-1)) (familyIIG id (-1) (b * Real.exp (-c))) k x) ↔
      k = 1 / 2 := by
  refine ⟨fun h ↦ ?_, fun hk x ↦ hk ▸ constPotExpPos_riccati_half b c x⟩
  have hODE := isSo21CoupledODE_familyII (M := fun _ ↦ 1) (u := id) (U := Set.univ)
    (fun _ _ ↦ zero_lt_one) (fun y _ ↦ by simpa using hasDerivAt_id y)
    (s := -1) (by norm_num) (b * Real.exp (-c))
  have hc0 := h c
  rw [constPotExpPos_apply, (hasDerivAt_constPotExpPos b c c).deriv,
    soPotential_eq_of_coupledODE hODE k (Set.mem_univ c),
    familyIIF_apply, familyIIG_apply, id_eq,
    show b * Real.exp (-c) * Real.exp (-(-1 : ℝ) * c) = b by
      rw [mul_assoc, ← Real.exp_add, show -c + -(-1 : ℝ) * c = 0 by ring,
        Real.exp_zero, mul_one]] at hc0
  simp only [sub_self, Real.exp_zero, mul_one] at hc0
  have h2k : 2 * k - 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hb
  linarith

/-- Closed form of the $\mathrm{so}(2, 1)$ potential for Family III at constant mass `M ≡ 1`
away from `c`. -/
theorem soPotential_constMass_familyIII (b c k : ℝ) {x : ℝ} (hx : x ≠ c) :
    soPotential (fun _ ↦ 1) (familyIIIF id c) (familyIIIG id b c) k x =
      (k ^ 2 - 1 / 4 + b ^ 2) * (Real.sinh (x - c))⁻¹ ^ 2 -
        2 * k * b * (Real.tanh (x - c))⁻¹ * (Real.sinh (x - c))⁻¹ := by
  have hODE := isSo21CoupledODE_familyIII (M := fun _ ↦ 1) (u := id) (U := {y | y ≠ c})
    (fun _ _ ↦ zero_lt_one) (fun y _ ↦ by simpa using hasDerivAt_id y) b c
    (fun y hy ↦ sub_ne_zero.mpr hy)
  rw [soPotential_eq_of_coupledODE hODE k hx, familyIIIF_apply, familyIIIG_apply, id_eq,
    show 1 - (Real.tanh (x - c))⁻¹ ^ 2 = -(Real.sinh (x - c))⁻¹ ^ 2 by
      linarith [inv_tanh_sq_sub_one (sub_ne_zero.mpr hx)]]
  ring

/-- Derivative of `constPotCsch b c` away from `c`. -/
theorem hasDerivAt_constPotCsch (b c : ℝ) {x : ℝ} (hx : x ≠ c) :
    HasDerivAt (constPotCsch b c) (-b * (Real.tanh (x - c))⁻¹ * (Real.sinh (x - c))⁻¹) x := by
  have hxc := sub_ne_zero.mpr hx; have hsh := sinh_ne_zero_of_ne_zero hxc
  have h1 := (Real.hasDerivAt_sinh (x - c)).comp x ((hasDerivAt_id x).sub_const c)
  dsimp only [Function.comp_def, id_eq] at h1
  rw [constPotCsch_def]; convert (h1.fun_inv hsh).const_mul b using 1
  rw [Real.tanh_eq_sinh_div_cosh, inv_div]; field_simp [hsh, (Real.cosh_pos (x - c)).ne']

/-- `constPotCsch b c` solves the constant-mass Riccati equation with Family III potential at
`k = 1 / 2` for `x ≠ c`. -/
theorem constPotCsch_riccati_half (b c : ℝ) {x : ℝ} (hx : x ≠ c) :
    constPotCsch b c x ^ 2 + 1 * deriv (constPotCsch b c) x =
      soPotential (fun _ ↦ 1) (familyIIIF id c) (familyIIIG id b c) (1 / 2) x := by
  rw [constPotCsch_apply, (hasDerivAt_constPotCsch b c hx).deriv,
    soPotential_constMass_familyIII b c (1 / 2) hx]; ring

/-- For `b ≠ 0`, `constPotCsch b c` satisfies the constant-mass Riccati equation for Family III
on `{x | x ≠ c}` if and only if `k = 1 / 2`. -/
theorem constPotCsch_riccati_iff {b : ℝ} (hb : b ≠ 0) (c k : ℝ) :
    (∀ x : ℝ, x ≠ c → constPotCsch b c x ^ 2 + 1 * deriv (constPotCsch b c) x =
      soPotential (fun _ ↦ 1) (familyIIIF id c) (familyIIIG id b c) k x) ↔ k = 1 / 2 := by
  refine ⟨fun h ↦ ?_, fun hk x hx ↦ hk ▸ constPotCsch_riccati_half b c hx⟩
  have hmul : ∀ t : ℝ, t ≠ 0 → (1 / 4 - k ^ 2) + (2 * k - 1) * b * Real.cosh t = 0 := by
    intro t ht
    have hx : c + t ≠ c := fun heq ↦ ht (by linarith)
    have heq := h (c + t) hx
    rw [constPotCsch_apply, (hasDerivAt_constPotCsch b c hx).deriv,
      soPotential_constMass_familyIII b c k hx, add_sub_cancel_left] at heq
    have hsh := sinh_ne_zero_of_ne_zero ht; have hch := (Real.cosh_pos t).ne'
    rw [Real.tanh_eq_sinh_div_cosh, inv_div] at heq
    have hd : ((1 / 4 - k ^ 2) + (2 * k - 1) * b * Real.cosh t) / Real.sinh t ^ 2 = 0 := by
      field_simp [hsh, hch] at heq ⊢; linarith
    exact (div_eq_zero_iff.mp hd).resolve_right (pow_ne_zero 2 hsh)
  have h1 := hmul 1 one_ne_zero; have h2 := hmul 2 two_ne_zero
  have hcosh_ne : Real.cosh 2 - Real.cosh 1 ≠ 0 := by
    have hch1 : 1 < Real.cosh 1 := by
      have := Real.cosh_sq_sub_sinh_sq 1
      have := sq_pos_of_ne_zero (sinh_ne_zero_of_ne_zero one_ne_zero)
      have := Real.cosh_pos 1; nlinarith
    have hch2 : Real.cosh 2 = 2 * Real.cosh 1 ^ 2 - 1 := by
      have h := Real.cosh_two_mul 1; rw [mul_one] at h
      have := Real.cosh_sq_sub_sinh_sq 1; linarith
    nlinarith
  have h2k : 2 * k - 1 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hcosh_ne)).resolve_right hb
  linarith

/-- Fixing $M = 1$, $v_f = 1$, and $A = m_0$ identifies the PDM + LFV Dirac Hamiltonian
`diracHamPDM` with the constant-mass, constant-LFV Dirac Hamiltonian `diracHamConst` with zero
electrostatic potential (`main-bis.tex:277` Footnote 3). -/
theorem diracHamPDM_constMass_eq_diracHamConst (m0 : ℝ) (W : ℝ → ℝ)
    (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    diracHamPDM (fun _ ↦ 1) (fun _ ↦ m0) W ψ x =
      diracHamConst 1 m0 W (fun _ ↦ 0) ψ x := by
  simp [diracHamPDM_apply, diracHamConst_apply]

end

end Papers.arxiv_2205_02017
