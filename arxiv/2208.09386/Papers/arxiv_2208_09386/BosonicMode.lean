module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Górecki, Alberto Riccardi, Lorenzo
   Maccone, "Quantum metrology of noisy spreading channels", arXiv:2208.09386,
   https://arxiv.org/abs/2208.09386, DOI: https://doi.org/10.1103/PhysRevLett.129.240503.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Single-Mode Bosonic Quantum Harmonic Oscillator

This module builds the single-mode bosonic quantum optics infrastructure used in Section 2 and
Appendices B–E of Górecki–Riccardi–Maccone, *Quantum metrology of noisy spreading channels*
(`arXiv:2208.09386`, `main.tex`), directly on top of TauCeti's
Hermite-function Hilbert basis (`TauCeti.hermiteHilbertBasis`) and Schwartz-space ladder operators
(`TauCeti.hermiteSchwartzMap`, `TauCeti.hermiteAnnihilationCLM`, `TauCeti.hermiteCreationCLM`):

* Complex Fock basis `fockState n = TauCeti.hermiteFunctionLp ℂ n` in `L²(ℝ, ℂ)` and Schwartz
  representatives `fockSchwartz n` in `𝓢(ℝ, ℂ)`.
* Complex ladder, number, quadrature, momentum, and rotated displacement-generator operators
  `annihilationCLM`, `creationCLM`, `numberCLM`, `positionCLM`, `momentumCLM`, `dispGenerator φ`
  on `𝓢(ℝ, ℂ)`, proving the canonical commutation relation `[a, a†] = I`, formal adjointness
  `⟪a f, g⟫ = ⟪f, a† g⟫`, formal self-adjointness of `G(φ)`, and the exact expansion
  `G(φ)² = -e^{2iφ} (a†)² - e^{-2iφ} a² + 2 a† a + 1` (`main.tex:348–356`).
* Displacement operators `displacementSchwartz z` (`D(z) = e^{z a† - z̄ a}`) and
  `displacementOp α φ = D(α e^{iφ})`, proving `L²`-isometry, the Weyl composition law,
  `D(α, φ + π) = D(-α, φ)`, ladder commutators `[a, D(z)]` / `[a†, D(z)]`, and the Stone
  derivative `∂_α D(α, φ) f = i G(φ) D(α, φ) f` (`main.tex:179, 338–339, 922`).
* Phase-rotation unitary `phaseRotation φ` (`U_φ |n⟩ = e^{-i n φ} |n⟩`) and squeezing operator
  `squeezeSchwartz r` (`(S(r) f)(x) = e^{r/2} f(e^r x)`), together with coherent states
  `coherentSchwartz β`, squeezed vacuum `squeezedVacuumSchwartz r`, and multi-cat states
  `multiCatUnnorm N θ β` (`main.tex:367, 438, 491, 749`).
-/

public section

namespace Papers.arxiv_2208_09386

open MeasureTheory SchwartzMap ContinuousLinearMap Complex
open scoped SchwartzMap Real

/-! ### Complex Fock basis and Schwartz-space ladder operators -/

/-- The `n`-th Fock state `|n⟩` in `L²(ℝ, ℂ)`, reusing `TauCeti.hermiteFunctionLp ℂ n`. -/
noncomputable abbrev fockState (n : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  TauCeti.hermiteFunctionLp ℂ n

/-- The Fock Hilbert basis `{|n⟩}_{n : ℕ}` of `L²(ℝ, ℂ)`, reusing `TauCeti.hermiteHilbertBasis`. -/
noncomputable abbrev fockBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  TauCeti.hermiteHilbertBasis ℂ

/-- The `n`-th Fock state as a complex Schwartz function `𝓢(ℝ, ℂ)`. -/
noncomputable def fockSchwartz (n : ℕ) : 𝓢(ℝ, ℂ) :=
  (TauCeti.hermiteSchwartzMap n).postcompCLM Complex.ofRealCLM

/-- Pointwise evaluation of `fockSchwartz n`. -/
@[simp]
theorem fockSchwartz_apply (n : ℕ) (x : ℝ) :
    fockSchwartz n x = (TauCeti.hermiteFunction n x : ℂ) := by
  simp [fockSchwartz]

/-- `fockSchwartz n` maps to `fockState n` in `L²(ℝ, ℂ)`. -/
theorem fockSchwartz_toLp (n : ℕ) :
    (fockSchwartz n).toLp 2 volume = fockState n := by
  refine Lp.ext ?_
  filter_upwards [SchwartzMap.coeFn_toLp (fockSchwartz n) 2 volume,
    TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n] with x hx1 hx2
  rw [hx1, hx2, fockSchwartz_apply]
  rfl

/-- `L²` inner product of two complex Schwartz functions via their canonical `L²` images. -/
noncomputable def schwartzInner (f g : 𝓢(ℝ, ℂ)) : ℂ :=
  inner ℂ (f.toLp 2 volume) (g.toLp 2 volume)

/-- Explicit integral representation of `schwartzInner f g`: `∫ x, star (f x) * g x`. -/
theorem schwartzInner_eq_integral (f g : 𝓢(ℝ, ℂ)) :
    schwartzInner f g = ∫ x : ℝ, star (f x) * g x := by
  rw [schwartzInner, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp f 2 volume, SchwartzMap.coeFn_toLp g 2 volume] with
    x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply, Complex.star_def, mul_comm]

/-- The product of two Schwartz functions (one conjugated) is integrable on `ℝ`. -/
private lemma integrable_star_mul_schwartz (f g : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ star (f x) * g x) volume := by
  have hf : MemLp (fun x : ℝ ↦ star (f x)) 2 volume :=
    (f.memLp 2 volume).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  have hg : MemLp (fun x : ℝ ↦ g x) 2 volume := g.memLp 2 volume
  exact hf.integrable_mul hg

/-- `schwartzInner` is conjugate-symmetric. -/
theorem schwartzInner_conj_symm (f g : 𝓢(ℝ, ℂ)) :
    star (schwartzInner f g) = schwartzInner g f :=
  inner_conj_symm (g.toLp 2 volume) (f.toLp 2 volume)

/-- `schwartzInner` is linear in the second argument. -/
theorem schwartzInner_add_right (f g₁ g₂ : 𝓢(ℝ, ℂ)) :
    schwartzInner f (g₁ + g₂) = schwartzInner f g₁ + schwartzInner f g₂ := by
  rw [schwartzInner_eq_integral, schwartzInner_eq_integral, schwartzInner_eq_integral]
  simp_rw [add_apply, mul_add]
  exact integral_add (integrable_star_mul_schwartz f g₁) (integrable_star_mul_schwartz f g₂)

/-- `schwartzInner` is additive in the first argument. -/
theorem schwartzInner_add_left (f₁ f₂ g : 𝓢(ℝ, ℂ)) :
    schwartzInner (f₁ + f₂) g = schwartzInner f₁ g + schwartzInner f₂ g := by
  rw [schwartzInner_eq_integral, schwartzInner_eq_integral, schwartzInner_eq_integral]
  simp_rw [add_apply, star_add, add_mul]
  exact integral_add (integrable_star_mul_schwartz f₁ g) (integrable_star_mul_schwartz f₂ g)

/-- `schwartzInner` respects subtraction in the second argument. -/
theorem schwartzInner_sub_right (f g₁ g₂ : 𝓢(ℝ, ℂ)) :
    schwartzInner f (g₁ - g₂) = schwartzInner f g₁ - schwartzInner f g₂ := by
  rw [schwartzInner_eq_integral, schwartzInner_eq_integral, schwartzInner_eq_integral]
  simp_rw [sub_apply, mul_sub]
  exact integral_sub (integrable_star_mul_schwartz f g₁) (integrable_star_mul_schwartz f g₂)

/-- `schwartzInner` respects subtraction in the first argument. -/
theorem schwartzInner_sub_left (f₁ f₂ g : 𝓢(ℝ, ℂ)) :
    schwartzInner (f₁ - f₂) g = schwartzInner f₁ g - schwartzInner f₂ g := by
  rw [schwartzInner_eq_integral, schwartzInner_eq_integral, schwartzInner_eq_integral]
  simp_rw [sub_apply, star_sub, sub_mul]
  exact integral_sub (integrable_star_mul_schwartz f₁ g) (integrable_star_mul_schwartz f₂ g)

/-- `schwartzInner` pulls scalars out of the second argument linearly. -/
theorem schwartzInner_smul_right (f g : 𝓢(ℝ, ℂ)) (c : ℂ) :
    schwartzInner f (c • g) = c * schwartzInner f g := by
  rw [schwartzInner_eq_integral, schwartzInner_eq_integral]
  have h : (fun x : ℝ ↦ star (f x) * (c • g) x) = fun x : ℝ ↦ c * (star (f x) * g x) := by
    funext x; simp [smul_eq_mul]; ring
  rw [h, integral_const_mul]

/-- `schwartzInner` pulls scalars out of the first argument conjugate-linearly. -/
theorem schwartzInner_smul_left (f g : 𝓢(ℝ, ℂ)) (c : ℂ) :
    schwartzInner (c • f) g = star c * schwartzInner f g := by
  rw [schwartzInner_eq_integral, schwartzInner_eq_integral]
  have h : (fun x : ℝ ↦ star ((c • f) x) * g x) = fun x : ℝ ↦ star c * (star (f x) * g x) := by
    funext x; simp [smul_eq_mul, star_mul']; ring
  rw [h, integral_const_mul]

/-- `schwartzInner` respects negation in the second argument. -/
theorem schwartzInner_neg_right (f g : 𝓢(ℝ, ℂ)) :
    schwartzInner f (-g) = -schwartzInner f g := by
  simpa using schwartzInner_smul_right f g (-1)

/-- `schwartzInner` distributes over finite sums in the second argument. -/
theorem schwartzInner_sum_right {ι : Type*} (f : 𝓢(ℝ, ℂ)) (s : Finset ι) (g : ι → 𝓢(ℝ, ℂ)) :
    schwartzInner f (∑ k ∈ s, g k) = ∑ k ∈ s, schwartzInner f (g k) := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, schwartzInner_eq_integral]
      simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, schwartzInner_add_right, ih]

/-- `schwartzInner f f` has nonnegative real part. -/
theorem schwartzInner_self_nonneg (f : 𝓢(ℝ, ℂ)) : 0 ≤ (schwartzInner f f).re := by
  rw [schwartzInner, inner_self_eq_norm_sq_to_K]
  have h : (RCLike.ofReal ‖f.toLp 2 volume‖ : ℂ) ^ 2 = ((‖f.toLp 2 volume‖ ^ 2 : ℝ) : ℂ) := by
    change (‖f.toLp 2 volume‖ : ℂ) ^ 2 = _
    exact (Complex.ofReal_pow _ 2).symm
  rw [h, Complex.ofReal_re]
  exact sq_nonneg _

/-- Orthonormality of the Fock Schwartz states. -/
theorem schwartzInner_fockSchwartz (m n : ℕ) :
    schwartzInner (fockSchwartz m) (fockSchwartz n) = if m = n then 1 else 0 := by
  rw [schwartzInner, fockSchwartz_toLp, fockSchwartz_toLp]
  exact TauCeti.inner_hermiteFunctionLp (𝕜 := ℂ) m n

/-- Helper: `x ↦ (x : ℂ)` has temperate growth. -/
private lemma hasTemperateGrowth_ofReal :
    Function.HasTemperateGrowth (fun x : ℝ ↦ (x : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth

/-- The position quadrature operator `x̂ = (a + a†) / √2` on `𝓢(ℝ, ℂ)` (`main.tex:899`). -/
noncomputable def positionCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))

/-- Pointwise evaluation of `positionCLM`. -/
@[simp]
theorem positionCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    positionCLM f x = (x : ℂ) * f x := by
  simp [positionCLM, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal]

/-- Complex differentiation `d/dx` on `𝓢(ℝ, ℂ)`. -/
noncomputable def derivComplexCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.derivCLM ℂ ℂ

/-- Pointwise evaluation of `derivComplexCLM`. -/
@[simp]
theorem derivComplexCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    derivComplexCLM f x = deriv f x :=
  SchwartzMap.derivCLM_apply ℂ f x

/-- The annihilation operator `a = (x + d/dx) / √2` on `𝓢(ℝ, ℂ)`. -/
noncomputable def annihilationCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (positionCLM + derivComplexCLM)

/-- The creation operator `a† = (x - d/dx) / √2` on `𝓢(ℝ, ℂ)`. -/
noncomputable def creationCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (positionCLM - derivComplexCLM)

/-- The photon number operator `N̂ = a† a` on `𝓢(ℝ, ℂ)`. -/
noncomputable def numberCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  creationCLM.comp annihilationCLM

/-- The momentum quadrature operator `p̂ = -i d/dx = (a - a†) / (i √2)` on `𝓢(ℝ, ℂ)`. -/
noncomputable def momentumCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (-Complex.I) • derivComplexCLM

/-- The rotated displacement generator `G(φ) = (1/i)(e^{iφ} a† - e^{-iφ} a)` on `𝓢(ℝ, ℂ)`
(`main.tex:339, 348–349`). -/
noncomputable def dispGenerator (φ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (-Complex.I) • (Complex.exp (Complex.I * φ) • creationCLM -
    Complex.exp (-Complex.I * φ) • annihilationCLM)

/-- Operator formula for `annihilationCLM`. -/
theorem annihilationCLM_eq :
    annihilationCLM = ((Real.sqrt 2 : ℂ)⁻¹) • (positionCLM + derivComplexCLM) := by rfl

/-- Operator formula for `creationCLM`. -/
theorem creationCLM_eq :
    creationCLM = ((Real.sqrt 2 : ℂ)⁻¹) • (positionCLM - derivComplexCLM) := by rfl

/-- Action formula for `dispGenerator φ`. -/
theorem dispGenerator_eq (φ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    dispGenerator φ f =
      (-Complex.I) • (Complex.exp (Complex.I * φ) • creationCLM f -
        Complex.exp (-Complex.I * φ) • annihilationCLM f) := by rfl

/-- Pointwise evaluation of `annihilationCLM`. -/
@[simp]
theorem annihilationCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    annihilationCLM f x = (Real.sqrt 2 : ℂ)⁻¹ * ((x : ℂ) * f x + deriv f x) := by
  simp [annihilationCLM]; ring

/-- Pointwise evaluation of `creationCLM`. -/
@[simp]
theorem creationCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    creationCLM f x = (Real.sqrt 2 : ℂ)⁻¹ * ((x : ℂ) * f x - deriv f x) := by
  simp [creationCLM]

/-- Quadrature identity `x̂ = (1/√2)(a + a†)` (`main.tex:899`). -/
theorem positionCLM_eq_annihilation_add_creation :
    positionCLM = ((Real.sqrt 2 : ℂ)⁻¹) • (annihilationCLM + creationCLM) := by
  ext f x
  simp only [positionCLM_apply, smul_apply, add_apply, annihilationCLM_apply, creationCLM_apply,
    smul_eq_mul]
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp [hs2]
  rw [hsq]
  ring

/-- Pointwise differential action of `dispGenerator φ`:
`G(φ) f x = √2 (sin φ · x · f x + i cos φ · f'(x))`. -/
theorem dispGenerator_apply (φ : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    dispGenerator φ f x =
      (Real.sqrt 2 : ℂ) * ((Real.sin φ : ℂ) * (x : ℂ) * f x +
        Complex.I * (Real.cos φ : ℂ) * deriv f x) := by
  simp only [dispGenerator, smul_apply, sub_apply, creationCLM_apply, annihilationCLM_apply,
    smul_eq_mul]
  have he1 : Complex.exp (Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have he2 : Complex.exp (-Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    have : -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [he1, he2]
  field_simp [hs2]
  rw [hsq]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Commutator `[d/dx, x] = id` on `𝓢(ℝ, ℂ)`. -/
private lemma derivComplexCLM_comm_positionCLM :
    derivComplexCLM.comp positionCLM - positionCLM.comp derivComplexCLM =
      ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext f x
  simp only [sub_apply, comp_apply, id_apply, derivComplexCLM_apply, positionCLM_apply]
  have hfun : (⇑(positionCLM f) : ℝ → ℂ) = fun y : ℝ ↦ (y : ℂ) * f y := by
    funext y; exact positionCLM_apply f y
  rw [hfun]
  have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := (hasDerivAt_id' x).ofReal_comp
  have hf : HasDerivAt (fun y : ℝ ↦ f y) (deriv f x) x := f.differentiableAt.hasDerivAt
  rw [(hid.fun_mul hf).deriv]
  ring

/-- **Canonical Commutation Relation (CCR)** on `𝓢(ℝ, ℂ)`: `[a, a†] = id`. -/
theorem annihilation_comm_creation :
    annihilationCLM.comp creationCLM - creationCLM.comp annihilationCLM =
      ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  let c : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have hc : c * c * 2 = 1 := by
    dsimp only [c]
    have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp [hs2]
    exact hsq.symm
  change (c • (positionCLM + derivComplexCLM)).comp (c • (positionCLM - derivComplexCLM)) -
      (c • (positionCLM - derivComplexCLM)).comp (c • (positionCLM + derivComplexCLM)) = _
  calc
    (c • (positionCLM + derivComplexCLM)).comp (c • (positionCLM - derivComplexCLM)) -
        (c • (positionCLM - derivComplexCLM)).comp (c • (positionCLM + derivComplexCLM))
      = (c * c * 2) • (derivComplexCLM.comp positionCLM - positionCLM.comp derivComplexCLM) := by
          simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
            ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub,
            ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp]
          module
    _ = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
          rw [derivComplexCLM_comm_positionCLM, hc, one_smul]

/-- **Quadratic generator expansion** (`main.tex:355–356`):
`G(φ)² = -e^{2iφ} (a†)² - e^{-2iφ} a² + 2 a† a + I`. -/
theorem dispGenerator_sq (φ : ℝ) :
    (dispGenerator φ).comp (dispGenerator φ) =
      -(Complex.exp (2 * Complex.I * φ)) • (creationCLM.comp creationCLM) -
      (Complex.exp (-(2 * Complex.I * φ))) • (annihilationCLM.comp annihilationCLM) +
      (2 : ℂ) • numberCLM + ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  have hzzb : Complex.exp (Complex.I * φ) * Complex.exp (-Complex.I * φ) = 1 := by
    rw [← Complex.exp_add]; simp
  have hz2 : Complex.exp (Complex.I * φ) * Complex.exp (Complex.I * φ) =
      Complex.exp (2 * Complex.I * φ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hzb2 : Complex.exp (-Complex.I * φ) * Complex.exp (-Complex.I * φ) =
      Complex.exp (-(2 * Complex.I * φ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have haa (f : 𝓢(ℝ, ℂ)) : annihilationCLM (creationCLM f) = numberCLM f + f := by
    have h := congrFun (congrArg DFunLike.coe annihilation_comm_creation) f
    simp only [sub_apply, comp_apply, id_apply] at h
    unfold numberCLM
    exact sub_eq_iff_eq_add'.mp h
  ext f x
  simp only [dispGenerator, comp_apply, smul_apply, sub_apply, add_apply, id_apply,
    map_sub, map_smul, haa, smul_eq_mul]
  unfold numberCLM
  simp only [comp_apply]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hz2' : Complex.exp (Complex.I * φ) ^ 2 = Complex.exp (2 * Complex.I * φ) := by
    rw [sq, hz2]
  have hzb2' : Complex.exp (-Complex.I * φ) ^ 2 = Complex.exp (-(2 * Complex.I * φ)) := by
    rw [sq, hzb2]
  linear_combination
    (creationCLM (creationCLM f) x * Complex.exp (Complex.I * φ) ^ 2 +
      annihilationCLM (annihilationCLM f) x * Complex.exp (-Complex.I * φ) ^ 2 -
      (2 * creationCLM (annihilationCLM f) x + f x) *
        (Complex.exp (Complex.I * φ) * Complex.exp (-Complex.I * φ))) * hI2 -
    creationCLM (creationCLM f) x * hz2' -
    annihilationCLM (annihilationCLM f) x * hzb2' +
    (2 * creationCLM (annihilationCLM f) x + f x) * hzzb

/-- Action of `annihilationCLM` on Fock states: `a |n⟩ = √n |n - 1⟩`. -/
theorem annihilationCLM_fockSchwartz (n : ℕ) :
    annihilationCLM (fockSchwartz n) = (Real.sqrt n : ℂ) • fockSchwartz (n - 1) := by
  ext x
  simp only [annihilationCLM_apply, fockSchwartz_apply, smul_apply, smul_eq_mul]
  have hderiv : deriv (fun y : ℝ ↦ (TauCeti.hermiteFunction n y : ℂ)) x =
      ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := by
    have h := (TauCeti.hasDerivAt_hermiteFunction n x).ofReal_comp
    rw [h.deriv, (TauCeti.hasDerivAt_hermiteFunction n x).deriv]
  have hfun : (⇑(fockSchwartz n) : ℝ → ℂ) = fun y : ℝ ↦ (TauCeti.hermiteFunction n y : ℂ) := by
    funext y; exact fockSchwartz_apply n y
  rw [hfun, hderiv]
  have hladder := TauCeti.mul_add_deriv_hermiteFunction n x
  have hcast : ((x : ℂ) * (TauCeti.hermiteFunction n x : ℂ) +
      ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ)) =
      ((Real.sqrt (2 * (n : ℝ)) * TauCeti.hermiteFunction (n - 1) x : ℝ) : ℂ) := by
    exact_mod_cast hladder
  rw [hcast, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hs2]

/-- Action of `creationCLM` on Fock states: `a† |n⟩ = √(n + 1) |n + 1⟩`. -/
theorem creationCLM_fockSchwartz (n : ℕ) :
    creationCLM (fockSchwartz n) = (Real.sqrt ((n : ℝ) + 1) : ℂ) • fockSchwartz (n + 1) := by
  ext x
  simp only [creationCLM_apply, fockSchwartz_apply, smul_apply, smul_eq_mul]
  have hderiv : deriv (fun y : ℝ ↦ (TauCeti.hermiteFunction n y : ℂ)) x =
      ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := by
    have h := (TauCeti.hasDerivAt_hermiteFunction n x).ofReal_comp
    rw [h.deriv, (TauCeti.hasDerivAt_hermiteFunction n x).deriv]
  have hfun : (⇑(fockSchwartz n) : ℝ → ℂ) = fun y : ℝ ↦ (TauCeti.hermiteFunction n y : ℂ) := by
    funext y; exact fockSchwartz_apply n y
  rw [hfun, hderiv]
  have hladder := TauCeti.mul_sub_deriv_hermiteFunction n x
  have hcast : ((x : ℂ) * (TauCeti.hermiteFunction n x : ℂ) -
      ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ)) =
      ((Real.sqrt (2 * ((n : ℝ) + 1)) * TauCeti.hermiteFunction (n + 1) x : ℝ) : ℂ) := by
    exact_mod_cast hladder
  rw [hcast, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hs2]

/-- Action of `numberCLM` on Fock states: `a† a |n⟩ = n |n⟩`. -/
theorem numberCLM_fockSchwartz (n : ℕ) :
    numberCLM (fockSchwartz n) = (n : ℂ) • fockSchwartz n := by
  change creationCLM (annihilationCLM (fockSchwartz n)) = _
  rw [annihilationCLM_fockSchwartz]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, map_smul, creationCLM_fockSchwartz, smul_smul, Nat.cast_add,
      Nat.cast_one]
    have hsq : (Real.sqrt ((m : ℝ) + 1) : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ) = (m : ℂ) + 1 := by
      exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
    rw [hsq]

/-! ### Formal adjointness on Schwartz space via integration by parts -/

/-- Integration by parts for complex Schwartz functions:
`∫ x, star (f' x) * g x = - ∫ x, star (f x) * g' x`. -/
theorem schwartzInner_deriv_left (f g : 𝓢(ℝ, ℂ)) :
    schwartzInner (derivComplexCLM f) g = -schwartzInner f (derivComplexCLM g) := by
  rw [schwartzInner_eq_integral, schwartzInner_eq_integral]
  simp only [derivComplexCLM_apply]
  have hf_diff (x : ℝ) : HasDerivAt (fun y : ℝ ↦ star (f y)) (star (deriv f x)) x :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x f.differentiableAt.hasDerivAt
  have hg_diff (x : ℝ) : HasDerivAt (fun y : ℝ ↦ g y) (deriv g x) x :=
    g.differentiableAt.hasDerivAt
  have hint_fg' : Integrable (fun x : ℝ ↦ star (f x) * deriv g x) volume := by
    simpa [derivComplexCLM_apply] using integrable_star_mul_schwartz f (derivComplexCLM g)
  have hint_f'g : Integrable (fun x : ℝ ↦ star (deriv f x) * g x) volume := by
    simpa [derivComplexCLM_apply] using integrable_star_mul_schwartz (derivComplexCLM f) g
  have hint_fg : Integrable (fun x : ℝ ↦ star (f x) * g x) volume :=
    integrable_star_mul_schwartz f g
  have h := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := ContinuousLinearMap.mul ℝ ℂ)
    (fun x _ ↦ hf_diff x) (fun x _ ↦ hg_diff x)
    (by simpa [ContinuousLinearMap.mul_apply'] using hint_fg')
    (by simpa [ContinuousLinearMap.mul_apply'] using hint_f'g)
    (by simpa [ContinuousLinearMap.mul_apply'] using hint_fg)
  simp only [ContinuousLinearMap.mul_apply'] at h
  linear_combination h

/-- `positionCLM` is formally self-adjoint on `𝓢(ℝ, ℂ)`. -/
theorem schwartzInner_position_left (f g : 𝓢(ℝ, ℂ)) :
    schwartzInner (positionCLM f) g = schwartzInner f (positionCLM g) := by
  rw [schwartzInner_eq_integral, schwartzInner_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [positionCLM_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- **Formal adjointness of ladder operators**: `⟪a f, g⟫ = ⟪f, a† g⟫`. -/
theorem schwartzInner_annihilation_left (f g : 𝓢(ℝ, ℂ)) :
    schwartzInner (annihilationCLM f) g = schwartzInner f (creationCLM g) := by
  change schwartzInner (((Real.sqrt 2 : ℂ)⁻¹) • (positionCLM f + derivComplexCLM f)) g =
    schwartzInner f (((Real.sqrt 2 : ℂ)⁻¹) • (positionCLM g - derivComplexCLM g))
  rw [schwartzInner_smul_left, schwartzInner_smul_right]
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [hstar]
  congr 1
  rw [schwartzInner_add_left, schwartzInner_sub_right, schwartzInner_position_left,
    schwartzInner_deriv_left, sub_eq_add_neg]

/-- Dual formal adjointness: `⟪a† f, g⟫ = ⟪f, a g⟫`. -/
theorem schwartzInner_creation_left (f g : 𝓢(ℝ, ℂ)) :
    schwartzInner (creationCLM f) g = schwartzInner f (annihilationCLM g) := by
  have h := congrArg star (schwartzInner_annihilation_left g f)
  rw [schwartzInner_conj_symm, schwartzInner_conj_symm] at h
  exact h.symm

/-- `dispGenerator φ` is formally self-adjoint on `𝓢(ℝ, ℂ)`: `⟪G(φ) f, g⟫ = ⟪f, G(φ) g⟫`. -/
theorem schwartzInner_dispGenerator_left (φ : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    schwartzInner (dispGenerator φ f) g = schwartzInner f (dispGenerator φ g) := by
  change schwartzInner ((-Complex.I) • (Complex.exp (Complex.I * φ) • creationCLM f -
      Complex.exp (-Complex.I * φ) • annihilationCLM f)) g =
    schwartzInner f ((-Complex.I) • (Complex.exp (Complex.I * φ) • creationCLM g -
      Complex.exp (-Complex.I * φ) • annihilationCLM g))
  rw [schwartzInner_smul_left, schwartzInner_smul_right,
    schwartzInner_sub_left, schwartzInner_sub_right,
    schwartzInner_smul_left, schwartzInner_smul_left,
    schwartzInner_smul_right, schwartzInner_smul_right,
    schwartzInner_creation_left, schwartzInner_annihilation_left]
  have hstar_I : star (-Complex.I) = Complex.I := by
    rw [Complex.star_def, map_neg, Complex.conj_I, neg_neg]
  have hstar_e1 : star (Complex.exp (Complex.I * ↑φ)) =
      Complex.exp (-Complex.I * ↑φ) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hstar_e2 : star (Complex.exp (-Complex.I * ↑φ)) =
      Complex.exp (Complex.I * ↑φ) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg,
      Complex.conj_ofReal]
  rw [hstar_I, hstar_e1, hstar_e2]
  ring

/-- `numberCLM` expectation equals `‖a f‖²`: `⟪f, a† a f⟫ = ⟪a f, a f⟫`. -/
theorem schwartzInner_numberCLM (f : 𝓢(ℝ, ℂ)) :
    schwartzInner f (numberCLM f) = schwartzInner (annihilationCLM f) (annihilationCLM f) := by
  change schwartzInner f (creationCLM (annihilationCLM f)) = _
  exact (schwartzInner_annihilation_left f (annihilationCLM f)).symm

/-! ### Displacement operator `D(z)` and squeezing operator `S(r)` on `𝓢(ℝ, ℂ)` -/

/-- Helper: the oscillatory character `x ↦ exp(i c x)` has temperate growth for every `c : ℝ`. -/
private lemma hasTemperateGrowth_cexp_mul_I (c : ℝ) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (x : ℂ))) := by
  refine ⟨?_, fun n ↦ ⟨0, |c| ^ n, fun x ↦ ?_⟩⟩
  · have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Complex.I * (c : ℂ) * (x : ℂ)) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff)
    exact Complex.contDiff_exp.comp hlin
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hiter (k : ℕ) :
        iteratedDeriv k (fun y : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (y : ℂ))) =
          fun y : ℝ ↦ (Complex.I * (c : ℂ)) ^ k *
            Complex.exp (Complex.I * (c : ℂ) * (y : ℂ)) := by
      induction k with
      | zero => funext y; simp
      | succ k ih =>
          rw [iteratedDeriv_succ, ih]
          funext y
          have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (c : ℂ) * (t : ℂ))
              (Complex.I * (c : ℂ)) y := by
            have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := (hasDerivAt_id' y).ofReal_comp
            simpa using hid.const_mul (Complex.I * (c : ℂ))
          have hd := (hlin.cexp).const_mul ((Complex.I * (c : ℂ)) ^ k)
          rw [hd.deriv, pow_succ]
          ring
    rw [hiter n, pow_zero, mul_one, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hexp_norm : ‖Complex.exp (Complex.I * (c : ℂ) * (x : ℂ))‖ = 1 := by
      have : Complex.I * (c : ℂ) * (x : ℂ) = ((c * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one]

/-- The complex displacement operator `D(z) = e^{z a† - z̄ a}` on `𝓢(ℝ, ℂ)` (`main.tex:179, 338`).
For `z = u + i v`, `(D(z) f)(x) = e^{-i u v} e^{i √2 v x} f(x - √2 u)`. -/
noncomputable def displacementSchwartz (z : ℂ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  Complex.exp (-Complex.I * ((z.re * z.im : ℝ) : ℂ)) •
    ((SchwartzMap.smulLeftCLM ℂ
      (fun x : ℝ ↦ Complex.exp (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) * (x : ℂ)))).comp
      (SchwartzMap.compSubConstCLM ℂ (Real.sqrt 2 * z.re)))

/-- Polar displacement operator `D(α, φ) = D(α e^{iφ})` (`main.tex:179, 338`). -/
noncomputable def displacementOp (α φ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  displacementSchwartz ((α : ℂ) * Complex.exp (Complex.I * φ))

/-- Formula relating `displacementOp` to `displacementSchwartz`. -/
theorem displacementOp_eq (α φ : ℝ) :
    displacementOp α φ = displacementSchwartz ((α : ℂ) * Complex.exp (Complex.I * φ)) := by rfl

/-- `2π`-periodicity of `displacementOp α φ` in `φ`. -/
theorem displacementOp_add_two_pi (α φ : ℝ) :
    displacementOp α (φ + 2 * Real.pi) = displacementOp α φ := by
  unfold displacementOp
  congr 2
  rw [Complex.ofReal_add, mul_add, Complex.exp_add,
    show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I, mul_one]

/-- Pointwise evaluation of `displacementSchwartz z`. -/
@[simp]
theorem displacementSchwartz_apply (z : ℂ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    displacementSchwartz z f x =
      Complex.exp (-Complex.I * ((z.re * z.im : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) * (x : ℂ)) *
        f (x - Real.sqrt 2 * z.re) := by
  unfold displacementSchwartz
  rw [smul_apply, comp_apply, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cexp_mul_I (Real.sqrt 2 * z.im)),
    SchwartzMap.compSubConstCLM_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]

/-- Pointwise evaluation of `displacementOp α φ`. -/
theorem displacementOp_apply (α φ : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    displacementOp α φ f x =
      Complex.exp (-Complex.I * ((α ^ 2 * Real.cos φ * Real.sin φ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.sqrt 2 * α * Real.sin φ : ℝ) : ℂ) * (x : ℂ)) *
        f (x - Real.sqrt 2 * α * Real.cos φ) := by
  unfold displacementOp
  rw [displacementSchwartz_apply]
  have hre : ((α : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).re = α * Real.cos φ := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : ((α : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).im = α * Real.sin φ := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre, him]
  congr 1
  · congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  · congr 1; ring

/-- `displacementSchwartz 0 = id`. -/
@[simp]
theorem displacementSchwartz_zero :
    displacementSchwartz 0 = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext f x
  simp

/-- **Weyl composition law**: `D(z₁) (D(z₂) f) = e^{(z₁ z̄₂ - z̄₁ z₂) / 2} • D(z₁ + z₂) f`. -/
theorem displacementSchwartz_comp (z₁ z₂ : ℂ) (f : 𝓢(ℝ, ℂ)) :
    displacementSchwartz z₁ (displacementSchwartz z₂ f) =
      Complex.exp ((z₁ * star z₂ - star z₁ * z₂) / 2) • displacementSchwartz (z₁ + z₂) f := by
  ext x
  simp only [displacementSchwartz_apply, smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im]
  have harg : x - Real.sqrt 2 * z₁.re - Real.sqrt 2 * z₂.re =
      x - Real.sqrt 2 * (z₁.re + z₂.re) := by ring
  rw [harg]
  have hphase :
      Complex.exp (-Complex.I * ((z₁.re * z₁.im : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.sqrt 2 * z₁.im : ℝ) : ℂ) * (x : ℂ)) *
        (Complex.exp (-Complex.I * ((z₂.re * z₂.im : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.sqrt 2 * z₂.im : ℝ) : ℂ) *
            ((x - Real.sqrt 2 * z₁.re : ℝ) : ℂ))) =
      Complex.exp ((z₁ * star z₂ - star z₁ * z₂) / 2) *
        (Complex.exp (-Complex.I * (((z₁.re + z₂.re) * (z₁.im + z₂.im) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.sqrt 2 * (z₁.im + z₂.im) : ℝ) : ℂ) * (x : ℂ))) := by
    simp only [← Complex.exp_add]
    congr 1
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hcomm : (z₁ * star z₂ - star z₁ * z₂) / 2 =
        Complex.I * ((z₁.im * z₂.re - z₁.re * z₂.im : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [Complex.mul_re, Complex.mul_im]
      · simp [Complex.mul_re, Complex.mul_im]
        ring
    rw [hcomm]
    push_cast
    linear_combination -(Complex.I * (z₂.im : ℂ) * (z₁.re : ℂ)) * hsq
  calc
    Complex.exp (-Complex.I * ↑(z₁.re * z₁.im)) *
        Complex.exp (Complex.I * ↑(Real.sqrt 2 * z₁.im) * ↑x) *
        (Complex.exp (-Complex.I * ↑(z₂.re * z₂.im)) *
          Complex.exp (Complex.I * ↑(Real.sqrt 2 * z₂.im) * ↑(x - Real.sqrt 2 * z₁.re)) *
          f (x - Real.sqrt 2 * (z₁.re + z₂.re)))
      = (Complex.exp (-Complex.I * ↑(z₁.re * z₁.im)) *
          Complex.exp (Complex.I * ↑(Real.sqrt 2 * z₁.im) * ↑x) *
          (Complex.exp (-Complex.I * ↑(z₂.re * z₂.im)) *
            Complex.exp (Complex.I * ↑(Real.sqrt 2 * z₂.im) * ↑(x - Real.sqrt 2 * z₁.re)))) *
          f (x - Real.sqrt 2 * (z₁.re + z₂.re)) := by ring
    _ = _ := by rw [hphase]; ring

/-- Inversion law: `D(-z) (D(z) f) = f`. -/
theorem displacementSchwartz_neg_comp (z : ℂ) (f : 𝓢(ℝ, ℂ)) :
    displacementSchwartz (-z) (displacementSchwartz z f) = f := by
  rw [displacementSchwartz_comp]
  have h0 : (-z * star z - star (-z) * z) / 2 = 0 := by simp [mul_comm]
  rw [h0, Complex.exp_zero, one_smul, neg_add_cancel, displacementSchwartz_zero, id_apply]

/-- Phase-shift symmetry `D(α, φ + π) = D(-α, φ)` (`main.tex:922`). -/
theorem displacementOp_add_pi (α φ : ℝ) :
    displacementOp α (φ + Real.pi) = displacementOp (-α) φ := by
  unfold displacementOp
  congr 1
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I Real.pi,
    Complex.exp_pi_mul_I]
  push_cast
  ring

/-- `D(z)` preserves the `L²` inner product (`schwartzInner`): `⟪D(z) f, D(z) g⟫ = ⟪f, g⟫`. -/
theorem schwartzInner_displacement (z : ℂ) (f g : 𝓢(ℝ, ℂ)) :
    schwartzInner (displacementSchwartz z f) (displacementSchwartz z g) = schwartzInner f g := by
  rw [schwartzInner_eq_integral, schwartzInner_eq_integral]
  have hpt (x : ℝ) :
      star (displacementSchwartz z f x) * displacementSchwartz z g x =
        star (f (x - Real.sqrt 2 * z.re)) * g (x - Real.sqrt 2 * z.re) := by
    simp only [displacementSchwartz_apply, star_mul']
    have hu1 : star (Complex.exp (-Complex.I * ((z.re * z.im : ℝ) : ℂ))) *
        Complex.exp (-Complex.I * ((z.re * z.im : ℝ) : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp
    have hu2 : star (Complex.exp (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) * (x : ℂ))) *
        Complex.exp (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) * (x : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp
    linear_combination
      (star (Complex.exp (Complex.I * ↑(Real.sqrt 2 * z.im) * ↑x)) *
        Complex.exp (Complex.I * ↑(Real.sqrt 2 * z.im) * ↑x) *
        star (f (x - Real.sqrt 2 * z.re)) * g (x - Real.sqrt 2 * z.re)) * hu1 +
      (star (f (x - Real.sqrt 2 * z.re)) * g (x - Real.sqrt 2 * z.re)) * hu2
  simp_rw [hpt]
  exact integral_sub_right_eq_self (fun y : ℝ ↦ star (f y) * g y) (Real.sqrt 2 * z.re)

/-- Adjoint of `D(z)` is `D(-z)`: `⟪D(z) f, g⟫ = ⟪f, D(-z) g⟫`. -/
theorem schwartzInner_displacement_left (z : ℂ) (f g : 𝓢(ℝ, ℂ)) :
    schwartzInner (displacementSchwartz z f) g = schwartzInner f (displacementSchwartz (-z) g) := by
  have h := schwartzInner_displacement (-z) (displacementSchwartz z f) g
  rw [displacementSchwartz_neg_comp] at h
  exact h.symm

/-- `displacementOp α φ` preserves `schwartzInner`. -/
theorem schwartzInner_displacementOp (α φ : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    schwartzInner (displacementOp α φ f) (displacementOp α φ g) = schwartzInner f g := by
  rw [displacementOp_eq]
  exact schwartzInner_displacement _ f g

/-- **Ladder commutator for annihilation**: `a (D(z) f) = D(z) (a f + z • f)`. -/
theorem annihilationCLM_displacement (z : ℂ) (f : 𝓢(ℝ, ℂ)) :
    annihilationCLM (displacementSchwartz z f) =
      displacementSchwartz z (annihilationCLM f + z • f) := by
  ext x
  simp only [annihilationCLM_apply, displacementSchwartz_apply, add_apply, smul_apply, smul_eq_mul]
  have hfun : (⇑(displacementSchwartz z f) : ℝ → ℂ) =
      fun y : ℝ ↦ Complex.exp (-Complex.I * ((z.re * z.im : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) * (y : ℂ)) *
        f (y - Real.sqrt 2 * z.re) := funext fun y ↦ displacementSchwartz_apply z f y
  rw [hfun]
  have hd_exp : HasDerivAt
      (fun y : ℝ ↦ Complex.exp (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) * (y : ℂ)))
      (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) * (x : ℂ))) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) * (y : ℂ))
        (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ)) x := by
      have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := (hasDerivAt_id' x).ofReal_comp
      simpa using hid.const_mul (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ))
    simpa [mul_comm] using hlin.cexp
  have hd_f : HasDerivAt (fun y : ℝ ↦ f (y - Real.sqrt 2 * z.re))
      (deriv f (x - Real.sqrt 2 * z.re)) x := by
    have h1 := (f.differentiableAt (x := x - Real.sqrt 2 * z.re)).hasDerivAt.scomp x
      ((hasDerivAt_id' x).sub_const (Real.sqrt 2 * z.re))
    simpa only [Function.comp_def, one_smul] using h1
  have hd_tot :=
    (hd_exp.const_mul (Complex.exp (-Complex.I * ((z.re * z.im : ℝ) : ℂ)))).fun_mul hd_f
  rw [hd_tot.deriv]
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  set e1 := Complex.exp (-Complex.I * ((z.re * z.im : ℝ) : ℂ))
  set e2 := Complex.exp (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) * (x : ℂ))
  set fv := f (x - Real.sqrt 2 * z.re)
  set dfv := deriv f (x - Real.sqrt 2 * z.re)
  have hz : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  simp only [Complex.ofReal_mul, Complex.ofReal_sub]
  field_simp [hs2]
  linear_combination (e1 * e2 * (Real.sqrt 2 : ℂ) * fv) * hz

/-- **Ladder commutator for creation**: `a† (D(z) f) = D(z) (a† f + star z • f)`. -/
theorem creationCLM_displacement (z : ℂ) (f : 𝓢(ℝ, ℂ)) :
    creationCLM (displacementSchwartz z f) =
      displacementSchwartz z (creationCLM f + (star z) • f) := by
  ext x
  simp only [creationCLM_apply, displacementSchwartz_apply, add_apply, smul_apply, smul_eq_mul]
  have hfun : (⇑(displacementSchwartz z f) : ℝ → ℂ) =
      fun y : ℝ ↦ Complex.exp (-Complex.I * ((z.re * z.im : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) * (y : ℂ)) *
        f (y - Real.sqrt 2 * z.re) := funext fun y ↦ displacementSchwartz_apply z f y
  rw [hfun]
  have hd_exp : HasDerivAt
      (fun y : ℝ ↦ Complex.exp (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) * (y : ℂ)))
      (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) * (x : ℂ))) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) * (y : ℂ))
        (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ)) x := by
      have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := (hasDerivAt_id' x).ofReal_comp
      simpa using hid.const_mul (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ))
    simpa [mul_comm] using hlin.cexp
  have hd_f : HasDerivAt (fun y : ℝ ↦ f (y - Real.sqrt 2 * z.re))
      (deriv f (x - Real.sqrt 2 * z.re)) x := by
    have h1 := (f.differentiableAt (x := x - Real.sqrt 2 * z.re)).hasDerivAt.scomp x
      ((hasDerivAt_id' x).sub_const (Real.sqrt 2 * z.re))
    simpa only [Function.comp_def, one_smul] using h1
  have hd_tot :=
    (hd_exp.const_mul (Complex.exp (-Complex.I * ((z.re * z.im : ℝ) : ℂ)))).fun_mul hd_f
  rw [hd_tot.deriv]
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  set e1 := Complex.exp (-Complex.I * ((z.re * z.im : ℝ) : ℂ))
  set e2 := Complex.exp (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) * (x : ℂ))
  set fv := f (x - Real.sqrt 2 * z.re)
  set dfv := deriv f (x - Real.sqrt 2 * z.re)
  have hsz : (z.re : ℂ) - (z.im : ℂ) * Complex.I = star z := by
    rw [Complex.star_def]
    apply Complex.ext <;> simp
  simp only [Complex.ofReal_mul, Complex.ofReal_sub]
  field_simp [hs2]
  linear_combination (e1 * e2 * (Real.sqrt 2 : ℂ) * fv) * hsz

/-- **Commutation of `D(α, φ)` with its generator `G(φ)`** (`main.tex:352–353`):
`G(φ) (D(α, φ) f) = D(α, φ) (G(φ) f)`. -/
theorem dispGenerator_displacementOp (α φ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    dispGenerator φ (displacementOp α φ f) = displacementOp α φ (dispGenerator φ f) := by
  let z : ℂ := (α : ℂ) * Complex.exp (Complex.I * φ)
  have hsz : star z = (α : ℂ) * Complex.exp (-Complex.I * φ) := by
    dsimp only [z]
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
  have hcancel : Complex.exp (Complex.I * φ) * star z - Complex.exp (-Complex.I * φ) * z = 0 := by
    rw [hsz]; dsimp only [z]
    have h1 : Complex.exp (Complex.I * φ) * Complex.exp (-Complex.I * φ) = 1 := by
      rw [← Complex.exp_add]; simp
    have h2 : Complex.exp (-Complex.I * φ) * Complex.exp (Complex.I * φ) = 1 := by
      rw [← Complex.exp_add]; simp
    calc
      Complex.exp (Complex.I * φ) * ((α : ℂ) * Complex.exp (-Complex.I * φ)) -
          Complex.exp (-Complex.I * φ) * ((α : ℂ) * Complex.exp (Complex.I * φ))
        = (α : ℂ) * (Complex.exp (Complex.I * φ) * Complex.exp (-Complex.I * φ)) -
          (α : ℂ) * (Complex.exp (-Complex.I * φ) * Complex.exp (Complex.I * φ)) := by ring
      _ = 0 := by rw [h1, h2, sub_self]
  change (-Complex.I) • (Complex.exp (Complex.I * φ) • creationCLM (displacementSchwartz z f) -
      Complex.exp (-Complex.I * φ) • annihilationCLM (displacementSchwartz z f)) =
    displacementSchwartz z ((-Complex.I) • (Complex.exp (Complex.I * φ) • creationCLM f -
      Complex.exp (-Complex.I * φ) • annihilationCLM f))
  rw [creationCLM_displacement, annihilationCLM_displacement]
  simp only [map_add, map_smul, map_sub, smul_add, smul_smul]
  have hrem : (Complex.exp (Complex.I * φ) * star z) • displacementSchwartz z f -
      (Complex.exp (-Complex.I * φ) * z) • displacementSchwartz z f = 0 := by
    rw [← sub_smul, hcancel, zero_smul]
  congr 1
  calc
    Complex.exp (Complex.I * φ) • displacementSchwartz z (creationCLM f) +
        (Complex.exp (Complex.I * φ) * star z) • displacementSchwartz z f -
        (Complex.exp (-Complex.I * φ) • displacementSchwartz z (annihilationCLM f) +
          (Complex.exp (-Complex.I * φ) * z) • displacementSchwartz z f)
      = Complex.exp (Complex.I * φ) • displacementSchwartz z (creationCLM f) -
        Complex.exp (-Complex.I * φ) • displacementSchwartz z (annihilationCLM f) +
        ((Complex.exp (Complex.I * φ) * star z) • displacementSchwartz z f -
          (Complex.exp (-Complex.I * φ) * z) • displacementSchwartz z f) := by abel
    _ = _ := by rw [hrem, add_zero]

/-- **Pointwise Stone derivative**: `∂_α (D(α, φ) f)(x) = (i G(φ) (D(α, φ) f))(x)`. -/
theorem hasDerivAt_displacementOp_apply (φ : ℝ) (f : 𝓢(ℝ, ℂ)) (x α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ displacementOp t φ f x)
      (Complex.I * dispGenerator φ (displacementOp α φ f) x) α := by
  have hfun : (fun t : ℝ ↦ displacementOp t φ f x) =
      fun t : ℝ ↦ Complex.exp (-Complex.I * ((t ^ 2 * Real.cos φ * Real.sin φ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.sqrt 2 * t * Real.sin φ : ℝ) : ℂ) * (x : ℂ)) *
        f (x - Real.sqrt 2 * t * Real.cos φ) := funext fun t ↦ displacementOp_apply t φ f x
  rw [hfun]
  have hd1 : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (-Complex.I * ((t ^ 2 * Real.cos φ * Real.sin φ : ℝ) : ℂ)))
      ((-Complex.I * ((2 * α * Real.cos φ * Real.sin φ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((α ^ 2 * Real.cos φ * Real.sin φ : ℝ) : ℂ))) α := by
    have hpoly : HasDerivAt (fun t : ℝ ↦ t ^ 2 * Real.cos φ * Real.sin φ)
        (2 * α * Real.cos φ * Real.sin φ) α := by
      have h := (((hasDerivAt_pow 2 α).mul_const (Real.cos φ)).mul_const (Real.sin φ))
      simpa [pow_one] using h
    have hlin := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt α hpoly).const_mul (-Complex.I)
    simpa [mul_comm] using hlin.cexp
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((Real.sqrt 2 * t * Real.sin φ : ℝ) : ℂ) * (x : ℂ)))
      ((Complex.I * ((Real.sqrt 2 * Real.sin φ : ℝ) : ℂ) * (x : ℂ)) *
        Complex.exp (Complex.I * ((Real.sqrt 2 * α * Real.sin φ : ℝ) : ℂ) * (x : ℂ))) α := by
    have hpoly : HasDerivAt (fun t : ℝ ↦ Real.sqrt 2 * t * Real.sin φ)
        (Real.sqrt 2 * Real.sin φ) α := by
      simpa using ((hasDerivAt_id α).const_mul (Real.sqrt 2)).mul_const (Real.sin φ)
    have hlin := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt α hpoly).const_mul
      Complex.I).mul_const (x : ℂ)
    simpa [mul_comm] using hlin.cexp
  have hd3 : HasDerivAt (fun t : ℝ ↦ f (x - Real.sqrt 2 * t * Real.cos φ))
      (((-(Real.sqrt 2 * Real.cos φ) : ℝ) : ℂ) * deriv f (x - Real.sqrt 2 * α * Real.cos φ)) α := by
    have harg : HasDerivAt (fun t : ℝ ↦ x - Real.sqrt 2 * t * Real.cos φ)
        (-(Real.sqrt 2 * Real.cos φ)) α := by
      have h := (hasDerivAt_const α x).fun_sub
        (((hasDerivAt_id' α).const_mul (Real.sqrt 2)).mul_const (Real.cos φ))
      simpa using h
    have hf := (f.differentiableAt (x := x - Real.sqrt 2 * α * Real.cos φ)).hasDerivAt.scomp α harg
    simpa only [Function.comp_def, Complex.real_smul] using hf
  have hprod := (hd1.fun_mul hd2).fun_mul hd3
  -- Compare with `i G(φ) (D(α, φ) f) x = i D(α, φ) (G(φ) f) x`.
  rw [dispGenerator_displacementOp, displacementOp_apply, dispGenerator_apply]
  convert hprod using 1
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  set e1 := Complex.exp (-Complex.I * ((α ^ 2 * Real.cos φ * Real.sin φ : ℝ) : ℂ))
  set e2 := Complex.exp (Complex.I * ((Real.sqrt 2 * α * Real.sin φ : ℝ) : ℂ) * (x : ℂ))
  set fv := f (x - Real.sqrt 2 * α * Real.cos φ)
  set dfv := deriv f (x - Real.sqrt 2 * α * Real.cos φ)
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_ofNat]
  linear_combination
    (e1 * e2 * dfv * (Real.sqrt 2 : ℂ) * (Real.cos φ : ℂ)) * hI2 -
    (Complex.I * e1 * e2 * fv * (α : ℂ) * (Real.cos φ : ℂ) * (Real.sin φ : ℂ)) * hsq

/-! ### Phase rotation unitary `U_φ = e^{-i φ a† a}` and squeezing operator `S(r)` -/

/-- Helper: multiplying each coordinate of an `ℓ²(ℕ, ℂ)` sequence by a unit-modulus phase is a
linear isometry equivalence. -/
private noncomputable def phaseMulLp (φ : ℝ) :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  have hnorm_phase (s : ℝ) (n : ℕ) (z : ℂ) :
      ‖Complex.exp (Complex.I * ((s * (n : ℝ) : ℝ) : ℂ)) * z‖ = ‖z‖ := by
    rw [norm_mul, show Complex.I * ((s * (n : ℝ) : ℝ) : ℂ) = ((s * (n : ℝ) : ℝ) : ℂ) * Complex.I by
      ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  LinearIsometryEquiv.mk
    { toFun := fun c ↦
        ⟨fun n ↦ Complex.exp (Complex.I * (((-φ) * (n : ℝ) : ℝ) : ℂ)) * c n,
          (lp.memℓp c).mono' fun n ↦ (hnorm_phase (-φ) n (c n)).le⟩
      map_add' := fun x y ↦ by ext n; exact mul_add _ (x n) (y n)
      map_smul' := fun a x ↦ by ext n; exact mul_left_comm _ a (x n)
      invFun := fun c ↦
        ⟨fun n ↦ Complex.exp (Complex.I * ((φ * (n : ℝ) : ℝ) : ℂ)) * c n,
          (lp.memℓp c).mono' fun n ↦ (hnorm_phase φ n (c n)).le⟩
      left_inv := fun x ↦ by
        ext n
        simp only [← mul_assoc, ← Complex.exp_add]
        have : Complex.I * ((φ * (n : ℝ) : ℝ) : ℂ) +
            Complex.I * (((-φ) * (n : ℝ) : ℝ) : ℂ) = 0 := by push_cast; ring
        rw [this, Complex.exp_zero, one_mul]
      right_inv := fun x ↦ by
        ext n
        simp only [← mul_assoc, ← Complex.exp_add]
        have : Complex.I * (((-φ) * (n : ℝ) : ℝ) : ℂ) +
            Complex.I * ((φ * (n : ℝ) : ℝ) : ℂ) = 0 := by push_cast; ring
        rw [this, Complex.exp_zero, one_mul] }
    (fun c ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
      congr 1
      refine tsum_congr fun n ↦ ?_
      change ‖Complex.exp (Complex.I * (((-φ) * (n : ℝ) : ℝ) : ℂ)) * c n‖ ^ (2 : ENNReal).toReal = _
      rw [hnorm_phase (-φ) n (c n)])

/-- The phase-rotation unitary `U_φ = e^{-i φ a† a}` on `L²(ℝ, ℂ)` (`main.tex:339`), defined on
the Fock basis by `U_φ |n⟩ = e^{-i n φ} |n⟩`. -/
noncomputable def phaseRotation (φ : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  fockBasis.repr.trans ((phaseMulLp φ).trans fockBasis.repr.symm)

/-- Action of `phaseRotation φ` on Fock basis vectors: `U_φ |n⟩ = e^{-i n φ} |n⟩`
(`main.tex:365–366`). -/
theorem phaseRotation_fockState (φ : ℝ) (n : ℕ) :
    phaseRotation φ (fockState n) =
      Complex.exp (-Complex.I * ((n : ℝ) * φ : ℝ)) • fockState n := by
  have hb : fockBasis n = fockState n := by
    change (TauCeti.hermiteHilbertBasis ℂ) n = TauCeti.hermiteFunctionLp ℂ n
    rw [TauCeti.coe_hermiteHilbertBasis]
  rw [← hb]
  apply fockBasis.repr.injective
  ext k
  simp only [phaseRotation, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
    map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fockBasis.repr_self]
  change Complex.exp (Complex.I * (((-φ) * (k : ℝ) : ℝ) : ℂ)) *
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 k) =
    Complex.exp (-Complex.I * ((n : ℝ) * φ : ℝ)) *
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 k)
  by_cases hkn : k = n
  · subst hkn
    congr 2; push_cast; ring
  · simp [lp.single_apply, hkn]

/-- Group law for phase rotations: `U_{φ₁} (U_{φ₂} ψ) = U_{φ₁ + φ₂} ψ`. -/
theorem phaseRotation_comp (φ₁ φ₂ : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    phaseRotation φ₁ (phaseRotation φ₂ ψ) = phaseRotation (φ₁ + φ₂) ψ := by
  apply fockBasis.repr.injective
  ext k
  simp only [phaseRotation, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  change Complex.exp (Complex.I * (((-φ₁) * (k : ℝ) : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * (((-φ₂) * (k : ℝ) : ℝ) : ℂ)) * fockBasis.repr ψ k) =
    Complex.exp (Complex.I * (((-(φ₁ + φ₂)) * (k : ℝ) : ℝ) : ℂ)) * fockBasis.repr ψ k
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- `2π`-periodicity of phase rotations: `U_{φ + 2π} = U_φ`. -/
theorem phaseRotation_add_two_pi (φ : ℝ) :
    phaseRotation (φ + 2 * Real.pi) = phaseRotation φ := by
  apply LinearIsometryEquiv.ext
  intro ψ
  apply fockBasis.repr.injective
  ext k
  simp only [phaseRotation, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  change Complex.exp (Complex.I * (((-(φ + 2 * Real.pi)) * (k : ℝ) : ℝ) : ℂ)) * fockBasis.repr ψ k =
    Complex.exp (Complex.I * (((-φ) * (k : ℝ) : ℝ) : ℂ)) * fockBasis.repr ψ k
  congr 1
  let m : ℤ := -(k : ℤ)
  have hsplit : Complex.I * (((-(φ + 2 * Real.pi)) * (k : ℝ) : ℝ) : ℂ) =
      Complex.I * (((-φ) * (k : ℝ) : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp only [m]; push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The real scaling continuous linear equivalence `x ↦ e^r * x` on `ℝ`. -/
noncomputable def expScaleCLE (r : ℝ) : ℝ ≃L[ℝ] ℝ :=
  { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ ℝ (Real.exp r) (Real.exp_ne_zero r)
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_const.mul continuous_id }

/-- The squeezing operator `S(r)` on `𝓢(ℝ, ℂ)` (`main.tex:367, 491`):
`(S(r) f)(x) = e^{r/2} f(e^r x)`. -/
noncomputable def squeezeSchwartz (r : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.exp (r / 2) : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expScaleCLE r)

/-- Pointwise evaluation of `squeezeSchwartz r`. -/
@[simp]
theorem squeezeSchwartz_apply (r : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    squeezeSchwartz r f x = (Real.exp (r / 2) : ℂ) * f (Real.exp r * x) := by
  change (Real.exp (r / 2) : ℂ) * f ((expScaleCLE r) x) = _
  rfl

/-- Group composition law: `S(r₁) (S(r₂) f) = S(r₁ + r₂) f`. -/
theorem squeezeSchwartz_comp (r₁ r₂ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    squeezeSchwartz r₁ (squeezeSchwartz r₂ f) = squeezeSchwartz (r₁ + r₂) f := by
  ext x
  simp only [squeezeSchwartz_apply]
  have hhalf : r₁ / 2 + r₂ / 2 = (r₁ + r₂) / 2 := by ring
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, hhalf,
    ← mul_assoc, ← Real.exp_add, add_comm r₂ r₁]

/-- `S(0) = id`. -/
@[simp]
theorem squeezeSchwartz_zero :
    squeezeSchwartz 0 = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext f x
  simp

/-- `S(r)` preserves `schwartzInner`: `⟪S(r) f, S(r) g⟫ = ⟪f, g⟫`. -/
theorem schwartzInner_squeeze (r : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    schwartzInner (squeezeSchwartz r f) (squeezeSchwartz r g) = schwartzInner f g := by
  rw [schwartzInner_eq_integral, schwartzInner_eq_integral]
  have hpt (x : ℝ) :
      star (squeezeSchwartz r f x) * squeezeSchwartz r g x =
        (Real.exp r : ℂ) * (star (f (Real.exp r * x)) * g (Real.exp r * x)) := by
    simp only [squeezeSchwartz_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hexp : (Real.exp (r / 2) : ℂ) * (Real.exp (r / 2) : ℂ) = (Real.exp r : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
    linear_combination ((starRingEnd ℂ) (f (Real.exp r * x)) * g (Real.exp r * x)) * hexp
  simp_rw [hpt]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun y : ℝ ↦ star (f y) * g y) (Real.exp r)]
  rw [abs_of_pos (inv_pos.mpr (Real.exp_pos r)), Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.exp_ne_zero r), Complex.ofReal_one, one_mul]

/-- Adjoint of `S(r)` is `S(-r)`: `⟪S(r) f, g⟫ = ⟪f, S(-r) g⟫` (`main.tex:491`). -/
theorem schwartzInner_squeeze_left (r : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    schwartzInner (squeezeSchwartz r f) g = schwartzInner f (squeezeSchwartz (-r) g) := by
  have h := schwartzInner_squeeze (-r) (squeezeSchwartz r f) g
  rw [squeezeSchwartz_comp, neg_add_cancel, squeezeSchwartz_zero, id_apply] at h
  exact h.symm

/-! ### Coherent, squeezed vacuum, and multi-cat states (`main.tex:367, 438, 749`) -/

/-- Coherent state `|β⟩ = D(β) |0⟩` in `𝓢(ℝ, ℂ)` (`main.tex:438`). -/
noncomputable def coherentSchwartz (β : ℂ) : 𝓢(ℝ, ℂ) :=
  displacementSchwartz β (fockSchwartz 0)

/-- Formula for `coherentSchwartz`. -/
theorem coherentSchwartz_eq (β : ℂ) :
    coherentSchwartz β = displacementSchwartz β (fockSchwartz 0) := by rfl

/-- Squeezed vacuum state `|r, 0⟩ = S(r) |0⟩` in `𝓢(ℝ, ℂ)` (`main.tex:367`). -/
noncomputable def squeezedVacuumSchwartz (r : ℝ) : 𝓢(ℝ, ℂ) :=
  squeezeSchwartz r (fockSchwartz 0)

/-- Formula for `squeezedVacuumSchwartz`. -/
theorem squeezedVacuumSchwartz_eq (r : ℝ) :
    squeezedVacuumSchwartz r = squeezeSchwartz r (fockSchwartz 0) := by rfl

/-- Unnormalized multi-cat state `∑_{n=1}^N |e^{2π i n / N + i θ} β⟩` (`main.tex:749`). -/
noncomputable def multiCatUnnorm (N : ℕ) (θ : ℝ) (β : ℂ) : 𝓢(ℝ, ℂ) :=
  ∑ n ∈ Finset.range N,
    coherentSchwartz
      (Complex.exp (Complex.I * ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / N + θ : ℝ) : ℂ)) * β)

/-- Every coherent state `|β⟩` is a unit vector: `⟪β | β⟫ = 1`. -/
theorem schwartzInner_coherent_self (β : ℂ) :
    schwartzInner (coherentSchwartz β) (coherentSchwartz β) = 1 := by
  rw [coherentSchwartz, schwartzInner_displacement, schwartzInner_fockSchwartz]
  simp

/-- Every squeezed vacuum state `|r, 0⟩` is a unit vector: `⟪r, 0 | r, 0⟫ = 1`. -/
theorem schwartzInner_squeezedVacuum_self (r : ℝ) :
    schwartzInner (squeezedVacuumSchwartz r) (squeezedVacuumSchwartz r) = 1 := by
  rw [squeezedVacuumSchwartz, schwartzInner_squeeze, schwartzInner_fockSchwartz]
  simp

/-- Eigenstate equation for coherent states: `a |β⟩ = β |β⟩`. -/
theorem annihilationCLM_coherentSchwartz (β : ℂ) :
    annihilationCLM (coherentSchwartz β) = β • coherentSchwartz β := by
  rw [coherentSchwartz, annihilationCLM_displacement, annihilationCLM_fockSchwartz]
  simp

end Papers.arxiv_2208_09386
