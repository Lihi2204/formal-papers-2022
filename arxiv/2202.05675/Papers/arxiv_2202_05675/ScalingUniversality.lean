module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Blaschke, Ondřej Nicolas Karpíšek,
   "Mechanization of scalar field theory in 1+1 dimensions", arXiv:2202.05675 (v1),
   https://arxiv.org/abs/2202.05675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2202_05675.FieldTheory

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Two-Kink Moduli Singularity and Collective-Coordinate Scaling Universality

Formalization in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
the kink-antikink superposition moduli-space singularity and the collective-coordinate scaling
universality theorems from Filip Blaschke and Ondřej Nicolas Karpíšek,
*"Mechanization of scalar field theory in 1+1 dimensions"* (`arXiv:2202.05675v1`):

1. **Two-kink superposition ansatz and `a = 0` moduli-space singularity
   (`twokinkAnsatz`, `twokinkMetricAA`, `twokinkMetricAB`, `twokinkMetricBB`,
   `twokinkAnsatz_at_zero_separation`, `twokinkMetric_det_pos`)**:
   spatial and time derivatives of the symmetric kink-antikink superposition background
   $\phi_{\mathrm{bkg}}(t, x) = \tanh(b(t)(x + a(t))) - \tanh(b(t)(x - a(t))) - 1$, its
   moduli-space Riemannian metric components $g_{aa}, g_{ab}, g_{bb}$, strict positive
   definiteness $\det g(a, b) > 0$ for all $a \neq 0$ and $b > 0$, and collapse at $a = 0$ where
   $\phi_{\mathrm{bkg}} \equiv -1$, $\partial_b \phi_{\mathrm{bkg}} \equiv 0$,
   $g_{bb}(0, b) = g_{ab}(0, b) = 0$, $g_{aa}(0, b) = \frac{16}{3} b$, and $\det g(0, b) = 0$.
2. **General kink scaling-ansatz universality (`generalKinkAnsatz`,
   `integral_generalKinkAnsatz_lagrangian`, `integral_generalKinkAnsatz_lagrangian_symmetric`)**:
   exact spatial integration of the 1+1D scalar field Lagrangian density on any differentiable
   profile $\phi(t, x) = f(b(t)(x - a(t)))$ with integrable moments of $f'^2$ and $V \circ f$,
   reducing under $C_f = 0$ and the static virial relation $U_f = \frac{1}{2} M_f$ to the
   relativistic BPS kink effective Lagrangian `bpsKinkCCMLagrangian`.
3. **General oscillon scaling-ansatz universality (`generalOscillonAnsatz`,
   `integral_generalOscillonAnsatz_lagrangian`)**:
   exact spatial integration of the $\phi^4$ Lagrangian density on any differentiable
   amplitude-width background $\phi(t, x) = -1 + A(t) f(x / R(t))$ with $R(t) > 0$, producing the
   universal seven-term effective Lagrangian shared by the continuum Gaussian oscillon and the
   symmetric $N = 2$ mechanized oscillon.

## Main declarations

- `twokinkProfile`, `twokinkAnsatz`, `hasDerivAt_twokinkAnsatz_space`,
  `hasDerivAt_twokinkAnsatz_time`
- `twokinkMetricAA`, `twokinkMetricAB`, `twokinkMetricBB`, `integral_twokinkAnsatz_kinetic`,
  `twokinkAnsatz_at_zero_separation`, `twokinkMetricAA_zero_left`, `twokinkMetric_det_pos`
- `generalKinkAnsatz`, `hasDerivAt_generalKinkAnsatz_space`, `hasDerivAt_generalKinkAnsatz_time`,
  `integral_generalKinkAnsatz_lagrangian`, `integral_generalKinkAnsatz_lagrangian_symmetric`,
  `integral_generalKinkAnsatz_lagrangian_of_even_deriv`
- `generalOscillonAnsatz`, `hasDerivAt_generalOscillonAnsatz_space`,
  `hasDerivAt_generalOscillonAnsatz_time`, `integral_generalOscillonAnsatz_lagrangian`,
  `integral_mul_self_deriv_eq_neg_half`

## Source correspondence

- `master2.tex` (`arXiv:2202.05675v1`):
  - Section I (, lines 142–146): kink-antikink superposition ansatz and
    moduli-space singularity at $a = 0$;
  - Section III (, line 507): universality of the relativistic kink
    collective-coordinate Lagrangian for general scaling backgrounds $\phi = f(b(x - a))$;
  - Section IV (, , line 722): universality of the
    oscillon collective-coordinate Lagrangian for general backgrounds $\phi = -1 + A f(x / R)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

open Filter MeasureTheory
open scoped Topology

/-! ### 1. Two-kink superposition ansatz and `a = 0` moduli-space singularity -/

/-- Static two-modulus kink-antikink superposition profile
`Real.tanh (b * (x + a)) - Real.tanh (b * (x - a)) - 1` parameterized by half-separation `a`
and inverse width `b`. -/
noncomputable def twokinkProfile (a b x : ℝ) : ℝ :=
  Real.tanh (b * (x + a)) - Real.tanh (b * (x - a)) - 1

/-- Definitional unfolding lemma for `twokinkProfile`. -/
theorem twokinkProfile_def (a b x : ℝ) :
    twokinkProfile a b x = Real.tanh (b * (x + a)) - Real.tanh (b * (x - a)) - 1 :=
  rfl

/-- Reflection symmetry `twokinkProfile a b (-x) = twokinkProfile a b x` in space. -/
theorem twokinkProfile_even_x (a b x : ℝ) :
    twokinkProfile a b (-x) = twokinkProfile a b x := by
  rw [twokinkProfile_def, twokinkProfile_def]
  have h1 : b * (-x + a) = -(b * (x - a)) := by ring
  have h2 : b * (-x - a) = -(b * (x + a)) := by ring
  rw [h1, h2, Real.tanh_neg, Real.tanh_neg]
  ring

/-- At zero separation `a = 0`, `twokinkProfile` collapses identically to the `-1` vacuum for
every inverse width `b` and spatial coordinate `x`. -/
theorem twokinkProfile_zero_left (b x : ℝ) : twokinkProfile 0 b x = -1 := by
  rw [twokinkProfile_def]
  simp

/-- Time-dependent kink-antikink superposition collective-coordinate ansatz
`Real.tanh (b t * (x + a t)) - Real.tanh (b t * (x - a t)) - 1`. -/
noncomputable def twokinkAnsatz (a b : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.tanh (b t * (x + a t)) - Real.tanh (b t * (x - a t)) - 1

/-- Definitional unfolding lemma for `twokinkAnsatz`. -/
theorem twokinkAnsatz_def (a b : ℝ → ℝ) (t x : ℝ) :
    twokinkAnsatz a b t x =
      Real.tanh (b t * (x + a t)) - Real.tanh (b t * (x - a t)) - 1 :=
  rfl

/-- `twokinkAnsatz` evaluates `twokinkProfile` along the moduli trajectories `(a t, b t)`. -/
theorem twokinkAnsatz_eq_profile (a b : ℝ → ℝ) (t x : ℝ) :
    twokinkAnsatz a b t x = twokinkProfile (a t) (b t) x :=
  rfl

private lemma hasDerivAt_tanh_comp {g : ℝ → ℝ} {t dg : ℝ} (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s ↦ Real.tanh (g s)) (dg / Real.cosh (g t) ^ 2) t := by
  have hfn : bpsKink = Real.tanh := funext bpsKink_def
  have hbps : HasDerivAt Real.tanh (1 / Real.cosh (g t) ^ 2) (g t) :=
    hfn ▸ hasDerivAt_bpsKink (g t)
  refine (hbps.comp t hg).congr_deriv ?_
  ring

/-- Spatial derivative of `twokinkAnsatz a b t` at `x`. -/
theorem hasDerivAt_twokinkAnsatz_space (a b : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt (twokinkAnsatz a b t)
      (b t / Real.cosh (b t * (x + a t)) ^ 2 -
        b t / Real.cosh (b t * (x - a t)) ^ 2) x := by
  have harg1 : HasDerivAt (fun y : ℝ ↦ b t * (y + a t)) (b t) x := by
    simpa using ((hasDerivAt_id x).add_const (a t)).const_mul (b t)
  have harg2 : HasDerivAt (fun y : ℝ ↦ b t * (y - a t)) (b t) x := by
    simpa using ((hasDerivAt_id x).sub_const (a t)).const_mul (b t)
  have hd := ((hasDerivAt_tanh_comp harg1).sub (hasDerivAt_tanh_comp harg2)).sub_const (1 : ℝ)
  exact hd

/-- Value of the spatial derivative `deriv (twokinkAnsatz a b t) x`. -/
theorem deriv_twokinkAnsatz_space (a b : ℝ → ℝ) (t x : ℝ) :
    deriv (twokinkAnsatz a b t) x =
      b t / Real.cosh (b t * (x + a t)) ^ 2 -
        b t / Real.cosh (b t * (x - a t)) ^ 2 :=
  (hasDerivAt_twokinkAnsatz_space a b t x).deriv

/-- Time derivative of `twokinkAnsatz a b · x` at `t`. -/
theorem hasDerivAt_twokinkAnsatz_time {a b : ℝ → ℝ} {t da db : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (x : ℝ) :
    HasDerivAt (fun s ↦ twokinkAnsatz a b s x)
      ((db * (x + a t) + b t * da) / Real.cosh (b t * (x + a t)) ^ 2 -
        (db * (x - a t) - b t * da) / Real.cosh (b t * (x - a t)) ^ 2) t := by
  have hadd : HasDerivAt (fun s ↦ x + a s) da t := by
    convert (hasDerivAt_const t x).add ha using 1
    ring
  have hsub : HasDerivAt (fun s ↦ x - a s) (-da) t := by
    convert (hasDerivAt_const t x).sub ha using 1
    ring
  have harg1 : HasDerivAt (fun s ↦ b s * (x + a s)) (db * (x + a t) + b t * da) t := by
    refine (hb.mul hadd).congr_deriv ?_
    ring
  have harg2 : HasDerivAt (fun s ↦ b s * (x - a s)) (db * (x - a t) - b t * da) t := by
    refine (hb.mul hsub).congr_deriv ?_
    ring
  exact ((hasDerivAt_tanh_comp harg1).sub (hasDerivAt_tanh_comp harg2)).sub_const (1 : ℝ)

/-- Value of the time derivative `deriv (fun s ↦ twokinkAnsatz a b s x) t`. -/
theorem deriv_twokinkAnsatz_time {a b : ℝ → ℝ} {t da db : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (x : ℝ) :
    deriv (fun s ↦ twokinkAnsatz a b s x) t =
      (db * (x + a t) + b t * da) / Real.cosh (b t * (x + a t)) ^ 2 -
        (db * (x - a t) - b t * da) / Real.cosh (b t * (x - a t)) ^ 2 :=
  (hasDerivAt_twokinkAnsatz_time ha hb x).deriv

/-- Partial derivative of `twokinkProfile` with respect to the separation modulus `a`. -/
theorem hasDerivAt_twokinkProfile_a (a b x : ℝ) :
    HasDerivAt (fun a' ↦ twokinkProfile a' b x)
      (b / Real.cosh (b * (x + a)) ^ 2 + b / Real.cosh (b * (x - a)) ^ 2) a := by
  have harg1 : HasDerivAt (fun a' : ℝ ↦ b * (x + a')) b a := by
    simpa using ((hasDerivAt_const a x).add (hasDerivAt_id a)).const_mul b
  have harg2 : HasDerivAt (fun a' : ℝ ↦ b * (x - a')) (-b) a := by
    refine (((hasDerivAt_const a x).sub (hasDerivAt_id a)).const_mul b).congr_deriv ?_
    ring
  refine (((hasDerivAt_tanh_comp harg1).sub (hasDerivAt_tanh_comp harg2)).sub_const
    (1 : ℝ)).congr_deriv ?_
  ring

/-- Value of `deriv (fun a' ↦ twokinkProfile a' b x) a`. -/
theorem deriv_twokinkProfile_a (a b x : ℝ) :
    deriv (fun a' ↦ twokinkProfile a' b x) a =
      b / Real.cosh (b * (x + a)) ^ 2 + b / Real.cosh (b * (x - a)) ^ 2 :=
  (hasDerivAt_twokinkProfile_a a b x).deriv

/-- Partial derivative of `twokinkProfile` with respect to the scaling modulus `b`. -/
theorem hasDerivAt_twokinkProfile_b (a b x : ℝ) :
    HasDerivAt (fun b' ↦ twokinkProfile a b' x)
      ((x + a) / Real.cosh (b * (x + a)) ^ 2 -
        (x - a) / Real.cosh (b * (x - a)) ^ 2) b := by
  have harg1 : HasDerivAt (fun b' : ℝ ↦ b' * (x + a)) (x + a) b := by
    simpa using (hasDerivAt_id b).mul_const (x + a)
  have harg2 : HasDerivAt (fun b' : ℝ ↦ b' * (x - a)) (x - a) b := by
    simpa using (hasDerivAt_id b).mul_const (x - a)
  exact ((hasDerivAt_tanh_comp harg1).sub (hasDerivAt_tanh_comp harg2)).sub_const (1 : ℝ)

/-- Value of `deriv (fun b' ↦ twokinkProfile a b' x) b`. -/
theorem deriv_twokinkProfile_b (a b x : ℝ) :
    deriv (fun b' ↦ twokinkProfile a b' x) b =
      (x + a) / Real.cosh (b * (x + a)) ^ 2 -
        (x - a) / Real.cosh (b * (x - a)) ^ 2 :=
  (hasDerivAt_twokinkProfile_b a b x).deriv

/-- Moduli-space chain rule decomposing `∂_t φ_bkg` along `(∂_a φ_bkg, ∂_b φ_bkg)`. -/
theorem deriv_twokinkAnsatz_time_eq_moduli {a b : ℝ → ℝ} {t da db : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (x : ℝ) :
    deriv (fun s ↦ twokinkAnsatz a b s x) t =
      deriv (fun a' ↦ twokinkProfile a' (b t) x) (a t) * da +
        deriv (fun b' ↦ twokinkProfile (a t) b' x) (b t) * db := by
  rw [deriv_twokinkAnsatz_time ha hb x, deriv_twokinkProfile_a, deriv_twokinkProfile_b]
  ring

/-- Moduli-space kinetic metric component `g_{aa}(a, b) = ∫ (∂_a φ_bkg)^2 dx` for the two-kink
superposition ansatz. -/
noncomputable def twokinkMetricAA (a b : ℝ) : ℝ :=
  ∫ x : ℝ, deriv (fun a' ↦ twokinkProfile a' b x) a ^ 2

/-- Definitional unfolding lemma for `twokinkMetricAA`. -/
theorem twokinkMetricAA_def (a b : ℝ) :
    twokinkMetricAA a b = ∫ x : ℝ, deriv (fun a' ↦ twokinkProfile a' b x) a ^ 2 :=
  rfl

/-- Moduli-space kinetic metric component `g_{ab}(a, b) = ∫ (∂_a φ_bkg)(∂_b φ_bkg) dx` for the
two-kink superposition ansatz. -/
noncomputable def twokinkMetricAB (a b : ℝ) : ℝ :=
  ∫ x : ℝ, deriv (fun a' ↦ twokinkProfile a' b x) a *
    deriv (fun b' ↦ twokinkProfile a b' x) b

/-- Definitional unfolding lemma for `twokinkMetricAB`. -/
theorem twokinkMetricAB_def (a b : ℝ) :
    twokinkMetricAB a b =
      ∫ x : ℝ, deriv (fun a' ↦ twokinkProfile a' b x) a *
        deriv (fun b' ↦ twokinkProfile a b' x) b :=
  rfl

/-- Moduli-space kinetic metric component `g_{bb}(a, b) = ∫ (∂_b φ_bkg)^2 dx` for the two-kink
superposition ansatz. -/
noncomputable def twokinkMetricBB (a b : ℝ) : ℝ :=
  ∫ x : ℝ, deriv (fun b' ↦ twokinkProfile a b' x) b ^ 2

/-- Definitional unfolding lemma for `twokinkMetricBB`. -/
theorem twokinkMetricBB_def (a b : ℝ) :
    twokinkMetricBB a b = ∫ x : ℝ, deriv (fun b' ↦ twokinkProfile a b' x) b ^ 2 :=
  rfl

/-- Explicit spatial integral representation of `twokinkMetricAA`. -/
theorem twokinkMetricAA_eq_integral (a b : ℝ) :
    twokinkMetricAA a b =
      ∫ x : ℝ, (b / Real.cosh (b * (x + a)) ^ 2 + b / Real.cosh (b * (x - a)) ^ 2) ^ 2 := by
  rw [twokinkMetricAA_def]
  simp_rw [deriv_twokinkProfile_a]

/-- Explicit spatial integral representation of `twokinkMetricAB`. -/
theorem twokinkMetricAB_eq_integral (a b : ℝ) :
    twokinkMetricAB a b =
      ∫ x : ℝ, (b / Real.cosh (b * (x + a)) ^ 2 + b / Real.cosh (b * (x - a)) ^ 2) *
        ((x + a) / Real.cosh (b * (x + a)) ^ 2 -
          (x - a) / Real.cosh (b * (x - a)) ^ 2) := by
  rw [twokinkMetricAB_def]
  simp_rw [deriv_twokinkProfile_a, deriv_twokinkProfile_b]

/-- Explicit spatial integral representation of `twokinkMetricBB`. -/
theorem twokinkMetricBB_eq_integral (a b : ℝ) :
    twokinkMetricBB a b =
      ∫ x : ℝ, ((x + a) / Real.cosh (b * (x + a)) ^ 2 -
        (x - a) / Real.cosh (b * (x - a)) ^ 2) ^ 2 := by
  rw [twokinkMetricBB_def]
  simp_rw [deriv_twokinkProfile_b]

private lemma integrable_sech_four : Integrable (fun u : ℝ ↦ 1 / Real.cosh u ^ 4) := by
  by_contra h
  have h0 : ∫ u : ℝ, 1 / Real.cosh u ^ 4 = 0 := integral_undef h
  linarith [integral_inv_cosh_sq_sq]

private lemma integrable_sq_mul_sech_four :
    Integrable (fun u : ℝ ↦ u ^ 2 * (1 / Real.cosh u ^ 4)) := by
  by_contra h
  have h0 : ∫ u : ℝ, u ^ 2 * (1 / Real.cosh u ^ 4) = 0 := integral_undef h
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hval := integral_mul_sq_inv_cosh_sq_sq
  nlinarith

private lemma integrable_comp_affine {g : ℝ → ℝ} (hg : Integrable g) {b : ℝ} (hb : b ≠ 0)
    (c : ℝ) : Integrable (fun x : ℝ ↦ g (b * (x + c))) := by
  simpa using (hg.comp_mul_left' hb).comp_add_right c

private lemma integral_comp_affine_pos {g : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫ x : ℝ, g (b * (x + c)) = b⁻¹ * ∫ u : ℝ, g u := by
  have hshift : ∫ x : ℝ, g (b * (x + c)) = ∫ y : ℝ, g (b * y) :=
    integral_add_right_eq_self (fun y : ℝ ↦ g (b * y)) c
  rw [hshift, Measure.integral_comp_mul_left g b, smul_eq_mul, abs_inv, abs_of_pos hb]

private lemma continuous_div_cosh_sq {f : ℝ → ℝ} (hf : Continuous f) (b c : ℝ) :
    Continuous (fun x : ℝ ↦ f x / Real.cosh (b * (x + c)) ^ 2) :=
  hf.div ((Real.continuous_cosh.comp (by fun_prop)).pow 2)
    (fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne')

private lemma continuous_div_cosh_sq_sub {f : ℝ → ℝ} (hf : Continuous f) (b c : ℝ) :
    Continuous (fun x : ℝ ↦ f x / Real.cosh (b * (x - c)) ^ 2) :=
  hf.div ((Real.continuous_cosh.comp (by fun_prop)).pow 2)
    (fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne')

private lemma integrable_sq_sum {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf2 : Integrable (fun x ↦ f x ^ 2)) (hg2 : Integrable (fun x ↦ g x ^ 2)) :
    Integrable (fun x ↦ (f x + g x) ^ 2) := by
  refine ((hf2.add hg2).const_mul 2).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (f x - g x)]

private lemma integrable_mul_of_sq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf2 : Integrable (fun x ↦ f x ^ 2)) (hg2 : Integrable (fun x ↦ g x ^ 2)) :
    Integrable (fun x ↦ f x * g x) := by
  refine ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono' (by fun_prop)
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  rcases le_total 0 (f x * g x) with hfg | hfg
  · rw [abs_of_nonneg hfg]
    nlinarith [sq_nonneg (f x - g x)]
  · rw [abs_of_nonpos hfg]
    nlinarith [sq_nonneg (f x + g x)]

/-- Integrability of `(∂_a φ_bkg)^2` over space when `0 < b`. -/
theorem integrable_twokinkProfile_deriv_a_sq {b : ℝ} (hb : 0 < b) (a : ℝ) :
    Integrable (fun x : ℝ ↦ deriv (fun a' ↦ twokinkProfile a' b x) a ^ 2) := by
  simp_rw [deriv_twokinkProfile_a]
  have h1 : Integrable (fun x : ℝ ↦ (b / Real.cosh (b * (x + a)) ^ 2) ^ 2) := by
    have hc := (integrable_comp_affine integrable_sech_four hb.ne' a).const_mul (b ^ 2)
    refine hc.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    ring
  have h2 : Integrable (fun x : ℝ ↦ (b / Real.cosh (b * (x - a)) ^ 2) ^ 2) := by
    have hc := (integrable_comp_affine integrable_sech_four hb.ne' (-a)).const_mul (b ^ 2)
    refine hc.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    ring_nf
  exact integrable_sq_sum (continuous_div_cosh_sq continuous_const b a)
    (continuous_div_cosh_sq_sub continuous_const b a) h1 h2

/-- Integrability of `(∂_b φ_bkg)^2` over space when `0 < b`. -/
theorem integrable_twokinkProfile_deriv_b_sq {b : ℝ} (hb : 0 < b) (a : ℝ) :
    Integrable (fun x : ℝ ↦ deriv (fun b' ↦ twokinkProfile a b' x) b ^ 2) := by
  simp_rw [deriv_twokinkProfile_b]
  have hb0 : b ≠ 0 := hb.ne'
  have h1 : Integrable (fun x : ℝ ↦ ((x + a) / Real.cosh (b * (x + a)) ^ 2) ^ 2) := by
    have hc := (integrable_comp_affine integrable_sq_mul_sech_four hb0 a).const_mul (1 / b ^ 2)
    refine hc.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    field_simp
  have h2 : Integrable (fun x : ℝ ↦ (-(x - a) / Real.cosh (b * (x - a)) ^ 2) ^ 2) := by
    have hc := (integrable_comp_affine integrable_sq_mul_sech_four hb0 (-a)).const_mul (1 / b ^ 2)
    refine hc.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hsub : x + -a = x - a := by ring
    rw [hsub]
    field_simp
  have hsum := integrable_sq_sum (continuous_div_cosh_sq (by fun_prop) b a)
    (continuous_div_cosh_sq_sub (by fun_prop) b a) h1 h2
  refine hsum.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  ring

/-- Integrability of `(∂_a φ_bkg) * (∂_b φ_bkg)` over space when `0 < b`. -/
theorem integrable_twokinkProfile_deriv_ab {b : ℝ} (hb : 0 < b) (a : ℝ) :
    Integrable (fun x : ℝ ↦ deriv (fun a' ↦ twokinkProfile a' b x) a *
      deriv (fun b' ↦ twokinkProfile a b' x) b) := by
  have hca : Continuous (fun x : ℝ ↦ deriv (fun a' ↦ twokinkProfile a' b x) a) := by
    simp_rw [deriv_twokinkProfile_a]
    exact (continuous_div_cosh_sq continuous_const b a).add
      (continuous_div_cosh_sq_sub continuous_const b a)
  have hcb : Continuous (fun x : ℝ ↦ deriv (fun b' ↦ twokinkProfile a b' x) b) := by
    simp_rw [deriv_twokinkProfile_b]
    exact (continuous_div_cosh_sq (by fun_prop) b a).sub
      (continuous_div_cosh_sq_sub (by fun_prop) b a)
  exact integrable_mul_of_sq hca hcb (integrable_twokinkProfile_deriv_a_sq hb a)
    (integrable_twokinkProfile_deriv_b_sq hb a)

/-- Exact continuum kinetic energy of `twokinkAnsatz` as the quadratic form of
`twokinkMetricAA`, `twokinkMetricAB`, and `twokinkMetricBB` on `(da, db)` when `0 < b t`. -/
theorem integral_twokinkAnsatz_kinetic {a b : ℝ → ℝ} {t da db : ℝ}
    (hb_pos : 0 < b t) (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) :
    ∫ x : ℝ, (1 / 2 : ℝ) * deriv (fun s ↦ twokinkAnsatz a b s x) t ^ 2 =
      (1 / 2 : ℝ) * twokinkMetricAA (a t) (b t) * da ^ 2 +
        twokinkMetricAB (a t) (b t) * da * db +
        (1 / 2 : ℝ) * twokinkMetricBB (a t) (b t) * db ^ 2 := by
  let fa : ℝ → ℝ := fun x ↦ deriv (fun a' ↦ twokinkProfile a' (b t) x) (a t)
  let fb : ℝ → ℝ := fun x ↦ deriv (fun b' ↦ twokinkProfile (a t) b' x) (b t)
  have hpoint : ∀ x : ℝ, (1 / 2 : ℝ) * deriv (fun s ↦ twokinkAnsatz a b s x) t ^ 2 =
      ((1 / 2 : ℝ) * da ^ 2) * fa x ^ 2 + (da * db) * (fa x * fb x) +
        ((1 / 2 : ℝ) * db ^ 2) * fb x ^ 2 := by
    intro x
    rw [deriv_twokinkAnsatz_time_eq_moduli ha hb x]
    dsimp only [fa, fb]
    ring
  have hia : Integrable (fun x : ℝ ↦ ((1 / 2 : ℝ) * da ^ 2) * fa x ^ 2) :=
    (integrable_twokinkProfile_deriv_a_sq hb_pos (a t)).const_mul _
  have hiab : Integrable (fun x : ℝ ↦ (da * db) * (fa x * fb x)) :=
    (integrable_twokinkProfile_deriv_ab hb_pos (a t)).const_mul _
  have hib : Integrable (fun x : ℝ ↦ ((1 / 2 : ℝ) * db ^ 2) * fb x ^ 2) :=
    (integrable_twokinkProfile_deriv_b_sq hb_pos (a t)).const_mul _
  have hs12 : Integrable (fun x : ℝ ↦ ((1 / 2 : ℝ) * da ^ 2) * fa x ^ 2 +
      (da * db) * (fa x * fb x)) := hia.add hiab
  simp_rw [hpoint]
  rw [integral_add hs12 hib, integral_add hia hiab,
    integral_const_mul, integral_const_mul, integral_const_mul,
    twokinkMetricAA_def, twokinkMetricAB_def, twokinkMetricBB_def]
  dsimp only [fa, fb]
  ring

/-- At `a = 0`, the scaling-modulus derivative `∂_b` of `twokinkProfile` vanishes identically. -/
theorem deriv_twokinkProfile_b_zero_left (b x : ℝ) :
    deriv (fun b' ↦ twokinkProfile 0 b' x) b = 0 := by
  rw [deriv_twokinkProfile_b]
  simp

/-- At `a = 0`, the `g_{bb}` metric component vanishes for every `b : ℝ`. -/
theorem twokinkMetricBB_zero_left (b : ℝ) : twokinkMetricBB 0 b = 0 := by
  rw [twokinkMetricBB_def]
  simp_rw [deriv_twokinkProfile_b_zero_left]
  simp

/-- At `a = 0`, the mixed `g_{ab}` metric component vanishes for every `b : ℝ`. -/
theorem twokinkMetricAB_zero_left (b : ℝ) : twokinkMetricAB 0 b = 0 := by
  rw [twokinkMetricAB_def]
  simp_rw [deriv_twokinkProfile_b_zero_left]
  simp

/-- At `a = 0` and `0 < b`, the separation metric component `g_{aa}(0, b)` equals `(16 / 3) * b`
and is strictly positive, so the rank of the moduli metric drops from `2` to `1`. -/
theorem twokinkMetricAA_zero_left {b : ℝ} (hb : 0 < b) :
    twokinkMetricAA 0 b = (16 / 3 : ℝ) * b := by
  rw [twokinkMetricAA_eq_integral]
  have hcongr : (fun x : ℝ ↦
      (b / Real.cosh (b * (x + 0)) ^ 2 + b / Real.cosh (b * (x - 0)) ^ 2) ^ 2) =
      fun x : ℝ ↦ (4 * b ^ 2) * (1 / Real.cosh (b * (x + 0)) ^ 4) := by
    ext x
    simp only [add_zero, sub_zero]
    ring
  rw [hcongr, integral_const_mul,
    integral_comp_affine_pos (g := fun u : ℝ ↦ 1 / Real.cosh u ^ 4) hb 0,
    integral_inv_cosh_sq_sq]
  have hb0 : b ≠ 0 := hb.ne'
  field_simp
  ring

/-- At `a = 0`, the determinant of the two-kink moduli metric vanishes identically. -/
theorem twokinkMetric_det_zero_left (b : ℝ) :
    twokinkMetricAA 0 b * twokinkMetricBB 0 b - twokinkMetricAB 0 b ^ 2 = 0 := by
  rw [twokinkMetricBB_zero_left, twokinkMetricAB_zero_left]
  ring

/-- Complete characterization of the `a = 0` moduli-space singularity of `twokinkAnsatz`:
whenever `a t = 0`, the profile collapses identically to `-1`, its scaling derivative `∂_b`
vanishes identically across space, and `twokinkMetricBB 0 (b t)`, `twokinkMetricAB 0 (b t)`,
and the metric determinant `g_{aa} g_{bb} - g_{ab}^2` all vanish. -/
theorem twokinkAnsatz_at_zero_separation {a : ℝ → ℝ} (b : ℝ → ℝ) {t : ℝ} (ha : a t = 0) :
    (∀ x : ℝ, twokinkAnsatz a b t x = -1) ∧
      (∀ x : ℝ, (x + 0) / Real.cosh (b t * (x + 0)) ^ 2 -
        (x - 0) / Real.cosh (b t * (x - 0)) ^ 2 = 0) ∧
      (∀ x : ℝ, deriv (fun b' ↦ twokinkProfile 0 b' x) (b t) = 0) ∧
      twokinkMetricBB 0 (b t) = 0 ∧
      twokinkMetricAB 0 (b t) = 0 ∧
      twokinkMetricAA 0 (b t) * twokinkMetricBB 0 (b t) - twokinkMetricAB 0 (b t) ^ 2 = 0 := by
  refine ⟨fun x ↦ ?_, fun x ↦ by simp, fun x ↦ deriv_twokinkProfile_b_zero_left (b t) x,
    twokinkMetricBB_zero_left (b t), twokinkMetricAB_zero_left (b t),
    twokinkMetric_det_zero_left (b t)⟩
  rw [twokinkAnsatz_eq_profile, ha, twokinkProfile_zero_left]

/-- Away from the collision point (`a ≠ 0`) and for `0 < b`, the `2 × 2` two-kink moduli-space
metric is strictly positive definite (`g_{aa} g_{bb} - g_{ab}^2 > 0`), confirming that `a = 0`
is a genuine isolated degeneracy locus. -/
theorem twokinkMetric_det_pos {a b : ℝ} (ha : a ≠ 0) (hb : 0 < b) :
    0 < twokinkMetricAA a b * twokinkMetricBB a b - twokinkMetricAB a b ^ 2 := by
  let φa : ℝ → ℝ := fun x ↦ deriv (fun a' ↦ twokinkProfile a' b x) a
  let φb : ℝ → ℝ := fun x ↦ deriv (fun b' ↦ twokinkProfile a b' x) b
  have hca : Continuous φa := by
    dsimp only [φa]
    simp_rw [deriv_twokinkProfile_a]
    exact (continuous_div_cosh_sq continuous_const b a).add
      (continuous_div_cosh_sq_sub continuous_const b a)
  have hcb : Continuous φb := by
    dsimp only [φb]
    simp_rw [deriv_twokinkProfile_b]
    exact (continuous_div_cosh_sq (by fun_prop) b a).sub
      (continuous_div_cosh_sq_sub (by fun_prop) b a)
  have hia : Integrable (fun x ↦ φa x ^ 2) := integrable_twokinkProfile_deriv_a_sq hb a
  have hib : Integrable (fun x ↦ φb x ^ 2) := integrable_twokinkProfile_deriv_b_sq hb a
  have hiab : Integrable (fun x ↦ φa x * φb x) := integrable_twokinkProfile_deriv_ab hb a
  have hgaa_pos : 0 < twokinkMetricAA a b := by
    rw [twokinkMetricAA_def]
    refine integral_pos_of_integrable_nonneg_ne_zero (hca.pow 2) hia (fun x ↦ sq_nonneg _)
      (x := 0) ?_
    rw [deriv_twokinkProfile_a]
    have hpos : 0 < b / Real.cosh (b * (0 + a)) ^ 2 + b / Real.cosh (b * (0 - a)) ^ 2 := by
      positivity
    exact pow_ne_zero 2 hpos.ne'
  set u : ℝ := -twokinkMetricAB a b
  set v : ℝ := twokinkMetricAA a b
  let h : ℝ → ℝ := fun x ↦ (u * φa x + v * φb x) ^ 2
  have h_pt : ∀ x : ℝ,
      h x = u ^ 2 * φa x ^ 2 + (2 * u * v) * (φa x * φb x) + v ^ 2 * φb x ^ 2 := by
    intro x
    dsimp only [h]
    ring
  have hs1 : Integrable (fun x ↦ u ^ 2 * φa x ^ 2) := hia.const_mul (u ^ 2)
  have hs2 : Integrable (fun x ↦ (2 * u * v) * (φa x * φb x)) := hiab.const_mul (2 * u * v)
  have hs3 : Integrable (fun x ↦ v ^ 2 * φb x ^ 2) := hib.const_mul (v ^ 2)
  have hs12 : Integrable (fun x ↦ u ^ 2 * φa x ^ 2 + (2 * u * v) * (φa x * φb x)) := hs1.add hs2
  have h_int : Integrable h := by
    have hfn : h = fun x ↦ u ^ 2 * φa x ^ 2 + (2 * u * v) * (φa x * φb x) + v ^ 2 * φb x ^ 2 :=
      funext h_pt
    rw [hfn]
    exact hs12.add hs3
  have h_integral : ∫ x : ℝ, h x =
      v * (twokinkMetricAA a b * twokinkMetricBB a b - twokinkMetricAB a b ^ 2) := by
    simp_rw [h_pt]
    rw [integral_add hs12 hs3, integral_add hs1 hs2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    change u ^ 2 * twokinkMetricAA a b + 2 * u * v * twokinkMetricAB a b +
      v ^ 2 * twokinkMetricBB a b =
      v * (twokinkMetricAA a b * twokinkMetricBB a b - twokinkMetricAB a b ^ 2)
    dsimp only [u, v]
    ring
  have h_not_both_zero : h 0 ≠ 0 ∨ h a ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hz0, hza⟩
    have hl0 : u * φa 0 + v * φb 0 = 0 := sq_eq_zero_iff.mp hz0
    have hla : u * φa a + v * φb a = 0 := sq_eq_zero_iff.mp hza
    have hφa0 : φa 0 = 2 * b / Real.cosh (b * a) ^ 2 := by
      dsimp only [φa]
      rw [deriv_twokinkProfile_a]
      have hneg : b * (0 - a) = -(b * a) := by ring
      rw [zero_add, hneg, Real.cosh_neg]
      ring
    have hφb0 : φb 0 = 2 * a / Real.cosh (b * a) ^ 2 := by
      dsimp only [φb]
      rw [deriv_twokinkProfile_b, zero_add, zero_sub, mul_neg, Real.cosh_neg]
      ring
    have hφaa : φa a = b / Real.cosh (2 * b * a) ^ 2 + b := by
      dsimp only [φa]
      rw [deriv_twokinkProfile_a]
      have h2a : b * (a + a) = 2 * b * a := by ring
      rw [h2a, sub_self, mul_zero, Real.cosh_zero]
      ring
    have hφba : φb a = 2 * a / Real.cosh (2 * b * a) ^ 2 := by
      dsimp only [φb]
      rw [deriv_twokinkProfile_b]
      have h2a : b * (a + a) = 2 * b * a := by ring
      rw [h2a, sub_self]
      ring
    rw [hφa0, hφb0] at hl0
    rw [hφaa, hφba] at hla
    have hc1 : Real.cosh (b * a) ≠ 0 := (Real.cosh_pos _).ne'
    have hc2 : Real.cosh (2 * b * a) ≠ 0 := (Real.cosh_pos _).ne'
    have hbu : b * u = -(a * v) := by
      have hmul : 2 * (b * u + a * v) / Real.cosh (b * a) ^ 2 = 0 := by
        linear_combination hl0
      have hnum : 2 * (b * u + a * v) = 0 := (div_eq_zero_iff.mp hmul).resolve_right
        (pow_ne_zero 2 hc1)
      linarith
    have hcomb : a * v * (1 - Real.cosh (2 * b * a) ^ 2) / Real.cosh (2 * b * a) ^ 2 = 0 := by
      have hla' : (b * u) / Real.cosh (2 * b * a) ^ 2 + (b * u) +
          2 * a * v / Real.cosh (2 * b * a) ^ 2 = 0 := by
        linear_combination hla
      rw [hbu] at hla'
      rw [← hla']
      field_simp
      ring
    have hnum2 : a * v * (1 - Real.cosh (2 * b * a) ^ 2) = 0 :=
      (div_eq_zero_iff.mp hcomb).resolve_right (pow_ne_zero 2 hc2)
    have hav : a * v ≠ 0 := mul_ne_zero ha hgaa_pos.ne'
    have hcosh_sq : Real.cosh (2 * b * a) ^ 2 = 1 := by
      have h1 : 1 - Real.cosh (2 * b * a) ^ 2 = 0 := (mul_eq_zero.mp hnum2).resolve_left hav
      linarith
    have hsinh_sq : Real.sinh (2 * b * a) ^ 2 = 0 := by
      linear_combination hcosh_sq - Real.cosh_sq_sub_sinh_sq (2 * b * a)
    have hsinh0 : Real.sinh (2 * b * a) = 0 := sq_eq_zero_iff.mp hsinh_sq
    have h2ba : 2 * b * a = 0 := Real.sinh_eq_zero.mp hsinh0
    have h2ba_ne : 2 * b * a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb.ne') ha
    exact h2ba_ne h2ba
  have h_pos : 0 < ∫ x : ℝ, h x := by
    have hcont : Continuous h := by
      dsimp only [h]
      fun_prop
    rcases h_not_both_zero with hz | hz
    · exact integral_pos_of_integrable_nonneg_ne_zero hcont h_int (fun x ↦ sq_nonneg _) hz
    · exact integral_pos_of_integrable_nonneg_ne_zero hcont h_int (fun x ↦ sq_nonneg _) hz
  rw [h_integral] at h_pos
  exact pos_of_mul_pos_right h_pos hgaa_pos.le

/-! ### 2. General kink scaling-ansatz universality -/

/-- General two-modulus kink scaling-and-translation ansatz `f (b t * (x - a t))`. -/
noncomputable def generalKinkAnsatz (f : ℝ → ℝ) (a b : ℝ → ℝ) (t x : ℝ) : ℝ :=
  f (b t * (x - a t))

/-- Definitional unfolding lemma for `generalKinkAnsatz`. -/
theorem generalKinkAnsatz_def (f : ℝ → ℝ) (a b : ℝ → ℝ) (t x : ℝ) :
    generalKinkAnsatz f a b t x = f (b t * (x - a t)) :=
  rfl

/-- Spatial derivative of `generalKinkAnsatz f a b t` at `x`. -/
theorem hasDerivAt_generalKinkAnsatz_space {f f' : ℝ → ℝ}
    (hf : ∀ y : ℝ, HasDerivAt f (f' y) y) (a b : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt (generalKinkAnsatz f a b t) (b t * f' (b t * (x - a t))) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ b t * (y - a t)) (b t) x := by
    simpa using ((hasDerivAt_id x).sub_const (a t)).const_mul (b t)
  refine ((hf (b t * (x - a t))).comp x harg).congr_deriv ?_
  ring

/-- Value of the spatial derivative `deriv (generalKinkAnsatz f a b t) x`. -/
theorem deriv_generalKinkAnsatz_space {f f' : ℝ → ℝ}
    (hf : ∀ y : ℝ, HasDerivAt f (f' y) y) (a b : ℝ → ℝ) (t x : ℝ) :
    deriv (generalKinkAnsatz f a b t) x = b t * f' (b t * (x - a t)) :=
  (hasDerivAt_generalKinkAnsatz_space hf a b t x).deriv

/-- Time derivative of `generalKinkAnsatz f a b · x` at `t`. -/
theorem hasDerivAt_generalKinkAnsatz_time {f f' a b : ℝ → ℝ} {t da db : ℝ}
    (hf : ∀ y : ℝ, HasDerivAt f (f' y) y)
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (x : ℝ) :
    HasDerivAt (fun s ↦ generalKinkAnsatz f a b s x)
      (f' (b t * (x - a t)) * (db * (x - a t) - b t * da)) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ x - a s) (-da) t := by
    convert (hasDerivAt_const t x).sub ha using 1
    ring
  have harg : HasDerivAt (fun s : ℝ ↦ b s * (x - a s)) (db * (x - a t) - b t * da) t := by
    refine (hb.mul hsub).congr_deriv ?_
    ring
  exact (hf (b t * (x - a t))).comp t harg

/-- Value of the time derivative `deriv (fun s ↦ generalKinkAnsatz f a b s x) t`. -/
theorem deriv_generalKinkAnsatz_time {f f' a b : ℝ → ℝ} {t da db : ℝ}
    (hf : ∀ y : ℝ, HasDerivAt f (f' y) y)
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (x : ℝ) :
    deriv (fun s ↦ generalKinkAnsatz f a b s x) t =
      f' (b t * (x - a t)) * (db * (x - a t) - b t * da) :=
  (hasDerivAt_generalKinkAnsatz_time hf ha hb x).deriv

/-- Integrability of the first moment `y ↦ y * f' y ^ 2` follows automatically from integrability
of the zeroth moment `y ↦ f' y ^ 2` and second moment `y ↦ y ^ 2 * f' y ^ 2`. -/
theorem integrable_mul_deriv_sq_of_moments {f' : ℝ → ℝ}
    (hM : Integrable (fun y : ℝ ↦ f' y ^ 2))
    (hQ : Integrable (fun y : ℝ ↦ y ^ 2 * f' y ^ 2)) :
    Integrable (fun y : ℝ ↦ y * f' y ^ 2) := by
  refine ((hM.add hQ).const_mul (1 / 2 : ℝ)).mono'
    (continuous_id.aestronglyMeasurable.mul hM.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.add_apply]
  have hnn : 0 ≤ f' y ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  have hy : |y| ≤ (1 / 2 : ℝ) * (1 + y ^ 2) := by
    nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
  calc
    |y| * f' y ^ 2 ≤ ((1 / 2 : ℝ) * (1 + y ^ 2)) * f' y ^ 2 := by gcongr
    _ = (1 / 2 : ℝ) * (f' y ^ 2 + y ^ 2 * f' y ^ 2) := by ring

/-- Exact spatial integration of `scalarLagrangianDensity V` on the general kink scaling ansatz
`generalKinkAnsatz f a b t` for `0 < b t`, expressed in terms of the profile moments
`M_f = ∫ y, f' y ^ 2`, `C_f = ∫ y, y * f' y ^ 2`, `Q_f = ∫ y, y ^ 2 * f' y ^ 2`, and
`U_f = ∫ y, V (f y)`. -/
theorem integral_generalKinkAnsatz_lagrangian {V f f' a b : ℝ → ℝ} {t da db : ℝ}
    (hb : 0 < b t) (hf : ∀ y : ℝ, HasDerivAt f (f' y) y)
    (ha : HasDerivAt a da t) (hb' : HasDerivAt b db t)
    (hM : Integrable (fun y : ℝ ↦ f' y ^ 2))
    (hC : Integrable (fun y : ℝ ↦ y * f' y ^ 2))
    (hQ : Integrable (fun y : ℝ ↦ y ^ 2 * f' y ^ 2))
    (hU : Integrable (fun y : ℝ ↦ V (f y))) :
    ∫ x : ℝ, scalarLagrangianDensity V (generalKinkAnsatz f a b t x)
      (deriv (fun s ↦ generalKinkAnsatz f a b s x) t)
      (deriv (generalKinkAnsatz f a b t) x) =
      (1 / 2 : ℝ) * (∫ y : ℝ, f' y ^ 2) * b t * da ^ 2 -
        (∫ y : ℝ, y * f' y ^ 2) * da * db / b t +
        ((∫ y : ℝ, y ^ 2 * f' y ^ 2) / (2 * b t ^ 3)) * db ^ 2 -
        (1 / 2 : ℝ) * (∫ y : ℝ, f' y ^ 2) * b t -
        (∫ y : ℝ, V (f y)) / b t := by
  let g2 : ℝ → ℝ := fun y ↦ y ^ 2 * f' y ^ 2
  let g1 : ℝ → ℝ := fun y ↦ y * f' y ^ 2
  let g0 : ℝ → ℝ := fun y ↦ f' y ^ 2
  let gV : ℝ → ℝ := fun y ↦ V (f y)
  let c2 : ℝ := (1 / 2 : ℝ) * (db / b t) ^ 2
  let c1 : ℝ := -(da * db)
  let c0 : ℝ := (1 / 2 : ℝ) * (b t ^ 2 * da ^ 2 - b t ^ 2)
  have hb0 : b t ≠ 0 := hb.ne'
  have hpoint : ∀ x : ℝ,
      scalarLagrangianDensity V (generalKinkAnsatz f a b t x)
        (deriv (fun s ↦ generalKinkAnsatz f a b s x) t)
        (deriv (generalKinkAnsatz f a b t) x) =
        c2 * g2 (b t * (x + -a t)) + c1 * g1 (b t * (x + -a t)) +
          c0 * g0 (b t * (x + -a t)) - gV (b t * (x + -a t)) := by
    intro x
    rw [deriv_generalKinkAnsatz_time hf ha hb' x, deriv_generalKinkAnsatz_space hf a b t x,
      scalarLagrangianDensity_def, generalKinkAnsatz_def]
    have harg : x + -a t = x - a t := by ring
    rw [harg]
    set y : ℝ := b t * (x - a t)
    have hx : x - a t = y / b t := by
      dsimp only [y]
      field_simp
    rw [hx]
    dsimp only [c2, c1, c0, g2, g1, g0, gV]
    field_simp
    ring
  have hi2 : Integrable (fun x : ℝ ↦ c2 * g2 (b t * (x + -a t))) :=
    (integrable_comp_affine hQ hb0 (-a t)).const_mul c2
  have hi1 : Integrable (fun x : ℝ ↦ c1 * g1 (b t * (x + -a t))) :=
    (integrable_comp_affine hC hb0 (-a t)).const_mul c1
  have hi0 : Integrable (fun x : ℝ ↦ c0 * g0 (b t * (x + -a t))) :=
    (integrable_comp_affine hM hb0 (-a t)).const_mul c0
  have hiV : Integrable (fun x : ℝ ↦ gV (b t * (x + -a t))) :=
    integrable_comp_affine hU hb0 (-a t)
  have hs21 : Integrable (fun x : ℝ ↦ c2 * g2 (b t * (x + -a t)) +
      c1 * g1 (b t * (x + -a t))) := hi2.add hi1
  have hs210 : Integrable (fun x : ℝ ↦ c2 * g2 (b t * (x + -a t)) +
      c1 * g1 (b t * (x + -a t)) + c0 * g0 (b t * (x + -a t))) := hs21.add hi0
  simp_rw [hpoint]
  rw [integral_sub hs210 hiV, integral_add hs21 hi0, integral_add hi2 hi1,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_comp_affine_pos hb (-a t), integral_comp_affine_pos hb (-a t),
    integral_comp_affine_pos hb (-a t), integral_comp_affine_pos hb (-a t)]
  dsimp only [c2, c1, c0, g2, g1, g0, gV]
  field_simp
  ring

/-- Symmetric kink scaling-ansatz universality: when the cross moment `C_f = ∫ y, y * f' y ^ 2`
vanishes and the virial identity `∫ y, V (f y) = (1 / 2) * ∫ y, f' y ^ 2` holds, the spatial
integral of `scalarLagrangianDensity V` on `generalKinkAnsatz f a b t` equals
`bpsKinkCCMLagrangian M_f Q_f (a t) (b t) da db`. -/
theorem integral_generalKinkAnsatz_lagrangian_symmetric {V f f' a b : ℝ → ℝ} {t da db : ℝ}
    (hb : 0 < b t) (hf : ∀ y : ℝ, HasDerivAt f (f' y) y)
    (ha : HasDerivAt a da t) (hb' : HasDerivAt b db t)
    (hM : Integrable (fun y : ℝ ↦ f' y ^ 2))
    (hC : Integrable (fun y : ℝ ↦ y * f' y ^ 2))
    (hQ : Integrable (fun y : ℝ ↦ y ^ 2 * f' y ^ 2))
    (hU : Integrable (fun y : ℝ ↦ V (f y)))
    (hC0 : ∫ y : ℝ, y * f' y ^ 2 = 0)
    (hUM : ∫ y : ℝ, V (f y) = (1 / 2 : ℝ) * ∫ y : ℝ, f' y ^ 2) :
    ∫ x : ℝ, scalarLagrangianDensity V (generalKinkAnsatz f a b t x)
      (deriv (fun s ↦ generalKinkAnsatz f a b s x) t)
      (deriv (generalKinkAnsatz f a b t) x) =
      bpsKinkCCMLagrangian (∫ y : ℝ, f' y ^ 2) (∫ y : ℝ, y ^ 2 * f' y ^ 2)
        (a t) (b t) da db := by
  rw [integral_generalKinkAnsatz_lagrangian hb hf ha hb' hM hC hQ hU, hC0, hUM,
    bpsKinkCCMLagrangian_def]
  have hb0 : b t ≠ 0 := hb.ne'
  field_simp
  ring

/-- For any profile whose derivative `f'` is even (`f' (-y) = f' y`) and satisfies the static
virial relation `∫ y, V (f y) = (1 / 2) * ∫ y, f' y ^ 2`, the general kink scaling ansatz
reproduces `bpsKinkCCMLagrangian` with zero cross-coupling between `da` and `db`. -/
theorem integral_generalKinkAnsatz_lagrangian_of_even_deriv {V f f' a b : ℝ → ℝ} {t da db : ℝ}
    (hb : 0 < b t) (hf : ∀ y : ℝ, HasDerivAt f (f' y) y) (heven : ∀ y : ℝ, f' (-y) = f' y)
    (ha : HasDerivAt a da t) (hb' : HasDerivAt b db t)
    (hM : Integrable (fun y : ℝ ↦ f' y ^ 2))
    (hQ : Integrable (fun y : ℝ ↦ y ^ 2 * f' y ^ 2))
    (hU : Integrable (fun y : ℝ ↦ V (f y)))
    (hUM : ∫ y : ℝ, V (f y) = (1 / 2 : ℝ) * ∫ y : ℝ, f' y ^ 2) :
    ∫ x : ℝ, scalarLagrangianDensity V (generalKinkAnsatz f a b t x)
      (deriv (fun s ↦ generalKinkAnsatz f a b s x) t)
      (deriv (generalKinkAnsatz f a b t) x) =
      bpsKinkCCMLagrangian (∫ y : ℝ, f' y ^ 2) (∫ y : ℝ, y ^ 2 * f' y ^ 2)
        (a t) (b t) da db := by
  have hC : Integrable (fun y : ℝ ↦ y * f' y ^ 2) := integrable_mul_deriv_sq_of_moments hM hQ
  have hC0 : ∫ y : ℝ, y * f' y ^ 2 = 0 := by
    have hneg : ∫ y : ℝ, (-y) * f' (-y) ^ 2 = ∫ y : ℝ, y * f' y ^ 2 :=
      integral_neg_eq_self (fun y : ℝ ↦ y * f' y ^ 2) volume
    have hodd : (fun y : ℝ ↦ (-y) * f' (-y) ^ 2) = fun y : ℝ ↦ -(y * f' y ^ 2) := by
      ext y
      rw [heven y]
      ring
    rw [hodd, integral_neg] at hneg
    linarith
  exact integral_generalKinkAnsatz_lagrangian_symmetric hb hf ha hb' hM hC hQ hU hC0 hUM

/-- Specializing `generalKinkAnsatz` to `bpsKink` recovers `bpsKinkAnsatz` identically. -/
theorem generalKinkAnsatz_bpsKink_eq (a b : ℝ → ℝ) (t x : ℝ) :
    generalKinkAnsatz bpsKink a b t x = bpsKinkAnsatz a b t x := by
  rw [generalKinkAnsatz_def, bpsKink_def, bpsKinkAnsatz_def]

/-! ### 3. General oscillon scaling-ansatz universality -/

/-- General two-modulus oscillon amplitude-and-width ansatz `-1 + A t * f (x / R t)` on top of
the `-1` vacuum. -/
noncomputable def generalOscillonAnsatz (f : ℝ → ℝ) (A R : ℝ → ℝ) (t x : ℝ) : ℝ :=
  -1 + A t * f (x / R t)

/-- Definitional unfolding lemma for `generalOscillonAnsatz`. -/
theorem generalOscillonAnsatz_def (f : ℝ → ℝ) (A R : ℝ → ℝ) (t x : ℝ) :
    generalOscillonAnsatz f A R t x = -1 + A t * f (x / R t) :=
  rfl

/-- Spatial derivative of `generalOscillonAnsatz f A R t` at `x`. -/
theorem hasDerivAt_generalOscillonAnsatz_space {f f' : ℝ → ℝ}
    (hf : ∀ y : ℝ, HasDerivAt f (f' y) y) (A R : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt (generalOscillonAnsatz f A R t)
      ((A t / R t) * f' (x / R t)) x := by
  have harg : HasDerivAt (fun z : ℝ ↦ z / R t) (1 / R t) x := by
    simpa using (hasDerivAt_id x).div_const (R t)
  have hcomp : HasDerivAt (fun z : ℝ ↦ f (z / R t)) (f' (x / R t) * (1 / R t)) x :=
    (hf (x / R t)).comp x harg
  refine ((hcomp.const_mul (A t)).const_add (-1 : ℝ)).congr_deriv ?_
  ring

/-- Value of the spatial derivative `deriv (generalOscillonAnsatz f A R t) x`. -/
theorem deriv_generalOscillonAnsatz_space {f f' : ℝ → ℝ}
    (hf : ∀ y : ℝ, HasDerivAt f (f' y) y) (A R : ℝ → ℝ) (t x : ℝ) :
    deriv (generalOscillonAnsatz f A R t) x = (A t / R t) * f' (x / R t) :=
  (hasDerivAt_generalOscillonAnsatz_space hf A R t x).deriv

/-- Time derivative of `generalOscillonAnsatz f A R · x` at `t` when `R t ≠ 0`. -/
theorem hasDerivAt_generalOscillonAnsatz_time {f f' A R : ℝ → ℝ} {t dA dR : ℝ}
    (hR0 : R t ≠ 0) (hf : ∀ y : ℝ, HasDerivAt f (f' y) y)
    (hA : HasDerivAt A dA t) (hR : HasDerivAt R dR t) (x : ℝ) :
    HasDerivAt (fun s ↦ generalOscillonAnsatz f A R s x)
      (dA * f (x / R t) - (A t * dR / R t) * ((x / R t) * f' (x / R t))) t := by
  have hquot : HasDerivAt (fun s : ℝ ↦ x / R s) ((0 * R t - x * dR) / R t ^ 2) t :=
    (hasDerivAt_const t x).div hR hR0
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (x / R s))
      (f' (x / R t) * ((0 * R t - x * dR) / R t ^ 2)) t :=
    (hf (x / R t)).comp t hquot
  refine ((hA.mul hcomp).const_add (-1 : ℝ)).congr_deriv ?_
  field_simp
  ring

/-- Value of the time derivative `deriv (fun s ↦ generalOscillonAnsatz f A R s x) t` when
`R t ≠ 0`. -/
theorem deriv_generalOscillonAnsatz_time {f f' A R : ℝ → ℝ} {t dA dR : ℝ}
    (hR0 : R t ≠ 0) (hf : ∀ y : ℝ, HasDerivAt f (f' y) y)
    (hA : HasDerivAt A dA t) (hR : HasDerivAt R dR t) (x : ℝ) :
    deriv (fun s ↦ generalOscillonAnsatz f A R s x) t =
      dA * f (x / R t) - (A t * dR / R t) * ((x / R t) * f' (x / R t)) :=
  (hasDerivAt_generalOscillonAnsatz_time hR0 hf hA hR x).deriv

/-- Integrability of the mixed oscillon moment `y ↦ y * f y * f' y` follows automatically from
`∀ y, HasDerivAt f (f' y) y` and integrability of `f^2` and `y^2 * f'^2`. -/
theorem integrable_mul_self_deriv_of_moments {f f' : ℝ → ℝ}
    (hf : ∀ y : ℝ, HasDerivAt f (f' y) y)
    (hI0 : Integrable (fun y : ℝ ↦ f y ^ 2))
    (hI2 : Integrable (fun y : ℝ ↦ y ^ 2 * f' y ^ 2)) :
    Integrable (fun y : ℝ ↦ y * f y * f' y) := by
  have hf_cont : Continuous f := Differentiable.continuous fun y ↦ (hf y).differentiableAt
  have hf'_eq : f' = deriv f := funext fun y ↦ (hf y).deriv.symm
  have hf'_meas : AEStronglyMeasurable f' volume := by
    rw [hf'_eq]
    exact aestronglyMeasurable_deriv f volume
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ y * f y * f' y) volume :=
    (continuous_id.aestronglyMeasurable.mul hf_cont.aestronglyMeasurable).mul hf'_meas
  refine ((hI0.add hI2).const_mul (1 / 2 : ℝ)).mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  rcases le_total 0 (y * f y * f' y) with hpos | hneg
  · rw [abs_of_nonneg hpos]
    nlinarith [sq_nonneg (f y - y * f' y)]
  · rw [abs_of_nonpos hneg]
    nlinarith [sq_nonneg (f y + y * f' y)]

/-- Integration-by-parts identity `∫ y, y * f y * f' y = -(1 / 2) * ∫ y, f y ^ 2` whenever
`y * f y ^ 2 → 0` as `y → ±∞`, explaining why the `A dA dR` kinetic cross term carries
coefficient `+(1 / 2) * I_0`. -/
theorem integral_mul_self_deriv_eq_neg_half {f f' : ℝ → ℝ}
    (hf : ∀ y : ℝ, HasDerivAt f (f' y) y)
    (hI0 : Integrable (fun y : ℝ ↦ f y ^ 2))
    (hI1 : Integrable (fun y : ℝ ↦ y * f y * f' y))
    (hbot : Tendsto (fun y : ℝ ↦ y * f y ^ 2) atBot (𝓝 0))
    (htop : Tendsto (fun y : ℝ ↦ y * f y ^ 2) atTop (𝓝 0)) :
    ∫ y : ℝ, y * f y * f' y = -(1 / 2 : ℝ) * ∫ y : ℝ, f y ^ 2 := by
  have hderiv : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * (z * f z ^ 2))
      ((1 / 2 : ℝ) * f y ^ 2 + y * f y * f' y) y := by
    intro y
    have hf2 : HasDerivAt (fun z : ℝ ↦ f z ^ 2) (2 * f y ^ 1 * f' y) y := (hf y).pow 2
    have hmul : HasDerivAt (fun z : ℝ ↦ z * f z ^ 2) (1 * f y ^ 2 + y * (2 * f y ^ 1 * f' y)) y :=
      (hasDerivAt_id y).mul hf2
    refine (hmul.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    ring
  have hbot' : Tendsto (fun z : ℝ ↦ (1 / 2 : ℝ) * (z * f z ^ 2)) atBot (𝓝 0) := by
    simpa using hbot.const_mul (1 / 2 : ℝ)
  have htop' : Tendsto (fun z : ℝ ↦ (1 / 2 : ℝ) * (z * f z ^ 2)) atTop (𝓝 0) := by
    simpa using htop.const_mul (1 / 2 : ℝ)
  have hftc : ∫ y : ℝ, ((1 / 2 : ℝ) * f y ^ 2 + y * f y * f' y) = 0 - 0 :=
    integral_of_hasDerivAt_of_tendsto hderiv ((hI0.const_mul (1 / 2 : ℝ)).add hI1) hbot' htop'
  rw [integral_add (hI0.const_mul (1 / 2 : ℝ)) hI1, integral_const_mul] at hftc
  linarith

private lemma integral_comp_div_pos {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R) :
    ∫ x : ℝ, g (x / R) = R * ∫ y : ℝ, g y := by
  rw [Measure.integral_comp_div g R, smul_eq_mul, abs_of_pos hR]

/-- Exact spatial integration of `scalarLagrangianDensity phi4Potential` on the general oscillon
scaling ansatz `generalOscillonAnsatz f A R t` for `0 < R t`, yielding the universal seven-term
effective Lagrangian in terms of the profile moments
`I_0 = ∫ y, f y ^ 2`, `I_1 = ∫ y, y * f y * f' y`, `I_2 = ∫ y, y ^ 2 * f' y ^ 2`,
`K_0 = ∫ y, f' y ^ 2`, `I_3 = ∫ y, f y ^ 3`, and `I_4 = ∫ y, f y ^ 4`. -/
theorem integral_generalOscillonAnsatz_lagrangian {f f' A R : ℝ → ℝ} {t dA dR : ℝ}
    (hR_pos : 0 < R t) (hf : ∀ y : ℝ, HasDerivAt f (f' y) y)
    (hA : HasDerivAt A dA t) (hR : HasDerivAt R dR t)
    (hI0 : Integrable (fun y : ℝ ↦ f y ^ 2))
    (hI1 : Integrable (fun y : ℝ ↦ y * f y * f' y))
    (hI2 : Integrable (fun y : ℝ ↦ y ^ 2 * f' y ^ 2))
    (hK0 : Integrable (fun y : ℝ ↦ f' y ^ 2))
    (hI3 : Integrable (fun y : ℝ ↦ f y ^ 3))
    (hI4 : Integrable (fun y : ℝ ↦ f y ^ 4)) :
    ∫ x : ℝ, scalarLagrangianDensity phi4Potential (generalOscillonAnsatz f A R t x)
      (deriv (fun s ↦ generalOscillonAnsatz f A R s x) t)
      (deriv (generalOscillonAnsatz f A R t) x) =
      (1 / 2 : ℝ) * (∫ y : ℝ, f y ^ 2) * R t * dA ^ 2 -
        (∫ y : ℝ, y * f y * f' y) * A t * dA * dR +
        (1 / 2 : ℝ) * (∫ y : ℝ, y ^ 2 * f' y ^ 2) * (A t ^ 2 / R t) * dR ^ 2 -
        (1 / 2 : ℝ) * (∫ y : ℝ, f' y ^ 2) * (A t ^ 2 / R t) -
        2 * (∫ y : ℝ, f y ^ 2) * A t ^ 2 * R t +
        2 * (∫ y : ℝ, f y ^ 3) * A t ^ 3 * R t -
        (1 / 2 : ℝ) * (∫ y : ℝ, f y ^ 4) * A t ^ 4 * R t := by
  have hR0 : R t ≠ 0 := hR_pos.ne'
  let g0 : ℝ → ℝ := fun y ↦ f y ^ 2
  let g1 : ℝ → ℝ := fun y ↦ y * f y * f' y
  let g2 : ℝ → ℝ := fun y ↦ y ^ 2 * f' y ^ 2
  let gk : ℝ → ℝ := fun y ↦ f' y ^ 2
  let g3 : ℝ → ℝ := fun y ↦ f y ^ 3
  let g4 : ℝ → ℝ := fun y ↦ f y ^ 4
  let c0 : ℝ := (1 / 2 : ℝ) * dA ^ 2 - 2 * A t ^ 2
  let c1 : ℝ := -(A t * dA * dR / R t)
  let c2 : ℝ := (1 / 2 : ℝ) * (A t ^ 2 * dR ^ 2 / R t ^ 2)
  let ck : ℝ := -((1 / 2 : ℝ) * (A t ^ 2 / R t ^ 2))
  let c3 : ℝ := 2 * A t ^ 3
  let c4 : ℝ := -((1 / 2 : ℝ) * A t ^ 4)
  have hpoint : ∀ x : ℝ,
      scalarLagrangianDensity phi4Potential (generalOscillonAnsatz f A R t x)
        (deriv (fun s ↦ generalOscillonAnsatz f A R s x) t)
        (deriv (generalOscillonAnsatz f A R t) x) =
        c0 * g0 (x / R t) + c1 * g1 (x / R t) + c2 * g2 (x / R t) +
          ck * gk (x / R t) + c3 * g3 (x / R t) + c4 * g4 (x / R t) := by
    intro x
    rw [deriv_generalOscillonAnsatz_time hR0 hf hA hR x,
      deriv_generalOscillonAnsatz_space hf A R t x,
      scalarLagrangianDensity_def, generalOscillonAnsatz_def, phi4Potential_def]
    dsimp only [c0, c1, c2, ck, c3, c4, g0, g1, g2, gk, g3, g4]
    field_simp
    ring
  have hi0 : Integrable (fun x : ℝ ↦ c0 * g0 (x / R t)) := (hI0.comp_div hR0).const_mul c0
  have hi1 : Integrable (fun x : ℝ ↦ c1 * g1 (x / R t)) := (hI1.comp_div hR0).const_mul c1
  have hi2 : Integrable (fun x : ℝ ↦ c2 * g2 (x / R t)) := (hI2.comp_div hR0).const_mul c2
  have hik : Integrable (fun x : ℝ ↦ ck * gk (x / R t)) := (hK0.comp_div hR0).const_mul ck
  have hi3 : Integrable (fun x : ℝ ↦ c3 * g3 (x / R t)) := (hI3.comp_div hR0).const_mul c3
  have hi4 : Integrable (fun x : ℝ ↦ c4 * g4 (x / R t)) := (hI4.comp_div hR0).const_mul c4
  have hs01 : Integrable (fun x : ℝ ↦ c0 * g0 (x / R t) + c1 * g1 (x / R t)) := hi0.add hi1
  have hs02 : Integrable (fun x : ℝ ↦ c0 * g0 (x / R t) + c1 * g1 (x / R t) +
      c2 * g2 (x / R t)) := hs01.add hi2
  have hs0k : Integrable (fun x : ℝ ↦ c0 * g0 (x / R t) + c1 * g1 (x / R t) +
      c2 * g2 (x / R t) + ck * gk (x / R t)) := hs02.add hik
  have hs03 : Integrable (fun x : ℝ ↦ c0 * g0 (x / R t) + c1 * g1 (x / R t) +
      c2 * g2 (x / R t) + ck * gk (x / R t) + c3 * g3 (x / R t)) := hs0k.add hi3
  simp_rw [hpoint]
  rw [integral_add hs03 hi4, integral_add hs0k hi3, integral_add hs02 hik,
    integral_add hs01 hi2, integral_add hi0 hi1,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_comp_div_pos hR_pos, integral_comp_div_pos hR_pos, integral_comp_div_pos hR_pos,
    integral_comp_div_pos hR_pos, integral_comp_div_pos hR_pos, integral_comp_div_pos hR_pos]
  dsimp only [c0, c1, c2, ck, c3, c4, g0, g1, g2, gk, g3, g4]
  field_simp
  ring

/-- Specializing `generalOscillonAnsatz` to the unit Gaussian `y ↦ Real.exp (-(y ^ 2))` recovers
`gaussianOscillonAnsatz` whenever `0 < R t`. -/
theorem generalOscillonAnsatz_gaussian_eq {A R : ℝ → ℝ} {t : ℝ} (hR : 0 < R t) (x : ℝ) :
    generalOscillonAnsatz (fun y : ℝ ↦ Real.exp (-(y ^ 2))) A R t x =
      gaussianOscillonAnsatz A R t x := by
  rw [generalOscillonAnsatz_def, gaussianOscillonAnsatz_def]
  have harg : -((x / R t) ^ 2) = -(x ^ 2) / R t ^ 2 := by
    have hR0 : R t ≠ 0 := hR.ne'
    field_simp
  rw [harg]

end Papers.arxiv_2202_05675

end
