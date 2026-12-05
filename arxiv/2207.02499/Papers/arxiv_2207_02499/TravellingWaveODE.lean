module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Caso-Huerta, Antonio Degasperis,
   Priscila Leal da Silva, Sara Lombardo, Matteo Sommacal, "Periodic and solitary wave solutions
   of the long wave-short wave Yajima-Oikawa-Newell model", arXiv:2207.02499 (v1),
   https://arxiv.org/abs/2207.02499v1, DOI: https://doi.org/10.3390/fluids7070227. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Reciprocal
public import Papers.arxiv_2207_02499.Defs
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Travelling-Wave Ansatz and ODE Reductions for the YON Model

Reduction of the Yajima-Oikawa-Newell (YON) system along `z = x - V t`, first integrals,
reduction to the quartic elliptic ODE for `u(z)`, the converse PDE theorem, and exclusion of
nonconstant real Jacobi `sn` solutions from Section 2 and Section 2.1 of `arXiv:2207.02499v1`.

## Main declarations

- `travellingS`, `travellingL`: travelling-wave ansatz `(S, L)` in terms of `s`, `φ`, `ℓ`.
- `yonTravelEq1`, `yonTravelEq2`: ODE residuals for `(s, φ)` and equivalence with `IsYONSolveAt`.
- `yonPhaseOfS`, `yonTravelReducedEq2`, `yonQuad11`: first integrals for `φ'` and `(s')²`.
- `yonU0`, `yonC1`, `yonC2`, `yonC3`, `yonMu0`, `yonPhaseU`: parameter reparameterizations and
  phase quadrature in terms of `u(z)`.
- `four_sq_mul_sQuad_eq`, `phase_from_u_eq`, `isYONSolveAt_travelling_of_u_ode`: algebraic
  reduction to the quartic ODE and converse PDE theorem.
- `no_nonconstant_jacobiSn_solution`, `no_nonconstant_jacobiSn_classical`,
  `no_nonconstant_jacobiSn_travelling`: non-existence of nonconstant real `sn` solutions.

## Source correspondence (`YON_fluids_arXiv.tex`, `arXiv:2207.02499v1`, Section 2 & 2.1)

- `\eqref{eq:ansatz}` (`:209`): `travellingS`, `travellingL`.
- `\eqref{eq:F}` (`:216`): `yonEq2_travelling_eq_zero`, `travelling_L_eq_of_isYONSolve`.
- `\eqref{eq:system1}`, `\eqref{eq:system2}` (`:224-226`): `yonTravelEq1`, `yonTravelEq2`,
  `isYONSolveAt_travelling_iff`.
- `\eqref{eq:psiprime}`–`\eqref{eq:psiprime2}` (`:242-257`): `yonPhaseOfS`, `yonTravelReducedEq2`,
  `yonQuad11`, `hasDerivAt_yonPhaseIntegral`, `hasDerivAt_sq_sub_yonQuad11`.
- `\eqref{diffellip}` & parameter maps (`:393-430`): `yonU0`, `yonC1`, `yonC2`, `yonC3`, `yonMu0`,
  `yonPhaseU`, `four_sq_mul_sQuad_eq`, `phase_from_u_eq`, `isYONSolveAt_travelling_of_u_ode`.
- `\eqref{eq:Jes}` (`:498-506`): `no_nonconstant_jacobiSn_solution`,
  `no_nonconstant_jacobiSn_travelling`.

## Formalization Notes

- `YON_fluids_arXiv.tex:423`: `c₃` prints `V³` instead of `-V` before
  `[-2 α³ μ₁ + 2 α² μ₂ (c + α V) - (c + α V)³]`; `yonC3` uses the repaired leading factor `V`.
- `YON_fluids_arXiv.tex:408`: the `c`-coefficient of `μ₀` prints `2 α V² (μ₂ + 6 ω)` instead of
  `2 α² V (μ₂ + 6 ω)`; `yonMu0` uses the repaired coefficient.
-/

public section

namespace Papers.arxiv_2207_02499

open Filter Topology

/-! ### Travelling-wave ansatz and PDE-to-ODE equivalence -/

/-- Travelling-wave short-wave field `S(x, t) = s(x - V t) exp(i (φ(x - V t) - ω t))`. -/
noncomputable def travellingS (s φ : ℝ → ℝ) (ω V : ℝ) (x t : ℝ) : ℂ :=
  ((s (x - V * t) : ℝ) : ℂ) * Complex.exp (Complex.I * (((φ (x - V * t) - ω * t : ℝ) : ℂ)))

/-- Unfolding identity for `travellingS`. -/
theorem travellingS_def (s φ : ℝ → ℝ) (ω V : ℝ) :
    travellingS s φ ω V = fun x t ↦ ((s (x - V * t) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((φ (x - V * t) - ω * t : ℝ) : ℂ))) := by rfl

/-- Pointwise evaluation of `travellingS`. -/
@[simp, grind =]
theorem travellingS_apply (s φ : ℝ → ℝ) (ω V x t : ℝ) :
    travellingS s φ ω V x t = ((s (x - V * t) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((φ (x - V * t) - ω * t : ℝ) : ℂ))) := by rfl

/-- Travelling-wave long-wave field `L(x, t) = ℓ(x - V t)`. -/
def travellingL (ℓ : ℝ → ℝ) (V : ℝ) (x t : ℝ) : ℝ := ℓ (x - V * t)

/-- Unfolding identity for `travellingL`. -/
theorem travellingL_def (ℓ : ℝ → ℝ) (V : ℝ) : travellingL ℓ V = fun x t ↦ ℓ (x - V * t) := by rfl

/-- Pointwise evaluation of `travellingL`. -/
@[simp, grind =]
theorem travellingL_apply (ℓ : ℝ → ℝ) (V x t : ℝ) : travellingL ℓ V x t = ℓ (x - V * t) := by rfl

/-- Squared modulus `|S(x, t)|² = s(x - V t)²` of the travelling-wave short-wave field. -/
theorem norm_travellingS_sq (s φ : ℝ → ℝ) (ω V x t : ℝ) :
    ‖travellingS s φ ω V x t‖ ^ 2 = s (x - V * t) ^ 2 := by
  rw [travellingS_apply, norm_mul, mul_comm Complex.I _,
    Complex.norm_exp_ofReal_mul_I (φ (x - V * t) - ω * t), mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- First coupled travelling-wave ODE residual `s φ'' + 2 s' φ' - (V + 4 α / V s²) s'`. -/
noncomputable def yonTravelEq1 (α V s s' φ' φ'' : ℝ) : ℝ :=
  s * φ'' + 2 * s' * φ' - (V + 4 * α / V * s ^ 2) * s'

/-- Unfolding identity for `yonTravelEq1`. -/
theorem yonTravelEq1_def (α V : ℝ) : yonTravelEq1 α V = fun s s' φ' φ'' ↦
    s * φ'' + 2 * s' * φ' - (V + 4 * α / V * s ^ 2) * s' := by rfl

/-- Pointwise evaluation of `yonTravelEq1`. -/
@[simp, grind =]
theorem yonTravelEq1_apply (α V s s' φ' φ'' : ℝ) :
    yonTravelEq1 α V s s' φ' φ'' = s * φ'' + 2 * s' * φ' - (V + 4 * α / V * s ^ 2) * s' := by rfl

/-- Second coupled travelling-wave ODE residual after integrating `L`. -/
noncomputable def yonTravelEq2 (α β V ω c₁ s s'' φ' : ℝ) : ℝ :=
  s'' - s * φ' ^ 2 + V * s * φ' + (α ^ 2 * c₁ ^ 2 - β * c₁ + ω) * s +
    (2 * β / V - 4 * α ^ 2 * c₁ / V - 2 * α) * s ^ 3 + 4 * α ^ 2 / V ^ 2 * s ^ 5

/-- Unfolding identity for `yonTravelEq2`. -/
theorem yonTravelEq2_def (α β V ω c₁ : ℝ) : yonTravelEq2 α β V ω c₁ = fun s s'' φ' ↦
    s'' - s * φ' ^ 2 + V * s * φ' + (α ^ 2 * c₁ ^ 2 - β * c₁ + ω) * s +
      (2 * β / V - 4 * α ^ 2 * c₁ / V - 2 * α) * s ^ 3 + 4 * α ^ 2 / V ^ 2 * s ^ 5 := by rfl

/-- Pointwise evaluation of `yonTravelEq2`. -/
@[simp, grind =]
theorem yonTravelEq2_apply (α β V ω c₁ s s'' φ' : ℝ) :
    yonTravelEq2 α β V ω c₁ s s'' φ' =
      s'' - s * φ' ^ 2 + V * s * φ' + (α ^ 2 * c₁ ^ 2 - β * c₁ + ω) * s +
        (2 * β / V - 4 * α ^ 2 * c₁ / V - 2 * α) * s ^ 3 + 4 * α ^ 2 / V ^ 2 * s ^ 5 := by rfl

private lemma const_of_hasDerivAt_eq_zero {f : ℝ → ℝ} (hf : ∀ x : ℝ, HasDerivAt f 0 x)
    (x : ℝ) : f x = f 0 := by
  have hm := monotone_of_hasDerivAt_nonneg hf (fun _ ↦ le_rfl)
  have ha := antitone_of_hasDerivAt_nonpos hf (fun _ ↦ le_rfl)
  rcases le_total x 0 with hx | hx <;> exact le_antisymm (by first | exact hm hx | exact ha hx)
    (by first | exact ha hx | exact hm hx)

private lemma hasDerivAt_shift_x (V x t : ℝ) : HasDerivAt (fun ξ : ℝ ↦ ξ - V * t) 1 x :=
  (hasDerivAt_id x).sub_const (V * t)

private lemma hasDerivAt_shift_t (V x t : ℝ) : HasDerivAt (fun τ : ℝ ↦ x - V * τ) (-V) t := by
  simpa using ((hasDerivAt_id t).const_mul V).const_sub x

private lemma hasDerivAt_travellingL_x {ℓ : ℝ → ℝ} {V x t ℓ' : ℝ}
    (hℓ : HasDerivAt ℓ ℓ' (x - V * t)) : HasDerivAt (fun ξ ↦ travellingL ℓ V ξ t) ℓ' x :=
  (hℓ.comp x (hasDerivAt_shift_x V x t)).congr_deriv (mul_one ℓ')

private lemma hasDerivAt_travellingL_t {ℓ : ℝ → ℝ} {V x t ℓ' : ℝ}
    (hℓ : HasDerivAt ℓ ℓ' (x - V * t)) : HasDerivAt (fun τ ↦ travellingL ℓ V x τ) (-V * ℓ') t :=
  (hℓ.comp t (hasDerivAt_shift_t V x t)).congr_deriv (by ring)

private lemma hasDerivAt_travellingS_t {s φ : ℝ → ℝ} {ω V x t s' φ' : ℝ}
    (hs : HasDerivAt s s' (x - V * t)) (hφ : HasDerivAt φ φ' (x - V * t)) :
    HasDerivAt (fun τ ↦ travellingS s φ ω V x τ)
      ((((-V * s' : ℝ) : ℂ) + ((s (x - V * t) : ℝ) : ℂ) *
          (Complex.I * ((-V * φ' - ω : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (((φ (x - V * t) - ω * t : ℝ) : ℂ)))) t := by
  have hz := hasDerivAt_shift_t V x t
  have hs_c : HasDerivAt (fun τ ↦ ((s (x - V * τ) : ℝ) : ℂ)) ((-V * s' : ℝ) : ℂ) t := by
    simpa [mul_comm] using (hs.comp t hz).ofReal_comp
  have hθ : HasDerivAt (fun τ ↦ φ (x - V * τ) - ω * τ) (-V * φ' - ω) t :=
    ((hφ.comp t hz).congr_deriv (by ring : φ' * -V = -V * φ')).sub
      (by simpa using (hasDerivAt_id t).const_mul ω)
  exact (hs_c.mul (hθ.ofReal_comp.const_mul Complex.I).cexp).congr_deriv (by ring)

private noncomputable def travellingSxAux (s s' φ φ' : ℝ → ℝ) (ω V t ξ : ℝ) : ℂ :=
  (((s' (ξ - V * t) : ℝ) : ℂ) +
      ((s (ξ - V * t) : ℝ) : ℂ) * Complex.I * ((φ' (ξ - V * t) : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (((φ (ξ - V * t) - ω * t : ℝ) : ℂ)))

private lemma hasDerivAt_travellingS_x {s s' φ φ' : ℝ → ℝ} {ω V t ξ : ℝ}
    (hs : HasDerivAt s (s' (ξ - V * t)) (ξ - V * t))
    (hφ : HasDerivAt φ (φ' (ξ - V * t)) (ξ - V * t)) :
    HasDerivAt (fun u ↦ travellingS s φ ω V u t) (travellingSxAux s s' φ φ' ω V t ξ) ξ := by
  have hz := hasDerivAt_shift_x V ξ t
  have hs_c : HasDerivAt (fun u ↦ ((s (u - V * t) : ℝ) : ℂ)) ((s' (ξ - V * t) : ℝ) : ℂ) ξ := by
    simpa using (hs.comp ξ hz).ofReal_comp
  have hθ : HasDerivAt (fun u ↦ φ (u - V * t) - ω * t) (φ' (ξ - V * t)) ξ := by
    simpa using (hφ.comp ξ hz).sub_const (ω * t)
  exact (hs_c.mul (hθ.ofReal_comp.const_mul Complex.I).cexp).congr_deriv
    (by simp only [travellingSxAux]; ring)

private lemma hasDerivAt_travellingSxAux {s s' φ φ' : ℝ → ℝ} {ω V x t s'' φ'' : ℝ}
    (hs : HasDerivAt s (s' (x - V * t)) (x - V * t)) (hs' : HasDerivAt s' s'' (x - V * t))
    (hφ : HasDerivAt φ (φ' (x - V * t)) (x - V * t)) (hφ' : HasDerivAt φ' φ'' (x - V * t)) :
    HasDerivAt (travellingSxAux s s' φ φ' ω V t)
      ((((s'' - s (x - V * t) * φ' (x - V * t) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((s (x - V * t) * φ'' + 2 * s' (x - V * t) * φ' (x - V * t) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((φ (x - V * t) - ω * t : ℝ) : ℂ)))) x := by
  have hz := hasDerivAt_shift_x V x t
  have hs_c : HasDerivAt (fun u ↦ ((s (u - V * t) : ℝ) : ℂ)) ((s' (x - V * t) : ℝ) : ℂ) x := by
    simpa using (hs.comp x hz).ofReal_comp
  have hs'_c : HasDerivAt (fun u ↦ ((s' (u - V * t) : ℝ) : ℂ)) (s'' : ℂ) x := by
    simpa using (hs'.comp x hz).ofReal_comp
  have hφ'_c : HasDerivAt (fun u ↦ ((φ' (u - V * t) : ℝ) : ℂ)) (φ'' : ℂ) x := by
    simpa using (hφ'.comp x hz).ofReal_comp
  have hθ : HasDerivAt (fun u ↦ φ (u - V * t) - ω * t) (φ' (x - V * t)) x := by
    simpa using (hφ.comp x hz).sub_const (ω * t)
  refine (((hs'_c.add ((hs_c.mul_const Complex.I).mul hφ'_c)).mul
    (hθ.ofReal_comp.const_mul Complex.I).cexp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · simp only [travellingSxAux, Pi.add_apply, Pi.mul_apply]
  · simp only [Pi.add_apply, Pi.mul_apply]; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma travelling_dxx_helper {s s' φ φ' : ℝ → ℝ} {ω V x t s'' φ'' : ℝ}
    (hs : ∀ᶠ ζ in 𝓝 (x - V * t), HasDerivAt s (s' ζ) ζ) (hs' : HasDerivAt s' s'' (x - V * t))
    (hφ : ∀ᶠ ζ in 𝓝 (x - V * t), HasDerivAt φ (φ' ζ) ζ) (hφ' : HasDerivAt φ' φ'' (x - V * t)) :
    DifferentiableAt ℝ (fun ξ ↦ travellingS s φ ω V ξ t) x ∧
      DifferentiableAt ℝ (fun ξ ↦ dx (travellingS s φ ω V) ξ t) x ∧
      dxx (travellingS s φ ω V) x t =
        ((((s'' - s (x - V * t) * φ' (x - V * t) ^ 2 : ℝ) : ℂ) +
            Complex.I * ((s (x - V * t) * φ'' + 2 * s' (x - V * t) * φ' (x - V * t) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((φ (x - V * t) - ω * t : ℝ) : ℂ)))) := by
  have hsx_ev : ∀ᶠ ξ in 𝓝 x, HasDerivAt (fun u ↦ travellingS s φ ω V u t)
      (travellingSxAux s s' φ φ' ω V t ξ) ξ := by
    have hshift : ContinuousAt (fun ξ : ℝ ↦ ξ - V * t) x :=
      (continuous_id.sub continuous_const).continuousAt
    filter_upwards [hshift.eventually hs, hshift.eventually hφ] with ξ hξs hξφ
    exact hasDerivAt_travellingS_x hξs hξφ
  have hdxx := dxx_eq_of_hasDerivAt_eventually hsx_ev
    (hasDerivAt_travellingSxAux hs.self_of_nhds hs' hφ.self_of_nhds hφ')
  exact ⟨hsx_ev.self_of_nhds.differentiableAt, hdxx.1, hdxx.2⟩

/-- Pointwise evaluation of the second YON residual `yonEq2` along the travelling-wave ansatz. -/
theorem yonEq2_travelling_eq {s φ ℓ : ℝ → ℝ} {ω V x t s' ℓ' : ℝ}
    (hs : HasDerivAt s s' (x - V * t)) (hℓ : HasDerivAt ℓ ℓ' (x - V * t)) :
    yonEq2 (travellingS s φ ω V) (travellingL ℓ V) x t = -V * ℓ' - 4 * s (x - V * t) * s' := by
  have hSsq : HasDerivAt (fun ξ ↦ ‖travellingS s φ ω V ξ t‖ ^ 2) (2 * s (x - V * t) * s') x :=
    (((hs.comp x (hasDerivAt_shift_x V x t)).pow 2).congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (norm_travellingS_sq s φ ω V · t))
  rw [yonEq2_apply, dt_eq_of_hasDerivAt (hasDerivAt_travellingL_t hℓ), hSsq.deriv]; ring

/-- When `ℓ(z) = -(2 / V) s(z)² + c₁` near `z = x - V t`, the second YON equation holds
identically along the travelling-wave ansatz. -/
theorem yonEq2_travelling_eq_zero {s φ ℓ : ℝ → ℝ} {ω V c₁ x t s' : ℝ} (hV : V ≠ 0)
    (hs : HasDerivAt s s' (x - V * t))
    (hℓ : ∀ᶠ ζ in 𝓝 (x - V * t), ℓ ζ = -(2 / V) * s ζ ^ 2 + c₁) :
    DifferentiableAt ℝ (fun ξ ↦ travellingL ℓ V ξ t) x ∧
      DifferentiableAt ℝ (fun τ ↦ travellingL ℓ V x τ) t ∧
      HasDerivAt ℓ (-(4 / V) * s (x - V * t) * s') (x - V * t) ∧
      yonEq2 (travellingS s φ ω V) (travellingL ℓ V) x t = 0 := by
  have hℓd : HasDerivAt ℓ (-(4 / V) * s (x - V * t) * s') (x - V * t) :=
    ((((hs.pow 2).const_mul (-(2 / V))).add_const c₁).congr_of_eventuallyEq hℓ).congr_deriv
      (by ring)
  refine ⟨(hasDerivAt_travellingL_x hℓd).differentiableAt,
    (hasDerivAt_travellingL_t hℓd).differentiableAt, hℓd,
    by rw [yonEq2_travelling_eq hs hℓd]; field_simp; ring⟩

/-- Global integration of `\eqref{eq:F}`: if `(travellingS, travellingL)` is a classical YON
solution everywhere and `s, ℓ` are differentiable everywhere, then `ℓ(z) = -(2/V) s(z)² + c₁`. -/
theorem travelling_L_eq_of_isYONSolve {α β : ℝ} {s s' φ ℓ ℓ' : ℝ → ℝ} {ω V : ℝ}
    (hV : V ≠ 0) (hs : ∀ z : ℝ, HasDerivAt s (s' z) z) (hℓ : ∀ z : ℝ, HasDerivAt ℓ (ℓ' z) z)
    (hsol : IsYONSolve α β (travellingS s φ ω V) (travellingL ℓ V)) :
    ∃ c₁ : ℝ, ∀ z : ℝ, ℓ z = -(2 / V) * s z ^ 2 + c₁ := by
  have hconst : ∀ z : ℝ, HasDerivAt (fun ζ ↦ ℓ ζ + 2 / V * s ζ ^ 2) 0 z := fun z ↦ by
    have h2 : yonEq2 (travellingS s φ ω V) (travellingL ℓ V) z 0 = 0 :=
      (isYONSolveAt_iff.mp (isYONSolve_iff.mp hsol z 0)).2.2.2.2.2.2
    have hz : z - V * 0 = z := by ring
    have heq := yonEq2_travelling_eq (s := s) (φ := φ) (ℓ := ℓ) (ω := ω) (V := V) (x := z)
      (t := 0) (hz ▸ hs z) (hz ▸ hℓ z)
    rw [hz, h2] at heq
    refine ((hℓ z).add (((hs z).pow 2).const_mul (2 / V))).congr_deriv ?_
    have hcalc : ℓ' z + 2 / V * (2 * s z ^ (2 - 1) * s' z) =
        -(-V * ℓ' z - 4 * s z * s' z) / V := by field_simp; ring
    simp only [Nat.cast_ofNat]; rw [hcalc, ← heq]; simp
  exact ⟨ℓ 0 + 2 / V * s 0 ^ 2, fun z ↦ by linarith [const_of_hasDerivAt_eq_zero hconst z]⟩

/-- Pointwise evaluation of the first YON residual `yonEq1` along the travelling-wave ansatz. -/
theorem yonEq1_travelling_eq {α β : ℝ} {s s' φ φ' ℓ : ℝ → ℝ} {ω V c₁ x t s'' φ'' ℓ' : ℝ}
    (hV : V ≠ 0)
    (hs : ∀ᶠ ζ in 𝓝 (x - V * t), HasDerivAt s (s' ζ) ζ) (hs' : HasDerivAt s' s'' (x - V * t))
    (hφ : ∀ᶠ ζ in 𝓝 (x - V * t), HasDerivAt φ (φ' ζ) ζ) (hφ' : HasDerivAt φ' φ'' (x - V * t))
    (hℓ : HasDerivAt ℓ ℓ' (x - V * t))
    (hℓ_val : ℓ (x - V * t) = -(2 / V) * s (x - V * t) ^ 2 + c₁)
    (hℓ'_val : ℓ' = -(4 / V) * s (x - V * t) * s' (x - V * t)) :
    yonEq1 α β (travellingS s φ ω V) (travellingL ℓ V) x t =
      (((yonTravelEq2 α β V ω c₁ (s (x - V * t)) s'' (φ' (x - V * t)) : ℝ) : ℂ) +
        Complex.I * ((yonTravelEq1 α V (s (x - V * t)) (s' (x - V * t))
          (φ' (x - V * t)) φ'' : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((φ (x - V * t) - ω * t : ℝ) : ℂ))) := by
  have hdxx := (travelling_dxx_helper (ω := ω) hs hs' hφ hφ').2.2
  have hdtS := dt_eq_of_hasDerivAt (f := travellingS s φ ω V)
    (hasDerivAt_travellingS_t hs.self_of_nhds hφ.self_of_nhds)
  have hdxL := dx_eq_of_hasDerivAt (f := travellingL ℓ V) (hasDerivAt_travellingL_x hℓ)
  rw [yonEq1_apply, hdtS, hdxx, hdxL, travellingL_apply, norm_travellingS_sq, travellingS_apply,
    hℓ_val, hℓ'_val, yonTravelEq2_apply, yonTravelEq1_apply]
  push_cast
  have hVc : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV
  field_simp [hVc]; ring_nf; rw [Complex.I_sq]; ring

private lemma isYONSolveAt_travelling_aux {α β : ℝ} {s s' φ φ' ℓ : ℝ → ℝ}
    {ω V c₁ x t s'' φ'' ℓ' : ℝ} (hV : V ≠ 0)
    (hs : ∀ᶠ ζ in 𝓝 (x - V * t), HasDerivAt s (s' ζ) ζ) (hs' : HasDerivAt s' s'' (x - V * t))
    (hφ : ∀ᶠ ζ in 𝓝 (x - V * t), HasDerivAt φ (φ' ζ) ζ) (hφ' : HasDerivAt φ' φ'' (x - V * t))
    (hℓ : HasDerivAt ℓ ℓ' (x - V * t))
    (hℓ_val : ℓ (x - V * t) = -(2 / V) * s (x - V * t) ^ 2 + c₁) :
    IsYONSolveAt α β (travellingS s φ ω V) (travellingL ℓ V) x t ↔
      ℓ' = -(4 / V) * s (x - V * t) * s' (x - V * t) ∧
        yonTravelEq1 α V (s (x - V * t)) (s' (x - V * t)) (φ' (x - V * t)) φ'' = 0 ∧
        yonTravelEq2 α β V ω c₁ (s (x - V * t)) s'' (φ' (x - V * t)) = 0 := by
  obtain ⟨hSx, hdxDiff, _⟩ := travelling_dxx_helper (ω := ω) hs hs' hφ hφ'
  have hSt := (hasDerivAt_travellingS_t (ω := ω) hs.self_of_nhds hφ.self_of_nhds).differentiableAt
  have hLx := (hasDerivAt_travellingL_x hℓ).differentiableAt
  have hLt := (hasDerivAt_travellingL_t hℓ).differentiableAt
  have hy2 := yonEq2_travelling_eq (φ := φ) (ω := ω) hs.self_of_nhds hℓ
  rw [isYONSolveAt_iff]
  constructor
  · intro h
    have hℓ'_val : ℓ' = -(4 / V) * s (x - V * t) * s' (x - V * t) := by
      have hy2_zero : -V * ℓ' - 4 * s (x - V * t) * s' (x - V * t) = 0 := hy2 ▸ h.2.2.2.2.2.2
      exact eq_of_sub_eq_zero ((mul_eq_zero.mp (by field_simp; linarith :
        V * (ℓ' - -(4 / V) * s (x - V * t) * s' (x - V * t)) = 0)).resolve_left hV)
    have hy1 := yonEq1_travelling_eq (α := α) (β := β) (φ := φ) (ω := ω) (c₁ := c₁)
      hV hs hs' hφ hφ' hℓ hℓ_val hℓ'_val
    have heq1 := h.2.2.2.2.2.1
    rw [hy1, mul_eq_zero] at heq1
    rcases heq1 with hzero | hexp
    · have hre := congrArg Complex.re hzero
      have him := congrArg Complex.im hzero
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.mul_im,
        Complex.zero_im] at hre him
      exact ⟨hℓ'_val, by linarith, by linarith⟩
    · exact absurd hexp (Complex.exp_ne_zero _)
  · rintro ⟨hℓ'_val, h1, h2⟩
    have hy1 := yonEq1_travelling_eq (α := α) (β := β) (φ := φ) (ω := ω) (c₁ := c₁)
      hV hs hs' hφ hφ' hℓ hℓ_val hℓ'_val
    refine ⟨hSt, hSx, hdxDiff, hLx, hLt, by rw [hy1, h1, h2]; simp,
      by rw [hy2, hℓ'_val]; field_simp; ring⟩

/-- Exact equivalence between `IsYONSolveAt` and the travelling-wave ODE system
`\eqref{eq:system1}`–`\eqref{eq:system2}` under `ℓ(z) = -(2/V) s(z)² + c₁`. -/
theorem isYONSolveAt_travelling_iff {α β : ℝ} {s s' φ φ' ℓ : ℝ → ℝ} {ω V c₁ x t s'' φ'' : ℝ}
    (hV : V ≠ 0)
    (hs : ∀ᶠ ζ in 𝓝 (x - V * t), HasDerivAt s (s' ζ) ζ) (hs' : HasDerivAt s' s'' (x - V * t))
    (hφ : ∀ᶠ ζ in 𝓝 (x - V * t), HasDerivAt φ (φ' ζ) ζ) (hφ' : HasDerivAt φ' φ'' (x - V * t))
    (hℓ : ∀ᶠ ζ in 𝓝 (x - V * t), ℓ ζ = -(2 / V) * s ζ ^ 2 + c₁) :
    IsYONSolveAt α β (travellingS s φ ω V) (travellingL ℓ V) x t ↔
      yonTravelEq1 α V (s (x - V * t)) (s' (x - V * t)) (φ' (x - V * t)) φ'' = 0 ∧
        yonTravelEq2 α β V ω c₁ (s (x - V * t)) s'' (φ' (x - V * t)) = 0 := by
  obtain ⟨_, _, hℓd, _⟩ := yonEq2_travelling_eq_zero (φ := φ) (ω := ω) hV hs.self_of_nhds hℓ
  rw [isYONSolveAt_travelling_aux hV hs hs' hφ hφ' hℓd hℓ.self_of_nhds]; simp

/-- Pointwise equivalence between `IsYONSolveAt` and the travelling-wave ODE system for an
arbitrary differentiable long-wave profile `ℓ` with local constant `c₁ = ℓ(z) + 2/V · s(z)²`. -/
theorem isYONSolveAt_travelling_iff_pointwise {α β : ℝ} {s s' φ φ' ℓ : ℝ → ℝ}
    {ω V x t s'' φ'' ℓ' : ℝ} (hV : V ≠ 0)
    (hs : ∀ᶠ ζ in 𝓝 (x - V * t), HasDerivAt s (s' ζ) ζ) (hs' : HasDerivAt s' s'' (x - V * t))
    (hφ : ∀ᶠ ζ in 𝓝 (x - V * t), HasDerivAt φ (φ' ζ) ζ) (hφ' : HasDerivAt φ' φ'' (x - V * t))
    (hℓ : HasDerivAt ℓ ℓ' (x - V * t)) :
    let c₁ := ℓ (x - V * t) + 2 / V * s (x - V * t) ^ 2
    IsYONSolveAt α β (travellingS s φ ω V) (travellingL ℓ V) x t ↔
      ℓ' = -(4 / V) * s (x - V * t) * s' (x - V * t) ∧
        yonTravelEq1 α V (s (x - V * t)) (s' (x - V * t)) (φ' (x - V * t)) φ'' = 0 ∧
        yonTravelEq2 α β V ω c₁ (s (x - V * t)) s'' (φ' (x - V * t)) = 0 :=
  isYONSolveAt_travelling_aux hV hs hs' hφ hφ' hℓ (by ring)

/-! ### First integrals and quadrature in `s` -/

/-- Phase derivative quadrature in terms of `s`: `α / V s² + V / 2 + c₂ s⁻²`. -/
noncomputable def yonPhaseOfS (α V c₂ s : ℝ) : ℝ := α / V * s ^ 2 + V / 2 + c₂ * s⁻¹ ^ 2

/-- Unfolding identity for `yonPhaseOfS`. -/
theorem yonPhaseOfS_def (α V c₂ : ℝ) :
    yonPhaseOfS α V c₂ = fun s ↦ α / V * s ^ 2 + V / 2 + c₂ * s⁻¹ ^ 2 := by rfl

/-- Pointwise evaluation of `yonPhaseOfS`. -/
@[simp, grind =]
theorem yonPhaseOfS_apply (α V c₂ s : ℝ) :
    yonPhaseOfS α V c₂ s = α / V * s ^ 2 + V / 2 + c₂ * s⁻¹ ^ 2 := by rfl

/-- Reduced second-order ODE residual `\eqref{eq:psisecond}` for `s` after eliminating `φ'`. -/
noncomputable def yonTravelReducedEq2 (α β V ω c₁ c₂ s s'' : ℝ) : ℝ :=
  s'' + 1 / (4 * V) * (V ^ 3 + 4 * V * (α ^ 2 * c₁ ^ 2 - β * c₁ + ω) - 8 * α * c₂) * s +
    2 / V * (β - α * V - 2 * α ^ 2 * c₁) * s ^ 3 + 3 * α ^ 2 / V ^ 2 * s ^ 5 - c₂ ^ 2 * s⁻¹ ^ 3

/-- Unfolding identity for `yonTravelReducedEq2`. -/
theorem yonTravelReducedEq2_def (α β V ω c₁ c₂ : ℝ) :
    yonTravelReducedEq2 α β V ω c₁ c₂ = fun s s'' ↦
      s'' + 1 / (4 * V) * (V ^ 3 + 4 * V * (α ^ 2 * c₁ ^ 2 - β * c₁ + ω) - 8 * α * c₂) * s +
        2 / V * (β - α * V - 2 * α ^ 2 * c₁) * s ^ 3 +
        3 * α ^ 2 / V ^ 2 * s ^ 5 - c₂ ^ 2 * s⁻¹ ^ 3 := by rfl

/-- Pointwise evaluation of `yonTravelReducedEq2`. -/
@[simp, grind =]
theorem yonTravelReducedEq2_apply (α β V ω c₁ c₂ s s'' : ℝ) :
    yonTravelReducedEq2 α β V ω c₁ c₂ s s'' =
      s'' + 1 / (4 * V) * (V ^ 3 + 4 * V * (α ^ 2 * c₁ ^ 2 - β * c₁ + ω) - 8 * α * c₂) * s +
        2 / V * (β - α * V - 2 * α ^ 2 * c₁) * s ^ 3 +
        3 * α ^ 2 / V ^ 2 * s ^ 5 - c₂ ^ 2 * s⁻¹ ^ 3 := by rfl

/-- Right-hand side of the quadrature `\eqref{eq:psiprime2}` for `(s')²`. -/
noncomputable def yonQuad11 (α β V ω c₁ c₂ c₃ s : ℝ) : ℝ :=
  -(1 / (4 * V)) * (V ^ 3 + 4 * V * (α ^ 2 * c₁ ^ 2 - β * c₁ + ω) - 8 * α * c₂) * s ^ 2 +
    1 / V * (-β + α * V + 2 * α ^ 2 * c₁) * s ^ 4 -
    α ^ 2 / V ^ 2 * s ^ 6 + 2 * c₃ - c₂ ^ 2 * s⁻¹ ^ 2

/-- Unfolding identity for `yonQuad11`. -/
theorem yonQuad11_def (α β V ω c₁ c₂ c₃ : ℝ) :
    yonQuad11 α β V ω c₁ c₂ c₃ = fun s ↦
      -(1 / (4 * V)) * (V ^ 3 + 4 * V * (α ^ 2 * c₁ ^ 2 - β * c₁ + ω) - 8 * α * c₂) * s ^ 2 +
        1 / V * (-β + α * V + 2 * α ^ 2 * c₁) * s ^ 4 -
        α ^ 2 / V ^ 2 * s ^ 6 + 2 * c₃ - c₂ ^ 2 * s⁻¹ ^ 2 := by rfl

/-- Pointwise evaluation of `yonQuad11`. -/
@[simp, grind =]
theorem yonQuad11_apply (α β V ω c₁ c₂ c₃ s : ℝ) :
    yonQuad11 α β V ω c₁ c₂ c₃ s =
      -(1 / (4 * V)) * (V ^ 3 + 4 * V * (α ^ 2 * c₁ ^ 2 - β * c₁ + ω) - 8 * α * c₂) * s ^ 2 +
        1 / V * (-β + α * V + 2 * α ^ 2 * c₁) * s ^ 4 -
        α ^ 2 / V ^ 2 * s ^ 6 + 2 * c₃ - c₂ ^ 2 * s⁻¹ ^ 2 := by rfl

/-- Integrating factor `s` for `\eqref{eq:system1}`: `d/dz (s² φ' - (V/2) s² - (α/V) s⁴)`. -/
theorem hasDerivAt_yonPhaseIntegral {α V z s' φ'' : ℝ} {s φ' : ℝ → ℝ}
    (hs : HasDerivAt s s' z) (hφ' : HasDerivAt φ' φ'' z) :
    HasDerivAt (fun ζ ↦ s ζ ^ 2 * φ' ζ - V / 2 * s ζ ^ 2 - α / V * s ζ ^ 4)
      (s z * yonTravelEq1 α V (s z) s' (φ' z) φ'') z := by
  have h1 := ((hs.pow 2).mul hφ').sub ((hs.pow 2).const_mul (V / 2))
  have h2 := h1.sub ((hs.pow 4).const_mul (α / V))
  refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [Pi.pow_apply, yonTravelEq1_apply]; ring

/-- Solving the first integral for `φ'` when `s(z) ≠ 0` yields `\eqref{eq:psiprime}`. -/
theorem phaseDeriv_eq_yonPhaseOfS_of_eq {α V c₂ s φ' : ℝ} (hs : s ≠ 0)
    (hint : s ^ 2 * φ' - V / 2 * s ^ 2 - α / V * s ^ 4 = c₂) : φ' = yonPhaseOfS α V c₂ s := by
  rw [yonPhaseOfS_apply]
  have hsi : s ^ 2 * s⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hs, one_pow]
  linear_combination (s⁻¹ ^ 2) * hint + (-φ' + α / V * s ^ 2 + V / 2) * hsi

/-- Global first integral of `\eqref{eq:system1}`: if `yonTravelEq1 = 0` everywhere, then
`s² φ' - (V/2) s² - (α/V) s⁴` is constant. -/
theorem yonPhaseIntegral_const_of_yonTravelEq1 {α V : ℝ} {s s' φ' φ'' : ℝ → ℝ}
    (hs : ∀ z : ℝ, HasDerivAt s (s' z) z) (hφ' : ∀ z : ℝ, HasDerivAt φ' (φ'' z) z)
    (heq : ∀ z : ℝ, yonTravelEq1 α V (s z) (s' z) (φ' z) (φ'' z) = 0) :
    ∃ c₂ : ℝ, ∀ z : ℝ, s z ^ 2 * φ' z - V / 2 * s z ^ 2 - α / V * s z ^ 4 = c₂ := by
  have hzero : ∀ z : ℝ,
      HasDerivAt (fun ζ ↦ s ζ ^ 2 * φ' ζ - V / 2 * s ζ ^ 2 - α / V * s ζ ^ 4) 0 z := fun z ↦ by
    simpa only [heq z, mul_zero] using hasDerivAt_yonPhaseIntegral (α := α) (V := V) (hs z) (hφ' z)
  exact ⟨_, fun z ↦ const_of_hasDerivAt_eq_zero hzero z⟩

/-- Conversely, any `C¹` profile with `s ≠ 0` whose phase derivative satisfies `\eqref{eq:psiprime}`
near `z` automatically solves `\eqref{eq:system1}` at `z`. -/
theorem yonTravelEq1_of_yonPhaseOfS {α V c₂ z s' φ'' : ℝ} {s φ' : ℝ → ℝ}
    (hs0 : s z ≠ 0) (hs : HasDerivAt s s' z) (hφ' : HasDerivAt φ' φ'' z)
    (hquad : ∀ᶠ ζ in 𝓝 z, φ' ζ = yonPhaseOfS α V c₂ (s ζ)) :
    yonTravelEq1 α V (s z) s' (φ' z) φ'' = 0 := by
  have hint_ev : (fun ζ ↦ s ζ ^ 2 * φ' ζ - V / 2 * s ζ ^ 2 - α / V * s ζ ^ 4) =ᶠ[𝓝 z]
      fun _ ↦ c₂ := by
    filter_upwards [hquad, hs.continuousAt.eventually_ne hs0] with ζ hζ hζ0
    rw [hζ, yonPhaseOfS_apply]
    have hsi : s ζ ^ 2 * (s ζ)⁻¹ ^ 2 = 1 := by field_simp [hζ0]
    linear_combination c₂ * hsi
  have hd := (hasDerivAt_const z c₂).congr_of_eventuallyEq hint_ev
  have hd2 := hasDerivAt_yonPhaseIntegral (α := α) (V := V) hs hφ'
  exact (mul_eq_zero.mp (hd2.deriv.symm.trans hd.deriv)).resolve_left hs0

/-- Substituting `\eqref{eq:psiprime}` into `\eqref{eq:system2}` yields `\eqref{eq:psisecond}`. -/
theorem yonTravelEq2_subst_yonPhaseOfS {α β V ω c₁ c₂ s s'' : ℝ} (hV : V ≠ 0) (hs : s ≠ 0) :
    yonTravelEq2 α β V ω c₁ s s'' (yonPhaseOfS α V c₂ s) =
      yonTravelReducedEq2 α β V ω c₁ c₂ s s'' := by
  rw [yonTravelEq2_apply, yonPhaseOfS_apply, yonTravelReducedEq2_apply]; field_simp; ring

/-- Multiplying `\eqref{eq:psisecond}` by `2 s'` gives `(d/dz)((s')² - yonQuad11(s))`. -/
theorem hasDerivAt_sq_sub_yonQuad11 {α β V ω c₁ c₂ c₃ z s'' : ℝ} {s s' : ℝ → ℝ}
    (hs0 : s z ≠ 0) (hs : HasDerivAt s (s' z) z) (hs' : HasDerivAt s' s'' z) :
    HasDerivAt (fun ζ ↦ s' ζ ^ 2 - yonQuad11 α β V ω c₁ c₂ c₃ (s ζ))
      (2 * s' z * yonTravelReducedEq2 α β V ω c₁ c₂ (s z) s'') z := by
  have h1 := (hs.pow 2).const_mul
    (-(1 / (4 * V)) * (V ^ 3 + 4 * V * (α ^ 2 * c₁ ^ 2 - β * c₁ + ω) - 8 * α * c₂))
  have h2 := (hs.pow 4).const_mul (1 / V * (-β + α * V + 2 * α ^ 2 * c₁))
  have h3 := (hs.pow 6).const_mul (α ^ 2 / V ^ 2)
  have h4 := ((hs.inv hs0).pow 2).const_mul (c₂ ^ 2)
  have hsub := (hs'.pow 2).sub ((((h1.add h2).sub h3).add_const (2 * c₃)).sub h4)
  refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply, Pi.pow_apply, Pi.add_apply, Pi.inv_apply, yonQuad11_apply]
  · simp only [Pi.inv_apply, Nat.cast_ofNat, yonTravelReducedEq2_apply]
    have hsi : 2 * (s z)⁻¹ ^ (2 - 1) * (-s' z / s z ^ 2) = -2 * s' z * (s z)⁻¹ ^ 3 := by
      simp only [Nat.reduceSub, pow_one]; field_simp [hs0]
    rw [hsi]; ring

/-- First integral of `\eqref{eq:psisecond}` for non-vanishing `s`: `(s')² = yonQuad11(s)`. -/
theorem yonQuad11_const_of_yonTravelReducedEq2 {α β V ω c₁ c₂ : ℝ} {s s' s'' : ℝ → ℝ}
    (hs0 : ∀ z : ℝ, s z ≠ 0) (hs : ∀ z : ℝ, HasDerivAt s (s' z) z)
    (hs' : ∀ z : ℝ, HasDerivAt s' (s'' z) z)
    (heq : ∀ z : ℝ, yonTravelReducedEq2 α β V ω c₁ c₂ (s z) (s'' z) = 0) :
    ∃ c₃ : ℝ, ∀ z : ℝ, s' z ^ 2 = yonQuad11 α β V ω c₁ c₂ c₃ (s z) := by
  have hzero : ∀ z : ℝ,
      HasDerivAt (fun ζ ↦ s' ζ ^ 2 - yonQuad11 α β V ω c₁ c₂ 0 (s ζ)) 0 z := fun z ↦ by
    simpa only [heq z, mul_zero] using hasDerivAt_sq_sub_yonQuad11 (α := α) (β := β) (V := V)
      (ω := ω) (c₁ := c₁) (c₂ := c₂) (c₃ := 0) (hs0 z) (hs z) (hs' z)
  let c₃ : ℝ := (s' 0 ^ 2 - yonQuad11 α β V ω c₁ c₂ 0 (s 0)) / 2
  refine ⟨c₃, fun z ↦ ?_⟩
  have hconst := const_of_hasDerivAt_eq_zero hzero z
  have hc₃ : 2 * c₃ = s' 0 ^ 2 - yonQuad11 α β V ω c₁ c₂ 0 (s 0) := by dsimp [c₃]; ring
  have hdiff : yonQuad11 α β V ω c₁ c₂ c₃ (s z) =
      yonQuad11 α β V ω c₁ c₂ 0 (s z) + 2 * c₃ := by simp only [yonQuad11_apply]; ring
  linarith

/-! ### Reparameterization to `u(z)` and converse PDE theorem -/

/-- Shift constant `u₀ = V (α V + 2 c₁ α² - β) / (4 α²)` relating `s²` and `u`. -/
noncomputable def yonU0 (α β V c₁ : ℝ) : ℝ := V * (α * V + 2 * c₁ * α ^ 2 - β) / (4 * α ^ 2)

/-- Unfolding identity for `yonU0`. -/
theorem yonU0_def (α β V c₁ : ℝ) :
    yonU0 α β V c₁ = V * (α * V + 2 * c₁ * α ^ 2 - β) / (4 * α ^ 2) := by rfl

/-- Pointwise evaluation of `yonU0`. -/
@[simp, grind =]
theorem yonU0_apply (α β V c₁ : ℝ) :
    yonU0 α β V c₁ = V * (α * V + 2 * c₁ * α ^ 2 - β) / (4 * α ^ 2) := by rfl

/-- Integration constant `c₁` in terms of `(β, c, α)`. -/
noncomputable def yonC1 (β c α : ℝ) : ℝ := (c + β) / (2 * α ^ 2)

/-- Unfolding identity for `yonC1`. -/
theorem yonC1_def (β c α : ℝ) : yonC1 β c α = (c + β) / (2 * α ^ 2) := by rfl

/-- Pointwise evaluation of `yonC1`. -/
@[simp, grind =]
theorem yonC1_apply (β c α : ℝ) : yonC1 β c α = (c + β) / (2 * α ^ 2) := by rfl

/-- Integration constant `c₂` in terms of `(α, β, V, ω, c, μ₂)`. -/
noncomputable def yonC2 (α β V ω c μ₂ : ℝ) : ℝ :=
  -(V * (c ^ 2 + 6 * c * α * V + 2 * β ^ 2 + α ^ 2 * (V ^ 2 - 2 * (μ₂ + 4 * ω)))) / (16 * α ^ 3)

/-- Unfolding identity for `yonC2`. -/
theorem yonC2_def (α β V ω c μ₂ : ℝ) : yonC2 α β V ω c μ₂ = -(V * (c ^ 2 + 6 * c * α * V +
    2 * β ^ 2 + α ^ 2 * (V ^ 2 - 2 * (μ₂ + 4 * ω)))) / (16 * α ^ 3) := by rfl

/-- Pointwise evaluation of `yonC2`. -/
@[simp, grind =]
theorem yonC2_apply (α β V ω c μ₂ : ℝ) : yonC2 α β V ω c μ₂ = -(V * (c ^ 2 + 6 * c * α * V +
    2 * β ^ 2 + α ^ 2 * (V ^ 2 - 2 * (μ₂ + 4 * ω)))) / (16 * α ^ 3) := by rfl

/-- Repaired integration constant `c₃` (leading factor `V` instead of `-V³`). -/
noncomputable def yonC3 (α V c μ₁ μ₂ : ℝ) : ℝ :=
  V * (2 * α ^ 3 * μ₁ - 2 * α ^ 2 * μ₂ * (c + α * V) + (c + α * V) ^ 3) / (32 * α ^ 4)

/-- Unfolding identity for `yonC3`. -/
theorem yonC3_def (α V c μ₁ μ₂ : ℝ) : yonC3 α V c μ₁ μ₂ = V * (2 * α ^ 3 * μ₁ -
    2 * α ^ 2 * μ₂ * (c + α * V) + (c + α * V) ^ 3) / (32 * α ^ 4) := by rfl

/-- Pointwise evaluation of `yonC3`. -/
@[simp, grind =]
theorem yonC3_apply (α V c μ₁ μ₂ : ℝ) : yonC3 α V c μ₁ μ₂ = V * (2 * α ^ 3 * μ₁ -
    2 * α ^ 2 * μ₂ * (c + α * V) + (c + α * V) ^ 3) / (32 * α ^ 4) := by rfl

/-- Repaired constant term `μ₀` in `\eqref{diffellip}` (`2 α² V (μ₂ + 6 ω)` for `c`). -/
noncomputable def yonMu0 (α β V ω c μ₁ μ₂ : ℝ) : ℝ :=
  -(V / (2 * α ^ 3)) * c ^ 3 + (4 * α ^ 2 * ω - 8 * α ^ 2 * V ^ 2 - β ^ 2) / (4 * α ^ 4) *
      c ^ 2 +
    (α ^ 2 * μ₁ + 2 * α ^ 2 * V * (μ₂ + 6 * ω) - α ^ 2 * V ^ 3 - 3 * β ^ 2 * V) /
      (2 * α ^ 3) * c +
    1 / 4 * (2 * μ₁ * V + V ^ 2 * (4 * ω - β ^ 2 / α ^ 2) -
      (β ^ 2 - α ^ 2 * (μ₂ + 4 * ω)) ^ 2 / α ^ 4)

/-- Unfolding identity for `yonMu0`. -/
theorem yonMu0_def (α β V ω c μ₁ μ₂ : ℝ) : yonMu0 α β V ω c μ₁ μ₂ =
    -(V / (2 * α ^ 3)) * c ^ 3 + (4 * α ^ 2 * ω - 8 * α ^ 2 * V ^ 2 - β ^ 2) / (4 * α ^ 4) *
      c ^ 2 + (α ^ 2 * μ₁ + 2 * α ^ 2 * V * (μ₂ + 6 * ω) - α ^ 2 * V ^ 3 - 3 * β ^ 2 * V) /
      (2 * α ^ 3) * c + 1 / 4 * (2 * μ₁ * V + V ^ 2 * (4 * ω - β ^ 2 / α ^ 2) -
      (β ^ 2 - α ^ 2 * (μ₂ + 4 * ω)) ^ 2 / α ^ 4) := by rfl

/-- Pointwise evaluation of `yonMu0`. -/
@[simp, grind =]
theorem yonMu0_apply (α β V ω c μ₁ μ₂ : ℝ) : yonMu0 α β V ω c μ₁ μ₂ =
    -(V / (2 * α ^ 3)) * c ^ 3 + (4 * α ^ 2 * ω - 8 * α ^ 2 * V ^ 2 - β ^ 2) / (4 * α ^ 4) *
      c ^ 2 + (α ^ 2 * μ₁ + 2 * α ^ 2 * V * (μ₂ + 6 * ω) - α ^ 2 * V ^ 3 - 3 * β ^ 2 * V) /
      (2 * α ^ 3) * c + 1 / 4 * (2 * μ₁ * V + V ^ 2 * (4 * ω - β ^ 2 / α ^ 2) -
      (β ^ 2 - α ^ 2 * (μ₂ + 4 * ω)) ^ 2 / α ^ 4) := by rfl

/-- Phase derivative `φ'(z)` expressed in terms of `u(z)` (eq. (17), line 429). -/
noncomputable def yonPhaseU (α β V ω c μ₂ u : ℝ) : ℝ :=
  (α * (α * V ^ 2 - c * V + α * (μ₂ + 4 * ω)) - β ^ 2 +
      2 * α * u * (c + 2 * α * V + α * u)) / (2 * α * (c + α * V + 2 * α * u))

/-- Unfolding identity for `yonPhaseU`. -/
theorem yonPhaseU_def (α β V ω c μ₂ : ℝ) : yonPhaseU α β V ω c μ₂ = fun u ↦
    (α * (α * V ^ 2 - c * V + α * (μ₂ + 4 * ω)) - β ^ 2 +
      2 * α * u * (c + 2 * α * V + α * u)) / (2 * α * (c + α * V + 2 * α * u)) := by rfl

/-- Pointwise evaluation of `yonPhaseU`. -/
@[simp, grind =]
theorem yonPhaseU_apply (α β V ω c μ₂ u : ℝ) : yonPhaseU α β V ω c μ₂ u =
    (α * (α * V ^ 2 - c * V + α * (μ₂ + 4 * ω)) - β ^ 2 +
      2 * α * u * (c + 2 * α * V + α * u)) / (2 * α * (c + α * V + 2 * α * u)) := by rfl

/-- Simplified expression for `s² = (V / (2 α)) u + yonU0 α β V (yonC1 β c α)`. -/
theorem yonU0_yonC1 {α β V c u : ℝ} (hα : α ≠ 0) :
    V / (2 * α) * u + yonU0 α β V (yonC1 β c α) = V * (c + α * V + 2 * α * u) / (4 * α ^ 2) := by
  rw [yonU0_apply, yonC1_apply]; field_simp; ring

/-- Exact algebraic equivalence between `yonQuad11` and the quartic ODE `\eqref{diffellip}`. -/
theorem four_sq_mul_sQuad_eq {α β V ω c μ₁ μ₂ s u : ℝ}
    (hα : α ≠ 0) (hV : V ≠ 0) (hs : s ≠ 0)
    (hsu : s ^ 2 = V / (2 * α) * u + yonU0 α β V (yonC1 β c α)) :
    4 * s ^ 2 *
        yonQuad11 α β V ω (yonC1 β c α) (yonC2 α β V ω c μ₂) (yonC3 α V c μ₁ μ₂) s =
      (V / (2 * α)) ^ 2 * (-u ^ 4 + μ₂ * u ^ 2 + μ₁ * u + yonMu0 α β V ω c μ₁ μ₂) := by
  have hs2 : s ^ 2 = V * (c + α * V + 2 * α * u) / (4 * α ^ 2) := by rw [hsu, yonU0_yonC1 hα]
  have hden : c + α * V + 2 * α * u ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_div] at hs2; exact pow_ne_zero 2 hs hs2
  rw [yonQuad11_apply, yonC1_apply, yonC2_apply, yonC3_apply, yonMu0_apply,
    show s ^ 6 = (s ^ 2) ^ 3 by ring, show s ^ 4 = (s ^ 2) ^ 2 by ring, inv_pow, hs2, inv_div]
  set D := c + α * V + 2 * α * u; have hD : D ≠ 0 := hden
  field_simp [hα, hV, hD]; dsimp only [D]; ring

/-- Algebraic identity equating the `s`-phase formula `\eqref{eq:psiprime}` with `yonPhaseU`. -/
theorem phase_from_u_eq {α β V ω c μ₂ s u : ℝ} (hα : α ≠ 0) (hV : V ≠ 0) (hs : s ≠ 0)
    (hsu : s ^ 2 = V / (2 * α) * u + yonU0 α β V (yonC1 β c α)) :
    yonPhaseOfS α V (yonC2 α β V ω c μ₂) s = yonPhaseU α β V ω c μ₂ u := by
  have hs2 : s ^ 2 = V * (c + α * V + 2 * α * u) / (4 * α ^ 2) := by rw [hsu, yonU0_yonC1 hα]
  have hden : c + α * V + 2 * α * u ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_div] at hs2; exact pow_ne_zero 2 hs hs2
  rw [yonPhaseOfS_apply, yonC2_apply, yonPhaseU_apply, inv_pow, hs2, inv_div]
  set D := c + α * V + 2 * α * u; have hD : D ≠ 0 := hden
  field_simp [hα, hV, hD]; dsimp only [D]; ring

private noncomputable def yonPhaseUDeriv (α β V ω c μ₂ u : ℝ) : ℝ :=
  (2 * α * (c + 2 * α * V + 2 * α * u) * (2 * α * (c + α * V + 2 * α * u)) -
      4 * α ^ 2 * (α * (α * V ^ 2 - c * V + α * (μ₂ + 4 * ω)) - β ^ 2 +
        2 * α * u * (c + 2 * α * V + α * u))) / (2 * α * (c + α * V + 2 * α * u)) ^ 2

private lemma hasDerivAt_yonPhaseU {α β V ω c μ₂ u : ℝ}
    (hα : α ≠ 0) (hu : c + α * V + 2 * α * u ≠ 0) :
    HasDerivAt (yonPhaseU α β V ω c μ₂) (yonPhaseUDeriv α β V ω c μ₂ u) u := by
  have hden0 : 2 * α * (c + α * V + 2 * α * u) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hα) hu
  have hmul : HasDerivAt (fun v : ℝ ↦ 2 * α * v * (c + 2 * α * V + α * v))
      ((2 * α * 1) * (c + 2 * α * V + α * u) + 2 * α * u * α) u :=
    ((hasDerivAt_id u).const_mul (2 * α)).mul
      (by simpa using ((hasDerivAt_id u).const_mul α).const_add (c + 2 * α * V))
  have hnum : HasDerivAt (fun v : ℝ ↦ α * (α * V ^ 2 - c * V + α * (μ₂ + 4 * ω)) - β ^ 2 +
      2 * α * v * (c + 2 * α * V + α * v))
      (2 * α * (c + 2 * α * V + α * u) + 2 * α * u * α) u := by
    simpa only [mul_one] using
      hmul.const_add (α * (α * V ^ 2 - c * V + α * (μ₂ + 4 * ω)) - β ^ 2)
  have hden : HasDerivAt (fun v : ℝ ↦ 2 * α * (c + α * V + 2 * α * v)) (2 * α * (2 * α)) u := by
    simpa using (((hasDerivAt_id u).const_mul (2 * α)).const_add (c + α * V)).const_mul (2 * α)
  refine ((hnum.div hden hden0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦
    (yonPhaseU_apply α β V ω c μ₂ v).symm)).congr_deriv ?_
  simp only [yonPhaseUDeriv]; ring

/-- **Converse PDE verification theorem**: any local `C²` solution `(u, φ)` of `\eqref{diffellip}`
(`μ₁ = 0`) and phase quadrature `\eqref{eq:17}` with positive amplitude radical yields a classical
solution `IsYONSolveAt` of the YON PDE under the travelling-wave ansatz. -/
theorem isYONSolveAt_travelling_of_u_ode {α β V ω c μ₂ x t u'' : ℝ}
    {u u' φ s ℓ : ℝ → ℝ} (hα : α ≠ 0) (hV : V ≠ 0)
    (hu : ∀ᶠ ζ in 𝓝 (x - V * t), HasDerivAt u (u' ζ) ζ) (hu' : HasDerivAt u' u'' (x - V * t))
    (hpos : 0 < V * (c + α * V + 2 * α * u (x - V * t)))
    (hu_ode1 : u' (x - V * t) ^ 2 =
      -u (x - V * t) ^ 4 + μ₂ * u (x - V * t) ^ 2 + yonMu0 α β V ω c 0 μ₂)
    (hu_ode2 : u'' = -2 * u (x - V * t) ^ 3 + μ₂ * u (x - V * t))
    (hφ : ∀ᶠ ζ in 𝓝 (x - V * t), HasDerivAt φ (yonPhaseU α β V ω c μ₂ (u ζ)) ζ)
    (hs : ∀ᶠ ζ in 𝓝 (x - V * t), s ζ = √(V * (c + α * V + 2 * α * u ζ) / (4 * α ^ 2)))
    (hℓ : ∀ᶠ ζ in 𝓝 (x - V * t), ℓ ζ = -(2 / V) * s ζ ^ 2 + yonC1 β c α) :
    IsYONSolveAt α β (travellingS s φ ω V) (travellingL ℓ V) x t := by
  let z := x - V * t
  let q : ℝ → ℝ := fun ζ ↦ V * (c + α * V + 2 * α * u ζ) / (4 * α ^ 2)
  let s' : ℝ → ℝ := fun ζ ↦ V * u' ζ / (4 * α * √(q ζ))
  have hqz_pos : 0 < q z := div_pos hpos (by positivity)
  have hq_pos : ∀ᶠ ζ in 𝓝 z, 0 < q ζ := continuousAt_const.eventually_lt
    ((continuousAt_const.mul (continuousAt_const.add
      (continuousAt_const.mul hu.self_of_nhds.continuousAt))).div_const (4 * α ^ 2)) hqz_pos
  have hsqrt_at : ∀ {ζ : ℝ}, HasDerivAt u (u' ζ) ζ → 0 < q ζ →
      HasDerivAt (fun ξ ↦ √(q ξ)) (s' ζ) ζ := fun {ζ} hζu hζpos ↦ by
    have hq_d : HasDerivAt q (V * (2 * α * u' ζ) / (4 * α ^ 2)) ζ :=
      (((hζu.const_mul (2 * α)).const_add (c + α * V)).const_mul V).div_const (4 * α ^ 2)
    refine (hq_d.sqrt hζpos.ne').congr_deriv ?_
    simp only [s']; field_simp
  have hs_ev : ∀ᶠ ζ in 𝓝 z, HasDerivAt s (s' ζ) ζ := by
    filter_upwards [hu, hq_pos, eventually_eventually_nhds.mpr hs] with ζ hζu hζpos hζeq
    exact (hsqrt_at hζu hζpos).congr_of_eventuallyEq hζeq
  let s'' : ℝ := (V * u'' * (4 * α * √(q z)) - V * u' z * (4 * α * s' z)) / (4 * α * √(q z)) ^ 2
  have hs'_z : HasDerivAt s' s'' z :=
    (hu'.const_mul V).div ((hsqrt_at hu.self_of_nhds hqz_pos).const_mul (4 * α))
      (mul_ne_zero (mul_ne_zero (by norm_num) hα) (Real.sqrt_pos.mpr hqz_pos).ne')
  have hden_u : c + α * V + 2 * α * u z ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hpos; linarith
  have hφ'_z : HasDerivAt (fun ζ ↦ yonPhaseU α β V ω c μ₂ (u ζ))
      (yonPhaseUDeriv α β V ω c μ₂ (u z) * u' z) z :=
    (hasDerivAt_yonPhaseU hα hden_u).comp z hu.self_of_nhds
  rw [isYONSolveAt_travelling_iff (c₁ := yonC1 β c α) hV hs_ev hs'_z hφ hφ'_z hℓ]
  set S := √(q z)
  have hS0 : S ≠ 0 := (Real.sqrt_pos.mpr hqz_pos).ne'
  have hsq_qz : S ^ 2 = q z := Real.sq_sqrt hqz_pos.le
  have hsz : s z = S := hs.self_of_nhds
  have hs'_eq : s' z = S * (V * u' z / (4 * α * q z)) := by
    simp only [s']; rw [show √(q z) = S from rfl, ← hsq_qz]; field_simp [hα, hS0]
  have hs''_eq : s'' = S * ((4 * α * V * u'' - (V * u' z) ^ 2 / q z) / (16 * α ^ 2 * q z)) := by
    dsimp only [s'']; rw [hs'_eq, show √(q z) = S from rfl, ← hsq_qz]
    field_simp [hα, hS0]; ring
  constructor
  · change yonTravelEq1 α V (s z) (s' z) (yonPhaseU α β V ω c μ₂ (u z))
        (yonPhaseUDeriv α β V ω c μ₂ (u z) * u' z) = 0
    rw [yonTravelEq1_apply, hsz, hs'_eq, yonPhaseU_apply, yonPhaseUDeriv, hsq_qz]
    simp only [q]
    set D := c + α * V + 2 * α * u z; have hD : D ≠ 0 := hden_u
    field_simp [hα, hV, hD]; dsimp only [D]; ring
  · change yonTravelEq2 α β V ω (yonC1 β c α) (s z) s'' (yonPhaseU α β V ω c μ₂ (u z)) = 0
    rw [yonTravelEq2_apply, hsz, hs''_eq, show S ^ 3 = S * q z by rw [← hsq_qz]; ring,
      show S ^ 5 = S * q z ^ 2 by rw [← hsq_qz]; ring, yonPhaseU_apply, yonC1_apply,
      show u'' = -2 * u z ^ 3 + μ₂ * u z from hu_ode2,
      show (V * u' z) ^ 2 = V ^ 2 * (-u z ^ 4 + μ₂ * u z ^ 2 + yonMu0 α β V ω c 0 μ₂) by
        rw [mul_pow, show u' z ^ 2 = _ from hu_ode1], yonMu0_apply]
    simp only [q]
    set D := c + α * V + 2 * α * u z; have hD : D ≠ 0 := hden_u
    field_simp [hα, hV, hD]; dsimp only [D]; ring

/-- Global version of `isYONSolveAt_travelling_of_u_ode` on all of `ℝ × ℝ`. -/
theorem isYONSolve_travelling_of_u_ode {α β V ω c μ₂ : ℝ}
    {u u' u'' φ s ℓ : ℝ → ℝ} (hα : α ≠ 0) (hV : V ≠ 0)
    (hu : ∀ z : ℝ, HasDerivAt u (u' z) z) (hu' : ∀ z : ℝ, HasDerivAt u' (u'' z) z)
    (hpos : ∀ z : ℝ, 0 < V * (c + α * V + 2 * α * u z))
    (hu_ode1 : ∀ z : ℝ, u' z ^ 2 = -u z ^ 4 + μ₂ * u z ^ 2 + yonMu0 α β V ω c 0 μ₂)
    (hu_ode2 : ∀ z : ℝ, u'' z = -2 * u z ^ 3 + μ₂ * u z)
    (hφ : ∀ z : ℝ, HasDerivAt φ (yonPhaseU α β V ω c μ₂ (u z)) z)
    (hs : ∀ z : ℝ, s z = √(V * (c + α * V + 2 * α * u z) / (4 * α ^ 2)))
    (hℓ : ∀ z : ℝ, ℓ z = -(2 / V) * s z ^ 2 + yonC1 β c α) :
    IsYONSolve α β (travellingS s φ ω V) (travellingL ℓ V) :=
  isYONSolve_iff.mpr fun x t ↦ isYONSolveAt_travelling_of_u_ode hα hV (Eventually.of_forall hu)
    (hu' (x - V * t)) (hpos (x - V * t)) (hu_ode1 (x - V * t)) (hu_ode2 (x - V * t))
    (Eventually.of_forall hφ) (Eventually.of_forall hs) (Eventually.of_forall hℓ)

/-! ### Section 2.1: Non-existence of nonconstant real Jacobi `sn` solutions -/

private lemma exists_five_values_jacobiSnExt {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1) :
    ∃ y : Fin 5 → ℝ, Function.Injective y ∧
      ∀ i : Fin 5, ∃ w : ℝ, TauCeti.Real.jacobiSnExt m w = y i := by
  rcases hm₁.lt_or_eq with hm_lt | rfl
  · have hm2 : m ^ 2 < 1 := by nlinarith
    have hsnK : TauCeti.Real.jacobiSnExt m (TauCeti.Real.legendreK m) = 1 := by
      rw [TauCeti.Real.jacobiSnExt_of_sq_lt_one hm2, TauCeti.Real.jacobiSn_legendreK hm2]
    let y : Fin 5 → ℝ := fun i ↦ (i : ℝ) / 4
    refine ⟨y, fun i j hij ↦ Fin.ext (Nat.cast_injective (R := ℝ) (by
      dsimp only [y] at hij; linarith)), fun i ↦ ?_⟩
    have hiv : y i ∈ Set.Icc (TauCeti.Real.jacobiSnExt m 0)
        (TauCeti.Real.jacobiSnExt m (TauCeti.Real.legendreK m)) := by
      rw [TauCeti.Real.jacobiSnExt_zero, hsnK]
      have hi4 : (i : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      exact ⟨by simp only [y]; positivity, by simp only [y]; linarith⟩
    obtain ⟨w, _, hw⟩ := intermediate_value_Icc (TauCeti.Real.legendreK_pos hm2).le
      (TauCeti.Real.continuous_jacobiSnExt m).continuousOn hiv
    exact ⟨w, hw⟩
  · refine ⟨fun i ↦ Real.tanh (i : ℝ),
      fun _ _ h ↦ Fin.ext (Nat.cast_injective (Real.tanh_strictMono.injective h)),
      fun i ↦ ⟨(i : ℝ), congrFun TauCeti.Real.jacobiSnExt_one_modulus _⟩⟩

private lemma hasDerivAt_jacobiSn_affine (m a γ₀ γ₁ z₀ z : ℝ) :
    HasDerivAt (fun ζ ↦ γ₀ + γ₁ * TauCeti.Real.jacobiSnExt m (a * (ζ - z₀)))
      (γ₁ * (TauCeti.Real.jacobiCnExt m (a * (z - z₀)) *
        TauCeti.Real.jacobiDnExt m (a * (z - z₀)) * a)) z := by
  have hlin : HasDerivAt (fun ζ ↦ a * (ζ - z₀)) a z := by
    simpa using ((hasDerivAt_id z).sub_const z₀).const_mul a
  exact (((TauCeti.Real.hasDerivAt_jacobiSnExt m (a * (z - z₀))).comp z hlin).const_mul
    γ₁).const_add γ₀

private lemma jacobiSn_poly_eval_zero {m a γ₀ γ₁ z₀ μ₂ μ₀ w : ℝ} (ha : a ≠ 0)
    (hode : ∀ z : ℝ,
      deriv (fun ζ ↦ γ₀ + γ₁ * TauCeti.Real.jacobiSnExt m (a * (ζ - z₀))) z ^ 2 =
        -(γ₀ + γ₁ * TauCeti.Real.jacobiSnExt m (a * (z - z₀))) ^ 4 +
          μ₂ * (γ₀ + γ₁ * TauCeti.Real.jacobiSnExt m (a * (z - z₀))) ^ 2 + μ₀) :
    let y := TauCeti.Real.jacobiSnExt m w
    (γ₁ ^ 2 * a ^ 2) * (1 - y ^ 2) * (1 - m ^ 2 * y ^ 2) +
      (γ₀ + γ₁ * y) ^ 4 - μ₂ * (γ₀ + γ₁ * y) ^ 2 - μ₀ = 0 := by
  let z : ℝ := z₀ + w / a
  have hz : a * (z - z₀) = w := by simp only [z]; rw [add_sub_cancel_left, mul_div_cancel₀ _ ha]
  have h1 := hode z
  rw [(hasDerivAt_jacobiSn_affine m a γ₀ γ₁ z₀ z).deriv, hz] at h1
  have hcn : TauCeti.Real.jacobiCnExt m w ^ 2 = 1 - TauCeti.Real.jacobiSnExt m w ^ 2 := by
    linarith [TauCeti.Real.jacobiSnExt_sq_add_jacobiCnExt_sq m w]
  have hdn : TauCeti.Real.jacobiDnExt m w ^ 2 = 1 - m ^ 2 * TauCeti.Real.jacobiSnExt m w ^ 2 := by
    linarith [TauCeti.Real.jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq m w]
  rw [mul_pow, mul_pow, mul_pow, hcn, hdn] at h1; linarith

/-- Non-existence of nonconstant real Jacobi elliptic `sn` solutions (`\eqref{eq:Jes}`,
Section 2.1): if `u(z) = γ₀ + γ₁ jacobiSnExt m (a (z - z₀))` with `0 ≤ m ≤ 1` and `a ≠ 0`
satisfies `(u')² = -u⁴ + μ₂ u² + μ₀` globally on `ℝ`, then `γ₁ = 0`. -/
theorem no_nonconstant_jacobiSn_solution {m a γ₀ γ₁ z₀ μ₂ μ₀ : ℝ}
    (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1) (ha : a ≠ 0)
    (hode : ∀ z : ℝ,
      deriv (fun ζ ↦ γ₀ + γ₁ * TauCeti.Real.jacobiSnExt m (a * (ζ - z₀))) z ^ 2 =
        -(γ₀ + γ₁ * TauCeti.Real.jacobiSnExt m (a * (z - z₀))) ^ 4 +
          μ₂ * (γ₀ + γ₁ * TauCeti.Real.jacobiSnExt m (a * (z - z₀))) ^ 2 + μ₀) :
    γ₁ = 0 := by
  let P : Polynomial ℝ :=
    Polynomial.C (γ₁ ^ 2 * a ^ 2) * (1 - Polynomial.X ^ 2) *
        (1 - Polynomial.C (m ^ 2) * Polynomial.X ^ 2) +
      (Polynomial.C γ₀ + Polynomial.C γ₁ * Polynomial.X) ^ 4 -
      Polynomial.C μ₂ * (Polynomial.C γ₀ + Polynomial.C γ₁ * Polynomial.X) ^ 2 - Polynomial.C μ₀
  have hP_expand : P =
      Polynomial.C (γ₁ ^ 2 * (m ^ 2 * a ^ 2 + γ₁ ^ 2)) * Polynomial.X ^ 4 +
        Polynomial.C (4 * γ₀ * γ₁ ^ 3) * Polynomial.X ^ 3 +
        Polynomial.C (-γ₁ ^ 2 * (a ^ 2 * m ^ 2 + a ^ 2 - 6 * γ₀ ^ 2 + μ₂)) * Polynomial.X ^ 2 +
        Polynomial.C (2 * γ₀ * γ₁ * (2 * γ₀ ^ 2 - μ₂)) * Polynomial.X +
        Polynomial.C (a ^ 2 * γ₁ ^ 2 + γ₀ ^ 4 - γ₀ ^ 2 * μ₂ - μ₀) := by
    simp only [P, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
  have hP_deg : P.natDegree ≤ 4 := by
    rw [hP_expand]
    have hc : ∀ (c : ℝ) (k : ℕ), k ≤ 4 → (Polynomial.C c * Polynomial.X ^ k).natDegree ≤ 4 :=
      fun c k hk ↦ (Polynomial.natDegree_C_mul_le c _).trans
        ((Polynomial.natDegree_X_pow_le k).trans hk)
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ (by simpa only [pow_one] using hc _ 1 (by decide)))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hc _ 2 (by decide)))
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (hc _ 4 le_rfl) (hc _ 3 (by decide)))
  have hP_eval : ∀ w : ℝ, P.eval (TauCeti.Real.jacobiSnExt m w) = 0 := fun w ↦ by
    simpa [P] using jacobiSn_poly_eval_zero (w := w) ha hode
  obtain ⟨y, hy_inj, hy_att⟩ := exists_five_values_jacobiSnExt hm₀ hm₁
  have hP_zero : P = 0 := by
    by_contra hne
    have hsub : Finset.image y Finset.univ ⊆ P.roots.toFinset := fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
      obtain ⟨w, hw⟩ := hy_att i
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hw ▸ hP_eval w))
    have := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le P.roots)
    rw [Finset.card_image_of_injective _ hy_inj, Finset.card_fin] at this
    exact absurd (this.trans (Polynomial.card_roots' P)) (by omega)
  have hc4 := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff 4) hP_zero
  rw [hP_expand] at hc4
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hc4
  norm_num at hc4
  rcases hc4 with rfl | hsum
  · rfl
  · have : 0 ≤ m ^ 2 * a ^ 2 := by positivity
    exact sq_eq_zero_iff.mp (by linarith [sq_nonneg γ₁])

/-- Classical-regime formulation of `no_nonconstant_jacobiSn_solution` using
`TauCeti.Real.jacobiSn` for `0 ≤ m < 1`. -/
theorem no_nonconstant_jacobiSn_classical {m a γ₀ γ₁ z₀ μ₂ μ₀ : ℝ}
    (hm₀ : 0 ≤ m) (hm₁ : m < 1) (ha : a ≠ 0)
    (hode : ∀ z : ℝ,
      deriv (fun ζ ↦ γ₀ + γ₁ * TauCeti.Real.jacobiSn m (a * (ζ - z₀))) z ^ 2 =
        -(γ₀ + γ₁ * TauCeti.Real.jacobiSn m (a * (z - z₀))) ^ 4 +
          μ₂ * (γ₀ + γ₁ * TauCeti.Real.jacobiSn m (a * (z - z₀))) ^ 2 + μ₀) :
    γ₁ = 0 := by
  have hm2 : m ^ 2 < 1 := by nlinarith
  simp_rw [← TauCeti.Real.jacobiSnExt_of_sq_lt_one hm2] at hode
  exact no_nonconstant_jacobiSn_solution hm₀ hm₁.le ha hode

/-- Travelling-wave amplitude formulation of Section 2.1: if `s(z)` arises from a real `sn`
ansatz `u(z) = γ₀ + γ₁ jacobiSnExt m (a (z - z₀))` (`0 ≤ m ≤ 1`, `a ≠ 0`) and satisfies the
YON quadrature `\eqref{eq:psiprime2}` (`μ₁ = 0`) everywhere, then `γ₁ = 0`. -/
theorem no_nonconstant_jacobiSn_travelling {α β V ω c μ₂ m a γ₀ γ₁ z₀ : ℝ}
    {s : ℝ → ℝ} (hα : α ≠ 0) (hV : V ≠ 0) (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1) (ha : a ≠ 0)
    (hpos : ∀ z : ℝ, 0 < V * (c + α * V + 2 * α * (γ₀ + γ₁ *
      TauCeti.Real.jacobiSnExt m (a * (z - z₀)))))
    (hs : ∀ z : ℝ, s z = √(V * (c + α * V + 2 * α * (γ₀ + γ₁ *
      TauCeti.Real.jacobiSnExt m (a * (z - z₀)))) / (4 * α ^ 2)))
    (hquad : ∀ z : ℝ, deriv s z ^ 2 =
      yonQuad11 α β V ω (yonC1 β c α) (yonC2 α β V ω c μ₂) (yonC3 α V c 0 μ₂) (s z)) :
    γ₁ = 0 := by
  let u : ℝ → ℝ := fun z ↦ γ₀ + γ₁ * TauCeti.Real.jacobiSnExt m (a * (z - z₀))
  refine no_nonconstant_jacobiSn_solution (γ₀ := γ₀) (γ₁ := γ₁) (z₀ := z₀) (μ₂ := μ₂)
    (μ₀ := yonMu0 α β V ω c 0 μ₂) hm₀ hm₁ ha fun z ↦ ?_
  have hdu := hasDerivAt_jacobiSn_affine m a γ₀ γ₁ z₀ z
  have hqz_pos : 0 < V * (c + α * V + 2 * α * u z) / (4 * α ^ 2) :=
    div_pos (hpos z) (by positivity)
  have hq_deriv : HasDerivAt (fun ζ ↦ V * (c + α * V + 2 * α * u ζ) / (4 * α ^ 2))
      (V * (2 * α * deriv u z) / (4 * α ^ 2)) z := by
    rw [hdu.deriv]
    exact (((hdu.const_mul (2 * α)).const_add (c + α * V)).const_mul V).div_const (4 * α ^ 2)
  have hs_deriv : HasDerivAt s (V * (2 * α * deriv u z) / (4 * α ^ 2) / (2 * s z)) z := by
    have hs_fn : (fun ζ ↦ √(V * (c + α * V + 2 * α * u ζ) / (4 * α ^ 2))) = s :=
      funext fun ζ ↦ (hs ζ).symm
    simpa only [hs_fn, hs z] using hq_deriv.sqrt hqz_pos.ne'
  have hs_ne : s z ≠ 0 := by rw [hs z]; exact (Real.sqrt_pos.mpr hqz_pos).ne'
  have hsu : s z ^ 2 = V / (2 * α) * u z + yonU0 α β V (yonC1 β c α) := by
    rw [hs z, Real.sq_sqrt hqz_pos.le, yonU0_yonC1 hα]
  have hRHS := four_sq_mul_sQuad_eq (β := β) (ω := ω) (μ₁ := 0) (μ₂ := μ₂) hα hV hs_ne hsu
  have hLHS : 4 * s z ^ 2 * deriv s z ^ 2 = (V / (2 * α)) ^ 2 * deriv u z ^ 2 := by
    rw [hs_deriv.deriv]; field_simp [hα, hs_ne]; ring
  rw [← hquad z, hLHS, zero_mul, add_zero] at hRHS
  exact mul_left_cancel₀ (pow_ne_zero 2 (div_ne_zero hV (mul_ne_zero two_ne_zero hα))) hRHS

end Papers.arxiv_2207_02499
