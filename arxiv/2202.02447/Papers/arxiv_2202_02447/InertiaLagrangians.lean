module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Segovia, L. C. Vestal, Z. E.
   Musielak, "Nonstandard Null Lagrangians and Gauge Functions and Dissipative Forces in
   Dynamics", arXiv:2202.02447, https://arxiv.org/abs/2202.02447, DOI:
   https://doi.org/10.1016/j.physleta.2022.128457. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02447.VariationalFoundations

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Nonstandard Lagrangians for the Law of Inertia

Formalizes the standard Lagrangian, general nonstandard Lagrangian, energy functions, and the
two nonstandard Lagrangian families for Newton's law of inertia ($\ddot{x} = 0$) from Section 2
(with explicit inertia forms in Section 4) of Segovia, Vestal, and Musielak (`arXiv:2202.02447`).

## Main declarations

* `Papers.arxiv_2202_02447.standardInertiaLagrangian`: the standard Lagrangian
  $L_s(t, (q, v)) = v^2 / 2$, with `*_def`, `*_apply`, partial derivatives,
  `energyFunction_standardInertiaLagrangian`, `eulerLagrange_standardInertiaLagrangian`,
  `eulerLagrange_standardInertiaLagrangian_eq_zero_iff`,
  `hasDerivAt_energyFunction_standardInertiaLagrangian`, and
  `hasDerivAt_energyFunction_standardInertiaLagrangian_iff`.
* `Papers.arxiv_2202_02447.nslDenom`,
  `Papers.arxiv_2202_02447.generalNSL`,
  `Papers.arxiv_2202_02447.generalNSLEnergy`: the general nonstandard Lagrangian
  $L_{ns}(t, (q, v)) = (g_1(t) v + g_2(t) q + g_3(t))^{-1}$ and its Jacobi energy function, with
  `*_def`, `*_apply`, partial derivatives, `energyFunction_generalNSL`, `eulerLagrange_generalNSL`,
  `hasDerivAt_energyFunction_generalNSL_iff`, and `hasDerivAt_generalNSLEnergy_iff`.
* `Papers.arxiv_2202_02447.inertiaFactor`,
  `Papers.arxiv_2202_02447.firstNSLDenom`,
  `Papers.arxiv_2202_02447.firstNSL`,
  `Papers.arxiv_2202_02447.secondNSL`: the first and second nonstandard Lagrangians for
  the law of inertia, with `*_def`, `*_apply`, `firstNSL_eq_generalNSL`, `secondNSL_eq_generalNSL`,
  `eulerLagrange_firstNSL`, `eulerLagrange_firstNSL_eq_zero_iff`, `eulerLagrange_secondNSL`,
  `eulerLagrange_secondNSL_eq_zero_iff`, `energyFunction_firstNSL`, and
  `energyFunction_secondNSL`.
* `Papers.arxiv_2202_02447.exists_inertia_lagrangians_distinct_energies_witness`:
  concrete non-vacuity witness showing that all three Lagrangians share stationary trajectories
  along $x(t) = 2t + 1$ on $[0, 2]$ while assigning pairwise distinct energies at $t = 1$.

## Source correspondence

Formalizes Section 2 and the inertia Lagrangians from Section 4 of A. L. Segovia, L. C. Vestal,
and Z. E. Musielak, *Nonstandard Null Lagrangians and Gauge Functions and Dissipative Forces in
Dynamics*, Phys. Lett. A **453** (2022), 128457 (`arXiv:2202.02447v2`):
* Section 2: $L_s(\dot{x}) = \dot{x}^2/2$, $E_s = L_s$, and $\ddot{x} = 0$.
* Section 2, Eqs. (1)–(2): $L_{ns}$ and $E_{ns}$, and equivalence between
  $dE_{ns}/dt = -\partial L_{ns}/\partial t$ and the Euler–Lagrange equation.
* Section 2 and Section 4, Eqs. (10)–(11): the two nonstandard Lagrangian families for the law of
  inertia.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2202_02447

/-! ### Standard Lagrangian for the law of inertia -/

/-- The standard Lagrangian $L_s(\dot{x}) = \dot{x}^2 / 2$ for the law of inertia. -/
noncomputable def standardInertiaLagrangian : ℝ → ℝ × ℝ → ℝ :=
  fun _ pv ↦ pv.2 ^ 2 / 2

/-- Definitional unfolding of `standardInertiaLagrangian`. -/
theorem standardInertiaLagrangian_def :
    standardInertiaLagrangian = fun _ pv ↦ pv.2 ^ 2 / 2 :=
  rfl

/-- Evaluation lemma for `standardInertiaLagrangian`. -/
@[simp, grind =]
theorem standardInertiaLagrangian_apply (t : ℝ) (pv : ℝ × ℝ) :
    standardInertiaLagrangian t pv = pv.2 ^ 2 / 2 :=
  rfl

/-- The canonical momentum of `standardInertiaLagrangian` equals the velocity `v`. -/
theorem momentumDeriv_standardInertiaLagrangian (t q v : ℝ) :
    momentumDeriv standardInertiaLagrangian t q v = v := by
  rw [momentumDeriv_apply]
  have h : HasDerivAt (fun u : ℝ ↦ standardInertiaLagrangian t (q, u)) v v := by
    simpa only [standardInertiaLagrangian_apply] using
      ((hasDerivAt_pow 2 v).div_const 2).congr_deriv (by ring)
  exact h.deriv

/-- The generalized force of `standardInertiaLagrangian` vanishes identically. -/
theorem posDeriv_standardInertiaLagrangian (t q v : ℝ) :
    posDeriv standardInertiaLagrangian t q v = 0 := by
  rw [posDeriv_apply]
  simp only [standardInertiaLagrangian_apply, deriv_const]

/-- The partial time derivative of `standardInertiaLagrangian` vanishes identically. -/
theorem timeDeriv_standardInertiaLagrangian (t q v : ℝ) :
    timeDeriv standardInertiaLagrangian t q v = 0 := by
  rw [timeDeriv_apply]
  simp only [standardInertiaLagrangian_apply, deriv_const]

/-- The Jacobi energy function of `standardInertiaLagrangian` equals
`standardInertiaLagrangian` itself. -/
theorem energyFunction_standardInertiaLagrangian (t q v : ℝ) :
    energyFunction standardInertiaLagrangian t q v = standardInertiaLagrangian t (q, v) := by
  rw [energyFunction_apply, momentumDeriv_standardInertiaLagrangian,
    standardInertiaLagrangian_apply]
  ring

/-- The Euler–Lagrange expression of `standardInertiaLagrangian` along a curve `x` with
differentiable velocity at `t` equals `deriv (deriv x) t`. -/
theorem eulerLagrange_standardInertiaLagrangian {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ (deriv x) t) :
    eulerLagrange standardInertiaLagrangian x t = deriv (deriv x) t := by
  have hdt : deriv (fun s ↦ momentumDeriv standardInertiaLagrangian s (x s) (deriv x s)) t =
      deriv (deriv x) t :=
    (hx.hasDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      momentumDeriv_standardInertiaLagrangian s (x s) (deriv x s))).deriv
  rw [eulerLagrange_apply, hdt, posDeriv_standardInertiaLagrangian, sub_zero]

/-- Along a curve with differentiable velocity at `t`, the Euler–Lagrange expression of
`standardInertiaLagrangian` vanishes if and only if `deriv (deriv x) t = 0`. -/
theorem eulerLagrange_standardInertiaLagrangian_eq_zero_iff {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ (deriv x) t) :
    eulerLagrange standardInertiaLagrangian x t = 0 ↔ deriv (deriv x) t = 0 := by
  rw [eulerLagrange_standardInertiaLagrangian hx]

private lemma contDiffAt_standardInertiaLagrangian (t q v : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry standardInertiaLagrangian) (t, (q, v)) := by
  have huncurry : Function.uncurry standardInertiaLagrangian =
      fun z : ℝ × ℝ × ℝ ↦ z.2.2 ^ 2 / 2 := by
    funext z
    rfl
  rw [huncurry]
  fun_prop

/-- Along a `C²` curve `x` with `deriv (deriv x) t = 0`, the Jacobi energy function of
`standardInertiaLagrangian` has derivative `0` at `t`. -/
theorem hasDerivAt_energyFunction_standardInertiaLagrangian {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hddx : deriv (deriv x) t = 0) :
    HasDerivAt (fun s ↦ energyFunction standardInertiaLagrangian s (x s) (deriv x s)) 0 t := by
  have halong := hasDerivAt_energyFunction_along hx
    (contDiffAt_standardInertiaLagrangian t (x t) (deriv x t))
  have hdx : DifferentiableAt ℝ (deriv x) t :=
    (hx.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  refine halong.congr_deriv ?_
  rw [timeDeriv_standardInertiaLagrangian, eulerLagrange_standardInertiaLagrangian hdx, hddx]
  ring

/-- Along a `C²` curve `x` with nonzero velocity `deriv x t ≠ 0`, the energy balance
`dE_s/dt = -∂L_s/∂t` holds at `t` if and only if
`eulerLagrange standardInertiaLagrangian x t = 0`. -/
theorem hasDerivAt_energyFunction_standardInertiaLagrangian_iff {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hv : deriv x t ≠ 0) :
    HasDerivAt (fun s ↦ energyFunction standardInertiaLagrangian s (x s) (deriv x s))
        (-timeDeriv standardInertiaLagrangian t (x t) (deriv x t)) t ↔
      eulerLagrange standardInertiaLagrangian x t = 0 :=
  hasDerivAt_energyFunction_eq_neg_timeDeriv_iff hx
    (contDiffAt_standardInertiaLagrangian t (x t) (deriv x t)) hv

/-! ### General nonstandard Lagrangian, energy, and Euler–Lagrange equation -/

/-- The denominator $g_1(t) v + g_2(t) q + g_3(t)$ of the general nonstandard Lagrangian. -/
noncomputable def nslDenom (g₁ g₂ g₃ : ℝ → ℝ) (t q v : ℝ) : ℝ :=
  g₁ t * v + g₂ t * q + g₃ t

/-- Definitional unfolding of `nslDenom`. -/
theorem nslDenom_def (g₁ g₂ g₃ : ℝ → ℝ) :
    nslDenom g₁ g₂ g₃ = fun t q v ↦ g₁ t * v + g₂ t * q + g₃ t :=
  rfl

/-- Evaluation lemma for `nslDenom`. -/
@[simp, grind =]
theorem nslDenom_apply (g₁ g₂ g₃ : ℝ → ℝ) (t q v : ℝ) :
    nslDenom g₁ g₂ g₃ t q v = g₁ t * v + g₂ t * q + g₃ t :=
  rfl

/-- The general nonstandard Lagrangian
$L_{ns}(t, (q, v)) = (g_1(t) v + g_2(t) q + g_3(t))^{-1}$. -/
noncomputable def generalNSL (g₁ g₂ g₃ : ℝ → ℝ) : ℝ → ℝ × ℝ → ℝ :=
  fun t pv ↦ 1 / nslDenom g₁ g₂ g₃ t pv.1 pv.2

/-- Definitional unfolding of `generalNSL`. -/
theorem generalNSL_def (g₁ g₂ g₃ : ℝ → ℝ) :
    generalNSL g₁ g₂ g₃ = fun t pv ↦ 1 / nslDenom g₁ g₂ g₃ t pv.1 pv.2 :=
  rfl

/-- Evaluation lemma for `generalNSL`. -/
@[simp, grind =]
theorem generalNSL_apply (g₁ g₂ g₃ : ℝ → ℝ) (t : ℝ) (pv : ℝ × ℝ) :
    generalNSL g₁ g₂ g₃ t pv = 1 / nslDenom g₁ g₂ g₃ t pv.1 pv.2 :=
  rfl

/-- The Jacobi energy function
$E_{ns}(t, q, v) = -(1 + g_1(t) v \, L_{ns}(t, (q, v))) \, L_{ns}(t, (q, v))$
of the general nonstandard Lagrangian. -/
noncomputable def generalNSLEnergy (g₁ g₂ g₃ : ℝ → ℝ) (t q v : ℝ) : ℝ :=
  -(1 + g₁ t * v * generalNSL g₁ g₂ g₃ t (q, v)) * generalNSL g₁ g₂ g₃ t (q, v)

/-- Definitional unfolding of `generalNSLEnergy`. -/
theorem generalNSLEnergy_def (g₁ g₂ g₃ : ℝ → ℝ) :
    generalNSLEnergy g₁ g₂ g₃ = fun t q v ↦
      -(1 + g₁ t * v * generalNSL g₁ g₂ g₃ t (q, v)) * generalNSL g₁ g₂ g₃ t (q, v) :=
  rfl

/-- Evaluation lemma for `generalNSLEnergy`. -/
@[simp, grind =]
theorem generalNSLEnergy_apply (g₁ g₂ g₃ : ℝ → ℝ) (t q v : ℝ) :
    generalNSLEnergy g₁ g₂ g₃ t q v =
      -(1 + g₁ t * v * generalNSL g₁ g₂ g₃ t (q, v)) * generalNSL g₁ g₂ g₃ t (q, v) :=
  rfl

private lemma deriv_one_div_of_hasDerivAt {f : ℝ → ℝ} {x f' : ℝ}
    (hf : HasDerivAt f f' x) (hfx : f x ≠ 0) :
    deriv (fun u ↦ 1 / f u) x = -f' / f x ^ 2 := by
  have h : HasDerivAt (fun u ↦ 1 / f u) (-f' / f x ^ 2) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_div hf hfx).congr_deriv (by ring)
  exact h.deriv

/-- Where `nslDenom g₁ g₂ g₃ t q v ≠ 0`, the canonical momentum of `generalNSL g₁ g₂ g₃` equals
`-g₁ t / nslDenom g₁ g₂ g₃ t q v ^ 2`. -/
theorem momentumDeriv_generalNSL {g₁ g₂ g₃ : ℝ → ℝ} {t q v : ℝ}
    (hD : nslDenom g₁ g₂ g₃ t q v ≠ 0) :
    momentumDeriv (generalNSL g₁ g₂ g₃) t q v = -g₁ t / nslDenom g₁ g₂ g₃ t q v ^ 2 := by
  rw [momentumDeriv_apply]
  have hden : HasDerivAt (fun u ↦ nslDenom g₁ g₂ g₃ t q u) (g₁ t) v := by
    have hraw := (((hasDerivAt_id' v).const_mul (g₁ t)).add_const (g₂ t * q)).add_const (g₃ t)
    exact hraw.congr_deriv (by ring)
  simpa only [generalNSL_apply] using deriv_one_div_of_hasDerivAt hden hD

/-- Where `nslDenom g₁ g₂ g₃ t q v ≠ 0`, the generalized force of `generalNSL g₁ g₂ g₃` equals
`-g₂ t / nslDenom g₁ g₂ g₃ t q v ^ 2`. -/
theorem posDeriv_generalNSL {g₁ g₂ g₃ : ℝ → ℝ} {t q v : ℝ}
    (hD : nslDenom g₁ g₂ g₃ t q v ≠ 0) :
    posDeriv (generalNSL g₁ g₂ g₃) t q v = -g₂ t / nslDenom g₁ g₂ g₃ t q v ^ 2 := by
  rw [posDeriv_apply]
  have hden : HasDerivAt (fun y ↦ nslDenom g₁ g₂ g₃ t y v) (g₂ t) q := by
    have hraw :=
      (((hasDerivAt_id' q).const_mul (g₂ t)).const_add (g₁ t * v)).add_const (g₃ t)
    exact hraw.congr_deriv (by ring)
  simpa only [generalNSL_apply] using deriv_one_div_of_hasDerivAt hden hD

/-- Where `g₁`, `g₂`, and `g₃` are differentiable at `t` and `nslDenom g₁ g₂ g₃ t q v ≠ 0`, the
partial time derivative of `generalNSL g₁ g₂ g₃` equals
`-(deriv g₁ t * v + deriv g₂ t * q + deriv g₃ t) / nslDenom g₁ g₂ g₃ t q v ^ 2`. -/
theorem timeDeriv_generalNSL {g₁ g₂ g₃ : ℝ → ℝ} {t q v : ℝ}
    (hg₁ : DifferentiableAt ℝ g₁ t) (hg₂ : DifferentiableAt ℝ g₂ t)
    (hg₃ : DifferentiableAt ℝ g₃ t) (hD : nslDenom g₁ g₂ g₃ t q v ≠ 0) :
    timeDeriv (generalNSL g₁ g₂ g₃) t q v =
      -(deriv g₁ t * v + deriv g₂ t * q + deriv g₃ t) / nslDenom g₁ g₂ g₃ t q v ^ 2 := by
  rw [timeDeriv_apply]
  have hden : HasDerivAt (fun s ↦ nslDenom g₁ g₂ g₃ s q v)
      (deriv g₁ t * v + deriv g₂ t * q + deriv g₃ t) t :=
    ((hg₁.hasDerivAt.mul_const v).fun_add (hg₂.hasDerivAt.mul_const q)).fun_add hg₃.hasDerivAt
  simpa only [generalNSL_apply] using deriv_one_div_of_hasDerivAt hden hD

/-- Where `nslDenom g₁ g₂ g₃ t q v ≠ 0`, the Jacobi energy function of `generalNSL g₁ g₂ g₃`
equals `generalNSLEnergy g₁ g₂ g₃ t q v`. -/
theorem energyFunction_generalNSL {g₁ g₂ g₃ : ℝ → ℝ} {t q v : ℝ}
    (hD : nslDenom g₁ g₂ g₃ t q v ≠ 0) :
    energyFunction (generalNSL g₁ g₂ g₃) t q v = generalNSLEnergy g₁ g₂ g₃ t q v := by
  rw [energyFunction_apply, momentumDeriv_generalNSL hD, generalNSLEnergy_apply,
    generalNSL_apply]
  field_simp [hD]
  ring

/-- Explicit formula for the Euler–Lagrange expression of `generalNSL g₁ g₂ g₃` along a curve `x`
when `g₁`, `g₂`, `g₃`, `x`, and `deriv x` are differentiable at `t` and
`nslDenom g₁ g₂ g₃ t (x t) (deriv x t) ≠ 0`. -/
theorem eulerLagrange_generalNSL {g₁ g₂ g₃ x : ℝ → ℝ} {t : ℝ}
    (hg₁ : DifferentiableAt ℝ g₁ t) (hg₂ : DifferentiableAt ℝ g₂ t)
    (hg₃ : DifferentiableAt ℝ g₃ t) (hx : DifferentiableAt ℝ x t)
    (hdx : DifferentiableAt ℝ (deriv x) t) (hD : nslDenom g₁ g₂ g₃ t (x t) (deriv x t) ≠ 0) :
    eulerLagrange (generalNSL g₁ g₂ g₃) x t =
      (2 * g₁ t ^ 2 * deriv (deriv x) t +
        (g₁ t * deriv g₁ t + 3 * g₁ t * g₂ t) * deriv x t +
        (2 * g₁ t * deriv g₂ t - deriv g₁ t * g₂ t + g₂ t ^ 2) * x t +
        (2 * g₁ t * deriv g₃ t - deriv g₁ t * g₃ t + g₂ t * g₃ t)) /
        nslDenom g₁ g₂ g₃ t (x t) (deriv x t) ^ 3 := by
  let D : ℝ → ℝ := fun s ↦ nslDenom g₁ g₂ g₃ s (x s) (deriv x s)
  have hD_deriv : HasDerivAt D
      (deriv g₁ t * deriv x t + g₁ t * deriv (deriv x) t +
        (deriv g₂ t * x t + g₂ t * deriv x t) + deriv g₃ t) t := by
    have h1 : HasDerivAt (fun s ↦ g₁ s * deriv x s)
        (deriv g₁ t * deriv x t + g₁ t * deriv (deriv x) t) t :=
      hg₁.hasDerivAt.fun_mul hdx.hasDerivAt
    have h2 : HasDerivAt (fun s ↦ g₂ s * x s) (deriv g₂ t * x t + g₂ t * deriv x t) t :=
      hg₂.hasDerivAt.fun_mul hx.hasDerivAt
    exact (h1.fun_add h2).fun_add hg₃.hasDerivAt
  have hD_ne : ∀ᶠ s in 𝓝 t, D s ≠ 0 := hD_deriv.continuousAt.eventually_ne hD
  have hmom_eq : (fun s ↦ momentumDeriv (generalNSL g₁ g₂ g₃) s (x s) (deriv x s)) =ᶠ[𝓝 t]
      fun s ↦ -g₁ s / D s ^ 2 := by
    filter_upwards [hD_ne] with s hs
    exact momentumDeriv_generalNSL hs
  have hD2_deriv : HasDerivAt (fun s ↦ D s ^ 2)
      (2 * D t ^ 1 * (deriv g₁ t * deriv x t + g₁ t * deriv (deriv x) t +
        (deriv g₂ t * x t + g₂ t * deriv x t) + deriv g₃ t)) t :=
    hD_deriv.pow 2
  have hquot : HasDerivAt (fun s ↦ -g₁ s / D s ^ 2)
      ((-deriv g₁ t * D t ^ 2 - (-g₁ t) * (2 * D t ^ 1 *
        (deriv g₁ t * deriv x t + g₁ t * deriv (deriv x) t +
          (deriv g₂ t * x t + g₂ t * deriv x t) + deriv g₃ t))) / (D t ^ 2) ^ 2) t :=
    hg₁.hasDerivAt.fun_neg.fun_div hD2_deriv (pow_ne_zero 2 hD)
  have hmom_deriv : deriv (fun s ↦ momentumDeriv (generalNSL g₁ g₂ g₃) s (x s) (deriv x s)) t =
      (-deriv g₁ t * D t ^ 2 + 2 * g₁ t * D t *
        (deriv g₁ t * deriv x t + g₁ t * deriv (deriv x) t +
          (deriv g₂ t * x t + g₂ t * deriv x t) + deriv g₃ t)) / D t ^ 4 := by
    rw [hmom_eq.deriv_eq, hquot.deriv]
    field_simp [hD]
    ring
  rw [eulerLagrange_apply, hmom_deriv, posDeriv_generalNSL hD]
  simp only [D, nslDenom_apply] at hD ⊢
  field_simp [hD]
  ring

private lemma contDiffAt_generalNSL {g₁ g₂ g₃ : ℝ → ℝ} {t q v : ℝ}
    (hg₁ : ContDiffAt ℝ 2 g₁ t) (hg₂ : ContDiffAt ℝ 2 g₂ t) (hg₃ : ContDiffAt ℝ 2 g₃ t)
    (hD : nslDenom g₁ g₂ g₃ t q v ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry (generalNSL g₁ g₂ g₃)) (t, (q, v)) := by
  have huncurry : Function.uncurry (generalNSL g₁ g₂ g₃) =
      fun z : ℝ × ℝ × ℝ ↦ (g₁ z.1 * z.2.2 + g₂ z.1 * z.2.1 + g₃ z.1)⁻¹ := by
    funext z
    simp only [Function.uncurry_def, generalNSL_apply, nslDenom_apply, one_div]
  rw [huncurry]
  have hden : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ g₁ z.1 * z.2.2 + g₂ z.1 * z.2.1 + g₃ z.1)
      (t, (q, v)) := by
    have h1 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ g₁ z.1) (t, (q, v)) :=
      hg₁.comp _ contDiffAt_fst
    have h2 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ g₂ z.1) (t, (q, v)) :=
      hg₂.comp _ contDiffAt_fst
    have h3 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ g₃ z.1) (t, (q, v)) :=
      hg₃.comp _ contDiffAt_fst
    exact ((h1.mul contDiffAt_snd.snd).add (h2.mul contDiffAt_snd.fst)).add h3
  exact hden.inv hD

/-- Along a `C²` curve `x` with nonzero velocity at `t`, for `C²` coefficient functions
`g₁`, `g₂`, `g₃` and nonvanishing `nslDenom`, the energy balance
`dE/dt = -timeDeriv (generalNSL g₁ g₂ g₃)` holds at `t` if and only if the Euler–Lagrange
expression of `generalNSL g₁ g₂ g₃` vanishes at `t`. -/
theorem hasDerivAt_energyFunction_generalNSL_iff {g₁ g₂ g₃ x : ℝ → ℝ} {t : ℝ}
    (hg₁ : ContDiffAt ℝ 2 g₁ t) (hg₂ : ContDiffAt ℝ 2 g₂ t) (hg₃ : ContDiffAt ℝ 2 g₃ t)
    (hx : ContDiffAt ℝ 2 x t) (hD : nslDenom g₁ g₂ g₃ t (x t) (deriv x t) ≠ 0)
    (hv : deriv x t ≠ 0) :
    HasDerivAt (fun s ↦ energyFunction (generalNSL g₁ g₂ g₃) s (x s) (deriv x s))
        (-timeDeriv (generalNSL g₁ g₂ g₃) t (x t) (deriv x t)) t ↔
      eulerLagrange (generalNSL g₁ g₂ g₃) x t = 0 :=
  hasDerivAt_energyFunction_eq_neg_timeDeriv_iff hx (contDiffAt_generalNSL hg₁ hg₂ hg₃ hD) hv

/-- Along a `C²` curve `x` with nonzero velocity at `t`, for `C²` coefficient functions
`g₁`, `g₂`, `g₃` and nonvanishing `nslDenom`, the explicit energy function `generalNSLEnergy`
satisfies `dE_{ns}/dt = -timeDeriv (generalNSL g₁ g₂ g₃)` at `t` if and only if
`eulerLagrange (generalNSL g₁ g₂ g₃) x t = 0`. -/
theorem hasDerivAt_generalNSLEnergy_iff {g₁ g₂ g₃ x : ℝ → ℝ} {t : ℝ}
    (hg₁ : ContDiffAt ℝ 2 g₁ t) (hg₂ : ContDiffAt ℝ 2 g₂ t) (hg₃ : ContDiffAt ℝ 2 g₃ t)
    (hx : ContDiffAt ℝ 2 x t) (hD : nslDenom g₁ g₂ g₃ t (x t) (deriv x t) ≠ 0)
    (hv : deriv x t ≠ 0) :
    HasDerivAt (fun s ↦ generalNSLEnergy g₁ g₂ g₃ s (x s) (deriv x s))
        (-timeDeriv (generalNSL g₁ g₂ g₃) t (x t) (deriv x t)) t ↔
      eulerLagrange (generalNSL g₁ g₂ g₃) x t = 0 := by
  have hcont : ContinuousAt (fun s ↦ nslDenom g₁ g₂ g₃ s (x s) (deriv x s)) t := by
    have hcd : ContinuousAt (fun s ↦ deriv x s) t := (hx.derivWithin (m := 1) le_rfl).continuousAt
    simp only [nslDenom_def]
    exact ((hg₁.continuousAt.mul hcd).add (hg₂.continuousAt.mul hx.continuousAt)).add
      hg₃.continuousAt
  have heq : (fun s ↦ generalNSLEnergy g₁ g₂ g₃ s (x s) (deriv x s)) =ᶠ[𝓝 t]
      fun s ↦ energyFunction (generalNSL g₁ g₂ g₃) s (x s) (deriv x s) := by
    filter_upwards [hcont.eventually_ne hD] with s hs
    exact (energyFunction_generalNSL hs).symm
  rw [← hasDerivAt_energyFunction_generalNSL_iff hg₁ hg₂ hg₃ hx hD hv]
  exact ⟨fun h ↦ h.congr_of_eventuallyEq heq.symm, fun h ↦ h.congr_of_eventuallyEq heq⟩

/-! ### First and second nonstandard Lagrangians for the law of inertia -/

/-- The linear time factor $f(t) = a_0 t + v_0$ in the first nonstandard Lagrangian for the law
of inertia. -/
noncomputable def inertiaFactor (a₀ v₀ t : ℝ) : ℝ :=
  a₀ * t + v₀

/-- Definitional unfolding of `inertiaFactor`. -/
theorem inertiaFactor_def (a₀ v₀ : ℝ) :
    inertiaFactor a₀ v₀ = fun t ↦ a₀ * t + v₀ :=
  rfl

/-- Evaluation lemma for `inertiaFactor`. -/
@[simp, grind =]
theorem inertiaFactor_apply (a₀ v₀ t : ℝ) :
    inertiaFactor a₀ v₀ t = a₀ * t + v₀ :=
  rfl

/-- The denominator $C_1 f(t)^2 (f(t) v - a_0 q + C_2)$ of the first nonstandard Lagrangian for
the law of inertia, where $f(t) = a_0 t + v_0$. -/
noncomputable def firstNSLDenom (C₁ C₂ a₀ v₀ t q v : ℝ) : ℝ :=
  C₁ * inertiaFactor a₀ v₀ t ^ 2 * (inertiaFactor a₀ v₀ t * v - a₀ * q + C₂)

/-- Definitional unfolding of `firstNSLDenom`. -/
theorem firstNSLDenom_def (C₁ C₂ a₀ v₀ : ℝ) :
    firstNSLDenom C₁ C₂ a₀ v₀ = fun t q v ↦
      C₁ * inertiaFactor a₀ v₀ t ^ 2 * (inertiaFactor a₀ v₀ t * v - a₀ * q + C₂) :=
  rfl

/-- Evaluation lemma for `firstNSLDenom`. -/
@[simp, grind =]
theorem firstNSLDenom_apply (C₁ C₂ a₀ v₀ t q v : ℝ) :
    firstNSLDenom C₁ C₂ a₀ v₀ t q v =
      C₁ * inertiaFactor a₀ v₀ t ^ 2 * (inertiaFactor a₀ v₀ t * v - a₀ * q + C₂) :=
  rfl

/-- The first nonstandard Lagrangian
$L_1(t, (q, v)) = (C_1 (a_0 t + v_0)^2 ((a_0 t + v_0) v - a_0 q + C_2))^{-1}$
for the law of inertia. -/
noncomputable def firstNSL (C₁ C₂ a₀ v₀ : ℝ) : ℝ → ℝ × ℝ → ℝ :=
  fun t pv ↦ 1 / firstNSLDenom C₁ C₂ a₀ v₀ t pv.1 pv.2

/-- Definitional unfolding of `firstNSL`. -/
theorem firstNSL_def (C₁ C₂ a₀ v₀ : ℝ) :
    firstNSL C₁ C₂ a₀ v₀ = fun t pv ↦ 1 / firstNSLDenom C₁ C₂ a₀ v₀ t pv.1 pv.2 :=
  rfl

/-- Evaluation lemma for `firstNSL`. -/
@[simp, grind =]
theorem firstNSL_apply (C₁ C₂ a₀ v₀ : ℝ) (t : ℝ) (pv : ℝ × ℝ) :
    firstNSL C₁ C₂ a₀ v₀ t pv = 1 / firstNSLDenom C₁ C₂ a₀ v₀ t pv.1 pv.2 :=
  rfl

/-- The second nonstandard Lagrangian $L_2(t, (q, v)) = (C_3 v)^{-1}$ for the law of inertia. -/
noncomputable def secondNSL (C₃ : ℝ) : ℝ → ℝ × ℝ → ℝ :=
  fun _ pv ↦ 1 / (C₃ * pv.2)

/-- Definitional unfolding of `secondNSL`. -/
theorem secondNSL_def (C₃ : ℝ) :
    secondNSL C₃ = fun _ pv ↦ 1 / (C₃ * pv.2) :=
  rfl

/-- Evaluation lemma for `secondNSL`. -/
@[simp, grind =]
theorem secondNSL_apply (C₃ : ℝ) (t : ℝ) (pv : ℝ × ℝ) :
    secondNSL C₃ t pv = 1 / (C₃ * pv.2) :=
  rfl

/-- `firstNSL C₁ C₂ a₀ v₀` equals `generalNSL` with
$g_1(t) = C_1 f(t)^3$, $g_2(t) = -C_1 a_0 f(t)^2$, and $g_3(t) = C_1 C_2 f(t)^2$. -/
theorem firstNSL_eq_generalNSL (C₁ C₂ a₀ v₀ : ℝ) :
    firstNSL C₁ C₂ a₀ v₀ =
      generalNSL (fun t ↦ C₁ * inertiaFactor a₀ v₀ t ^ 3)
        (fun t ↦ -C₁ * a₀ * inertiaFactor a₀ v₀ t ^ 2)
        (fun t ↦ C₁ * C₂ * inertiaFactor a₀ v₀ t ^ 2) := by
  funext t pv
  simp only [firstNSL_apply, generalNSL_apply, firstNSLDenom_apply, nslDenom_apply]
  congr 1
  ring

/-- `secondNSL C₃` equals `generalNSL` with $g_1(t) = C_3$, $g_2(t) = 0$, and $g_3(t) = 0$. -/
theorem secondNSL_eq_generalNSL (C₃ : ℝ) :
    secondNSL C₃ = generalNSL (fun _ ↦ C₃) (fun _ ↦ 0) (fun _ ↦ 0) := by
  funext t pv
  simp only [secondNSL_apply, generalNSL_apply, nslDenom_apply]
  congr 1
  ring

/-- Explicit formula for the Euler–Lagrange expression of `firstNSL C₁ C₂ a₀ v₀` along a curve
`x` at time `t`, assuming `x` and `deriv x` are differentiable at `t` and the denominator factors
are nonzero. -/
theorem eulerLagrange_firstNSL {C₁ C₂ a₀ v₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hdx : DifferentiableAt ℝ (deriv x) t)
    (hC₁ : C₁ ≠ 0) (hf : inertiaFactor a₀ v₀ t ≠ 0)
    (hlin : inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂ ≠ 0) :
    eulerLagrange (firstNSL C₁ C₂ a₀ v₀) x t =
      2 * deriv (deriv x) t / (C₁ * (inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂) ^ 3) := by
  rw [firstNSL_eq_generalNSL]
  have hf_deriv : HasDerivAt (inertiaFactor a₀ v₀) a₀ t := by
    have hraw := ((hasDerivAt_id' t).const_mul a₀).add_const v₀
    exact hraw.congr_deriv (by ring)
  have hg₁ : HasDerivAt (fun s ↦ C₁ * inertiaFactor a₀ v₀ s ^ 3)
      (3 * C₁ * a₀ * inertiaFactor a₀ v₀ t ^ 2) t :=
    ((hf_deriv.pow 3).const_mul C₁).congr_deriv (by ring)
  have hg₂ : HasDerivAt (fun s ↦ -C₁ * a₀ * inertiaFactor a₀ v₀ s ^ 2)
      (-2 * C₁ * a₀ ^ 2 * inertiaFactor a₀ v₀ t) t :=
    ((hf_deriv.pow 2).const_mul (-C₁ * a₀)).congr_deriv (by ring)
  have hg₃ : HasDerivAt (fun s ↦ C₁ * C₂ * inertiaFactor a₀ v₀ s ^ 2)
      (2 * C₁ * C₂ * a₀ * inertiaFactor a₀ v₀ t) t :=
    ((hf_deriv.pow 2).const_mul (C₁ * C₂)).congr_deriv (by ring)
  have hD_eq : nslDenom (fun s ↦ C₁ * inertiaFactor a₀ v₀ s ^ 3)
      (fun s ↦ -C₁ * a₀ * inertiaFactor a₀ v₀ s ^ 2)
      (fun s ↦ C₁ * C₂ * inertiaFactor a₀ v₀ s ^ 2) t (x t) (deriv x t) =
      C₁ * inertiaFactor a₀ v₀ t ^ 2 *
        (inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂) := by
    simp only [nslDenom_apply]
    ring
  have hD : nslDenom (fun s ↦ C₁ * inertiaFactor a₀ v₀ s ^ 3)
      (fun s ↦ -C₁ * a₀ * inertiaFactor a₀ v₀ s ^ 2)
      (fun s ↦ C₁ * C₂ * inertiaFactor a₀ v₀ s ^ 2) t (x t) (deriv x t) ≠ 0 := by
    rw [hD_eq]
    exact mul_ne_zero (mul_ne_zero hC₁ (pow_ne_zero 2 hf)) hlin
  rw [eulerLagrange_generalNSL hg₁.differentiableAt hg₂.differentiableAt hg₃.differentiableAt
    hx hdx hD, hg₁.deriv, hg₂.deriv, hg₃.deriv, hD_eq]
  field_simp [hC₁, hf, hlin]
  ring

/-- Under the nonvanishing hypotheses of `eulerLagrange_firstNSL`, the Euler–Lagrange expression
of `firstNSL C₁ C₂ a₀ v₀` vanishes at `t` if and only if `deriv (deriv x) t = 0`. -/
theorem eulerLagrange_firstNSL_eq_zero_iff {C₁ C₂ a₀ v₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hdx : DifferentiableAt ℝ (deriv x) t)
    (hC₁ : C₁ ≠ 0) (hf : inertiaFactor a₀ v₀ t ≠ 0)
    (hlin : inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂ ≠ 0) :
    eulerLagrange (firstNSL C₁ C₂ a₀ v₀) x t = 0 ↔ deriv (deriv x) t = 0 := by
  rw [eulerLagrange_firstNSL hx hdx hC₁ hf hlin, div_eq_zero_iff]
  have hden : C₁ * (inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂) ^ 3 ≠ 0 :=
    mul_ne_zero hC₁ (pow_ne_zero 3 hlin)
  simp only [hden, or_false, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]

/-- Explicit formula for the Euler–Lagrange expression of `secondNSL C₃` along a curve `x` at
time `t`, assuming `x` and `deriv x` are differentiable at `t`, `C₃ ≠ 0`, and `deriv x t ≠ 0`. -/
theorem eulerLagrange_secondNSL {C₃ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hdx : DifferentiableAt ℝ (deriv x) t)
    (hC₃ : C₃ ≠ 0) (hv : deriv x t ≠ 0) :
    eulerLagrange (secondNSL C₃) x t = 2 * deriv (deriv x) t / (C₃ * deriv x t ^ 3) := by
  rw [secondNSL_eq_generalNSL]
  have hD : nslDenom (fun _ ↦ C₃) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ))
      t (x t) (deriv x t) ≠ 0 := by
    simp only [nslDenom_apply, zero_mul, add_zero]
    exact mul_ne_zero hC₃ hv
  rw [eulerLagrange_generalNSL (differentiableAt_const C₃) (differentiableAt_const 0)
    (differentiableAt_const 0) hx hdx hD]
  simp only [nslDenom_apply, deriv_const]
  field_simp [hC₃, hv]
  ring

/-- Under `C₃ ≠ 0` and `deriv x t ≠ 0`, the Euler–Lagrange expression of `secondNSL C₃` vanishes
at `t` if and only if `deriv (deriv x) t = 0`. -/
theorem eulerLagrange_secondNSL_eq_zero_iff {C₃ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hdx : DifferentiableAt ℝ (deriv x) t)
    (hC₃ : C₃ ≠ 0) (hv : deriv x t ≠ 0) :
    eulerLagrange (secondNSL C₃) x t = 0 ↔ deriv (deriv x) t = 0 := by
  rw [eulerLagrange_secondNSL hx hdx hC₃ hv, div_eq_zero_iff]
  have hden : C₃ * deriv x t ^ 3 ≠ 0 := mul_ne_zero hC₃ (pow_ne_zero 3 hv)
  simp only [hden, or_false, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]

/-- Explicit rational formula for the Jacobi energy function of `firstNSL C₁ C₂ a₀ v₀` when all
denominator factors are nonzero. -/
theorem energyFunction_firstNSL {C₁ C₂ a₀ v₀ t q v : ℝ}
    (hC₁ : C₁ ≠ 0) (hf : inertiaFactor a₀ v₀ t ≠ 0)
    (hlin : inertiaFactor a₀ v₀ t * v - a₀ * q + C₂ ≠ 0) :
    energyFunction (firstNSL C₁ C₂ a₀ v₀) t q v =
      -((2 * inertiaFactor a₀ v₀ t * v - a₀ * q + C₂) /
        (C₁ * inertiaFactor a₀ v₀ t ^ 2 * (inertiaFactor a₀ v₀ t * v - a₀ * q + C₂) ^ 2)) := by
  rw [firstNSL_eq_generalNSL]
  have hD_eq : nslDenom (fun s ↦ C₁ * inertiaFactor a₀ v₀ s ^ 3)
      (fun s ↦ -C₁ * a₀ * inertiaFactor a₀ v₀ s ^ 2)
      (fun s ↦ C₁ * C₂ * inertiaFactor a₀ v₀ s ^ 2) t q v =
      C₁ * inertiaFactor a₀ v₀ t ^ 2 * (inertiaFactor a₀ v₀ t * v - a₀ * q + C₂) := by
    simp only [nslDenom_apply]
    ring
  have hD : nslDenom (fun s ↦ C₁ * inertiaFactor a₀ v₀ s ^ 3)
      (fun s ↦ -C₁ * a₀ * inertiaFactor a₀ v₀ s ^ 2)
      (fun s ↦ C₁ * C₂ * inertiaFactor a₀ v₀ s ^ 2) t q v ≠ 0 := by
    rw [hD_eq]
    exact mul_ne_zero (mul_ne_zero hC₁ (pow_ne_zero 2 hf)) hlin
  rw [energyFunction_generalNSL hD, generalNSLEnergy_apply, generalNSL_apply, hD_eq]
  field_simp [hC₁, hf, hlin]
  ring

/-- Explicit rational formula for the Jacobi energy function of `secondNSL C₃` when `C₃ ≠ 0` and
`v ≠ 0`. -/
theorem energyFunction_secondNSL {C₃ t q v : ℝ} (hC₃ : C₃ ≠ 0) (hv : v ≠ 0) :
    energyFunction (secondNSL C₃) t q v = -2 / (C₃ * v) := by
  rw [secondNSL_eq_generalNSL]
  have hD : nslDenom (fun _ ↦ C₃) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) t q v ≠ 0 := by
    simp only [nslDenom_apply, zero_mul, add_zero]
    exact mul_ne_zero hC₃ hv
  rw [energyFunction_generalNSL hD, generalNSLEnergy_apply, generalNSL_apply]
  simp only [nslDenom_apply]
  field_simp [hC₃, hv]
  ring

/-! ### Non-vacuity witness -/

/-- **Non-vacuity witness.** With $C_1 = 1$, $C_2 = 5$, $C_3 = 1$, $a_0 = 1$, $v_0 = 1$, and
$x(t) = 2t + 1$ on $[0, 2]$, all denominators remain nonzero on $[0, 2]$, all three Lagrangians
(`standardInertiaLagrangian`, `firstNSL`, and `secondNSL`) have vanishing Euler–Lagrange
expression and make `x` action-stationary of order `∞` on `[0, 2]`, while their energy functions
take pairwise distinct values at `t = 1`. -/
theorem exists_inertia_lagrangians_distinct_energies_witness :
    ∃ (C₁ C₂ C₃ a₀ v₀ : ℝ) (x : ℝ → ℝ),
      C₁ ≠ 0 ∧ C₃ ≠ 0 ∧ a₀ ≠ 0 ∧
      (∀ t ∈ uIcc (0 : ℝ) 2,
        firstNSLDenom C₁ C₂ a₀ v₀ t (x t) (deriv x t) ≠ 0 ∧ C₃ * deriv x t ≠ 0) ∧
      (∀ t ∈ uIcc (0 : ℝ) 2,
        eulerLagrange standardInertiaLagrangian x t = 0 ∧
        eulerLagrange (firstNSL C₁ C₂ a₀ v₀) x t = 0 ∧
        eulerLagrange (secondNSL C₃) x t = 0) ∧
      TauCeti.IsActionStationary ∞ standardInertiaLagrangian x 0 2 ∧
      TauCeti.IsActionStationary ∞ (firstNSL C₁ C₂ a₀ v₀) x 0 2 ∧
      TauCeti.IsActionStationary ∞ (secondNSL C₃) x 0 2 ∧
      energyFunction standardInertiaLagrangian 1 (x 1) (deriv x 1) ≠
        energyFunction (firstNSL C₁ C₂ a₀ v₀) 1 (x 1) (deriv x 1) ∧
      energyFunction standardInertiaLagrangian 1 (x 1) (deriv x 1) ≠
        energyFunction (secondNSL C₃) 1 (x 1) (deriv x 1) ∧
      energyFunction (firstNSL C₁ C₂ a₀ v₀) 1 (x 1) (deriv x 1) ≠
        energyFunction (secondNSL C₃) 1 (x 1) (deriv x 1) := by
  let x : ℝ → ℝ := fun t ↦ 2 * t + 1
  have hx_cd : ContDiff ℝ ∞ x := by
    dsimp [x]
    fun_prop
  have hx_deriv : ∀ t, deriv x t = 2 := fun t ↦ by
    have h : HasDerivAt x 2 t := by
      simpa only [x] using ((hasDerivAt_id' t).const_mul 2).add_const 1 |>.congr_deriv (by ring)
    exact h.deriv
  have hx_dderiv : ∀ t, deriv (deriv x) t = 0 := fun t ↦ by
    have hfun : deriv x = fun _ ↦ (2 : ℝ) := funext hx_deriv
    rw [hfun, deriv_const]
  have hx_diff : ∀ t, DifferentiableAt ℝ x t := fun t ↦ hx_cd.differentiable (by simp) t
  have hdx_diff : ∀ t, DifferentiableAt ℝ (deriv x) t := fun t ↦ by
    have hfun : deriv x = fun _ ↦ (2 : ℝ) := funext hx_deriv
    rw [hfun]
    exact differentiableAt_const 2
  have hf_ne : ∀ t ∈ uIcc (0 : ℝ) 2, inertiaFactor 1 1 t ≠ 0 := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [inertiaFactor_apply]
    linarith [ht.1]
  have hlin_ne : ∀ t ∈ uIcc (0 : ℝ) 2,
      inertiaFactor 1 1 t * deriv x t - 1 * x t + 5 ≠ 0 := by
    intro t _
    rw [inertiaFactor_apply, hx_deriv]
    dsimp [x]
    linarith
  have hEL_std : ∀ t ∈ uIcc (0 : ℝ) 2,
      eulerLagrange standardInertiaLagrangian x t = 0 := fun t _ ↦ by
    rw [eulerLagrange_standardInertiaLagrangian (hdx_diff t), hx_dderiv t]
  have hEL_first : ∀ t ∈ uIcc (0 : ℝ) 2,
      eulerLagrange (firstNSL 1 5 1 1) x t = 0 := fun t ht ↦ by
    rw [eulerLagrange_firstNSL (hx_diff t) (hdx_diff t) one_ne_zero (hf_ne t ht)
      (hlin_ne t ht), hx_dderiv t]
    ring
  have hEL_second : ∀ t ∈ uIcc (0 : ℝ) 2,
      eulerLagrange (secondNSL 1) x t = 0 := fun t _ ↦ by
    have hv : deriv x t ≠ 0 := by rw [hx_deriv]; norm_num
    rw [eulerLagrange_secondNSL (hx_diff t) (hdx_diff t) one_ne_zero hv, hx_dderiv t]
    ring
  refine ⟨1, 5, 1, 1, 1, x, one_ne_zero, one_ne_zero, one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, ?_⟩
    · rw [firstNSLDenom_apply]
      exact mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 2 (hf_ne t ht))) (hlin_ne t ht)
    · rw [hx_deriv]
      norm_num
  · intro t ht
    exact ⟨hEL_std t ht, hEL_first t ht, hEL_second t ht⟩
  · refine (isActionStationary_iff_eulerLagrange_eq_zero (n := ∞) (by simp) le_rfl
      (fun _ _ ↦ hx_cd.contDiffAt) (fun t _ ↦ ?_)).mpr fun t ht ↦
      hEL_std t (uIoo_subset_uIcc_self ht)
    have huncurry : Function.uncurry standardInertiaLagrangian =
        fun z : ℝ × ℝ × ℝ ↦ z.2.2 ^ 2 / 2 := by
      funext z
      rfl
    rw [huncurry]
    fun_prop
  · refine (isActionStationary_iff_eulerLagrange_eq_zero (n := ∞) (by simp) le_rfl
      (fun _ _ ↦ hx_cd.contDiffAt) (fun t ht ↦ ?_)).mpr fun t ht ↦
      hEL_first t (uIoo_subset_uIcc_self ht)
    rw [firstNSL_eq_generalNSL]
    have hg₁ : ContDiffAt ℝ 2 (fun s : ℝ ↦ (1 : ℝ) * inertiaFactor 1 1 s ^ 3) t := by
      simp only [inertiaFactor_def]
      fun_prop
    have hg₂ : ContDiffAt ℝ 2 (fun s : ℝ ↦ -(1 : ℝ) * 1 * inertiaFactor 1 1 s ^ 2) t := by
      simp only [inertiaFactor_def]
      fun_prop
    have hg₃ : ContDiffAt ℝ 2 (fun s : ℝ ↦ (1 : ℝ) * 5 * inertiaFactor 1 1 s ^ 2) t := by
      simp only [inertiaFactor_def]
      fun_prop
    have hD : nslDenom (fun s ↦ (1 : ℝ) * inertiaFactor 1 1 s ^ 3)
        (fun s ↦ -(1 : ℝ) * 1 * inertiaFactor 1 1 s ^ 2)
        (fun s ↦ (1 : ℝ) * 5 * inertiaFactor 1 1 s ^ 2) t (x t) (deriv x t) ≠ 0 := by
      have hEq : nslDenom (fun s ↦ (1 : ℝ) * inertiaFactor 1 1 s ^ 3)
          (fun s ↦ -(1 : ℝ) * 1 * inertiaFactor 1 1 s ^ 2)
          (fun s ↦ (1 : ℝ) * 5 * inertiaFactor 1 1 s ^ 2) t (x t) (deriv x t) =
          (1 : ℝ) * inertiaFactor 1 1 t ^ 2 *
            (inertiaFactor 1 1 t * deriv x t - 1 * x t + 5) := by
        simp only [nslDenom_apply]
        ring
      rw [hEq]
      exact mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 2 (hf_ne t ht))) (hlin_ne t ht)
    exact contDiffAt_generalNSL hg₁ hg₂ hg₃ hD
  · refine (isActionStationary_iff_eulerLagrange_eq_zero (n := ∞) (by simp) le_rfl
      (fun _ _ ↦ hx_cd.contDiffAt) (fun t _ ↦ ?_)).mpr fun t ht ↦
      hEL_second t (uIoo_subset_uIcc_self ht)
    rw [secondNSL_eq_generalNSL]
    have hD : nslDenom (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ))
        t (x t) (deriv x t) ≠ 0 := by
      simp only [nslDenom_apply, zero_mul, add_zero, hx_deriv]
      norm_num
    exact contDiffAt_generalNSL contDiffAt_const contDiffAt_const contDiffAt_const hD
  · have hf1 : inertiaFactor 1 1 1 ≠ 0 := by rw [inertiaFactor_apply]; norm_num
    have hlin1 : inertiaFactor 1 1 1 * deriv x 1 - 1 * x 1 + 5 ≠ 0 := by
      rw [inertiaFactor_apply, hx_deriv]
      dsimp [x]
      norm_num
    rw [energyFunction_standardInertiaLagrangian, energyFunction_firstNSL one_ne_zero hf1 hlin1]
    simp only [standardInertiaLagrangian_apply, inertiaFactor_apply, hx_deriv, x]
    norm_num
  · have hv1 : deriv x 1 ≠ 0 := by rw [hx_deriv]; norm_num
    rw [energyFunction_standardInertiaLagrangian, energyFunction_secondNSL one_ne_zero hv1]
    simp only [standardInertiaLagrangian_apply, hx_deriv]
    norm_num
  · have hf1 : inertiaFactor 1 1 1 ≠ 0 := by rw [inertiaFactor_apply]; norm_num
    have hlin1 : inertiaFactor 1 1 1 * deriv x 1 - 1 * x 1 + 5 ≠ 0 := by
      rw [inertiaFactor_apply, hx_deriv]
      dsimp [x]
      norm_num
    have hv1 : deriv x 1 ≠ 0 := by rw [hx_deriv]; norm_num
    rw [energyFunction_firstNSL one_ne_zero hf1 hlin1, energyFunction_secondNSL one_ne_zero hv1]
    simp only [inertiaFactor_apply, hx_deriv, x]
    norm_num

end Papers.arxiv_2202_02447
