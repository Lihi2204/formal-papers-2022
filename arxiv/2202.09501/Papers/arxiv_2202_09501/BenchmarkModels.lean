module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bian Li, Yi-An Ma, J. Nathan Kutz, Xiu
   Yang, "The Adaptive Spectral Koopman Method for Dynamical Systems", arXiv:2202.09501,
   https://arxiv.org/abs/2202.09501. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2202_09501.AdaptiveMethod

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Nonlinear ODE Benchmark Systems, Closed-Form Invariants, and Koopman Spectral Diagnostics

Formalization of the six nonlinear benchmark ODE systems (`d = 1, 2, 3`), collocation complexity,
finite-dimensional Koopman observable closure, conjugate eigenvalue multiplicity, real-system modal
specializations, and resonance/checkpoint diagnostics:
1. **Benchmark ODEs**: cosine (`arctan` trajectory), Lotka–Volterra (equilibria and logarithmic
   Hamiltonian conservation on `(0, ∞)²`), simple pendulum (`L = g ≠ 0` reduction, second-order
   equivalence, energy conservation), limit cycle (global unit-circle and punctured-plane
   closed-form
   solutions, plus an earlier-draft uncoupled `arcsin` counterexample), Kraichnan–Orszag (two
   quadratic invariants), and Lorenz (`ℤ₂` symmetry and constant divergence `-14`).
2. **Complexity & 2D RMS error**: `(N + 1)^d` grid cardinalities, checkpoint bounds along
   `askRunSteps`, and positive-definiteness of `rmsError2D`.
3. **Brunton–Lusch Koopman subspace**: `3 × 3` linear closure for `(x₁, x₂, x₁²)`, global semiflow
   and ODE solution for both `β = 2 α` and `β ≠ 2 α`, matrix-exponential evolution, non-resonant
   modal closed form, and resonant pure-exponential impossibility at `α = 1, β = 2`.
4. **Spectral & checkpoint diagnostics**: conjugate `charpoly` multiplicity, `[v, star v]`
   independence for `lam.im ≠ 0`, `im = 0` specializations for `askLocalGen1D`/`2D`/`3D`, and
   separation between `T - baseTime` and naive `T - τ_n` when no domain update occurs.

## Main declarations

* `Papers.arxiv_2202_09501.cosineModelField`, `Papers.arxiv_2202_09501.cosineModelSol`,
  `Papers.arxiv_2202_09501.hasDerivAt_cosineModelSol`,
  `Papers.arxiv_2202_09501.lotkaVolterraField`,
  `Papers.arxiv_2202_09501.lotkaVolterraHamiltonian`,
  `Papers.arxiv_2202_09501.hasDerivAt_lotkaVolterraHamiltonian_eq_zero`,
  `Papers.arxiv_2202_09501.pendulumParamField`, `Papers.arxiv_2202_09501.simplePendulumField`,
  `Papers.arxiv_2202_09501.simplePendulumEnergy`,
  `Papers.arxiv_2202_09501.hasDerivAt_simplePendulumEnergy_eq_zero`.
* `Papers.arxiv_2202_09501.limitCycleField`, `Papers.arxiv_2202_09501.limitCycleSourceFormula`,
  `Papers.arxiv_2202_09501.not_hasDerivAt_limitCycleSourceFormula_paper_init`,
  `Papers.arxiv_2202_09501.limitCycleUnitSol`, `Papers.arxiv_2202_09501.limitCyclePolarSol`,
  `Papers.arxiv_2202_09501.hasDerivAt_limitCyclePolarSol`,
  `Papers.arxiv_2202_09501.kraichnanOrszagField`,
  `Papers.arxiv_2202_09501.hasDerivAt_kraichnanOrszagDiffSq_eq_zero`,
  `Papers.arxiv_2202_09501.hasDerivAt_kraichnanOrszagEnergy_eq_zero`,
  `Papers.arxiv_2202_09501.lorenzField`, `Papers.arxiv_2202_09501.lorenzField_z2_symm`,
  `Papers.arxiv_2202_09501.sum_deriv_lorenzField`.
* `Papers.arxiv_2202_09501.askCollocCount`, `Papers.arxiv_2202_09501.askFuncEvalCount`,
  `Papers.arxiv_2202_09501.askFuncEvalCount_decompCount_bounds`,
  `Papers.arxiv_2202_09501.rmsError2D`, `Papers.arxiv_2202_09501.bruntonLuschField`,
  `Papers.arxiv_2202_09501.bruntonLuschObs`, `Papers.arxiv_2202_09501.bruntonLuschMat`,
  `Papers.arxiv_2202_09501.bruntonLuschFlow`,
  `Papers.arxiv_2202_09501.bruntonLuschObs_flow_eq_exp_mulVec`,
  `Papers.arxiv_2202_09501.not_exists_exp_modal_bruntonLusch_resonant`.
* `Papers.arxiv_2202_09501.rootMultiplicity_charpoly_star_of_real`,
  `Papers.arxiv_2202_09501.linearIndependent_conj_eigenvector_of_im_ne_zero`,
  `Papers.arxiv_2202_09501.askLocalGen1D_singleEval_im_eq_zero`,
  `Papers.arxiv_2202_09501.askLocalGen2D_vecEval_im_eq_zero`,
  `Papers.arxiv_2202_09501.askLocalGen3D_vecEval_im_eq_zero`,
  `Papers.arxiv_2202_09501.askRun1D_vs_naive_prev_checkpoint_erratum`.

## Source correspondence

* `numeric_1.tex` (Section 4):
  - Section 4.1.1 (Cosine model): `cosineModelField`, `cosineModelSol`,
    `cosineModelSol_zero`, `cosineModelSol_pi_div_four`, `cosineModelSol_mem_Ioo`,
    `hasDerivAt_cosineModelSol`.
  - Section 4.1.2 (Lotka–Volterra model): `lotkaVolterraField`, `lotkaVolterraHamiltonian`,
    `lotkaVolterraField_zero`, `lotkaVolterraField_equilibrium`,
    `hasDerivAt_lotkaVolterraHamiltonian_eq_zero`.
  - Section 4.1.3 (Simple pendulum): `pendulumParamField`, `simplePendulumField`,
    `pendulumParamField_self`, `pendulumParamField_ode_iff`, `simplePendulumEnergy`,
    `hasDerivAt_simplePendulumEnergy_eq_zero`.
  - Section 4.1.4 (Limit cycle): `limitCycleField`, `limitCycleSourceFormula`,
    `not_hasDerivAt_limitCycleSourceFormula_paper_init`, `limitCycleUnitSol`,
    `hasDerivAt_limitCycleUnitSol`, `limitCycleUnitSol_paper_init`, `limitCyclePolarSol`,
    `hasDerivAt_limitCyclePolarSol`.
  - Section 4.1.5 (Kraichnan–Orszag model) & Section 4.1.6 (Lorenz attractor):
    `kraichnanOrszagField`, `kraichnanOrszagDiffSq`, `kraichnanOrszagEnergy`,
    `hasDerivAt_kraichnanOrszagDiffSq_eq_zero`, `hasDerivAt_kraichnanOrszagEnergy_eq_zero`,
    `lorenzField`, `lorenzField_z2_symm`, `sum_deriv_lorenzField`.
  - Section 4.2 (Computational complexity): `askCollocCount`, `askFuncEvalCount`,
    `card_fin_eq_askCollocCount_one`, `card_prod2D_eq_askCollocCount_two`,
    `card_prod3D_eq_askCollocCount_three`, `askFuncEvalCount_decompCount_bounds`, `rmsError2D`,
    `rmsError2D_nonneg`, `rmsError2D_eq_zero_iff`.
* `append.tex` (Appendix A):
  `bruntonLuschField`, `bruntonLuschObs`, `bruntonLuschMat`, `hasDerivAt_bruntonLuschObs`,
  `bruntonLuschFlow`, `isSemiflow_bruntonLuschFlow`, `hasDerivAt_bruntonLuschFlow`,
  `bruntonLuschObs_flow_eq_exp_mulVec`, `bruntonLuschObs_flow_ones_of_ne`,
  `bruntonLuschFlow_ones_of_ne`, `not_exists_exp_modal_bruntonLusch_resonant`.
* `method.tex` (Section 3.5, Lemma 3.1 & Theorem 3.2; Section 3.6, Algorithm 1):
  `rootMultiplicity_charpoly_star_of_real`, `linearIndependent_conj_eigenvector_of_im_ne_zero`,
  `askLocalGen1D_singleEval_im_eq_zero`, `askLocalGen2D_vecEval_im_eq_zero`,
  `askLocalGen3D_vecEval_im_eq_zero`, `askRun1D_vs_naive_prev_checkpoint_erratum`.
-/

@[expose] public section

namespace Papers.arxiv_2202_09501

open Dynamics.Semigroup
open scoped ComplexConjugate Matrix Polynomial

/-! ### 1. Cosine Nonlinear Benchmark System -/

section CosineModel
/-- Scalar vector field `f(x) = -(1 / 2) cos²(x)` of the one-dimensional cosine ODE. -/
noncomputable def cosineModelField (x : ℝ) : ℝ := -(1 / 2 : ℝ) * (Real.cos x) ^ 2
theorem cosineModelField_def : cosineModelField = fun x ↦ -(1 / 2 : ℝ) * (Real.cos x) ^ 2 := rfl
@[simp, grind =] theorem cosineModelField_apply (x : ℝ) :
    cosineModelField x = -(1 / 2 : ℝ) * (Real.cos x) ^ 2 := rfl
/-- Closed-form trajectory `x(t) = arctan(-(1 / 2) t + tan x₀)` of the cosine ODE. -/
noncomputable def cosineModelSol (x₀ t : ℝ) : ℝ := Real.arctan (-(1 / 2 : ℝ) * t + Real.tan x₀)
theorem cosineModelSol_def (x₀ : ℝ) :
    cosineModelSol x₀ = fun t ↦ Real.arctan (-(1 / 2 : ℝ) * t + Real.tan x₀) := rfl
@[simp, grind =] theorem cosineModelSol_apply (x₀ t : ℝ) :
    cosineModelSol x₀ t = Real.arctan (-(1 / 2 : ℝ) * t + Real.tan x₀) := rfl
/-- For initial state `x₀ ∈ (-π / 2, π / 2)`, `cosineModelSol x₀ 0` equals `x₀`. -/
theorem cosineModelSol_zero {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    cosineModelSol x₀ 0 = x₀ := by simp [cosineModelSol_apply, Real.arctan_tan hx₀.1 hx₀.2]
/-- At initial state `x₀ = π / 4`, `cosineModelSol (π / 4) 0 = π / 4`. -/
theorem cosineModelSol_pi_div_four : cosineModelSol (Real.pi / 4) 0 = Real.pi / 4 :=
  cosineModelSol_zero ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
/-- Every value of `cosineModelSol x₀ t` lies strictly inside `(-π / 2, π / 2)`. -/
theorem cosineModelSol_mem_Ioo (x₀ t : ℝ) :
    cosineModelSol x₀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
/-- For all `x₀, t ∈ ℝ`, `s ↦ cosineModelSol x₀ s` satisfies `x'(t) = cosineModelField (x(t))`. -/
theorem hasDerivAt_cosineModelSol (x₀ t : ℝ) :
    HasDerivAt (cosineModelSol x₀) (cosineModelField (cosineModelSol x₀ t)) t := by
  let u : ℝ := -(1 / 2 : ℝ) * t + Real.tan x₀
  have hu : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * s + Real.tan x₀) (-(1 / 2 : ℝ)) t :=
    (((hasDerivAt_id' t).const_mul (-(1 / 2 : ℝ))).add_const (Real.tan x₀)).congr_deriv (by ring)
  have hcos_sq : (Real.cos (Real.arctan u)) ^ 2 = 1 / (1 + u ^ 2) := by
    rw [Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity)]
  refine ((Real.hasDerivAt_arctan u).comp t hu).congr_deriv ?_
  simp only [cosineModelField_apply, cosineModelSol_apply, u, hcos_sq]; ring
end CosineModel

/-! ### 2. Lotka–Volterra Predator–Prey System -/

section LotkaVolterra
/-- Planar Lotka–Volterra vector field `(1.1 x₁ - 0.4 x₁ x₂, 0.1 x₁ x₂ - 0.4 x₂)`. -/
noncomputable def lotkaVolterraField (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1.1 * x 0 - 0.4 * x 0 * x 1, 0.1 * x 0 * x 1 - 0.4 * x 1]
theorem lotkaVolterraField_def (x : Fin 2 → ℝ) :
    lotkaVolterraField x = ![1.1 * x 0 - 0.4 * x 0 * x 1, 0.1 * x 0 * x 1 - 0.4 * x 1] := rfl
@[simp, grind =] theorem lotkaVolterraField_apply_zero (x : Fin 2 → ℝ) :
    lotkaVolterraField x 0 = 1.1 * x 0 - 0.4 * x 0 * x 1 := rfl
@[simp, grind =] theorem lotkaVolterraField_apply_one (x : Fin 2 → ℝ) :
    lotkaVolterraField x 1 = 0.1 * x 0 * x 1 - 0.4 * x 1 := rfl
/-- Logarithmic Hamiltonian invariant `0.1 x₁ - 0.4 log x₁ + 0.4 x₂ - 1.1 log x₂` on `(0, ∞)²`. -/
noncomputable def lotkaVolterraHamiltonian (x : Fin 2 → ℝ) : ℝ :=
  0.1 * x 0 - 0.4 * Real.log (x 0) + 0.4 * x 1 - 1.1 * Real.log (x 1)
theorem lotkaVolterraHamiltonian_def : lotkaVolterraHamiltonian =
    fun x ↦ 0.1 * x 0 - 0.4 * Real.log (x 0) + 0.4 * x 1 - 1.1 * Real.log (x 1) := rfl
@[simp, grind =] theorem lotkaVolterraHamiltonian_apply (x : Fin 2 → ℝ) :
    lotkaVolterraHamiltonian x =
      0.1 * x 0 - 0.4 * Real.log (x 0) + 0.4 * x 1 - 1.1 * Real.log (x 1) := rfl
/-- Extinction equilibrium `(0, 0)` of `lotkaVolterraField`. -/
theorem lotkaVolterraField_zero : lotkaVolterraField ![0, 0] = 0 := by ext i; fin_cases i <;> simp
/-- Positive coexistence equilibrium `(4, 11 / 4)` of `lotkaVolterraField`. -/
theorem lotkaVolterraField_equilibrium : lotkaVolterraField ![4, 11 / 4] = 0 := by
  ext i; fin_cases i <;> simp <;> norm_num
/-- Conservation of `lotkaVolterraHamiltonian` along positive trajectories of
`lotkaVolterraField`. -/
theorem hasDerivAt_lotkaVolterraHamiltonian_eq_zero {x : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hx0 : 0 < x t 0) (hx1 : 0 < x t 1)
    (hd : ∀ i : Fin 2, HasDerivAt (fun s ↦ x s i) (lotkaVolterraField (x t) i) t) :
    HasDerivAt (fun s ↦ lotkaVolterraHamiltonian (x s)) 0 t := by
  have hd0 := hd 0; have hd1 := hd 1
  have hcomb := (((hd0.const_mul 0.1).sub ((hd0.log hx0.ne').const_mul 0.4)).add
    (hd1.const_mul 0.4)).sub ((hd1.log hx1.ne').const_mul 1.1)
  have hne0 : x t 0 ≠ 0 := hx0.ne'; have hne1 : x t 1 ≠ 0 := hx1.ne'
  exact hcomb.congr_deriv (by
    simp only [lotkaVolterraField_apply_zero, lotkaVolterraField_apply_one]; field_simp; ring)
end LotkaVolterra

/-! ### 3. Simple Pendulum System and Energy Conservation -/

section SimplePendulum
/-- Parameterized simple-pendulum vector field `(x₂, -(g / L) sin x₁)`. -/
noncomputable def pendulumParamField (g L : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1, -(g / L) * Real.sin (x 0)]
theorem pendulumParamField_def (g L : ℝ) (x : Fin 2 → ℝ) :
    pendulumParamField g L x = ![x 1, -(g / L) * Real.sin (x 0)] := rfl
@[simp, grind =] theorem pendulumParamField_apply_zero (g L : ℝ) (x : Fin 2 → ℝ) :
    pendulumParamField g L x 0 = x 1 := rfl
@[simp, grind =] theorem pendulumParamField_apply_one (g L : ℝ) (x : Fin 2 → ℝ) :
    pendulumParamField g L x 1 = -(g / L) * Real.sin (x 0) := rfl
/-- Normalized simple-pendulum vector field `(x₂, -sin x₁)`. -/
noncomputable def simplePendulumField (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 1, -Real.sin (x 0)]
theorem simplePendulumField_def (x : Fin 2 → ℝ) :
    simplePendulumField x = ![x 1, -Real.sin (x 0)] := rfl
@[simp, grind =] theorem simplePendulumField_apply_zero (x : Fin 2 → ℝ) :
    simplePendulumField x 0 = x 1 := rfl
@[simp, grind =] theorem simplePendulumField_apply_one (x : Fin 2 → ℝ) :
    simplePendulumField x 1 = -Real.sin (x 0) := rfl
/-- When `L = g ≠ 0`, `pendulumParamField g g` reduces to `simplePendulumField`. -/
theorem pendulumParamField_self {g : ℝ} (hg : g ≠ 0) :
    pendulumParamField g g = simplePendulumField := by
  ext x i; fin_cases i <;> simp [div_self hg]
/-- Equivalence between the first-order state system for `s ↦ ![θ s, θ' s]` and the coupled pair
`θ'(t)` and `(θ')'(t) = -(g / L) sin(θ(t))`, together with `L * θ'' = -g sin θ` when `L ≠ 0`. -/
theorem pendulumParamField_ode_iff {g L : ℝ} (hL : L ≠ 0) {θ θ' : ℝ → ℝ} {t : ℝ} :
    ((∀ i : Fin 2, HasDerivAt (fun s ↦ (![θ s, θ' s] : Fin 2 → ℝ) i)
        (pendulumParamField g L ![θ t, θ' t] i) t) ↔
      HasDerivAt θ (θ' t) t ∧ HasDerivAt θ' (-(g / L) * Real.sin (θ t)) t) ∧
    (HasDerivAt θ' (-(g / L) * Real.sin (θ t)) t ↔
      HasDerivAt (fun s ↦ L * θ' s) (-g * Real.sin (θ t)) t) := by
  refine ⟨⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩, fun ⟨h0, h1⟩ i ↦ ?_⟩,
    ⟨fun h ↦ (h.const_mul L).congr_deriv (by field_simp), fun h ↦ ?_⟩⟩
  · fin_cases i <;> [simpa using h0; simpa using h1]
  · have hmul := h.const_mul L⁻¹
    rw [show (fun s ↦ L⁻¹ * (L * θ' s)) = θ' from funext fun s ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hL, one_mul]] at hmul
    exact hmul.congr_deriv (by field_simp)
/-- Mechanical energy `x₂² / 2 + (1 - cos x₁)` of the normalized simple pendulum. -/
noncomputable def simplePendulumEnergy (x : Fin 2 → ℝ) : ℝ := (x 1) ^ 2 / 2 + (1 - Real.cos (x 0))
theorem simplePendulumEnergy_def :
    simplePendulumEnergy = fun x ↦ (x 1) ^ 2 / 2 + (1 - Real.cos (x 0)) := rfl
@[simp, grind =] theorem simplePendulumEnergy_apply (x : Fin 2 → ℝ) :
    simplePendulumEnergy x = (x 1) ^ 2 / 2 + (1 - Real.cos (x 0)) := rfl
/-- Conservation of `simplePendulumEnergy` along every trajectory of `simplePendulumField`. -/
theorem hasDerivAt_simplePendulumEnergy_eq_zero {x : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hd : ∀ i : Fin 2, HasDerivAt (fun s ↦ x s i) (simplePendulumField (x t) i) t) :
    HasDerivAt (fun s ↦ simplePendulumEnergy (x s)) 0 t := by
  have hsum := (((hd 1).pow 2).div_const 2).add ((hasDerivAt_const t (1 : ℝ)).sub (hd 0).cos)
  exact hsum.congr_deriv (by
    simp only [simplePendulumField_apply_zero, simplePendulumField_apply_one]; ring)
end SimplePendulum

/-! ### 4. Planar Limit Cycle System: Counterexample and Global Closed-Form Solutions -/

section LimitCycle
/-- Planar limit-cycle vector field
`(-x₁ - x₂ + x₁ / √(x₁² + x₂²), x₁ - x₂ + x₂ / √(x₁² + x₂²))`. -/
noncomputable def limitCycleField (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-x 0 - x 1 + x 0 / Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2),
    x 0 - x 1 + x 1 / Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2)]
theorem limitCycleField_def (x : Fin 2 → ℝ) : limitCycleField x =
    ![-x 0 - x 1 + x 0 / Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2),
      x 0 - x 1 + x 1 / Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2)] := rfl
@[simp, grind =] theorem limitCycleField_apply_zero (x : Fin 2 → ℝ) :
    limitCycleField x 0 = -x 0 - x 1 + x 0 / Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := rfl
@[simp, grind =] theorem limitCycleField_apply_one (x : Fin 2 → ℝ) :
    limitCycleField x 1 = x 0 - x 1 + x 1 / Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := rfl
/-- Uncoupled `arcsin` candidate `(cos(t + arcsin x₁(0)), sin(t + arcsin x₂(0)))`. -/
noncomputable def limitCycleSourceFormula (x₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![Real.cos (t + Real.arcsin (x₀ 0)), Real.sin (t + Real.arcsin (x₀ 1))]
theorem limitCycleSourceFormula_def (x₀ : Fin 2 → ℝ) (t : ℝ) : limitCycleSourceFormula x₀ t =
    ![Real.cos (t + Real.arcsin (x₀ 0)), Real.sin (t + Real.arcsin (x₀ 1))] := rfl
@[simp, grind =] theorem limitCycleSourceFormula_apply_zero (x₀ : Fin 2 → ℝ) (t : ℝ) :
    limitCycleSourceFormula x₀ t 0 = Real.cos (t + Real.arcsin (x₀ 0)) := rfl
@[simp, grind =] theorem limitCycleSourceFormula_apply_one (x₀ : Fin 2 → ℝ) (t : ℝ) :
    limitCycleSourceFormula x₀ t 1 = Real.sin (t + Real.arcsin (x₀ 1)) := rfl
/-- At `x₀ = (√2 / 2, -√2 / 2)`, `x₀` lies on the unit circle and `limitCycleSourceFormula x₀ 0 =
x₀`, yet `limitCycleSourceFormula x₀ (π / 4) = (0, 0)` hits the origin singularity and its first
component fails `HasDerivAt` for `limitCycleField` at `t = 0`. -/
theorem not_hasDerivAt_limitCycleSourceFormula_paper_init :
    let x₀ : Fin 2 → ℝ := ![Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)]
    (x₀ 0) ^ 2 + (x₀ 1) ^ 2 = 1 ∧ limitCycleSourceFormula x₀ 0 = x₀ ∧
      limitCycleSourceFormula x₀ (Real.pi / 4) = ![0, 0] ∧
      ¬ HasDerivAt (fun t ↦ limitCycleSourceFormula x₀ t 0)
          (limitCycleField (limitCycleSourceFormula x₀ 0) 0) 0 := by
  dsimp only; let x₀ : Fin 2 → ℝ := ![Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)]
  have hnorm : (x₀ 0) ^ 2 + (x₀ 1) ^ 2 = 1 := by
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [div_pow, neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have harcsin_pos : Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 := by
    rw [← Real.sin_pi_div_four]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have harcsin_neg : Real.arcsin (-(Real.sqrt 2 / 2)) = -(Real.pi / 4) := by
    rw [Real.arcsin_neg, harcsin_pos]
  have hinit : limitCycleSourceFormula x₀ 0 = x₀ := by
    ext i; fin_cases i <;>
      simp [x₀, harcsin_pos, harcsin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsing : limitCycleSourceFormula x₀ (Real.pi / 4) = ![0, 0] := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, limitCycleSourceFormula_apply_zero, x₀, Matrix.cons_val_zero,
        harcsin_pos]; rw [show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
    · simp [x₀, harcsin_neg]
  refine ⟨hnorm, hinit, hsing, fun hd ↦ ?_⟩
  have htrue : HasDerivAt (fun t ↦ limitCycleSourceFormula x₀ t 0) (-(Real.sqrt 2 / 2)) 0 := by
    simpa only [limitCycleSourceFormula_apply_zero, zero_add, x₀, Matrix.cons_val_zero,
      harcsin_pos, Real.sin_pi_div_four, mul_one] using
        ((hasDerivAt_id' (0 : ℝ)).add_const (Real.arcsin (x₀ 0))).cos
  have hfield : limitCycleField (limitCycleSourceFormula x₀ 0) 0 = Real.sqrt 2 / 2 := by
    rw [hinit, limitCycleField_apply_zero, hnorm, Real.sqrt_one, div_one]
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  rw [hfield] at hd
  linarith [htrue.unique hd, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
/-- Harmonic rotation `(x₀₁ cos t - x₀₂ sin t, x₀₁ sin t + x₀₂ cos t)` solving `limitCycleField` on
the unit circle. -/
noncomputable def limitCycleUnitSol (x₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![x₀ 0 * Real.cos t - x₀ 1 * Real.sin t, x₀ 0 * Real.sin t + x₀ 1 * Real.cos t]
theorem limitCycleUnitSol_def (x₀ : Fin 2 → ℝ) (t : ℝ) : limitCycleUnitSol x₀ t =
    ![x₀ 0 * Real.cos t - x₀ 1 * Real.sin t, x₀ 0 * Real.sin t + x₀ 1 * Real.cos t] := rfl
@[simp, grind =] theorem limitCycleUnitSol_apply_zero (x₀ : Fin 2 → ℝ) (t : ℝ) :
    limitCycleUnitSol x₀ t 0 = x₀ 0 * Real.cos t - x₀ 1 * Real.sin t := rfl
@[simp, grind =] theorem limitCycleUnitSol_apply_one (x₀ : Fin 2 → ℝ) (t : ℝ) :
    limitCycleUnitSol x₀ t 1 = x₀ 0 * Real.sin t + x₀ 1 * Real.cos t := rfl
/-- At `t = 0`, `limitCycleUnitSol x₀ 0` equals `x₀`. -/
@[simp] theorem limitCycleUnitSol_zero (x₀ : Fin 2 → ℝ) : limitCycleUnitSol x₀ 0 = x₀ := by
  ext i; fin_cases i <;> simp
/-- Norm-squared preservation of `limitCycleUnitSol` for every initial vector `x₀` and time `t`. -/
theorem limitCycleUnitSol_norm_sq (x₀ : Fin 2 → ℝ) (t : ℝ) :
    (limitCycleUnitSol x₀ t 0) ^ 2 + (limitCycleUnitSol x₀ t 1) ^ 2 = (x₀ 0) ^ 2 + (x₀ 1) ^ 2 := by
  simp only [limitCycleUnitSol_apply_zero, limitCycleUnitSol_apply_one]
  linear_combination ((x₀ 0) ^ 2 + (x₀ 1) ^ 2) * Real.cos_sq_add_sin_sq t
/-- Unit-circle invariance of `limitCycleUnitSol` when `(x₀ 0)² + (x₀ 1)² = 1`. -/
theorem limitCycleUnitSol_unit_circle {x₀ : Fin 2 → ℝ} (hx₀ : (x₀ 0) ^ 2 + (x₀ 1) ^ 2 = 1)
    (t : ℝ) : (limitCycleUnitSol x₀ t 0) ^ 2 + (limitCycleUnitSol x₀ t 1) ^ 2 = 1 := by
  rw [limitCycleUnitSol_norm_sq, hx₀]
private lemma hasDerivAt_limitCycleUnitSol_rot (x₀ : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ limitCycleUnitSol x₀ s 0) (-limitCycleUnitSol x₀ t 1) t ∧
      HasDerivAt (fun s ↦ limitCycleUnitSol x₀ s 1) (limitCycleUnitSol x₀ t 0) t :=
  ⟨(((Real.hasDerivAt_cos t).const_mul (x₀ 0)).sub
      ((Real.hasDerivAt_sin t).const_mul (x₀ 1))).congr_deriv
        (by simp only [limitCycleUnitSol_apply_one]; ring),
    (((Real.hasDerivAt_sin t).const_mul (x₀ 0)).add
      ((Real.hasDerivAt_cos t).const_mul (x₀ 1))).congr_deriv
        (by simp only [limitCycleUnitSol_apply_zero]; ring)⟩
/-- For every unit-norm initial state `(x₀ 0)² + (x₀ 1)² = 1`, `limitCycleUnitSol x₀` solves
`x'(t) = limitCycleField (x(t))` for all `t ∈ ℝ`. -/
theorem hasDerivAt_limitCycleUnitSol {x₀ : Fin 2 → ℝ} (hx₀ : (x₀ 0) ^ 2 + (x₀ 1) ^ 2 = 1)
    (t : ℝ) (i : Fin 2) : HasDerivAt (fun s ↦ limitCycleUnitSol x₀ s i)
      (limitCycleField (limitCycleUnitSol x₀ t) i) t := by
  have hrot := hasDerivAt_limitCycleUnitSol_rot x₀ t
  have hunit := limitCycleUnitSol_unit_circle hx₀ t
  fin_cases i
  · exact hrot.1.congr_deriv (by
      simp only [Fin.zero_eta, limitCycleField_apply_zero, hunit, Real.sqrt_one, div_one]; ring)
  · exact hrot.2.congr_deriv (by
      simp only [Fin.mk_one, limitCycleField_apply_one, hunit, Real.sqrt_one, div_one]; ring)
/-- At `x₀ = (√2 / 2, -√2 / 2)`, `limitCycleUnitSol x₀ t` equals `(cos(t - π / 4), sin(t - π / 4))`.
-/
theorem limitCycleUnitSol_paper_init (t : ℝ) :
    limitCycleUnitSol ![Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)] t =
      ![Real.cos (t - Real.pi / 4), Real.sin (t - Real.pi / 4)] := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, limitCycleUnitSol_apply_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cos_sub, Real.cos_pi_div_four,
      Real.sin_pi_div_four]; ring
  · simp only [Fin.mk_one, limitCycleUnitSol_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.sin_sub, Real.cos_pi_div_four,
      Real.sin_pi_div_four]; ring
/-- General punctured-plane polar trajectory
`((1 + (r₀ - 1) e^{-t}) / r₀) • limitCycleUnitSol x₀ t` with `r₀ = √(x₀₁² + x₀₂²)`. -/
noncomputable def limitCyclePolarSol (x₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  let r₀ := Real.sqrt ((x₀ 0) ^ 2 + (x₀ 1) ^ 2)
  ((1 + (r₀ - 1) * Real.exp (-t)) / r₀) • limitCycleUnitSol x₀ t
theorem limitCyclePolarSol_def (x₀ : Fin 2 → ℝ) (t : ℝ) : limitCyclePolarSol x₀ t =
    ((1 + (Real.sqrt ((x₀ 0) ^ 2 + (x₀ 1) ^ 2) - 1) * Real.exp (-t)) /
      Real.sqrt ((x₀ 0) ^ 2 + (x₀ 1) ^ 2)) • limitCycleUnitSol x₀ t := rfl
@[simp, grind =] theorem limitCyclePolarSol_apply (x₀ : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) :
    limitCyclePolarSol x₀ t i =
      ((1 + (Real.sqrt ((x₀ 0) ^ 2 + (x₀ 1) ^ 2) - 1) * Real.exp (-t)) /
        Real.sqrt ((x₀ 0) ^ 2 + (x₀ 1) ^ 2)) * limitCycleUnitSol x₀ t i := rfl
/-- For any nonzero initial state `0 < (x₀ 0)² + (x₀ 1)²`, `limitCyclePolarSol x₀ 0 = x₀`. -/
theorem limitCyclePolarSol_zero {x₀ : Fin 2 → ℝ} (hx₀ : 0 < (x₀ 0) ^ 2 + (x₀ 1) ^ 2) :
    limitCyclePolarSol x₀ 0 = x₀ := by
  ext i; simp [limitCyclePolarSol_apply, div_self (Real.sqrt_pos.mpr hx₀).ne']
/-- For `0 < (x₀ 0)² + (x₀ 1)²` and `0 ≤ t`, `limitCyclePolarSol x₀ t` has strictly positive
squared norm `(1 + (r₀ - 1) e^{-t})² > 0`. -/
theorem limitCyclePolarSol_norm_sq_pos {x₀ : Fin 2 → ℝ} (hx₀ : 0 < (x₀ 0) ^ 2 + (x₀ 1) ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    let r₀ := Real.sqrt ((x₀ 0) ^ 2 + (x₀ 1) ^ 2)
    (limitCyclePolarSol x₀ t 0) ^ 2 + (limitCyclePolarSol x₀ t 1) ^ 2 =
      (1 + (r₀ - 1) * Real.exp (-t)) ^ 2 ∧ 0 < (1 + (r₀ - 1) * Real.exp (-t)) ^ 2 := by
  dsimp only; let r₀ := Real.sqrt ((x₀ 0) ^ 2 + (x₀ 1) ^ 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hx₀
  have hnorm : (limitCyclePolarSol x₀ t 0) ^ 2 + (limitCyclePolarSol x₀ t 1) ^ 2 =
      (1 + (r₀ - 1) * Real.exp (-t)) ^ 2 := by
    simp only [limitCyclePolarSol_apply]
    change (((1 + (r₀ - 1) * Real.exp (-t)) / r₀) * limitCycleUnitSol x₀ t 0) ^ 2 +
      (((1 + (r₀ - 1) * Real.exp (-t)) / r₀) * limitCycleUnitSol x₀ t 1) ^ 2 = _
    rw [show (((1 + (r₀ - 1) * Real.exp (-t)) / r₀) * limitCycleUnitSol x₀ t 0) ^ 2 +
        (((1 + (r₀ - 1) * Real.exp (-t)) / r₀) * limitCycleUnitSol x₀ t 1) ^ 2 =
        ((1 + (r₀ - 1) * Real.exp (-t)) ^ 2 / r₀ ^ 2) *
          ((limitCycleUnitSol x₀ t 0) ^ 2 + (limitCycleUnitSol x₀ t 1) ^ 2) by ring,
      limitCycleUnitSol_norm_sq, ← Real.sq_sqrt hx₀.le,
      div_mul_cancel₀ _ (pow_ne_zero 2 hr₀_pos.ne')]
  have hρ_pos : 0 < 1 + (r₀ - 1) * Real.exp (-t) := by
    rw [show 1 + (r₀ - 1) * Real.exp (-t) = (1 - Real.exp (-t)) + r₀ * Real.exp (-t) by ring]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
      (mul_pos hr₀_pos (Real.exp_pos (-t)))
  exact ⟨hnorm, sq_pos_of_pos hρ_pos⟩
/-- For every nonzero initial state `0 < (x₀ 0)² + (x₀ 1)²` and `t ≥ 0`, `limitCyclePolarSol x₀`
solves `x'(t) = limitCycleField (x(t))`. -/
theorem hasDerivAt_limitCyclePolarSol {x₀ : Fin 2 → ℝ} (hx₀ : 0 < (x₀ 0) ^ 2 + (x₀ 1) ^ 2)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) : HasDerivAt (fun s ↦ limitCyclePolarSol x₀ s i)
      (limitCycleField (limitCyclePolarSol x₀ t) i) t := by
  let r₀ := Real.sqrt ((x₀ 0) ^ 2 + (x₀ 1) ^ 2); have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hx₀
  let ρ : ℝ → ℝ := fun s ↦ 1 + (r₀ - 1) * Real.exp (-s)
  have hρ_pos : 0 < ρ t := by
    rw [show ρ t = (1 - Real.exp (-t)) + r₀ * Real.exp (-t) by dsimp [ρ]; ring]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
      (mul_pos hr₀_pos (Real.exp_pos (-t)))
  have hsqrt : Real.sqrt ((limitCyclePolarSol x₀ t 0) ^ 2 + (limitCyclePolarSol x₀ t 1) ^ 2) =
      ρ t := by rw [(limitCyclePolarSol_norm_sq_pos hx₀ ht).1, Real.sqrt_sq hρ_pos.le]
  have hρ_deriv : HasDerivAt (fun s ↦ ρ s / r₀) ((1 - ρ t) / r₀) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    exact (((hasDerivAt_const t (1 : ℝ)).add (hexp.const_mul (r₀ - 1))).congr_deriv
      (by dsimp only [ρ]; ring)).div_const r₀
  have hrot := hasDerivAt_limitCycleUnitSol_rot x₀ t
  have hr₀_ne : r₀ ≠ 0 := hr₀_pos.ne'; have hρ_ne : ρ t ≠ 0 := hρ_pos.ne'
  fin_cases i
  · refine (hρ_deriv.mul hrot.1).congr_deriv ?_; simp only [Fin.zero_eta]
    rw [limitCycleField_apply_zero, hsqrt, limitCyclePolarSol_apply, limitCyclePolarSol_apply]
    dsimp only [r₀, ρ] at hr₀_ne hρ_ne ⊢; field_simp; ring
  · refine (hρ_deriv.mul hrot.2).congr_deriv ?_; simp only [Fin.mk_one]
    rw [limitCycleField_apply_one, hsqrt, limitCyclePolarSol_apply, limitCyclePolarSol_apply]
    dsimp only [r₀, ρ] at hr₀_ne hρ_ne ⊢; field_simp; ring
end LimitCycle

/-! ### 5. Kraichnan–Orszag Three-Mode System and Quadratic Invariants -/

section KraichnanOrszag
/-- Three-dimensional Kraichnan–Orszag vector field `(x₂ x₃, x₁ x₃, -2 x₁ x₂)`. -/
noncomputable def kraichnanOrszagField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * x 2, x 0 * x 2, -2 * x 0 * x 1]
theorem kraichnanOrszagField_def (x : Fin 3 → ℝ) :
    kraichnanOrszagField x = ![x 1 * x 2, x 0 * x 2, -2 * x 0 * x 1] := rfl
@[simp, grind =] theorem kraichnanOrszagField_apply_zero (x : Fin 3 → ℝ) :
    kraichnanOrszagField x 0 = x 1 * x 2 := rfl
@[simp, grind =] theorem kraichnanOrszagField_apply_one (x : Fin 3 → ℝ) :
    kraichnanOrszagField x 1 = x 0 * x 2 := rfl
@[simp, grind =] theorem kraichnanOrszagField_apply_two (x : Fin 3 → ℝ) :
    kraichnanOrszagField x 2 = -2 * x 0 * x 1 := rfl
/-- First quadratic invariant `x₁² - x₂²` of the Kraichnan–Orszag system. -/
noncomputable def kraichnanOrszagDiffSq (x : Fin 3 → ℝ) : ℝ := (x 0) ^ 2 - (x 1) ^ 2
theorem kraichnanOrszagDiffSq_def : kraichnanOrszagDiffSq = fun x ↦ (x 0) ^ 2 - (x 1) ^ 2 := rfl
@[simp, grind =] theorem kraichnanOrszagDiffSq_apply (x : Fin 3 → ℝ) :
    kraichnanOrszagDiffSq x = (x 0) ^ 2 - (x 1) ^ 2 := rfl
/-- Second quadratic invariant `x₁² + x₂² + x₃²` of the Kraichnan–Orszag system. -/
noncomputable def kraichnanOrszagEnergy (x : Fin 3 → ℝ) : ℝ := (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2
theorem kraichnanOrszagEnergy_def :
    kraichnanOrszagEnergy = fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := rfl
@[simp, grind =] theorem kraichnanOrszagEnergy_apply (x : Fin 3 → ℝ) :
    kraichnanOrszagEnergy x = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := rfl
/-- Conservation of `kraichnanOrszagDiffSq` along any trajectory of `kraichnanOrszagField`. -/
theorem hasDerivAt_kraichnanOrszagDiffSq_eq_zero {x : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hd : ∀ i : Fin 3, HasDerivAt (fun s ↦ x s i) (kraichnanOrszagField (x t) i) t) :
    HasDerivAt (fun s ↦ kraichnanOrszagDiffSq (x s)) 0 t :=
  (((hd 0).pow 2).sub ((hd 1).pow 2)).congr_deriv (by
    simp only [kraichnanOrszagField_apply_zero, kraichnanOrszagField_apply_one]; ring)
/-- Conservation of `kraichnanOrszagEnergy` along any trajectory of `kraichnanOrszagField`. -/
theorem hasDerivAt_kraichnanOrszagEnergy_eq_zero {x : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hd : ∀ i : Fin 3, HasDerivAt (fun s ↦ x s i) (kraichnanOrszagField (x t) i) t) :
    HasDerivAt (fun s ↦ kraichnanOrszagEnergy (x s)) 0 t :=
  ((((hd 0).pow 2).add ((hd 1).pow 2)).add ((hd 2).pow 2)).congr_deriv (by
    simp only [kraichnanOrszagField_apply_zero, kraichnanOrszagField_apply_one,
      kraichnanOrszagField_apply_two]; ring)
end KraichnanOrszag

/-! ### 6. Lorenz Attractor Symmetry and Coordinate Divergence -/

section LorenzModel
/-- Three-dimensional Lorenz vector field `(10 (x₂ - x₁), x₁ (28 - x₃) - x₂, x₁ x₂ - 3 x₃)`. -/
noncomputable def lorenzField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![10 * (x 1 - x 0), x 0 * (28 - x 2) - x 1, x 0 * x 1 - 3 * x 2]
theorem lorenzField_def (x : Fin 3 → ℝ) :
    lorenzField x = ![10 * (x 1 - x 0), x 0 * (28 - x 2) - x 1, x 0 * x 1 - 3 * x 2] := rfl
@[simp, grind =] theorem lorenzField_apply_zero (x : Fin 3 → ℝ) :
    lorenzField x 0 = 10 * (x 1 - x 0) := rfl
@[simp, grind =] theorem lorenzField_apply_one (x : Fin 3 → ℝ) :
    lorenzField x 1 = x 0 * (28 - x 2) - x 1 := rfl
@[simp, grind =] theorem lorenzField_apply_two (x : Fin 3 → ℝ) :
    lorenzField x 2 = x 0 * x 1 - 3 * x 2 := rfl
/-- Equivariance of `lorenzField` under the reflection `(x₁, x₂, x₃) ↦ (-x₁, -x₂, x₃)`. -/
theorem lorenzField_z2_symm (x : Fin 3 → ℝ) :
    lorenzField ![-x 0, -x 1, x 2] = ![-lorenzField x 0, -lorenzField x 1, lorenzField x 2] := by
  ext i; fin_cases i <;> simp <;> ring
/-- The coordinate divergence `∑ i, ∂_i f_i(x)` of `lorenzField` equals `-14` everywhere on `ℝ³`. -/
theorem sum_deriv_lorenzField (x : Fin 3 → ℝ) :
    (∑ i : Fin 3, deriv (fun u ↦ lorenzField (Function.update x i u) i) (x i)) = -14 := by
  rw [Fin.sum_univ_three]
  have hd0 : HasDerivAt (fun u ↦ lorenzField (Function.update x 0 u) 0) (-10) (x 0) := by
    rw [show (fun u ↦ lorenzField (Function.update x 0 u) 0) = fun u ↦ 10 * (x 1 - u) from
      funext fun u ↦ by simp]
    exact (((hasDerivAt_const (x 0) (x 1)).sub (hasDerivAt_id' (x 0))).const_mul 10).congr_deriv
      (by ring)
  have hd1 : HasDerivAt (fun u ↦ lorenzField (Function.update x 1 u) 1) (-1) (x 1) := by
    rw [show (fun u ↦ lorenzField (Function.update x 1 u) 1) = fun u ↦ x 0 * (28 - x 2) - u from
      funext fun u ↦ by simp]
    exact ((hasDerivAt_const (x 1) (x 0 * (28 - x 2))).sub (hasDerivAt_id' (x 1))).congr_deriv
      (by ring)
  have hd2 : HasDerivAt (fun u ↦ lorenzField (Function.update x 2 u) 2) (-3) (x 2) := by
    rw [show (fun u ↦ lorenzField (Function.update x 2 u) 2) = fun u ↦ x 0 * x 1 - 3 * u from
      funext fun u ↦ by simp]
    exact ((hasDerivAt_const (x 2) (x 0 * x 1)).sub
      ((hasDerivAt_id' (x 2)).const_mul 3)).congr_deriv (by ring)
  rw [hd0.deriv, hd1.deriv, hd2.deriv]; norm_num
end LorenzModel

/-! ### 7. Tensor-Grid Function Evaluation Complexity and 2D Root-Mean-Square Error -/

section ComplexityAndError
/-- Number `(N + 1)^d` of tensor-product Gauss–Lobatto collocation points in dimension `d`. -/
def askCollocCount (d N : ℕ) : ℕ := (N + 1) ^ d
theorem askCollocCount_def : askCollocCount = fun d N ↦ (N + 1) ^ d := rfl
@[simp, grind =] theorem askCollocCount_apply (d N : ℕ) : askCollocCount d N = (N + 1) ^ d := rfl
/-- Total number `q * (N + 1)^d` of vector-field evaluations across `q` local domain builds. -/
def askFuncEvalCount (d N q : ℕ) : ℕ := q * (N + 1) ^ d
theorem askFuncEvalCount_def : askFuncEvalCount = fun d N q ↦ q * (N + 1) ^ d := rfl
@[simp, grind =] theorem askFuncEvalCount_apply (d N q : ℕ) :
    askFuncEvalCount d N q = q * (N + 1) ^ d := rfl
/-- Cardinality of the 1D `(N + 1)`-point collocation index type equals `askCollocCount 1 N`. -/
theorem card_fin_eq_askCollocCount_one (N : ℕ) :
    Fintype.card (Fin (N + 1)) = askCollocCount 1 N := by simp
/-- Cardinality of the 2D tensor-product collocation index type equals `askCollocCount 2 N`. -/
theorem card_prod2D_eq_askCollocCount_two (N : ℕ) :
    Fintype.card (Fin (N + 1) × Fin (N + 1)) = askCollocCount 2 N := by simp [sq]
/-- Cardinality of the 3D tensor-product collocation index type equals `askCollocCount 3 N`. -/
theorem card_prod3D_eq_askCollocCount_three (N : ℕ) :
    Fintype.card (Fin (N + 1) × (Fin (N + 1) × Fin (N + 1))) = askCollocCount 3 N := by
  simp [pow_three]
/-- Across `n` adaptive checkpoints of `askRunSteps`, the total collocation evaluation count lies
between `askCollocCount d N` and `(n + 1) * askCollocCount d N`. -/
theorem askFuncEvalCount_decompCount_bounds {d : ℕ} (N : ℕ)
    (localEval : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (r : Fin d → ℝ) (γ : ℝ)
    (τ : ℕ → ℝ) (n : ℕ) (x₀ : Fin d → ℝ) :
    askCollocCount d N ≤ askFuncEvalCount d N (askRunSteps localEval r γ τ n x₀).decompCount ∧
      askFuncEvalCount d N (askRunSteps localEval r γ τ n x₀).decompCount ≤
        (n + 1) * askCollocCount d N := by
  obtain ⟨hlo, hhi⟩ := askRunSteps_decompCount_bounds localEval r γ τ n x₀
  simp only [askCollocCount_apply, askFuncEvalCount_apply]
  exact ⟨by simpa only [one_mul] using Nat.mul_le_mul_right ((N + 1) ^ d) hlo,
    Nat.mul_le_mul_right ((N + 1) ^ d) hhi⟩
/-- Two-component root-mean-square error `√((e₁² + e₂²) / 2)`. -/
noncomputable def rmsError2D (e₁ e₂ : ℝ) : ℝ := Real.sqrt ((e₁ ^ 2 + e₂ ^ 2) / 2)
theorem rmsError2D_def : rmsError2D = fun e₁ e₂ ↦ Real.sqrt ((e₁ ^ 2 + e₂ ^ 2) / 2) := rfl
@[simp, grind =] theorem rmsError2D_apply (e₁ e₂ : ℝ) :
    rmsError2D e₁ e₂ = Real.sqrt ((e₁ ^ 2 + e₂ ^ 2) / 2) := rfl
/-- Nonnegativity of `rmsError2D`. -/
theorem rmsError2D_nonneg (e₁ e₂ : ℝ) : 0 ≤ rmsError2D e₁ e₂ := Real.sqrt_nonneg _
/-- Definite vanishing characterization: `rmsError2D e₁ e₂ = 0` if and only if `e₁ = 0 ∧ e₂ = 0`. -/
theorem rmsError2D_eq_zero_iff (e₁ e₂ : ℝ) : rmsError2D e₁ e₂ = 0 ↔ e₁ = 0 ∧ e₂ = 0 := by
  rw [rmsError2D_apply, Real.sqrt_eq_zero (by positivity)]
  exact ⟨fun h ↦ ⟨by nlinarith [sq_nonneg e₁, sq_nonneg e₂],
    by nlinarith [sq_nonneg e₁, sq_nonneg e₂]⟩, fun ⟨h1, h2⟩ ↦ by subst h1 h2; norm_num⟩
end ComplexityAndError

/-! ### 8. Quadratic Koopman Invariant Subspace, Global Flow, and Resonance Counterexample -/

section BruntonLusch
/-- Planar quadratic ODE vector field `(α x₁, β (x₂ - x₁²))` admitting a three-dimensional
Koopman invariant subspace. -/
noncomputable def bruntonLuschField (α β : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![α * x 0, β * (x 1 - (x 0) ^ 2)]
theorem bruntonLuschField_def (α β : ℝ) (x : Fin 2 → ℝ) :
    bruntonLuschField α β x = ![α * x 0, β * (x 1 - (x 0) ^ 2)] := rfl
@[simp, grind =] theorem bruntonLuschField_apply_zero (α β : ℝ) (x : Fin 2 → ℝ) :
    bruntonLuschField α β x 0 = α * x 0 := rfl
@[simp, grind =] theorem bruntonLuschField_apply_one (α β : ℝ) (x : Fin 2 → ℝ) :
    bruntonLuschField α β x 1 = β * (x 1 - (x 0) ^ 2) := rfl
/-- Lifting observable `y = (x₁, x₂, x₁²)` spanning a closed Koopman invariant subspace. -/
noncomputable def bruntonLuschObs (x : Fin 2 → ℝ) : Fin 3 → ℝ := ![x 0, x 1, (x 0) ^ 2]
theorem bruntonLuschObs_def (x : Fin 2 → ℝ) : bruntonLuschObs x = ![x 0, x 1, (x 0) ^ 2] := rfl
@[simp, grind =] theorem bruntonLuschObs_apply_zero (x : Fin 2 → ℝ) :
    bruntonLuschObs x 0 = x 0 := rfl
@[simp, grind =] theorem bruntonLuschObs_apply_one (x : Fin 2 → ℝ) :
    bruntonLuschObs x 1 = x 1 := rfl
@[simp, grind =] theorem bruntonLuschObs_apply_two (x : Fin 2 → ℝ) :
    bruntonLuschObs x 2 = (x 0) ^ 2 := rfl
/-- Upper-triangular `3 × 3` Koopman generator matrix on `bruntonLuschObs`. -/
noncomputable def bruntonLuschMat (α β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => α | 1, 1 => β | 1, 2 => -β | 2, 2 => 2 * α | _, _ => 0
theorem bruntonLuschMat_def (α β : ℝ) : bruntonLuschMat α β = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => α | 1, 1 => β | 1, 2 => -β | 2, 2 => 2 * α | _, _ => 0 := rfl
@[simp, grind =] theorem bruntonLuschMat_apply (α β : ℝ) (i j : Fin 3) :
    bruntonLuschMat α β i j =
      match i, j with | 0, 0 => α | 1, 1 => β | 1, 2 => -β | 2, 2 => 2 * α | _, _ => 0 := rfl
/-- Exact linear ODE closure: for all `α, β ∈ ℝ` and any trajectory `x` solving
`bruntonLuschField α β` at `t`, `y(s) = bruntonLuschObs (x s)` satisfies
`y'(t) = bruntonLuschMat α β *ᵥ y(t)`. -/
theorem hasDerivAt_bruntonLuschObs (α β : ℝ) {x : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hd : ∀ i : Fin 2, HasDerivAt (fun s ↦ x s i) (bruntonLuschField α β (x t) i) t) (k : Fin 3) :
    HasDerivAt (fun s ↦ bruntonLuschObs (x s) k)
      ((bruntonLuschMat α β *ᵥ bruntonLuschObs (x t)) k) t := by
  fin_cases k
  · exact (hd 0).congr_deriv (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  · exact (hd 1).congr_deriv (by
      simp only [Fin.mk_one, bruntonLuschField_apply_one, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Fin.isValue, bruntonLuschMat_apply, bruntonLuschObs_apply_zero,
        bruntonLuschObs_apply_one, bruntonLuschObs_apply_two]; ring)
  · exact ((hd 0).pow 2).congr_deriv (by
      simp only [Fin.reduceFinMk, bruntonLuschField_apply_zero, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Fin.isValue, bruntonLuschMat_apply, bruntonLuschObs_apply_zero,
        bruntonLuschObs_apply_one, bruntonLuschObs_apply_two]; ring)
/-- Global exact flow of `bruntonLuschField α β` for all `α, β ∈ ℝ` (covering both `β = 2 α` and
`β ≠ 2 α`) and all initial states `x₀ ∈ ℝ²`. -/
noncomputable def bruntonLuschFlow (α β : ℝ) (t : ℝ) (x₀ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x₀ 0 * Real.exp (α * t),
    if β = 2 * α then (x₀ 1 - β * (x₀ 0) ^ 2 * t) * Real.exp (2 * α * t)
    else (x₀ 1 - (β / (β - 2 * α)) * (x₀ 0) ^ 2) * Real.exp (β * t) +
      (β / (β - 2 * α)) * (x₀ 0) ^ 2 * Real.exp (2 * α * t)]
theorem bruntonLuschFlow_def (α β : ℝ) (t : ℝ) (x₀ : Fin 2 → ℝ) : bruntonLuschFlow α β t x₀ =
    ![x₀ 0 * Real.exp (α * t),
      if β = 2 * α then (x₀ 1 - β * (x₀ 0) ^ 2 * t) * Real.exp (2 * α * t)
      else (x₀ 1 - (β / (β - 2 * α)) * (x₀ 0) ^ 2) * Real.exp (β * t) +
        (β / (β - 2 * α)) * (x₀ 0) ^ 2 * Real.exp (2 * α * t)] := rfl
@[simp, grind =] theorem bruntonLuschFlow_apply_zero (α β t : ℝ) (x₀ : Fin 2 → ℝ) :
    bruntonLuschFlow α β t x₀ 0 = x₀ 0 * Real.exp (α * t) := rfl
@[simp, grind =] theorem bruntonLuschFlow_apply_one (α β t : ℝ) (x₀ : Fin 2 → ℝ) :
    bruntonLuschFlow α β t x₀ 1 =
      if β = 2 * α then (x₀ 1 - β * (x₀ 0) ^ 2 * t) * Real.exp (2 * α * t)
      else (x₀ 1 - (β / (β - 2 * α)) * (x₀ 0) ^ 2) * Real.exp (β * t) +
        (β / (β - 2 * α)) * (x₀ 0) ^ 2 * Real.exp (2 * α * t) := rfl
/-- For every `α, β ∈ ℝ`, `bruntonLuschFlow α β` forms a one-parameter semiflow on `ℝ²`. -/
theorem isSemiflow_bruntonLuschFlow (α β : ℝ) : IsSemiflow (bruntonLuschFlow α β) := by
  refine ⟨fun x₀ ↦ ?_, fun s t _ _ x₀ ↦ ?_⟩
  · ext i; fin_cases i
    · simp
    · simp only [Fin.mk_one, bruntonLuschFlow_apply_one, mul_zero, Real.exp_zero, mul_one, sub_zero]
      split_ifs <;> ring
  · have hsq : (x₀ 0 * Real.exp (α * t)) ^ 2 = (x₀ 0) ^ 2 * Real.exp (2 * α * t) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    have hexp2 : Real.exp (2 * α * (s + t)) = Real.exp (2 * α * t) * Real.exp (2 * α * s) := by
      rw [← Real.exp_add]; congr 1; ring
    ext i; fin_cases i
    · simp only [Fin.zero_eta, bruntonLuschFlow_apply_zero, mul_add, Real.exp_add]; ring
    · simp only [Fin.mk_one, bruntonLuschFlow_apply_one, bruntonLuschFlow_apply_zero]
      split_ifs with hβ
      · rw [hsq, hexp2]; ring
      · rw [hsq, hexp2, show Real.exp (β * (s + t)) = Real.exp (β * t) * Real.exp (β * s) by
          rw [← Real.exp_add]; congr 1; ring]; ring
/-- Global ODE satisfaction: for all `α, β, t ∈ ℝ`, `x₀ ∈ ℝ²`, and `i : Fin 2`,
`bruntonLuschFlow α β · x₀` solves `bruntonLuschField α β`. -/
theorem hasDerivAt_bruntonLuschFlow (α β : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun s ↦ bruntonLuschFlow α β s x₀ i)
      (bruntonLuschField α β (bruntonLuschFlow α β t x₀) i) t := by
  have hexp_lin : ∀ c : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (c * s))
      (c * Real.exp (c * t)) t := fun c ↦
    (((hasDerivAt_id' t).const_mul c).congr_deriv (mul_one c)).exp.congr_deriv (mul_comm _ _)
  have hsq : (x₀ 0 * Real.exp (α * t)) ^ 2 = (x₀ 0) ^ 2 * Real.exp (2 * α * t) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  fin_cases i
  · exact ((hexp_lin α).const_mul (x₀ 0)).congr_deriv (by
      simp only [Fin.zero_eta, bruntonLuschField_apply_zero, bruntonLuschFlow_apply_zero]; ring)
  · simp only [Fin.mk_one]
    by_cases hβ : β = 2 * α
    · rw [show (fun s ↦ bruntonLuschFlow α β s x₀ 1) =
        fun s ↦ (x₀ 1 - β * (x₀ 0) ^ 2 * s) * Real.exp (2 * α * s) from funext fun s ↦ by
          simp [bruntonLuschFlow_apply_one, hβ]]
      have hpoly : HasDerivAt (fun s : ℝ ↦ x₀ 1 - β * (x₀ 0) ^ 2 * s) (-β * (x₀ 0) ^ 2) t :=
        ((hasDerivAt_const t (x₀ 1)).sub
          ((hasDerivAt_id' t).const_mul (β * (x₀ 0) ^ 2))).congr_deriv (by ring)
      exact (hpoly.mul (hexp_lin (2 * α))).congr_deriv (by
        simp only [bruntonLuschField_apply_one, bruntonLuschFlow_apply_one,
          bruntonLuschFlow_apply_zero, hβ, ↓reduceIte, hsq]; ring)
    · rw [show (fun s ↦ bruntonLuschFlow α β s x₀ 1) =
        fun s ↦ (x₀ 1 - (β / (β - 2 * α)) * (x₀ 0) ^ 2) * Real.exp (β * s) +
          (β / (β - 2 * α)) * (x₀ 0) ^ 2 * Real.exp (2 * α * s) from funext fun s ↦ by
            simp [bruntonLuschFlow_apply_one, hβ]]
      have hne : β - 2 * α ≠ 0 := sub_ne_zero.mpr hβ
      exact (((hexp_lin β).const_mul (x₀ 1 - (β / (β - 2 * α)) * (x₀ 0) ^ 2)).add
        ((hexp_lin (2 * α)).const_mul ((β / (β - 2 * α)) * (x₀ 0) ^ 2))).congr_deriv (by
          simp only [bruntonLuschField_apply_one, bruntonLuschFlow_apply_one,
            bruntonLuschFlow_apply_zero, hβ, ↓reduceIte, hsq]; field_simp; ring)
/-- Matrix-exponential Koopman evolution for all `α, β ∈ ℝ` and `t ≥ 0`:
`bruntonLuschObs (bruntonLuschFlow α β t x₀) = exp(t • bruntonLuschMat α β) *ᵥ bruntonLuschObs x₀`.
-/
theorem bruntonLuschObs_flow_eq_exp_mulVec (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) (x₀ : Fin 2 → ℝ) :
    bruntonLuschObs (bruntonLuschFlow α β t x₀) =
      NormedSpace.exp (t • bruntonLuschMat α β) *ᵥ bruntonLuschObs x₀ := by
  have hΦ := isSemiflow_bruntonLuschFlow α β
  have hderiv : ∀ (x : Fin 2 → ℝ) (s : ℝ),
      HasDerivAt (fun u ↦ bruntonLuschObs (bruntonLuschFlow α β u x))
        (bruntonLuschMat α β *ᵥ bruntonLuschObs (bruntonLuschFlow α β s x)) s := fun x s ↦
    hasDerivAt_pi.mpr fun k ↦
      hasDerivAt_bruntonLuschObs α β (hasDerivAt_bruntonLuschFlow α β x s) k
  have hcont : HasContinuousKoopmanOrbit (bruntonLuschFlow α β) bruntonLuschObs := fun x ↦
    (Differentiable.continuous fun s ↦ (hderiv x s).differentiableAt).continuousOn
  have hgen : HasKoopmanGenerator (bruntonLuschFlow α β) bruntonLuschObs
      (fun x ↦ bruntonLuschMat α β *ᵥ bruntonLuschObs x) := fun x ↦ by
    have h0 := hderiv x 0; rw [hΦ.map_zero x] at h0; exact h0.hasDerivWithinAt
  exact hΦ.eq_exp_matrix_mulVec_of_hasKoopmanGenerator hcont hgen ht x₀
/-- Non-resonant (`β ≠ 2 α`) Koopman modal closed form of `bruntonLuschObs` starting from `(1, 1)`.
-/
theorem bruntonLuschObs_flow_ones_of_ne {α β : ℝ} (hβ : β ≠ 2 * α) (t : ℝ) :
    bruntonLuschObs (bruntonLuschFlow α β t ![1, 1]) =
      Real.exp (α * t) • ![1, 0, 0] + ((-2 * α / (β - 2 * α)) * Real.exp (β * t)) • ![0, 1, 0] +
        Real.exp (2 * α * t) • ![0, β / (β - 2 * α), 1] := by
  have hne : β - 2 * α ≠ 0 := sub_ne_zero.mpr hβ
  have hsq : (Real.exp (α * t)) ^ 2 = Real.exp (2 * α * t) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  ext k; fin_cases k
  · simp
  · simp only [Fin.mk_one, bruntonLuschObs_apply_one, bruntonLuschFlow_apply_one, hβ, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_add]; field_simp; ring
  · simp [hsq]
/-- Non-resonant (`β ≠ 2 α`) state-space trajectory of `bruntonLuschFlow` starting from `(1, 1)`. -/
theorem bruntonLuschFlow_ones_of_ne {α β : ℝ} (hβ : β ≠ 2 * α) (t : ℝ) :
    bruntonLuschFlow α β t ![1, 1] =
      ![Real.exp (α * t),
        (-2 * α / (β - 2 * α)) * Real.exp (β * t) + (β / (β - 2 * α)) * Real.exp (2 * α * t)] := by
  have hne : β - 2 * α ≠ 0 := sub_ne_zero.mpr hβ
  ext i; fin_cases i
  · simp
  · simp only [Fin.mk_one, bruntonLuschFlow_apply_one, hβ, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one]; field_simp; ring
/-- At resonance `α = 1, β = 2` (`β = 2 α`) with initial state `(1, 1)`, no pure-exponential modal
combination `x₂(t) = c₁ e^{1 t} + c₂ e^{2 t} + c₃ e^{2·1 t}` satisfies `x₂(0) = 1` and
`x₂'(t) = 2 (x₂(t) - e^{2 t})` on `ℝ`, whereas `bruntonLuschFlow 1 2` solves the initial-value
problem globally via `(e^t, (1 - 2 t) e^{2 t})`. -/
theorem not_exists_exp_modal_bruntonLusch_resonant :
    (¬ ∃ c₁ c₂ c₃ : ℝ,
        let x₂ : ℝ → ℝ := fun t ↦
          c₁ * Real.exp (1 * t) + c₂ * Real.exp (2 * t) + c₃ * Real.exp (2 * 1 * t)
        x₂ 0 = 1 ∧ ∀ t : ℝ, HasDerivAt x₂ (2 * (x₂ t - Real.exp (2 * t))) t) ∧
      bruntonLuschFlow 1 2 0 ![1, 1] = ![1, 1] ∧
      ∀ t : ℝ, bruntonLuschFlow 1 2 t ![1, 1] = ![Real.exp t, (1 - 2 * t) * Real.exp (2 * t)] ∧
        ∀ i : Fin 2, HasDerivAt (fun s ↦ bruntonLuschFlow 1 2 s ![1, 1] i)
          (bruntonLuschField 1 2 (bruntonLuschFlow 1 2 t ![1, 1]) i) t := by
  refine ⟨?_, (isSemiflow_bruntonLuschFlow 1 2).map_zero ![1, 1], fun t ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨c₁, c₂, c₃, hx0, hode⟩
    have htrue : ∀ t : ℝ, HasDerivAt (fun s ↦ c₁ * Real.exp (1 * s) + c₂ * Real.exp (2 * s) +
        c₃ * Real.exp (2 * 1 * s)) (c₁ * Real.exp t + 2 * (c₂ + c₃) * Real.exp (2 * t)) t :=
      fun t ↦ by
        have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (1 * s)) (Real.exp t) t := by
          simpa using (hasDerivAt_id' t).exp
        have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t :=
          (((hasDerivAt_id' t).const_mul (2 : ℝ)).congr_deriv (mul_one _)).exp.congr_deriv
            (mul_comm _ _)
        have hd3 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * 1 * s)) (2 * Real.exp (2 * t)) t := by
          simpa only [mul_one] using hd2
        exact (((hd1.const_mul c₁).add (hd2.const_mul c₂)).add (hd3.const_mul c₃)).congr_deriv
          (by ring)
    dsimp only at hx0 hode; have hinit : c₁ + c₂ + c₃ = 1 := by simpa using hx0
    have h0 := (htrue 0).unique (hode 0); simp only [mul_zero, Real.exp_zero, mul_one] at h0
    have h1 := (htrue 1).unique (hode 1); simp only [mul_one] at h1
    rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]] at h1
    nlinarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  · ext i; fin_cases i <;> simp
  · exact hasDerivAt_bruntonLuschFlow 1 2 ![1, 1] t
end BruntonLusch

/-! ### 9. Conjugate Multiplicity, Real-System Reality, and Checkpoint Elapsed-Time Analysis -/

section SpectralAndAlgorithmDiagnostics
/-- For any real matrix `K : Matrix ι ι ℝ` and `lam ∈ ℂ`, the algebraic multiplicity
`rootMultiplicity` of `star lam` in `(K.map Complex.ofReal).charpoly` equals that of `lam`. -/
theorem rootMultiplicity_charpoly_star_of_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (lam : ℂ) :
    (K.map Complex.ofReal).charpoly.rootMultiplicity (star lam) =
      (K.map Complex.ofReal).charpoly.rootMultiplicity lam := by
  let p : ℂ[X] := (K.map Complex.ofReal).charpoly
  have hp_ne : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hp_map : p.map (starRingEnd ℂ) = p := by
    rw [show p = K.charpoly.map Complex.ofRealHom from Matrix.charpoly_map K Complex.ofRealHom,
      Polynomial.map_map]; congr 1; ext r; simp [Complex.conj_ofReal]
  have hle : ∀ z : ℂ, p.rootMultiplicity z ≤ p.rootMultiplicity (star z) := fun z ↦ by
    rw [Polynomial.le_rootMultiplicity_iff hp_ne]
    obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd p z
    exact ⟨q.map (starRingEnd ℂ), by
      simpa only [hp_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C, RCLike.star_def] using
          congrArg (Polynomial.map (starRingEnd ℂ)) hq⟩
  exact le_antisymm (by simpa only [star_star] using hle (star lam)) (hle lam)
/-- If a real matrix `K : Matrix ι ι ℝ` has a nonzero eigenvector `v` with non-real eigenvalue
`lam` (`lam.im ≠ 0`), then `star lam ≠ lam` and `![v, star v]` is `ℂ`-linearly independent. -/
theorem linearIndependent_conj_eigenvector_of_im_ne_zero {ι : Type*} [Fintype ι]
    (K : Matrix ι ι ℝ) {v : ι → ℂ} {lam : ℂ} (him : lam.im ≠ 0) (hv0 : v ≠ 0)
    (hv : K.map Complex.ofReal *ᵥ v = lam • v) :
    star lam ≠ lam ∧ LinearIndependent ℂ ![v, star v] := by
  have hstar_ne : star lam ≠ lam := fun heq ↦ by
    have him_eq := congrArg Complex.im heq
    simp only [Complex.star_def, Complex.conj_im] at him_eq; exact him (by linarith)
  refine ⟨hstar_ne, Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_⟩
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
  have hK : K.map Complex.ofReal *ᵥ (g 0 • v + g 1 • star v) = 0 := by rw [hg, Matrix.mulVec_zero]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv,
    conj_eigenvector_of_real_matrix K hv] at hK
  obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv0
  have hgi := congrFun hg i; have hKi := congrFun hK i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.star_apply, smul_eq_mul] at hgi hKi
  have hdiff : (g 1 * (star lam - lam)) * star (v i) = 0 := by linear_combination hKi - lam * hgi
  have hg1 : g 1 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (star_ne_zero.mpr hvi))).resolve_right
      (sub_ne_zero.mpr hstar_ne)
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_mul, add_zero] at hgi; exact (mul_eq_zero.mp hgi).resolve_right hvi
  fin_cases j <;> [exact hg0; exact hg1]
/-- Direct 1D real-system modal reality: for any real scalar field `f : ℝ → ℝ`, real observable
`g : ℝ → ℝ`, and invertible eigendecomposition `(V, lam)` of `askLocalGen1D kind f x₀ r m`, the
complex modal sum `askSingleEval` has zero imaginary part. -/
theorem askLocalGen1D_singleEval_im_eq_zero (kind : CollocKind) (f g : ℝ → ℝ) (x₀ r : ℝ) (m : ℕ)
    {V : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ} {lam : Fin (2 * m + 1) → ℂ}
    (hdiag : (askLocalGen1D kind f x₀ r m).map Complex.ofReal * V = V * Matrix.diagonal lam)
    (hV : IsUnit V.det) (i₀ : Fin (2 * m + 1)) (t : ℝ) :
    (askSingleEval V lam (fun j ↦ g (askGrid1D kind x₀ r m j)) i₀ t).im = 0 :=
  askSingleEval_im_eq_zero (askLocalGen1D kind f x₀ r m) hdiag hV _ i₀ t
/-- Collocation matrix of a real vector observable `g : (Fin 2 → ℝ) → (Fin d → ℝ)` on the 2D local
tensor grid centered at `x₀` with radii `r`. -/
noncomputable def askObsMat2D {d : ℕ} (kind : CollocKind) (g : (Fin 2 → ℝ) → (Fin d → ℝ))
    (x₀ r : Fin 2 → ℝ) (m : ℕ) : Matrix (Fin (2 * m + 1) × Fin (2 * m + 1)) (Fin d) ℝ :=
  Matrix.of fun p l ↦ g ![collocNode kind (x₀ 0 - r 0) (x₀ 0 + r 0) (2 * m) p.2,
    collocNode kind (x₀ 1 - r 1) (x₀ 1 + r 1) (2 * m) p.1] l
theorem askObsMat2D_def {d : ℕ} (kind : CollocKind) (g : (Fin 2 → ℝ) → (Fin d → ℝ))
    (x₀ r : Fin 2 → ℝ) (m : ℕ) : askObsMat2D kind g x₀ r m = Matrix.of fun p l ↦
      g ![collocNode kind (x₀ 0 - r 0) (x₀ 0 + r 0) (2 * m) p.2,
        collocNode kind (x₀ 1 - r 1) (x₀ 1 + r 1) (2 * m) p.1] l := rfl
@[simp, grind =] theorem askObsMat2D_apply {d : ℕ} (kind : CollocKind)
    (g : (Fin 2 → ℝ) → (Fin d → ℝ)) (x₀ r : Fin 2 → ℝ) (m : ℕ)
    (p : Fin (2 * m + 1) × Fin (2 * m + 1)) (l : Fin d) : askObsMat2D kind g x₀ r m p l =
      g ![collocNode kind (x₀ 0 - r 0) (x₀ 0 + r 0) (2 * m) p.2,
        collocNode kind (x₀ 1 - r 1) (x₀ 1 + r 1) (2 * m) p.1] l := rfl
/-- Direct 2D real-system modal reality: for any real planar field `f`, real vector observable `g`,
and invertible eigendecomposition `(V, lam)` of `askLocalGen2D kind f x₀ r m`, every component of
`askVecEval` has zero imaginary part. -/
theorem askLocalGen2D_vecEval_im_eq_zero {d : ℕ} (kind : CollocKind)
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (g : (Fin 2 → ℝ) → (Fin d → ℝ)) (x₀ r : Fin 2 → ℝ) (m : ℕ)
    {V : Matrix (Fin (2 * m + 1) × Fin (2 * m + 1)) (Fin (2 * m + 1) × Fin (2 * m + 1)) ℂ}
    {lam : (Fin (2 * m + 1) × Fin (2 * m + 1)) → ℂ}
    (hdiag : (askLocalGen2D kind f x₀ r m).map Complex.ofReal * V = V * Matrix.diagonal lam)
    (hV : IsUnit V.det) (p₀ : Fin (2 * m + 1) × Fin (2 * m + 1)) (t : ℝ) (l : Fin d) :
    (askVecEval V lam (askObsMat2D kind g x₀ r m) p₀ t l).im = 0 :=
  askVecEval_im_eq_zero (askLocalGen2D kind f x₀ r m) hdiag hV _ p₀ t l
/-- Collocation matrix of a real vector observable `g : (Fin 3 → ℝ) → (Fin d → ℝ)` on the 3D local
tensor grid centered at `x₀` with radii `r`. -/
noncomputable def askObsMat3D {d : ℕ} (kind : CollocKind) (g : (Fin 3 → ℝ) → (Fin d → ℝ))
    (x₀ r : Fin 3 → ℝ) (m : ℕ) :
    Matrix (Fin (2 * m + 1) × (Fin (2 * m + 1) × Fin (2 * m + 1))) (Fin d) ℝ :=
  Matrix.of fun p l ↦ g ![collocNode kind (x₀ 0 - r 0) (x₀ 0 + r 0) (2 * m) p.2.2,
    collocNode kind (x₀ 1 - r 1) (x₀ 1 + r 1) (2 * m) p.2.1,
    collocNode kind (x₀ 2 - r 2) (x₀ 2 + r 2) (2 * m) p.1] l
theorem askObsMat3D_def {d : ℕ} (kind : CollocKind) (g : (Fin 3 → ℝ) → (Fin d → ℝ))
    (x₀ r : Fin 3 → ℝ) (m : ℕ) : askObsMat3D kind g x₀ r m = Matrix.of fun p l ↦
      g ![collocNode kind (x₀ 0 - r 0) (x₀ 0 + r 0) (2 * m) p.2.2,
        collocNode kind (x₀ 1 - r 1) (x₀ 1 + r 1) (2 * m) p.2.1,
        collocNode kind (x₀ 2 - r 2) (x₀ 2 + r 2) (2 * m) p.1] l := rfl
@[simp, grind =] theorem askObsMat3D_apply {d : ℕ} (kind : CollocKind)
    (g : (Fin 3 → ℝ) → (Fin d → ℝ)) (x₀ r : Fin 3 → ℝ) (m : ℕ)
    (p : Fin (2 * m + 1) × (Fin (2 * m + 1) × Fin (2 * m + 1))) (l : Fin d) :
    askObsMat3D kind g x₀ r m p l = g ![collocNode kind (x₀ 0 - r 0) (x₀ 0 + r 0) (2 * m) p.2.2,
      collocNode kind (x₀ 1 - r 1) (x₀ 1 + r 1) (2 * m) p.2.1,
      collocNode kind (x₀ 2 - r 2) (x₀ 2 + r 2) (2 * m) p.1] l := rfl
/-- Direct 3D real-system modal reality: for any real 3D field `f`, real vector observable `g`,
and invertible eigendecomposition `(V, lam)` of `askLocalGen3D kind f x₀ r m`, every component of
`askVecEval` has zero imaginary part. -/
theorem askLocalGen3D_vecEval_im_eq_zero {d : ℕ} (kind : CollocKind)
    (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (g : (Fin 3 → ℝ) → (Fin d → ℝ)) (x₀ r : Fin 3 → ℝ) (m : ℕ)
    {V : Matrix (Fin (2 * m + 1) × (Fin (2 * m + 1) × Fin (2 * m + 1)))
      (Fin (2 * m + 1) × (Fin (2 * m + 1) × Fin (2 * m + 1))) ℂ}
    {lam : (Fin (2 * m + 1) × (Fin (2 * m + 1) × Fin (2 * m + 1))) → ℂ}
    (hdiag : (askLocalGen3D kind f x₀ r m).map Complex.ofReal * V = V * Matrix.diagonal lam)
    (hV : IsUnit V.det) (p₀ : Fin (2 * m + 1) × (Fin (2 * m + 1) × Fin (2 * m + 1)))
    (t : ℝ) (l : Fin d) : (askVecEval V lam (askObsMat3D kind g x₀ r m) p₀ t l).im = 0 :=
  askVecEval_im_eq_zero (askLocalGen3D kind f x₀ r m) hdiag hV _ p₀ t l
/-- Concrete separation between elapsed time from the active `baseTime` and naive step time from
the immediately preceding checkpoint when no domain update occurs: for `x' = 1`, `x₀ = 0`,
`r = 10`, `γ = 0.5`, `m = 1` (`N = 2`), `τ_k = k`, `n = 2`, and `T = 3`, neither checkpoint `k = 1`
nor `k = 2` triggers a domain update (`decompCount = 1`, `baseTime = 0`), `askRun1D` returns the
exact value `3` using `T - baseTime = 3 - 0`, whereas evaluating the active solver at `T - τ_2 =
3 - 2` returns `1 ≠ 3`. -/
theorem askRun1D_vs_naive_prev_checkpoint_erratum :
    let evalConst : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) :=
      fun c dt _ ↦ askStepEval1D .chebyshevLobatto (fun _ ↦ 1) id (c 0) 10 1 dt
    let τ : ℕ → ℝ := fun k ↦ (k : ℝ)
    let s := askRunSteps evalConst (fun _ ↦ 10) 0.5 τ 2 (fun _ ↦ 0)
    s.decompCount = 1 ∧ s.baseTime = 0 ∧
      askRun1D .chebyshevLobatto (fun _ ↦ 1) 10 0.5 1 τ 2 0 3 = 3 ∧
      askStepEval1D .chebyshevLobatto (fun _ ↦ 1) id 0 10 1 ((3 : ℝ) - τ 2) = 1 ∧
      askStepEval1D .chebyshevLobatto (fun _ ↦ 1) id 0 10 1 ((3 : ℝ) - τ 2) ≠
        askRun1D .chebyshevLobatto (fun _ ↦ 1) 10 0.5 1 τ 2 0 3 := by
  dsimp only
  let evalConst : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) :=
    fun c dt _ ↦ askStepEval1D .chebyshevLobatto (fun _ ↦ 1) id (c 0) 10 1 dt
  let τ : ℕ → ℝ := fun k ↦ (k : ℝ)
  have heval : ∀ c dt : ℝ,
      askStepEval1D .chebyshevLobatto (fun _ ↦ 1) id c 10 1 dt = c + dt := fun c dt ↦
    (askLocalGen1D_const_non_diag_and_exact .chebyshevLobatto c (by norm_num) le_rfl dt).2.2
  have hkeep_step : ∀ (xPrev tNext : ℝ), -5 ≤ tNext → tNext ≤ 5 →
      askStep evalConst (fun _ ↦ 10) 0.5 tNext ⟨0, fun _ ↦ 0, fun _ ↦ xPrev, 1⟩ =
        ⟨0, fun _ ↦ 0, fun _ ↦ tNext, 1⟩ := fun xPrev tNext hlo hhi ↦ by
    have hk : inAcceptableRegion (evalConst (fun _ ↦ 0) (tNext - 0))
        ((⟨0, fun _ ↦ 0, fun _ ↦ xPrev, 1⟩ : AskState 1).lower fun _ ↦ 10)
        ((⟨0, fun _ ↦ 0, fun _ ↦ xPrev, 1⟩ : AskState 1).upper fun _ ↦ 10) (fun _ ↦ 10) 0.5 := by
      rw [inAcceptableRegion_iff]
      intro _; simp only [AskState.lower_apply, AskState.upper_apply, evalConst, heval]
      exact ⟨by linarith, by linarith⟩
    rw [askStep_eq_keep _ _ _ _ _ hk]; congr 1; ext _; simp [evalConst, heval]
  have hs2 : askRunSteps evalConst (fun _ ↦ 10) 0.5 τ 2 (fun _ ↦ 0) =
      ⟨0, fun _ ↦ 0, fun _ ↦ 2, 1⟩ := by
    rw [askRunSteps_succ, askRunSteps_succ, askRunSteps_zero, askInitState_def,
      hkeep_step 0 (τ 1) (by norm_num [τ]) (by norm_num [τ]),
      hkeep_step (τ 1) (τ 2) (by norm_num [τ]) (by norm_num [τ])]
    simp [τ]
  have hrun : askRun1D .chebyshevLobatto (fun _ ↦ 1) 10 0.5 1 τ 2 0 3 = 3 := by
    rw [askRun1D_def, askRun_def]
    change evalConst (askRunSteps evalConst (fun _ ↦ 10) 0.5 τ 2 (fun _ ↦ 0)).center
      (3 - (askRunSteps evalConst (fun _ ↦ 10) 0.5 τ 2 (fun _ ↦ 0)).baseTime) 0 = 3
    rw [hs2]; simp only [evalConst, heval]; norm_num
  have hnaive : askStepEval1D .chebyshevLobatto (fun _ ↦ 1) id 0 10 1 ((3 : ℝ) - τ 2) = 1 := by
    rw [heval]; simp only [τ]; norm_num
  exact ⟨by rw [hs2], by rw [hs2], hrun, hnaive, by rw [hnaive, hrun]; norm_num⟩
end SpectralAndAlgorithmDiagnostics

end Papers.arxiv_2202_09501
