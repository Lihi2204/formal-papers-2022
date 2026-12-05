module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Porous Elastic System with Microtemperature: Parameters, Spaces, Energy, and Weak Form

This module establishes the foundational mathematical objects for `arXiv:2205.04337` (*Energy decay
analysis for Porous elastic system with microtemperature : A second spectrum approach* by Hamza
Zougheib, Toufic El Arwadi, and Mohammad El-Hindi):

- Physical material and geometric constants (`PorousCoefficients`) satisfying positivity and the
  constitutive ellipticity condition `0 < μ * ξ - b ^ 2`.
- Canonical one-dimensional Lebesgue and Sobolev function spaces on `(0, l)`:
  `BeamL2 l` (`L²(0, l)`), `BeamH1 l` (`H¹(0, l)`), `BeamH10 l` (`H₀¹(0, l)`),
  `BeamH2 l` (`H²(0, l)`), `BeamH20 l` (`H²(0, l) ∩ H₀¹(0, l)`), and the 5-component phase space
  `PhaseSpaceH l = H₀¹(0, l) × H₀¹(0, l) × L²(0, l) × H₀¹(0, l) × L²(0, l)`.
- One-dimensional Sobolev integration by parts (`inner_h1Val_h1Grad_eq_trace_sub`,
  `inner_h10Val_h10Grad_eq_neg`), Poincaré's inequality (`norm_h10Val_sq_le_poincareConst`) with
  explicit Poincaré constant `poincareConst l = l ^ 2`, and weak-to-strong `H²(0, l) ∩ H₀¹(0, l)`
  regularity lifting (`exists_h20_of_weakLaplacian`).
- The system energy functional `energyQuadratic` and its completed-square positive-definite form
  `energy`, together with their equality (`energyQuadratic_eq_energy`), strict positive
  definiteness (`energy_eq_zero_iff`), norm equivalence on `PhaseSpaceH`, and the continuous
  dissipation law (`hasDerivAt_energy_of_strongVariational`).
- The weak variational equations `(W2.1)` and Definition 1 (`IsWeakSolution`, together with the
  pointwise strong variational formulation `IsStrongVariationalSolution`).

## Main declarations

- `Papers.«arxiv-2205.04337».PorousCoefficients`: constitutive and geometric parameters of
  `(1.1)–(1.5)`.
- `Papers.«arxiv-2205.04337».BeamL2`, `BeamH1`, `BeamH10`, `BeamH2`, `BeamH20`, `PhaseSpaceH`:
  canonical Lebesgue and Sobolev carriers on `(0, l)`.
- `Papers.«arxiv-2205.04337».poincareConst`, `norm_h10Val_sq_le_poincareConst`: Poincaré bound on
  `H₀¹(0, l)`.
- `Papers.«arxiv-2205.04337».exists_h20_of_weakLaplacian`: 1D elliptic `H² ∩ H₀¹` regularity lift.
- `Papers.«arxiv-2205.04337».energyQuadratic`, `energy`, `energyQuadratic_eq_energy`: quadratic and
  completed-square energy functionals and their algebraic equivalence.
- `Papers.«arxiv-2205.04337».IsWeakSolution`, `IsStrongVariationalSolution`: weak and pointwise
  variational solutions of `(1.1)–(1.5)`.

## Source correspondence

- `main.tex:137-166` (System `(1.1)–(1.5)` and constitutive assumptions) -> `PorousCoefficients`
- `main.tex:191-197` (Energy `E(t)` and dissipation law) -> `energyQuadratic`, `energy`,
  `energyQuadratic_eq_energy`, `hasDerivAt_energy_of_strongVariational`
- `main.tex:203-216` (Phase space `\mathcal{H}`, `(W2.1)`, Definition 1) -> `PhaseSpaceH`,
  `WeakEq1`, `WeakEq2`, `IsWeakSolution`, `IsStrongVariationalSolution`

## Formalization notes

None in the definitions of Section 1 and Definition 1; see `WellPosedness.lean` and `README.md` for
the differential-algebraic initial-data compatibility analysis of `(W2.1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_04337

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.W1p0.instInnerProductSpace

/-! ### Physical and geometric coefficients -/

/-- Constitutive material constants and beam length for the one-dimensional porous elastic system
with microtemperature and eliminated second spectrum (`(1.1)–(1.5)`). All eleven physical constants
are strictly positive and satisfy the porous-elastic ellipticity condition `0 < μ * ξ - b ^ 2`. -/
structure PorousCoefficients where
  /-- Mass density of the solid elastic matrix (`ρ > 0`). -/
  ρ : ℝ
  /-- Equilibrated inertia coupling constant (`J > 0`). -/
  J : ℝ
  /-- Porous-elastic coupling modulus (`b > 0`). -/
  b : ℝ
  /-- Elastic shear/longitudinal modulus (`μ > 0`). -/
  μ : ℝ
  /-- Equilibrated stress modulus (`δ > 0`). -/
  δ : ℝ
  /-- Volume-fraction stiffness modulus (`ξ > 0`). -/
  ξ : ℝ
  /-- Microtemperature-porosity coupling constant (`d > 0`). -/
  d : ℝ
  /-- Microtemperature capacity coefficient (`α > 0`). -/
  α : ℝ
  /-- Microtemperature conductivity (`κ > 0`). -/
  κ : ℝ
  /-- Net microtemperature dissipation coefficient `k = k₁ - k₂ > 0`. -/
  k : ℝ
  /-- Length of the spatial interval `(0, l)` (`l > 0`). -/
  l : ℝ
  /-- Positivity of `ρ`. -/
  ρ_pos : 0 < ρ
  /-- Positivity of `J`. -/
  J_pos : 0 < J
  /-- Positivity of `b`. -/
  b_pos : 0 < b
  /-- Positivity of `μ`. -/
  μ_pos : 0 < μ
  /-- Positivity of `δ`. -/
  δ_pos : 0 < δ
  /-- Positivity of `ξ`. -/
  ξ_pos : 0 < ξ
  /-- Positivity of `d`. -/
  d_pos : 0 < d
  /-- Positivity of `α`. -/
  α_pos : 0 < α
  /-- Positivity of `κ`. -/
  κ_pos : 0 < κ
  /-- Positivity of `k`. -/
  k_pos : 0 < k
  /-- Positivity of the beam length `l`. -/
  l_pos : 0 < l
  /-- Constitutive positive-definiteness condition `μ * ξ - b ^ 2 > 0`. -/
  μξ_sub_sq_pos : 0 < μ * ξ - b ^ 2

/-- Standard benchmark instance of `PorousCoefficients` with `μ = 2` and all other constants equal
to `1` (`μ * ξ - b ^ 2 = 1 > 0`). -/
@[expose]
def unitPorousCoefficients : PorousCoefficients where
  ρ := 1
  J := 1
  b := 1
  μ := 2
  δ := 1
  ξ := 1
  d := 1
  α := 1
  κ := 1
  k := 1
  l := 1
  ρ_pos := by norm_num
  J_pos := by norm_num
  b_pos := by norm_num
  μ_pos := by norm_num
  δ_pos := by norm_num
  ξ_pos := by norm_num
  d_pos := by norm_num
  α_pos := by norm_num
  κ_pos := by norm_num
  k_pos := by norm_num
  l_pos := by norm_num
  μξ_sub_sq_pos := by norm_num

/-- Numerical-simulation parameter set (`ρ = J = b = δ = ξ = d = α = κ = 10⁻³`, `k = 1`,
`μ = 10⁻²`, `l = 1`), satisfying `μ * ξ - b ^ 2 = 9 * 10⁻⁶ > 0`. -/
@[expose]
def simulationPorousCoefficients : PorousCoefficients where
  ρ := 1 / 1000
  J := 1 / 1000
  b := 1 / 1000
  μ := 1 / 100
  δ := 1 / 1000
  ξ := 1 / 1000
  d := 1 / 1000
  α := 1 / 1000
  κ := 1 / 1000
  k := 1
  l := 1
  ρ_pos := by norm_num
  J_pos := by norm_num
  b_pos := by norm_num
  μ_pos := by norm_num
  δ_pos := by norm_num
  ξ_pos := by norm_num
  d_pos := by norm_num
  α_pos := by norm_num
  κ_pos := by norm_num
  k_pos := by norm_num
  l_pos := by norm_num
  μξ_sub_sq_pos := by norm_num

instance instInhabitedPorousCoefficients : Inhabited PorousCoefficients :=
  ⟨unitPorousCoefficients⟩

namespace PorousCoefficients

/-- Positivity of the completed-square elastic modulus `μ - b ^ 2 / ξ`. -/
theorem μ_sub_b_sq_div_ξ_pos (P : PorousCoefficients) : 0 < P.μ - P.b ^ 2 / P.ξ := by
  have hξ := P.ξ_pos
  have h : 0 < (P.μ * P.ξ - P.b ^ 2) / P.ξ := div_pos P.μξ_sub_sq_pos hξ
  have heq : (P.μ * P.ξ - P.b ^ 2) / P.ξ = P.μ - P.b ^ 2 / P.ξ := by
    field_simp [hξ.ne']
  rwa [heq] at h

/-- Positivity of `J * ρ / b`. -/
theorem Jρ_div_b_pos (P : PorousCoefficients) : 0 < P.J * P.ρ / P.b :=
  div_pos (mul_pos P.J_pos P.ρ_pos) P.b_pos

/-- Positivity of `J * μ / b`. -/
theorem Jμ_div_b_pos (P : PorousCoefficients) : 0 < P.J * P.μ / P.b :=
  div_pos (mul_pos P.J_pos P.μ_pos) P.b_pos

/-- Positivity of `Real.sqrt ξ`. -/
theorem sqrt_ξ_pos (P : PorousCoefficients) : 0 < Real.sqrt P.ξ :=
  Real.sqrt_pos.mpr P.ξ_pos

end PorousCoefficients

/-! ### Canonical one-dimensional Lebesgue and Sobolev spaces on `(0, l)` -/

/-- The open spatial beam interval `(0, l)` as an `Opens ℝ`. -/
abbrev beamInterval (l : ℝ) : Opens ℝ := ⟨Ioo 0 l, isOpen_Ioo⟩

/-- Canonical `L²(0, l)` space of square-integrable real functions on `(0, l)`. -/
abbrev BeamL2 (l : ℝ) : Type := Lp ℝ 2 (volume.restrict (beamInterval l : Set ℝ))

/-- Canonical first-order Sobolev space `H¹(0, l) = W^{1,2}(0, l)`. -/
abbrev BeamH1 (l : ℝ) : Type := TauCeti.W1p volume (beamInterval l) 2

/-- Canonical homogeneous-Dirichlet Sobolev space `H₀¹(0, l) = W₀^{1,2}(0, l)`. -/
abbrev BeamH10 (l : ℝ) : Type := TauCeti.W1p0 volume (beamInterval l) 2

/-- Canonical second-order Sobolev space `H²(0, l) = W^{2,2}(0, l)`. -/
abbrev BeamH2 (l : ℝ) : Type := TauCeti.Wkp volume (beamInterval l) 2 2

/-- The closed linear subspace `H²(0, l) ∩ H₀¹(0, l)` inside `H²(0, l)`, cut out as the preimage
of `W₀^{1,2}(0, l)` under the continuous first-order forgetful map `Wkp.lowerOrderL 1`. -/
def beamH20Submodule (l : ℝ) : Submodule ℝ (BeamH2 l) :=
  (TauCeti.w1p0Submodule volume (beamInterval l) 2).toSubmodule.comap
    (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := beamInterval l) (p := 2) 1).toLinearMap

theorem mem_beamH20Submodule_iff {l : ℝ} (u : BeamH2 l) :
    u ∈ beamH20Submodule l ↔
      TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume (beamInterval l) 2 := by
  rw [beamH20Submodule, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_succ 0 u, TauCeti.Wkp.firstOrder_zero]
  rfl

/-- `beamH20Submodule l` is a closed subspace of `H²(0, l)`. -/
theorem isClosed_beamH20Submodule (l : ℝ) :
    IsClosed (beamH20Submodule l : Set (BeamH2 l)) :=
  (TauCeti.w1p0Submodule volume (beamInterval l) 2).isClosed.preimage
    (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := beamInterval l) (p := 2) 1).continuous

/-- Canonical Sobolev space `H²(0, l) ∩ H₀¹(0, l)` of `H²(0, l)` functions with vanishing boundary
traces at `0` and `l`. -/
abbrev BeamH20 (l : ℝ) : Type := ↥(beamH20Submodule l)

instance instCompleteSpaceBeamH20 (l : ℝ) : CompleteSpace (BeamH20 l) :=
  (isClosed_beamH20Submodule l).completeSpace_coe

/-- The 5-component Hilbert phase space
`\mathcal{H} = H₀¹(0, l) × H₀¹(0, l) × L²(0, l) × H₀¹(0, l) × L²(0, l)` for tuples
`(u, u_t, u_{tt}, φ, w)`. -/
abbrev PhaseSpaceH (l : ℝ) : Type :=
  BeamH10 l × BeamH10 l × BeamL2 l × BeamH10 l × BeamL2 l

/-- Continuous linear inclusion `H₀¹(0, l) →L[ℝ] L²(0, l)` reading the `L²` value. -/
def h10ValL (l : ℝ) : BeamH10 l →L[ℝ] BeamL2 l :=
  TauCeti.W1p0.valueL (mu := volume) (Omega := beamInterval l) (p := 2)

@[simp]
theorem h10ValL_apply {l : ℝ} (u : BeamH10 l) :
    h10ValL l u = TauCeti.W1p.value (u : BeamH1 l) :=
  TauCeti.W1p0.valueL_apply u

/-- Injectivity of `H₀¹(0, l) → L²(0, l)`. -/
theorem h10ValL_injective (l : ℝ) : Function.Injective (h10ValL l) := by
  intro u v huv
  apply Subtype.ext
  apply TauCeti.W1p.ext_value
  simpa only [h10ValL_apply] using huv

/-- Density of `H₀¹(0, l)` inside `L²(0, l)`. -/
theorem denseRange_h10ValL (l : ℝ) : DenseRange (h10ValL l) :=
  TauCeti.W1p0.denseRange_valueL_two

/-- Continuous linear spatial derivative operator `∂_x : H₀¹(0, l) →L[ℝ] L²(0, l)`. -/
def h10GradL (l : ℝ) : BeamH10 l →L[ℝ] BeamL2 l :=
  (TauCeti.W1p.gradientL (mu := volume) (Omega := beamInterval l) (p := 2)).comp
    (TauCeti.w1p0Submodule volume (beamInterval l) 2).toSubmodule.subtypeL

@[simp]
theorem h10GradL_apply {l : ℝ} (u : BeamH10 l) :
    h10GradL l u = TauCeti.W1p.gradient (u : BeamH1 l) := by
  rw [h10GradL, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    TauCeti.W1p.gradientL_apply]

/-- Squared norm decomposition `‖u‖² = ‖u‖_{L²}² + ‖u_x‖_{L²}²` on `H₀¹(0, l)`. -/
theorem norm_h10_sq_eq {l : ℝ} (u : BeamH10 l) :
    ‖u‖ ^ 2 = ‖h10ValL l u‖ ^ 2 + ‖h10GradL l u‖ ^ 2 := by
  rw [h10ValL_apply, h10GradL_apply]
  exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : BeamH1 l)

/-- Continuous linear forgetful inclusion `H²(0, l) ∩ H₀¹(0, l) →L[ℝ] H₀¹(0, l)`. -/
def h20ToH10L (l : ℝ) : BeamH20 l →L[ℝ] BeamH10 l :=
  LinearMap.mkContinuous
    { toFun u := ⟨TauCeti.Wkp.lowerOrder 1 (u : BeamH2 l),
        (mem_beamH20Submodule_iff (u : BeamH2 l)).mp u.2⟩
      map_add' u v := by
        apply Subtype.ext
        simp only [Submodule.coe_add, ← TauCeti.Wkp.lowerOrderL_apply, map_add]
        rfl
      map_smul' c u := by
        apply Subtype.ext
        simp only [RingHom.id_apply, SetLike.val_smul, ← TauCeti.Wkp.lowerOrderL_apply, map_smul]
        rfl }
    1 fun u ↦ by
      rw [one_mul]
      exact TauCeti.Wkp.norm_lowerOrder_le 1 (u : BeamH2 l)

theorem coe_h20ToH10L_apply {l : ℝ} (u : BeamH20 l) :
    ((h20ToH10L l u : BeamH10 l) : BeamH1 l) = TauCeti.Wkp.lowerOrder 1 (u : BeamH2 l) := by
  rw [h20ToH10L, LinearMap.mkContinuous_apply]
  rfl

/-- Injectivity of `H²(0, l) ∩ H₀¹(0, l) → H₀¹(0, l)`. -/
theorem h20ToH10L_injective (l : ℝ) : Function.Injective (h20ToH10L l) := by
  intro u v huv
  apply Subtype.ext
  apply TauCeti.Wkp.ext_lowerOrder 1
  have hcoe := congrArg Subtype.val huv
  rw [coe_h20ToH10L_apply, coe_h20ToH10L_apply] at hcoe
  exact hcoe

/-- Continuous linear `L²(0, l)` evaluation on `H²(0, l) ∩ H₀¹(0, l)`. -/
def h20ValL (l : ℝ) : BeamH20 l →L[ℝ] BeamL2 l :=
  (h10ValL l).comp (h20ToH10L l)

theorem h20ValL_apply {l : ℝ} (u : BeamH20 l) :
    h20ValL l u = h10ValL l (h20ToH10L l u) := (rfl)

/-- Continuous linear first derivative `u_x ∈ L²(0, l)` on `H²(0, l) ∩ H₀¹(0, l)`. -/
def h20GradL (l : ℝ) : BeamH20 l →L[ℝ] BeamL2 l :=
  (h10GradL l).comp (h20ToH10L l)

theorem h20GradL_apply {l : ℝ} (u : BeamH20 l) :
    h20GradL l u = h10GradL l (h20ToH10L l u) := (rfl)

private def h20DerivH1Fun (l : ℝ) (u : BeamH20 l) : BeamH1 l :=
  TauCeti.Wkp.derivW1pL 0 l 2 (u : BeamH2 l)

/-- Continuous linear first derivative `u_x ∈ H¹(0, l)` on `H²(0, l) ∩ H₀¹(0, l)`. -/
def h20DerivH1L (l : ℝ) : BeamH20 l →L[ℝ] BeamH1 l :=
  LinearMap.mkContinuous
    { toFun := h20DerivH1Fun l
      map_add' u v := by
        simp only [h20DerivH1Fun, Submodule.coe_add, map_add]
      map_smul' c u := by
        simp only [h20DerivH1Fun, RingHom.id_apply, SetLike.val_smul, map_smul] }
    2 fun u ↦ by
      change ‖TauCeti.Wkp.derivW1pL 0 l 2 (u : BeamH2 l)‖ ≤ 2 * ‖u‖
      calc ‖TauCeti.Wkp.derivW1pL 0 l 2 (u : BeamH2 l)‖
          ≤ ‖TauCeti.Wkp.derivW1pL 0 l 2‖ * ‖(u : BeamH2 l)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 2 * ‖u‖ :=
            mul_le_mul_of_nonneg_right TauCeti.Wkp.norm_derivW1pL_le (norm_nonneg _)

theorem value_h20DerivH1L {l : ℝ} (u : BeamH20 l) :
    TauCeti.W1p.value (h20DerivH1L l u) = h20GradL l u := by
  rw [h20DerivH1L, LinearMap.mkContinuous_apply]
  change TauCeti.W1p.value (h20DerivH1Fun l u) = h20GradL l u
  rw [h20DerivH1Fun, TauCeti.Wkp.value_derivW1pL, h20GradL_apply, h10GradL_apply,
    coe_h20ToH10L_apply]

/-- Continuous linear second derivative `u_{xx} ∈ L²(0, l)` on `H²(0, l) ∩ H₀¹(0, l)`. -/
def h20LaplacianL (l : ℝ) : BeamH20 l →L[ℝ] BeamL2 l :=
  (TauCeti.W1p.gradientL (mu := volume) (Omega := beamInterval l) (p := 2)).comp (h20DerivH1L l)

theorem h20LaplacianL_apply {l : ℝ} (u : BeamH20 l) :
    h20LaplacianL l u = TauCeti.W1p.gradient (h20DerivH1L l u) := by
  rw [h20LaplacianL, ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply]

/-! ### One-dimensional Sobolev integration by parts, Poincaré inequality, and `H²` lifting -/

private theorem inner_beamL2_eq_intervalIntegral {l : ℝ} (hl : 0 < l) (f g : BeamL2 l) :
    ⟪f, g⟫_ℝ = ∫ x in (0 : ℝ)..l, f x * g x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hl.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards with x _
  simp [mul_comm]

/-- One-dimensional Sobolev integration by parts on `H¹(0, l)`:
`⟪u, v_x⟫_{L²(0, l)} = u(l) v(l) - u(0) v(0) - ⟪u_x, v⟫_{L²(0, l)}`. -/
theorem inner_h1Val_h1Grad_eq_trace_sub {l : ℝ} (hl : 0 < l) (u v : BeamH1 l) :
    ⟪TauCeti.W1p.value u, TauCeti.W1p.gradient v⟫_ℝ =
      (TauCeti.W1p.intervalTraceL hl u).2 * (TauCeti.W1p.intervalTraceL hl v).2 -
        (TauCeti.W1p.intervalTraceL hl u).1 * (TauCeti.W1p.intervalTraceL hl v).1 -
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.value v⟫_ℝ := by
  have hu := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hl u
  have hv := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hl v
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hu hv
  have h1 : ⟪TauCeti.W1p.value u, TauCeti.W1p.gradient v⟫_ℝ =
      ∫ t in (0 : ℝ)..l,
        TauCeti.W1p.intervalRepresentativeL hl u (projIcc 0 l hl.le t) *
          TauCeti.W1p.gradient v t := by
    rw [inner_beamL2_eq_intervalIntegral hl, intervalIntegral.integral_of_le hl.le,
      intervalIntegral.integral_of_le hl.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hu] with t ht hmem
    rw [ht hmem]
  have h2 : ⟪TauCeti.W1p.gradient u, TauCeti.W1p.value v⟫_ℝ =
      ∫ t in (0 : ℝ)..l,
        TauCeti.W1p.gradient u t *
          TauCeti.W1p.intervalRepresentativeL hl v (projIcc 0 l hl.le t) := by
    rw [inner_beamL2_eq_intervalIntegral hl, intervalIntegral.integral_of_le hl.le,
      intervalIntegral.integral_of_le hl.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hv] with t ht hmem
    rw [ht hmem]
  rw [h1, h2]
  exact TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hl u v

/-- Integration by parts when the first factor lies in `H₀¹(0, l)` and the second in `H¹(0, l)`. -/
theorem inner_h10Val_h1Grad_eq_neg {l : ℝ} (hl : 0 < l) (u : BeamH10 l) (v : BeamH1 l) :
    ⟪h10ValL l u, TauCeti.W1p.gradient v⟫_ℝ = -⟪h10GradL l u, TauCeti.W1p.value v⟫_ℝ := by
  have htr : TauCeti.W1p.intervalTraceL hl (u : BeamH1 l) = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hl u.2
  have hibp := inner_h1Val_h1Grad_eq_trace_sub hl (u : BeamH1 l) v
  rw [htr] at hibp
  rw [h10ValL_apply, h10GradL_apply]
  simpa using hibp

/-- Integration by parts on `H₀¹(0, l)`: `⟪u, v_x⟫_{L²} = -⟪u_x, v⟫_{L²}`. -/
theorem inner_h10Val_h10Grad_eq_neg {l : ℝ} (hl : 0 < l) (u v : BeamH10 l) :
    ⟪h10ValL l u, h10GradL l v⟫_ℝ = -⟪h10GradL l u, h10ValL l v⟫_ℝ := by
  simpa only [h10ValL_apply, h10GradL_apply] using inner_h10Val_h1Grad_eq_neg hl u (v : BeamH1 l)

/-- Skew-symmetry corollary: `⟪u, u_x⟫_{L²(0, l)} = 0` for every `u ∈ H₀¹(0, l)`. -/
theorem inner_h10Val_h10Grad_self {l : ℝ} (hl : 0 < l) (u : BeamH10 l) :
    ⟪h10ValL l u, h10GradL l u⟫_ℝ = 0 := by
  have h := inner_h10Val_h10Grad_eq_neg hl u u
  have hc : ⟪h10GradL l u, h10ValL l u⟫_ℝ = ⟪h10ValL l u, h10GradL l u⟫_ℝ :=
    real_inner_comm _ _
  linarith

/-- Integration by parts for `u ∈ H²(0, l) ∩ H₀¹(0, l)` against `v ∈ H₀¹(0, l)`:
`⟪u_{xx}, v⟫_{L²(0, l)} = -⟪u_x, v_x⟫_{L²(0, l)}`. -/
theorem inner_h20Laplacian_h10Val_eq_neg {l : ℝ} (hl : 0 < l) (u : BeamH20 l) (v : BeamH10 l) :
    ⟪h20LaplacianL l u, h10ValL l v⟫_ℝ = -⟪h20GradL l u, h10GradL l v⟫_ℝ := by
  rw [real_inner_comm, h20LaplacianL_apply, inner_h10Val_h1Grad_eq_neg hl v (h20DerivH1L l u),
    value_h20DerivH1L, real_inner_comm]

/-- Explicit Poincaré constant `c_p = l ^ 2` for `H₀¹(0, l)`. -/
def poincareConst (l : ℝ) : ℝ := l ^ 2

theorem poincareConst_def (l : ℝ) : poincareConst l = l ^ 2 := (rfl)

theorem poincareConst_pos {l : ℝ} (hl : 0 < l) : 0 < poincareConst l :=
  sq_pos_of_pos hl

/-- One-dimensional Poincaré inequality on `H₀¹(0, l)`:
`‖v‖_{L²(0, l)}² ≤ poincareConst l * ‖v_x‖_{L²(0, l)}²`. -/
theorem norm_h10Val_sq_le_poincareConst {l : ℝ} (hl : 0 < l) (v : BeamH10 l) :
    ‖h10ValL l v‖ ^ 2 ≤ poincareConst l * ‖h10GradL l v‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (beamInterval l : Set ℝ)) :=
    ⟨by simp [beamInterval, Real.volume_Ioo]⟩
  have hae := TauCeti.W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule v.2
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae
  let g : BeamL2 l := h10GradL l v
  have hg_int : Integrable (fun s ↦ |g s|) (volume.restrict (Ioo 0 l)) :=
    (Lp.memLp g).integrable (by norm_num) |>.abs
  have hcs : (∫ s in Ioo 0 l, |g s|) ^ 2 ≤ l * ‖g‖ ^ 2 := by
    have hone_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (beamInterval l : Set ℝ)) :=
      memLp_const (1 : ℝ)
    let oneLp : BeamL2 l := hone_mem.toLp (fun _ ↦ (1 : ℝ))
    let absLp : BeamL2 l := (Lp.memLp g).abs.toLp (fun s ↦ |g s|)
    have hone_ae : (oneLp : ℝ → ℝ) =ᵐ[volume.restrict (beamInterval l : Set ℝ)] fun _ ↦ (1 : ℝ) :=
      hone_mem.coeFn_toLp
    have habs_ae : (absLp : ℝ → ℝ) =ᵐ[volume.restrict (beamInterval l : Set ℝ)]
        fun s ↦ |g s| :=
      (Lp.memLp g).abs.coeFn_toLp
    have hinner : ⟪oneLp, absLp⟫_ℝ = ∫ s in Ioo 0 l, |g s| := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hone_ae, habs_ae] with s hs1 hs2
      change absLp s * oneLp s = |g s|
      rw [hs1, hs2]
      simp
    have hle := real_inner_le_norm oneLp absLp
    have hone_sq : ‖oneLp‖ ^ 2 = l := by
      rw [← Lp.integral_norm_sq_eq_norm_sq oneLp]
      have hc : ∫ s, ‖oneLp s‖ ^ 2 ∂volume.restrict (beamInterval l : Set ℝ) =
          ∫ _ in Ioo 0 l, (1 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [hone_ae] with s hs
        rw [hs]; simp
      rw [hc, setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left hl.le, smul_eq_mul,
        mul_one]
    have habs_sq : ‖absLp‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq absLp, ← Lp.integral_norm_sq_eq_norm_sq g]
      refine integral_congr_ae ?_
      filter_upwards [habs_ae] with s hs
      rw [hs]; simp
    have hnonneg : 0 ≤ ∫ s in Ioo 0 l, |g s| := integral_nonneg fun _ ↦ abs_nonneg _
    rw [← hinner] at hnonneg
    have hsq := mul_self_le_mul_self hnonneg hle
    calc (∫ s in Ioo 0 l, |g s|) ^ 2
        = ⟪oneLp, absLp⟫_ℝ ^ 2 := by rw [hinner]
      _ ≤ (‖oneLp‖ * ‖absLp‖) ^ 2 := by simpa [sq] using hsq
      _ = ‖oneLp‖ ^ 2 * ‖absLp‖ ^ 2 := mul_pow _ _ 2
      _ = l * ‖g‖ ^ 2 := by rw [hone_sq, habs_sq]
  have hpt : ∀ x ∈ Ioo 0 l, (∫ s in (0 : ℝ)..x, g s) ^ 2 ≤ l * ‖g‖ ^ 2 := by
    intro x hx
    rw [intervalIntegral.integral_of_le hx.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have habs : |∫ s in Ioo 0 x, g s| ≤ ∫ s in Ioo 0 l, |g s| := by
      calc |∫ s in Ioo 0 x, g s|
          ≤ ∫ s in Ioo 0 x, |g s| := abs_integral_le_integral_abs
        _ ≤ ∫ s in Ioo 0 l, |g s| :=
            setIntegral_mono_set hg_int (ae_of_all _ fun _ ↦ abs_nonneg _)
              (Filter.Eventually.of_forall (Ioo_subset_Ioo_right hx.2.le))
    have hsq : (∫ s in Ioo 0 x, g s) ^ 2 ≤ (∫ s in Ioo 0 l, |g s|) ^ 2 := by
      rw [← sq_abs (∫ s in Ioo 0 x, g s)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact hsq.trans hcs
  rw [h10ValL_apply, ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
  have hint_le : ∫ x in Ioo 0 l, (TauCeti.W1p.value (v : BeamH1 l) x) ^ 2 ≤
      ∫ _ in Ioo 0 l, l * ‖g‖ ^ 2 := by
    refine setIntegral_mono_ae_restrict
      ((Lp.memLp (TauCeti.W1p.value (v : BeamH1 l))).integrable_sq)
      (integrableOn_const (by simp [Real.volume_Ioo])) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with x hx hmem
    rw [hx hmem]
    have hg_eq : TauCeti.W1p.gradient (v : BeamH1 l) = g := (h10GradL_apply v).symm
    rw [hg_eq]
    exact hpt x hmem
  calc ∫ x in (beamInterval l : Set ℝ), (TauCeti.W1p.value (v : BeamH1 l) x) ^ 2
      ≤ ∫ _ in Ioo 0 l, l * ‖g‖ ^ 2 := hint_le
    _ = l * (l * ‖g‖ ^ 2) := by
        rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left hl.le, smul_eq_mul]
    _ = poincareConst l * ‖h10GradL l v‖ ^ 2 := by
        rw [poincareConst_def]; ring

/-- Injectivity of `∂_x : H₀¹(0, l) → L²(0, l)` for `0 < l`. -/
theorem h10GradL_injective {l : ℝ} (hl : 0 < l) : Function.Injective (h10GradL l) := by
  intro u v huv
  have hsub : h10GradL l (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hval : ‖h10ValL l (u - v)‖ ^ 2 ≤ 0 := by
    calc ‖h10ValL l (u - v)‖ ^ 2
        ≤ poincareConst l * ‖h10GradL l (u - v)‖ ^ 2 := norm_h10Val_sq_le_poincareConst hl (u - v)
      _ = 0 := by rw [hsub, norm_zero, sq, mul_zero, mul_zero]
  have hv0 : h10ValL l (u - v) = 0 := by
    have h0 : ‖h10ValL l (u - v)‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hval (sq_nonneg _))
    exact norm_eq_zero.mp h0
  exact sub_eq_zero.mp (h10ValL_injective l (by rw [hv0, map_zero]))

/-- Weak-to-strong elliptic regularity lift on `(0, l)`: if `u ∈ H₀¹(0, l)` and `g ∈ L²(0, l)`
satisfy `⟪u_x, v_x⟫_{L²(0, l)} = -⟪g, v⟫_{L²(0, l)}` for all `v ∈ H₀¹(0, l)`, then `u` lifts
uniquely to `U ∈ H²(0, l) ∩ H₀¹(0, l)` with `h20ToH10L l U = u` and `h20LaplacianL l U = g`. -/
theorem exists_h20_of_weakLaplacian {l : ℝ} (u : BeamH10 l) (g : BeamL2 l)
    (hweak : ∀ v : BeamH10 l, ⟪h10GradL l u, h10GradL l v⟫_ℝ = -⟪g, h10ValL l v⟫_ℝ) :
    ∃! U : BeamH20 l, h20ToH10L l U = u ∧ h20LaplacianL l U = g := by
  let smulOne : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  let D : Lp (ℝ →L[ℝ] ℝ) 2 (volume.restrict (beamInterval l : Set ℝ)) :=
    smulOne.compLpL 2 (volume.restrict (beamInterval l : Set ℝ)) g
  have hDae : (D : ℝ → ℝ →L[ℝ] ℝ) =ᵐ[volume.restrict (beamInterval l : Set ℝ)]
      fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g x) := by
    filter_upwards [
      smulOne.coeFn_compLpL (μ := volume.restrict (beamInterval l : Set ℝ)) (p := 2) g]
      with x hx
    rw [hx]; rfl
  have hd_line : TauCeti.HasWeakLineDerivOn volume (beamInterval l)
      (TauCeti.W1p.gradient (u : BeamH1 l)) g 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, TauCeti.W1p.locallyIntegrableOn_gradient (u : BeamH1 l),
      Lp.locallyIntegrableOn g (by norm_num), fun φ ↦ ?_⟩
    let vφ : BeamH10 l := ⟨TauCeti.W1p.ofTestFunctionₗ volume (beamInterval l) 2 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have hφ := hweak vφ
    have hgrad_eq : h10GradL l vφ =
        TauCeti.gradientTestFunctionLp (mu := volume) (Omega := beamInterval l) 2 φ := by
      rw [h10GradL_apply]
      exact TauCeti.W1p.gradient_ofTestFunctionₗ φ
    have hgrad_ae : (h10GradL l vφ : ℝ → ℝ) =ᵐ[volume.restrict (beamInterval l : Set ℝ)]
        fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 := by
      rw [hgrad_eq]
      have hφ1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
        (Omega := beamInterval l) 2 φ] with x hx
      rw [hx, ((hφ1.differentiable one_ne_zero) x).lineDeriv_eq_fderiv]
      have hinner : ⟪_root_.gradient (φ : ℝ → ℝ) x, (1 : ℝ)⟫_ℝ = fderiv ℝ (φ : ℝ → ℝ) x 1 := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      simpa [RCLike.inner_apply] using hinner
    have hval_ae : (h10ValL l vφ : ℝ → ℝ) =ᵐ[volume.restrict (beamInterval l : Set ℝ)] φ := by
      rw [h10ValL_apply]
      exact TauCeti.W1p.value_ofTestFunctionₗ_ae φ
    have hL : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • TauCeti.W1p.gradient (u : BeamH1 l) x =
        ⟪h10GradL l u, h10GradL l vφ⟫_ℝ := by
      have hind : Set.indicator (beamInterval l : Set ℝ)
          (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 • TauCeti.W1p.gradient (u : BeamH1 l) x) =
          (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 • TauCeti.W1p.gradient (u : BeamH1 l) x) := by
        apply Set.indicator_eq_self.mpr
        intro x hx
        simp only [Function.mem_support, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hx
        have hsupp : x ∈ tsupport (φ : ℝ → ℝ) := by
          by_contra hnot
          have hzero : (φ : ℝ → ℝ) =ᶠ[nhds x] 0 := by
            rw [Filter.EventuallyEq, eventually_nhds_iff]
            exact ⟨(tsupport (φ : ℝ → ℝ))ᶜ, fun y hy ↦ image_eq_zero_of_notMem_tsupport hy,
              (isClosed_tsupport (φ : ℝ → ℝ)).isOpen_compl, hnot⟩
          exact hx.1 (by rw [hzero.lineDeriv_eq]; simp [lineDeriv])
        exact φ.tsupport_subset hsupp
      conv_lhs => rw [← hind]
      rw [integral_indicator (beamInterval l).isOpen.measurableSet, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ae] with x hx
      rw [h10GradL_apply] at hx
      simp only [h10GradL_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, hx, mul_comm]
    have hR : ∫ x, (φ : ℝ → ℝ) x • g x = ⟪g, h10ValL l vφ⟫_ℝ := by
      have hind : Set.indicator (beamInterval l : Set ℝ) (fun x ↦ (φ : ℝ → ℝ) x • g x) =
          (fun x ↦ (φ : ℝ → ℝ) x • g x) := by
        apply Set.indicator_eq_self.mpr
        exact (Function.support_smul_subset_left (φ : ℝ → ℝ) g).trans
          ((subset_tsupport (φ : ℝ → ℝ)).trans φ.tsupport_subset)
      conv_lhs => rw [← hind]
      rw [integral_indicator (beamInterval l).isOpen.measurableSet, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hval_ae] with x hx
      rw [h10ValL_apply] at hx
      simp only [h10ValL_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, hx, mul_comm]
    rw [hL, hR, hφ]
  let u1 : TauCeti.Wkp volume (beamInterval l) 2 1 := (u : BeamH1 l)
  have hF₂ : TauCeti.HasWeakFDerivOn volume (beamInterval l)
      (TauCeti.Wkp.iteratedGradient 0 u1) D := by
    rw [TauCeti.Wkp.iteratedGradient_zero u1]
    refine TauCeti.hasWeakFDerivOn_iff.mpr fun c ↦ ?_
    have hsmul := hd_line.smul_direction c
    simp only [smul_eq_mul, mul_one] at hsmul
    refine hsmul.congr_ae_deriv ?_
    filter_upwards [hDae] with x hx
    rw [hx]
    simp [Pi.smul_apply, smul_eq_mul]
  let w : BeamH2 l := TauCeti.Wkp.mk 0 u1 D hF₂
  have hw_low : TauCeti.Wkp.lowerOrder 1 w = (u : BeamH1 l) :=
    TauCeti.Wkp.lowerOrder_mk 0 u1 D hF₂
  let U : BeamH20 l := ⟨w, by rw [mem_beamH20Submodule_iff, hw_low]; exact u.2⟩
  have hU_to : h20ToH10L l U = u := by
    apply Subtype.ext
    rw [coe_h20ToH10L_apply]
    exact hw_low
  have hU_lap : h20LaplacianL l U = g := by
    apply Lp.ext
    have h1 := TauCeti.Wkp.gradient_derivW1pL_ae w
    have h2 : TauCeti.Wkp.iteratedGradient 1 w = D :=
      TauCeti.Wkp.iteratedGradient_mk 0 u1 D hF₂
    filter_upwards [h1, hDae] with x hx1 hx2
    rw [h20LaplacianL_apply]
    change TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 l 2 w) x = g x
    rw [hx1, h2, hx2]
    change (1 : ℝ →L[ℝ] ℝ) (1 : ℝ) • g x = g x
    simp
  refine ⟨U, ⟨hU_to, hU_lap⟩, fun U' hU' ↦ ?_⟩
  exact h20ToH10L_injective l (hU'.1.trans hU_to.symm)

/-! ### Energy functional and continuous dissipation law -/

/-- Unfactored quadratic form of the system energy (`main.tex:191`) on a phase-space tuple
`V = (u, v, z, φ, w) ∈ PhaseSpaceH P.l`:
`E(V) = (1/2) (ρ ‖v‖² + μ ‖u_x‖² + δ ‖φ_x‖² + ξ ‖φ‖² + (Jρ/b) ‖z‖² + (Jμ/b) ‖v_x‖²`
`+ α ‖w‖² + 2b ⟪u_x, φ⟫)`. -/
@[expose]
def energyQuadratic (P : PorousCoefficients) (V : PhaseSpaceH P.l) : ℝ :=
  let (u, v, z, φ, w) := V
  (1 / 2 : ℝ) * (
    P.ρ * ‖h10ValL P.l v‖ ^ 2 +
    P.μ * ‖h10GradL P.l u‖ ^ 2 +
    P.δ * ‖h10GradL P.l φ‖ ^ 2 +
    P.ξ * ‖h10ValL P.l φ‖ ^ 2 +
    (P.J * P.ρ / P.b) * ‖z‖ ^ 2 +
    (P.J * P.μ / P.b) * ‖h10GradL P.l v‖ ^ 2 +
    P.α * ‖w‖ ^ 2 +
    2 * P.b * ⟪h10GradL P.l u, h10ValL P.l φ⟫_ℝ)

theorem energyQuadratic_def (P : PorousCoefficients) (V : PhaseSpaceH P.l) :
    energyQuadratic P V = (1 / 2 : ℝ) * (
      P.ρ * ‖h10ValL P.l V.2.1‖ ^ 2 +
      P.μ * ‖h10GradL P.l V.1‖ ^ 2 +
      P.δ * ‖h10GradL P.l V.2.2.2.1‖ ^ 2 +
      P.ξ * ‖h10ValL P.l V.2.2.2.1‖ ^ 2 +
      (P.J * P.ρ / P.b) * ‖V.2.2.1‖ ^ 2 +
      (P.J * P.μ / P.b) * ‖h10GradL P.l V.2.1‖ ^ 2 +
      P.α * ‖V.2.2.2.2‖ ^ 2 +
      2 * P.b * ⟪h10GradL P.l V.1, h10ValL P.l V.2.2.2.1⟫_ℝ) := (rfl)

/-- Completed-square positive-definite form of the system energy (`main.tex:193`) on
`V = (u, v, z, φ, w) ∈ PhaseSpaceH P.l`. -/
@[expose]
def energy (P : PorousCoefficients) (V : PhaseSpaceH P.l) : ℝ :=
  let (u, v, z, φ, w) := V
  (1 / 2 : ℝ) * (
    P.ρ * ‖h10ValL P.l v‖ ^ 2 +
    (P.J * P.ρ / P.b) * ‖z‖ ^ 2 +
    (P.μ - P.b ^ 2 / P.ξ) * ‖h10GradL P.l u‖ ^ 2 +
    (P.J * P.μ / P.b) * ‖h10GradL P.l v‖ ^ 2 +
    P.δ * ‖h10GradL P.l φ‖ ^ 2 +
    ‖(P.b / Real.sqrt P.ξ) • h10GradL P.l u + Real.sqrt P.ξ • h10ValL P.l φ‖ ^ 2 +
    P.α * ‖w‖ ^ 2)

theorem energy_def (P : PorousCoefficients) (V : PhaseSpaceH P.l) :
    energy P V = (1 / 2 : ℝ) * (
      P.ρ * ‖h10ValL P.l V.2.1‖ ^ 2 +
      (P.J * P.ρ / P.b) * ‖V.2.2.1‖ ^ 2 +
      (P.μ - P.b ^ 2 / P.ξ) * ‖h10GradL P.l V.1‖ ^ 2 +
      (P.J * P.μ / P.b) * ‖h10GradL P.l V.2.1‖ ^ 2 +
      P.δ * ‖h10GradL P.l V.2.2.2.1‖ ^ 2 +
      ‖(P.b / Real.sqrt P.ξ) • h10GradL P.l V.1 + Real.sqrt P.ξ • h10ValL P.l V.2.2.2.1‖ ^ 2 +
      P.α * ‖V.2.2.2.2‖ ^ 2) := (rfl)

/-- Exact algebraic equivalence (`main.tex:191-193`) between the unfactored quadratic energy
`energyQuadratic` and the completed-square positive-definite energy `energy`. -/
theorem energyQuadratic_eq_energy (P : PorousCoefficients) (V : PhaseSpaceH P.l) :
    energyQuadratic P V = energy P V := by
  rcases V with ⟨u, v, z, φ, w⟩
  have hξ : 0 < P.ξ := P.ξ_pos
  have hsq : Real.sqrt P.ξ ^ 2 = P.ξ := Real.sq_sqrt hξ.le
  have hsqrt_ne : Real.sqrt P.ξ ≠ 0 := P.sqrt_ξ_pos.ne'
  have hexpand :
      ‖(P.b / Real.sqrt P.ξ) • h10GradL P.l u + Real.sqrt P.ξ • h10ValL P.l φ‖ ^ 2 =
        (P.b ^ 2 / P.ξ) * ‖h10GradL P.l u‖ ^ 2 +
          2 * P.b * ⟪h10GradL P.l u, h10ValL P.l φ⟫_ℝ +
          P.ξ * ‖h10ValL P.l φ‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, div_pow, hsq]
    simp only [conj_trivial]
    have hmul : 2 * (P.b / Real.sqrt P.ξ * (Real.sqrt P.ξ * ⟪h10GradL P.l u, h10ValL P.l φ⟫_ℝ)) =
        2 * P.b * ⟪h10GradL P.l u, h10ValL P.l φ⟫_ℝ := by
      field_simp [hsqrt_ne]
    rw [hmul]
  simp only [energyQuadratic, energy, hexpand]
  ring

@[simp]
theorem energy_zero (P : PorousCoefficients) : energy P 0 = 0 := by
  unfold energy
  simp only [map_zero, norm_zero, smul_zero, add_zero]
  ring

/-- Nonnegativity of the system energy `E(V) ≥ 0` under `0 < μ * ξ - b ^ 2` (`main.tex:195`). -/
theorem energy_nonneg (P : PorousCoefficients) (V : PhaseSpaceH P.l) : 0 ≤ energy P V := by
  rcases V with ⟨u, v, z, φ, w⟩
  have hμ := P.μ_sub_b_sq_div_ξ_pos.le
  have h1 := P.ρ_pos.le
  have h2 := P.Jρ_div_b_pos.le
  have h3 := P.Jμ_div_b_pos.le
  have h4 := P.δ_pos.le
  have h5 := P.α_pos.le
  unfold energy
  positivity

/-- Strict positive-definiteness of `energy`: `E(V) = 0 ↔ V = 0` in `PhaseSpaceH P.l`. -/
theorem energy_eq_zero_iff (P : PorousCoefficients) (V : PhaseSpaceH P.l) :
    energy P V = 0 ↔ V = 0 := by
  constructor
  · rcases V with ⟨u, v, z, φ, w⟩
    intro hE
    unfold energy at hE
    have hsum :
        P.ρ * ‖h10ValL P.l v‖ ^ 2 +
        (P.J * P.ρ / P.b) * ‖z‖ ^ 2 +
        (P.μ - P.b ^ 2 / P.ξ) * ‖h10GradL P.l u‖ ^ 2 +
        (P.J * P.μ / P.b) * ‖h10GradL P.l v‖ ^ 2 +
        P.δ * ‖h10GradL P.l φ‖ ^ 2 +
        ‖(P.b / Real.sqrt P.ξ) • h10GradL P.l u + Real.sqrt P.ξ • h10ValL P.l φ‖ ^ 2 +
        P.α * ‖w‖ ^ 2 = 0 := by linarith
    have t1 : 0 ≤ P.ρ * ‖h10ValL P.l v‖ ^ 2 := mul_nonneg P.ρ_pos.le (sq_nonneg _)
    have t2 : 0 ≤ (P.J * P.ρ / P.b) * ‖z‖ ^ 2 := mul_nonneg P.Jρ_div_b_pos.le (sq_nonneg _)
    have t3 : 0 ≤ (P.μ - P.b ^ 2 / P.ξ) * ‖h10GradL P.l u‖ ^ 2 :=
      mul_nonneg P.μ_sub_b_sq_div_ξ_pos.le (sq_nonneg _)
    have t4 : 0 ≤ (P.J * P.μ / P.b) * ‖h10GradL P.l v‖ ^ 2 :=
      mul_nonneg P.Jμ_div_b_pos.le (sq_nonneg _)
    have t5 : 0 ≤ P.δ * ‖h10GradL P.l φ‖ ^ 2 := mul_nonneg P.δ_pos.le (sq_nonneg _)
    have t6 : 0 ≤ ‖(P.b / Real.sqrt P.ξ) • h10GradL P.l u + Real.sqrt P.ξ • h10ValL P.l φ‖ ^ 2 :=
      sq_nonneg _
    have t7 : 0 ≤ P.α * ‖w‖ ^ 2 := mul_nonneg P.α_pos.le (sq_nonneg _)
    have hz : z = 0 := by
      have : (P.J * P.ρ / P.b) * ‖z‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left
        P.Jρ_div_b_pos.ne'))
    have hw : w = 0 := by
      have : P.α * ‖w‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left P.α_pos.ne'))
    have hu : u = 0 := by
      have : (P.μ - P.b ^ 2 / P.ξ) * ‖h10GradL P.l u‖ ^ 2 = 0 := by linarith
      have hgu : h10GradL P.l u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp this).resolve_left P.μ_sub_b_sq_div_ξ_pos.ne'))
      exact h10GradL_injective P.l_pos (by rw [hgu, map_zero])
    have hv : v = 0 := by
      have : (P.J * P.μ / P.b) * ‖h10GradL P.l v‖ ^ 2 = 0 := by linarith
      have hgv : h10GradL P.l v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp this).resolve_left P.Jμ_div_b_pos.ne'))
      exact h10GradL_injective P.l_pos (by rw [hgv, map_zero])
    have hφ : φ = 0 := by
      have : P.δ * ‖h10GradL P.l φ‖ ^ 2 = 0 := by linarith
      have hgφ : h10GradL P.l φ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp this).resolve_left P.δ_pos.ne'))
      exact h10GradL_injective P.l_pos (by rw [hgφ, map_zero])
    simp [hu, hv, hz, hφ, hw]
  · intro hV
    rw [hV, energy_zero]

/-! ### Weak formulation `(W2.1)` and Definition 1 (`main.tex:205-216`) -/

/-- First weak variational equation `(W2.1a)` (`main.tex:208`):
`ρ ⟪z, ū⟫ + μ ⟪u_x, ū_x⟫ + b ⟪φ, ū_x⟫ = 0` for all `ū ∈ H₀¹(0, l)`. -/
@[expose]
def WeakEq1 (P : PorousCoefficients) (u : BeamH10 P.l) (z : BeamL2 P.l) (φ : BeamH10 P.l) : Prop :=
  ∀ u_bar : BeamH10 P.l,
    P.ρ * ⟪z, h10ValL P.l u_bar⟫_ℝ +
    P.μ * ⟪h10GradL P.l u, h10GradL P.l u_bar⟫_ℝ +
    P.b * ⟪h10ValL P.l φ, h10GradL P.l u_bar⟫_ℝ = 0

theorem weakEq1_iff (P : PorousCoefficients) (u : BeamH10 P.l) (z : BeamL2 P.l) (φ : BeamH10 P.l) :
    WeakEq1 P u z φ ↔
      ∀ u_bar : BeamH10 P.l,
        P.ρ * ⟪z, h10ValL P.l u_bar⟫_ℝ +
        P.μ * ⟪h10GradL P.l u, h10GradL P.l u_bar⟫_ℝ +
        P.b * ⟪h10ValL P.l φ, h10GradL P.l u_bar⟫_ℝ = 0 := Iff.rfl

/-- Second weak variational equation `(W2.1b)` (`main.tex:209`) for `w ∈ H₀¹(0, l)`:
`J ⟪z, φ̄_x⟫ + δ ⟪φ_x, φ̄_x⟫ + b ⟪u_x, φ̄⟫ + ξ ⟪φ, φ̄⟫ + d ⟪w_x, φ̄⟫ = 0` for all
`φ̄ ∈ H₀¹(0, l)`. -/
@[expose]
def WeakEq2 (P : PorousCoefficients) (u : BeamH10 P.l) (z : BeamL2 P.l)
    (φ w : BeamH10 P.l) : Prop :=
  ∀ φ_bar : BeamH10 P.l,
    P.J * ⟪z, h10GradL P.l φ_bar⟫_ℝ +
    P.δ * ⟪h10GradL P.l φ, h10GradL P.l φ_bar⟫_ℝ +
    P.b * ⟪h10GradL P.l u, h10ValL P.l φ_bar⟫_ℝ +
    P.ξ * ⟪h10ValL P.l φ, h10ValL P.l φ_bar⟫_ℝ +
    P.d * ⟪h10GradL P.l w, h10ValL P.l φ_bar⟫_ℝ = 0

theorem weakEq2_iff (P : PorousCoefficients) (u : BeamH10 P.l) (z : BeamL2 P.l)
    (φ w : BeamH10 P.l) :
    WeakEq2 P u z φ w ↔
      ∀ φ_bar : BeamH10 P.l,
        P.J * ⟪z, h10GradL P.l φ_bar⟫_ℝ +
        P.δ * ⟪h10GradL P.l φ, h10GradL P.l φ_bar⟫_ℝ +
        P.b * ⟪h10GradL P.l u, h10ValL P.l φ_bar⟫_ℝ +
        P.ξ * ⟪h10ValL P.l φ, h10ValL P.l φ_bar⟫_ℝ +
        P.d * ⟪h10GradL P.l w, h10ValL P.l φ_bar⟫_ℝ = 0 := Iff.rfl

/-- Third pointwise variational equation `(W2.1c)` (`main.tex:210`):
`α ⟪w_t, w̄⟫ + κ ⟪w_x, w̄_x⟫ + d ⟪φ_{tx}, w̄⟫ + k ⟪w, w̄⟫ = 0` for all `w̄ ∈ H₀¹(0, l)`. -/
@[expose]
def WeakEq3 (P : PorousCoefficients) (w_t : BeamL2 P.l) (w φ_t : BeamH10 P.l) : Prop :=
  ∀ w_bar : BeamH10 P.l,
    P.α * ⟪w_t, h10ValL P.l w_bar⟫_ℝ +
    P.κ * ⟪h10GradL P.l w, h10GradL P.l w_bar⟫_ℝ +
    P.d * ⟪h10GradL P.l φ_t, h10ValL P.l w_bar⟫_ℝ +
    P.k * ⟪h10ValL P.l w, h10ValL P.l w_bar⟫_ℝ = 0

theorem weakEq3_iff (P : PorousCoefficients) (w_t : BeamL2 P.l) (w φ_t : BeamH10 P.l) :
    WeakEq3 P w_t w φ_t ↔
      ∀ w_bar : BeamH10 P.l,
        P.α * ⟪w_t, h10ValL P.l w_bar⟫_ℝ +
        P.κ * ⟪h10GradL P.l w, h10GradL P.l w_bar⟫_ℝ +
        P.d * ⟪h10GradL P.l φ_t, h10ValL P.l w_bar⟫_ℝ +
        P.k * ⟪h10ValL P.l w, h10ValL P.l w_bar⟫_ℝ = 0 := Iff.rfl

/-- Weak solution of system `(1.1)–(1.5)` on `[0, T]` (`Definition 1`, `main.tex:214-216`),
formulated on `V(t) = (u(t), u_t(t), u_{tt}(t), φ(t), w(t)) ∈ C([0, T]; \mathcal{H})` with an
`L²(0, T; H₀¹(0, l))` lift `wH10` of the microtemperature component `w`, time-integral kinematics
linking `u, u_t, u_{tt}`, almost-everywhere satisfaction of `(W2.1a)–(W2.1b)`, and time-integrated
satisfaction of `(W2.1c)` (allowing `w_t ∈ L²(0, T; H⁻¹(0, l))` without assuming extra domain
regularity). -/
structure IsWeakSolution (P : PorousCoefficients) (T : ℝ) (V₀ : PhaseSpaceH P.l)
    (V : ℝ → PhaseSpaceH P.l) : Prop where
  /-- Continuity of the trajectory `V : [0, T] → \mathcal{H}`. -/
  continuousOn : ContinuousOn V (Icc 0 T)
  /-- Initial condition `V(0) = (u₀, u₁, u₂, φ₀, w₀)` (`(1.5)`). -/
  init : V 0 = V₀
  /-- First kinematic relation `u(t) = u(0) + ∫₀ᵗ u_t(s) ds` in `H₀¹(0, l)` on `[0, T]`. -/
  kinematic_u : ∀ t ∈ Icc 0 T, (V t).1 = (V 0).1 + ∫ s in (0 : ℝ)..t, (V s).2.1
  /-- Second kinematic relation `u_t(t) = u_t(0) + ∫₀ᵗ u_{tt}(s) ds` in `L²(0, l)` on `[0, T]`. -/
  kinematic_ut : ∀ t ∈ Icc 0 T,
    h10ValL P.l (V t).2.1 = h10ValL P.l (V 0).2.1 + ∫ s in (0 : ℝ)..t, (V s).2.2.1
  /-- Existence of an `L²(0, T; H₀¹(0, l))` microtemperature lift satisfying `(W2.1a)–(W2.1c)`. -/
  exists_microtemp_lift :
    ∃ wH10 : ℝ → BeamH10 P.l,
      MemLp wH10 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), h10ValL P.l (wH10 t) = (V t).2.2.2.2) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        WeakEq1 P (V t).1 (V t).2.2.1 (V t).2.2.2.1 ∧
        WeakEq2 P (V t).1 (V t).2.2.1 (V t).2.2.2.1 (wH10 t)) ∧
      ∀ t ∈ Icc 0 T, ∀ w_bar : BeamH10 P.l,
        P.α * ⟪(V t).2.2.2.2 - (V 0).2.2.2.2, h10ValL P.l w_bar⟫_ℝ +
        P.κ * (∫ s in (0 : ℝ)..t, ⟪h10GradL P.l (wH10 s), h10GradL P.l w_bar⟫_ℝ) +
        P.d * ⟪h10GradL P.l ((V t).2.2.2.1 - (V 0).2.2.2.1), h10ValL P.l w_bar⟫_ℝ +
        P.k * (∫ s in (0 : ℝ)..t, ⟪(V s).2.2.2.2, h10ValL P.l w_bar⟫_ℝ) = 0

/-- Pointwise strong variational solution on `[0, ∞)` (used for classical generator-domain orbits
and smooth multiplier identities in Section 3): `(u(t), v(t), z(t), φ(t), w(t))` is time-
differentiable on `[0, ∞)` with `u(t), v(t) ∈ H²(0, l) ∩ H₀¹(0, l)`, `z(t), φ(t), w(t) ∈ H₀¹(0, l)`,
and `(W2.1a)–(W2.1c)` hold at every `t ≥ 0`. -/
structure IsStrongVariationalSolution (P : PorousCoefficients)
    (u v : ℝ → BeamH20 P.l) (z φ w : ℝ → BeamH10 P.l)
    (z_t : ℝ → BeamL2 P.l) (φ_t : ℝ → BeamH10 P.l) (w_t : ℝ → BeamL2 P.l) : Prop where
  /-- Time derivative of `u` in `H₀¹(0, l)` is `v`. -/
  hasDeriv_u : ∀ t ≥ 0,
    HasDerivWithinAt (fun s ↦ h20ToH10L P.l (u s)) (h20ToH10L P.l (v t)) (Ici 0) t
  /-- Time derivative of `v` in `H₀¹(0, l)` is `z`. -/
  hasDeriv_v : ∀ t ≥ 0,
    HasDerivWithinAt (fun s ↦ h20ToH10L P.l (v s)) (z t) (Ici 0) t
  /-- Time derivative of `z` in `L²(0, l)` is `z_t`. -/
  hasDeriv_z : ∀ t ≥ 0,
    HasDerivWithinAt (fun s ↦ h10ValL P.l (z s)) (z_t t) (Ici 0) t
  /-- Time derivative of `φ` in `H₀¹(0, l)` is `φ_t`. -/
  hasDeriv_φ : ∀ t ≥ 0, HasDerivWithinAt φ (φ_t t) (Ici 0) t
  /-- Time derivative of `w` in `L²(0, l)` is `w_t`. -/
  hasDeriv_w : ∀ t ≥ 0,
    HasDerivWithinAt (fun s ↦ h10ValL P.l (w s)) (w_t t) (Ici 0) t
  /-- Pointwise equation `(W2.1a)` at every `t ≥ 0`. -/
  eq1 : ∀ t ≥ 0, WeakEq1 P (h20ToH10L P.l (u t)) (h10ValL P.l (z t)) (φ t)
  /-- Time-differentiated `(1.1)` (`ρ z_t = μ v_{xx} + b φ_{tx}` in `L²(0, l)`). -/
  eq1_dt : ∀ t ≥ 0,
    P.ρ • z_t t = P.μ • h20LaplacianL P.l (v t) + P.b • h10GradL P.l (φ_t t)
  /-- Pointwise equation `(W2.1b)` at every `t ≥ 0`. -/
  eq2 : ∀ t ≥ 0, WeakEq2 P (h20ToH10L P.l (u t)) (h10ValL P.l (z t)) (φ t) (w t)
  /-- Pointwise equation `(W2.1c)` at every `t ≥ 0`. -/
  eq3 : ∀ t ≥ 0, WeakEq3 P (w_t t) (w t) (φ_t t)

/-- Phase-space trajectory `t ↦ (u(t), v(t), z(t), φ(t), w(t)) ∈ \mathcal{H}` induced by a strong
variational tuple. -/
@[expose]
def strongPhaseTrajectory (P : PorousCoefficients) (u v : ℝ → BeamH20 P.l)
    (z φ w : ℝ → BeamH10 P.l) (t : ℝ) : PhaseSpaceH P.l :=
  (h20ToH10L P.l (u t), h20ToH10L P.l (v t), h10ValL P.l (z t), φ t, h10ValL P.l (w t))

@[simp]
theorem strongPhaseTrajectory_apply (P : PorousCoefficients) (u v : ℝ → BeamH20 P.l)
    (z φ w : ℝ → BeamH10 P.l) (t : ℝ) :
    strongPhaseTrajectory P u v z φ w t =
      (h20ToH10L P.l (u t), h20ToH10L P.l (v t), h10ValL P.l (z t), φ t, h10ValL P.l (w t)) :=
  rfl

/-- Exact continuous energy dissipation law (`main.tex:170-197`): along any strong variational
solution of `(1.1)–(1.5)`,
`d/dt E(t) = -κ ‖w_x(t)‖_{L²(0, l)}² - k ‖w(t)‖_{L²(0, l)}² ≤ 0`. -/
theorem hasDerivWithinAt_energy_of_strongVariational (P : PorousCoefficients)
    {u v : ℝ → BeamH20 P.l} {z φ w : ℝ → BeamH10 P.l}
    {z_t : ℝ → BeamL2 P.l} {φ_t : ℝ → BeamH10 P.l} {w_t : ℝ → BeamL2 P.l}
    (hsol : IsStrongVariationalSolution P u v z φ w z_t φ_t w_t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ energy P (strongPhaseTrajectory P u v z φ w s))
      (-P.κ * ‖h10GradL P.l (w t)‖ ^ 2 - P.k * ‖h10ValL P.l (w t)‖ ^ 2) (Ici 0) t := by
  have heq_fn : (fun s ↦ energy P (strongPhaseTrajectory P u v z φ w s)) =
      (fun s ↦ (1 / 2 : ℝ) * (
        ((P.ρ * ‖h10ValL P.l (h20ToH10L P.l (v s))‖ ^ 2 +
          P.μ * ‖h10GradL P.l (h20ToH10L P.l (u s))‖ ^ 2) +
         (P.δ * ‖h10GradL P.l (φ s)‖ ^ 2 +
          P.ξ * ‖h10ValL P.l (φ s)‖ ^ 2)) +
        (((P.J * P.ρ / P.b) * ‖h10ValL P.l (z s)‖ ^ 2 +
          (P.J * P.μ / P.b) * ‖h10GradL P.l (h20ToH10L P.l (v s))‖ ^ 2) +
         (P.α * ‖h10ValL P.l (w s)‖ ^ 2 +
          2 * P.b * ⟪h10GradL P.l (h20ToH10L P.l (u s)), h10ValL P.l (φ s)⟫_ℝ)))) := by
    ext s
    rw [← energyQuadratic_eq_energy P (strongPhaseTrajectory P u v z φ w s), energyQuadratic,
      strongPhaseTrajectory]
    ring
  rw [heq_fn]
  have hdu_grad : HasDerivWithinAt (fun s ↦ h10GradL P.l (h20ToH10L P.l (u s)))
      (h10GradL P.l (h20ToH10L P.l (v t))) (Ici 0) t :=
    (h10GradL P.l).hasFDerivAt.comp_hasDerivWithinAt t (hsol.hasDeriv_u t ht)
  have hdv_val : HasDerivWithinAt (fun s ↦ h10ValL P.l (h20ToH10L P.l (v s)))
      (h10ValL P.l (z t)) (Ici 0) t :=
    (h10ValL P.l).hasFDerivAt.comp_hasDerivWithinAt t (hsol.hasDeriv_v t ht)
  have hdv_grad : HasDerivWithinAt (fun s ↦ h10GradL P.l (h20ToH10L P.l (v s)))
      (h10GradL P.l (z t)) (Ici 0) t :=
    (h10GradL P.l).hasFDerivAt.comp_hasDerivWithinAt t (hsol.hasDeriv_v t ht)
  have hdφ_val : HasDerivWithinAt (fun s ↦ h10ValL P.l (φ s)) (h10ValL P.l (φ_t t)) (Ici 0) t :=
    (h10ValL P.l).hasFDerivAt.comp_hasDerivWithinAt t (hsol.hasDeriv_φ t ht)
  have hdφ_grad : HasDerivWithinAt (fun s ↦ h10GradL P.l (φ s)) (h10GradL P.l (φ_t t)) (Ici 0) t :=
    (h10GradL P.l).hasFDerivAt.comp_hasDerivWithinAt t (hsol.hasDeriv_φ t ht)
  have norm_sq_deriv : ∀ {f : ℝ → BeamL2 P.l} {f' : BeamL2 P.l},
      HasDerivWithinAt f f' (Ici 0) t →
        HasDerivWithinAt (fun s ↦ ‖f s‖ ^ 2) (2 * ⟪f t, f'⟫_ℝ) (Ici 0) t := by
    intro f f' hf
    have hinner := HasDerivWithinAt.inner (𝕜 := ℝ) hf hf
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm f' (f t), two_mul] using hinner
  have d1 := (norm_sq_deriv hdv_val).const_mul P.ρ
  have d2 := (norm_sq_deriv hdu_grad).const_mul P.μ
  have d3 := (norm_sq_deriv hdφ_grad).const_mul P.δ
  have d4 := (norm_sq_deriv hdφ_val).const_mul P.ξ
  have d5 := (norm_sq_deriv (hsol.hasDeriv_z t ht)).const_mul (P.J * P.ρ / P.b)
  have d6 := (norm_sq_deriv hdv_grad).const_mul (P.J * P.μ / P.b)
  have d7 := (norm_sq_deriv (hsol.hasDeriv_w t ht)).const_mul P.α
  have d8 := (HasDerivWithinAt.inner (𝕜 := ℝ) hdu_grad hdφ_val).const_mul (2 * P.b)
  have htot' := (((d1.fun_add d2).fun_add (d3.fun_add d4)).fun_add
    ((d5.fun_add d6).fun_add (d7.fun_add d8))).const_mul (1 / 2 : ℝ)
  refine htot'.congr_deriv ?_
  clear heq_fn hdu_grad hdv_val hdv_grad hdφ_val hdφ_grad norm_sq_deriv
    d1 d2 d3 d4 d5 d6 d7 d8 htot'
  have e1 := hsol.eq1 t ht (h20ToH10L P.l (v t))
  have e2 := hsol.eq2 t ht (φ_t t)
  have e3 := hsol.eq3 t ht (w t)
  have hibp_w : ⟪h10GradL P.l (w t), h10ValL P.l (φ_t t)⟫_ℝ =
      -⟪h10GradL P.l (φ_t t), h10ValL P.l (w t)⟫_ℝ := by
    rw [real_inner_comm, inner_h10Val_h10Grad_eq_neg P.l_pos (φ_t t) (w t), real_inner_comm]
  have hdt1 : P.b * ⟪h10ValL P.l (z t), h10GradL P.l (φ_t t)⟫_ℝ =
      P.ρ * ⟪h10ValL P.l (z t), z_t t⟫_ℝ +
        P.μ * ⟪h10GradL P.l (h20ToH10L P.l (v t)), h10GradL P.l (z t)⟫_ℝ := by
    have hsub : P.b • h10GradL P.l (φ_t t) =
        P.ρ • z_t t - P.μ • h20LaplacianL P.l (v t) := by
      rw [hsol.eq1_dt t ht]; abel
    have hin := congrArg (fun y ↦ ⟪h10ValL P.l (z t), y⟫_ℝ) hsub
    simp only [inner_sub_right, inner_smul_right] at hin
    have hlap : ⟪h10ValL P.l (z t), h20LaplacianL P.l (v t)⟫_ℝ =
        -⟪h10GradL P.l (h20ToH10L P.l (v t)), h10GradL P.l (z t)⟫_ℝ := by
      rw [real_inner_comm, inner_h20Laplacian_h10Val_eq_neg P.l_pos (v t) (z t), h20GradL_apply]
    rw [hlap] at hin
    linarith
  have hb_ne : P.b ≠ 0 := P.b_pos.ne'
  have hJz : P.J * ⟪h10ValL P.l (z t), h10GradL P.l (φ_t t)⟫_ℝ =
      (P.J * P.ρ / P.b) * ⟪h10ValL P.l (z t), z_t t⟫_ℝ +
        (P.J * P.μ / P.b) * ⟪h10GradL P.l (h20ToH10L P.l (v t)), h10GradL P.l (z t)⟫_ℝ := by
    have hmul := congrArg (fun x ↦ (P.J / P.b) * x) hdt1
    calc P.J * ⟪h10ValL P.l (z t), h10GradL P.l (φ_t t)⟫_ℝ
        = (P.J / P.b) * (P.b * ⟪h10ValL P.l (z t), h10GradL P.l (φ_t t)⟫_ℝ) := by
            field_simp [hb_ne]
      _ = (P.J / P.b) * (P.ρ * ⟪h10ValL P.l (z t), z_t t⟫_ℝ +
            P.μ * ⟪h10GradL P.l (h20ToH10L P.l (v t)), h10GradL P.l (z t)⟫_ℝ) := hmul
      _ = (P.J * P.ρ / P.b) * ⟪h10ValL P.l (z t), z_t t⟫_ℝ +
            (P.J * P.μ / P.b) * ⟪h10GradL P.l (h20ToH10L P.l (v t)), h10GradL P.l (z t)⟫_ℝ := by
            ring
  have hc1 : ⟪h10ValL P.l (z t), h10ValL P.l (h20ToH10L P.l (v t))⟫_ℝ =
      ⟪h10ValL P.l (h20ToH10L P.l (v t)), h10ValL P.l (z t)⟫_ℝ := real_inner_comm _ _
  have hc2 : ⟪w_t t, h10ValL P.l (w t)⟫_ℝ = ⟪h10ValL P.l (w t), w_t t⟫_ℝ := real_inner_comm _ _
  have hc3 : ⟪h10ValL P.l (φ t), h10GradL P.l (h20ToH10L P.l (v t))⟫_ℝ =
      ⟪h10GradL P.l (h20ToH10L P.l (v t)), h10ValL P.l (φ t)⟫_ℝ := real_inner_comm _ _
  have hn1 : ⟪h10GradL P.l (w t), h10GradL P.l (w t)⟫_ℝ = ‖h10GradL P.l (w t)‖ ^ 2 :=
    real_inner_self_eq_norm_sq _
  have hn2 : ⟪h10ValL P.l (w t), h10ValL P.l (w t)⟫_ℝ = ‖h10ValL P.l (w t)‖ ^ 2 :=
    real_inner_self_eq_norm_sq _
  rw [hc1, hc3] at e1
  rw [hibp_w, hJz] at e2
  rw [hc2, hn1, hn2] at e3
  linear_combination e1 + e2 + e3

end Papers.arxiv_2205_04337
