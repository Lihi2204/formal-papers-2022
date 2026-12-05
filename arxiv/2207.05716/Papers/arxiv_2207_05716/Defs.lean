module

/- Source paper attribution (adapted work):
   Title: Mathematical analysis and numerical simulation of the Guyer–Krumhansl heat equation
   Creators: A. J. A. Ramos, R. Kovács, M. M. Freitas, and D. S. Almeida Júnior
   Source: arXiv:2207.05716 (2022-07-12), https://arxiv.org/abs/2207.05716
   Copyright: Copyright © 2022 A. J. A. Ramos, R. Kovács, M. M. Freitas, D. S. Almeida Júnior
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Analysis.Sobolev.Duality.Basic
public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import PaperLib.Analysis.Sobolev.IntervalWirtinger
public import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Guyer–Krumhansl Heat Equation: Parameters, Onsagerian Structure, and Function Spaces

Foundational definitions for the formalization of A. J. A. Ramos, R. Kovács, M. M. Freitas, and
D. S. Almeida Júnior, *Mathematical analysis and numerical simulation of the Guyer–Krumhansl heat
equation* (`arXiv:2207.05716`, `2022-07-12`).

## Main declarations

* `Papers.arxiv_2207_05716.BaseThermalParams`, `Papers.arxiv_2207_05716.GKParams`,
  `Papers.arxiv_2207_05716.DiscreteGKParams`: physical domain and constitutive parameters
  `(l, ρ, c, k)` and non-Fourier relaxation/nonlocal coefficients `(τ_q, μ²)`.
* `Papers.arxiv_2207_05716.OnsagerParams`, `Papers.arxiv_2207_05716.onsagerTauQ`,
  `Papers.arxiv_2207_05716.onsagerFourierK`, `Papers.arxiv_2207_05716.onsagerMuSq`,
  `Papers.arxiv_2207_05716.onsagerEffectiveK`, `Papers.arxiv_2207_05716.onsager_const_eq_gk`,
  `Papers.arxiv_2207_05716.onsager_tempDep_eq_gke3`: Section 2 Onsagerian thermodynamic
  formulation and temperature-dependent constitutive identities.
* `Papers.arxiv_2207_05716.gkInterval`, `Papers.arxiv_2207_05716.L2On`,
  `Papers.arxiv_2207_05716.H1On`, `Papers.arxiv_2207_05716.H10On`,
  `Papers.arxiv_2207_05716.meanIntegralCLM`, `Papers.arxiv_2207_05716.zeroMeanL2Submodule`:
  canonical one-dimensional Sobolev spaces `L²(0, l)`, `H¹(0, l)`, `H₀¹(0, l)`, and zero-mean
  subspace `L_*²(0, l)`.
* `Papers.arxiv_2207_05716.PhaseSpace`, `Papers.arxiv_2207_05716.functionalEnergy`,
  `Papers.arxiv_2207_05716.VarSpace`: weighted Hilbert phase space `ℋ = L²(0, l) × L²(0, l)` with
  energy `E(U) = ½ ‖U‖_ℋ²` and variational space `𝒱 = L²(0, l) × H₀¹(0, l)`.
* `Papers.arxiv_2207_05716.integral_gradient_mul_value_eq_neg`,
  `Papers.arxiv_2207_05716.exists_h1On_of_testFunction`,
  `Papers.arxiv_2207_05716.tailPrimitive`: one-dimensional Sobolev integration by parts,
  weak-derivative reconstruction, and the tail primitive `∫_x^l u(s) ds ∈ H¹(0, l)` with `L²`
  Poincaré bound.

## Source correspondence

Anchored to `GK_model_V10.tex`:
* Section 1 (–, lines 149–162): `BaseThermalParams`, `GKParams`.
* Section 2 (–, lines 173–211): `OnsagerParams` and Onsagerian
  constitutive identities (`onsager_const_eq_gk`, `onsager_tempDep_eq_gke3`).
* Section 3 (, , , lines 229–252, 319–322):
  `PhaseSpace`, `functionalEnergy`, `VarSpace`.
* Section 4 (, lines 360–432): `zeroMeanL2Submodule` and
  `tailPrimitive`.

## Formalization notes

None in this module (Section 3–6 discrepancies are documented in `Errata.lean` and `README.md`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2207_05716

/-! ### 1. Physical Parameters and Benchmark Parameter Sets -/

/-- Base thermal parameters `(l, ρ, c, k)` on a one-dimensional rigid heat conductor `(0, l)`
with positive length `l > 0`, mass density `ρ > 0`, specific heat `c > 0`, and thermal
conductivity `k > 0`. -/
@[ext]
structure BaseThermalParams where
  /-- Spatial domain length `l > 0`. -/
  l : ℝ
  /-- Mass density `ρ > 0`. -/
  ρ : ℝ
  /-- Specific heat `c > 0`. -/
  c : ℝ
  /-- Thermal conductivity `k > 0`. -/
  k : ℝ
  /-- Positivity of domain length. -/
  l_pos : 0 < l
  /-- Positivity of mass density. -/
  rho_pos : 0 < ρ
  /-- Positivity of specific heat. -/
  c_pos : 0 < c
  /-- Positivity of thermal conductivity. -/
  k_pos : 0 < k

/-- Full non-Fourier Guyer–Krumhansl parameters with strictly positive relaxation time `τ_q > 0`
and nonlocal coefficient `μ² > 0`. -/
@[ext]
structure GKParams extends BaseThermalParams where
  /-- Heat-flux relaxation time `τ_q > 0`. -/
  tauQ : ℝ
  /-- Nonlocal heat-flux gradient coefficient `μ² > 0`. -/
  muSq : ℝ
  /-- Positivity of relaxation time. -/
  tauQ_pos : 0 < tauQ
  /-- Positivity of nonlocal coefficient. -/
  muSq_pos : 0 < muSq

/-- Nonnegative-parameter family supporting both the Guyer–Krumhansl regime `(τ_q, μ²) > (0, 0)`
and the Fourier limit `(τ_q, μ²) = (0, 0)` in discrete schemes. -/
@[ext]
structure DiscreteGKParams extends BaseThermalParams where
  /-- Nonnegative heat-flux relaxation time `τ_q ≥ 0`. -/
  tauQ : ℝ
  /-- Nonnegative nonlocal coefficient `μ² ≥ 0`. -/
  muSq : ℝ
  /-- Nonnegativity of relaxation time. -/
  tauQ_nonneg : 0 ≤ tauQ
  /-- Nonnegativity of nonlocal coefficient. -/
  muSq_nonneg : 0 ≤ muSq

namespace BaseThermalParams

/-- Positivity of heat capacity per unit volume `ρ * c > 0`. -/
theorem rho_mul_c_pos (b : BaseThermalParams) : 0 < b.ρ * b.c :=
  mul_pos b.rho_pos b.c_pos

/-- Attach strictly positive non-Fourier parameters `(τ_q, μ²)` to base thermal parameters. -/
def withNonFourier (b : BaseThermalParams) {tauQ muSq : ℝ}
    (hτ : 0 < tauQ) (hμ : 0 < muSq) : GKParams where
  toBaseThermalParams := b
  tauQ := tauQ
  muSq := muSq
  tauQ_pos := hτ
  muSq_pos := hμ

@[simp]
theorem withNonFourier_toBaseThermalParams (b : BaseThermalParams) {tauQ muSq : ℝ}
    (hτ : 0 < tauQ) (hμ : 0 < muSq) :
    (b.withNonFourier hτ hμ).toBaseThermalParams = b := rfl

@[simp]
theorem withNonFourier_tauQ (b : BaseThermalParams) {tauQ muSq : ℝ}
    (hτ : 0 < tauQ) (hμ : 0 < muSq) :
    (b.withNonFourier hτ hμ).tauQ = tauQ := rfl

@[simp]
theorem withNonFourier_muSq (b : BaseThermalParams) {tauQ muSq : ℝ}
    (hτ : 0 < tauQ) (hμ : 0 < muSq) :
    (b.withNonFourier hτ hμ).muSq = muSq := rfl

/-- Attach nonnegative non-Fourier parameters (including the Fourier limit `(0, 0)`) to `b`. -/
def withNonnegNonFourier (b : BaseThermalParams) {tauQ muSq : ℝ}
    (hτ : 0 ≤ tauQ) (hμ : 0 ≤ muSq) : DiscreteGKParams where
  toBaseThermalParams := b
  tauQ := tauQ
  muSq := muSq
  tauQ_nonneg := hτ
  muSq_nonneg := hμ

/-- Canonical unit base thermal parameters `(l, ρ, c, k) = (1, 1, 1, 1)`. -/
def unit : BaseThermalParams where
  l := 1
  ρ := 1
  c := 1
  k := 1
  l_pos := zero_lt_one
  rho_pos := zero_lt_one
  c_pos := zero_lt_one
  k_pos := zero_lt_one

@[simp] theorem unit_l : unit.l = 1 := rfl
@[simp] theorem unit_rho : unit.ρ = 1 := rfl
@[simp] theorem unit_c : unit.c = 1 := rfl
@[simp] theorem unit_k : unit.k = 1 := rfl

/-- Section 6 base thermal parameters: `l = 0.1`, `ρ = 2000`, `c = 500`, `k = 2000`. -/
def section6 : BaseThermalParams where
  l := (1 : ℝ) / 10
  ρ := 2000
  c := 500
  k := 2000
  l_pos := by norm_num
  rho_pos := by norm_num
  c_pos := by norm_num
  k_pos := by norm_num

@[simp] theorem section6_l : section6.l = (1 : ℝ) / 10 := rfl
@[simp] theorem section6_rho : section6.ρ = 2000 := rfl
@[simp] theorem section6_c : section6.c = 500 := rfl
@[simp] theorem section6_k : section6.k = 2000 := rfl

end BaseThermalParams

namespace GKParams

/-- View strictly positive `GKParams` as `DiscreteGKParams`. -/
def toDiscrete (p : GKParams) : DiscreteGKParams where
  toBaseThermalParams := p.toBaseThermalParams
  tauQ := p.tauQ
  muSq := p.muSq
  tauQ_nonneg := p.tauQ_pos.le
  muSq_nonneg := p.muSq_pos.le

@[simp]
theorem toDiscrete_toBaseThermalParams (p : GKParams) :
    p.toDiscrete.toBaseThermalParams = p.toBaseThermalParams := rfl

@[simp] theorem toDiscrete_tauQ (p : GKParams) : p.toDiscrete.tauQ = p.tauQ := rfl
@[simp] theorem toDiscrete_muSq (p : GKParams) : p.toDiscrete.muSq = p.muSq := rfl

/-- Positivity of `τ_q / k`. -/
theorem tauQ_div_k_pos (p : GKParams) : 0 < p.tauQ / p.k :=
  div_pos p.tauQ_pos p.k_pos

/-- Canonical unit Guyer–Krumhansl parameter set `(1, 1, 1, 1, 1, 1)`. -/
def unit : GKParams :=
  BaseThermalParams.unit.withNonFourier zero_lt_one zero_lt_one

@[simp]
theorem unit_toBaseThermalParams :
    unit.toBaseThermalParams = BaseThermalParams.unit := rfl

@[simp] theorem unit_tauQ : unit.tauQ = 1 := rfl
@[simp] theorem unit_muSq : unit.muSq = 1 := rfl

/-- Section 6 Guyer–Krumhansl parameter set (`τ_q = 8e-3`, `μ² = 2.8e-3`). -/
def section6 : GKParams :=
  BaseThermalParams.section6.withNonFourier (tauQ := 8 / 1000) (muSq := 28 / 10000)
    (by norm_num) (by norm_num)

@[simp]
theorem section6_toBaseThermalParams :
    section6.toBaseThermalParams = BaseThermalParams.section6 := rfl

@[simp] theorem section6_tauQ : section6.tauQ = 8 / 1000 := rfl
@[simp] theorem section6_muSq : section6.muSq = 28 / 10000 := rfl

end GKParams

namespace DiscreteGKParams

/-- Section 6 Fourier-limit parameter set `(τ_q, μ²) = (0, 0)`. -/
def section6Fourier : DiscreteGKParams :=
  BaseThermalParams.section6.withNonnegNonFourier le_rfl le_rfl

@[simp]
theorem section6Fourier_toBaseThermalParams :
    section6Fourier.toBaseThermalParams = BaseThermalParams.section6 := rfl

@[simp] theorem section6Fourier_tauQ : section6Fourier.tauQ = 0 := rfl
@[simp] theorem section6Fourier_muSq : section6Fourier.muSq = 0 := rfl

end DiscreteGKParams

/-! ### 2. Section 2: Onsagerian Formulation and Temperature-Dependent Coefficients -/

/-- Onsagerian constitutive parameters `(ρ, m, l₁, l₂)` with `ρ > 0`, `m ≥ 0`, `l₁ ≥ 0`, `l₂ > 0`
as introduced in Section 2. -/
@[ext]
structure OnsagerParams where
  /-- Mass density `ρ > 0`. -/
  ρ : ℝ
  /-- Internal-variable inertia coefficient `m ≥ 0`. -/
  m : ℝ
  /-- Weakly nonlocal Onsager coefficient `l₁ ≥ 0`. -/
  l1 : ℝ
  /-- Flux relaxation Onsager coefficient `l₂ > 0`. -/
  l2 : ℝ
  /-- Positivity of mass density. -/
  rho_pos : 0 < ρ
  /-- Nonnegativity of `m`. -/
  m_nonneg : 0 ≤ m
  /-- Nonnegativity of `l₁`. -/
  l1_nonneg : 0 ≤ l1
  /-- Positivity of `l₂`. -/
  l2_pos : 0 < l2

/-- Relaxation time `τ_q = ρ m / l₂` from Onsagerian parameters. -/
def onsagerTauQ (o : OnsagerParams) : ℝ := o.ρ * o.m / o.l2

theorem onsagerTauQ_def (o : OnsagerParams) : onsagerTauQ o = o.ρ * o.m / o.l2 := rfl

theorem onsagerTauQ_nonneg (o : OnsagerParams) : 0 ≤ onsagerTauQ o :=
  div_nonneg (mul_nonneg o.rho_pos.le o.m_nonneg) o.l2_pos.le

/-- Nonlocal parameter `μ² = l₁ / l₂` from Onsagerian parameters. -/
def onsagerMuSq (o : OnsagerParams) : ℝ := o.l1 / o.l2

theorem onsagerMuSq_def (o : OnsagerParams) : onsagerMuSq o = o.l1 / o.l2 := rfl

theorem onsagerMuSq_nonneg (o : OnsagerParams) : 0 ≤ onsagerMuSq o :=
  div_nonneg o.l1_nonneg o.l2_pos.le

/-- Temperature-dependent Fourier conductivity `k = 1 / (l₂ T²)`. -/
def onsagerFourierK (l2 T : ℝ) : ℝ := 1 / (l2 * T ^ 2)

theorem onsagerFourierK_def (l2 T : ℝ) : onsagerFourierK l2 T = 1 / (l2 * T ^ 2) := rfl

theorem onsagerFourierK_pos {l2 T : ℝ} (hl2 : 0 < l2) (hT : T ≠ 0) :
    0 < onsagerFourierK l2 T := by
  rw [onsagerFourierK_def]
  have hT2 : 0 < T ^ 2 := sq_pos_of_ne_zero hT
  positivity

/-- Effective apparent thermal conductivity `(1 / l₂) * (1 / T² - (dl₁/dT) q_x)` arising when
`l₁ = l₁(T)` depends on temperature. -/
def onsagerEffectiveK (l1' l2 T qx : ℝ) : ℝ := (1 / l2) * (1 / T ^ 2 - l1' * qx)

theorem onsagerEffectiveK_def (l1' l2 T qx : ℝ) :
    onsagerEffectiveK l1' l2 T qx = (1 / l2) * (1 / T ^ 2 - l1' * qx) := rfl

theorem onsagerEffectiveK_pos_iff {l1' l2 T qx : ℝ} (hl2 : 0 < l2) :
    0 < onsagerEffectiveK l1' l2 T qx ↔ l1' * qx < 1 / T ^ 2 := by
  rw [onsagerEffectiveK_def, mul_pos_iff_of_pos_left (one_div_pos.mpr hl2), sub_pos]

/-- Exact derivative formula for the constant-coefficient Onsagerian flux `x ↦ (T x)⁻¹ + l₁ q_x x`
appearing in . -/
theorem hasDerivAt_onsagerFlux {T qx : ℝ → ℝ} {l1 x T' q'' : ℝ}
    (hT : HasDerivAt T T' x) (hTx : T x ≠ 0) (hqx : HasDerivAt qx q'' x) :
    HasDerivAt (fun y ↦ (T y)⁻¹ + l1 * qx y) (-T' / T x ^ 2 + l1 * q'') x :=
  (hT.inv hTx).add (hqx.const_mul l1)

/-- For constant Onsager coefficients `(ρ, m, l₁, l₂)`, multiplying the Onsagerian balance
 by `-l₂⁻¹` yields the Guyer–Krumhansl constitutive equation  with
coefficients :
`τ_q q_t + q - μ² q_{xx} + k(T) T_x = 0`. -/
theorem onsager_const_eq_gk (o : OnsagerParams) {T qx : ℝ → ℝ} {x T' q'' qVal qt : ℝ}
    (hT : HasDerivAt T T' x) (hTx : T x ≠ 0) (hqx : HasDerivAt qx q'' x) :
    -o.l2⁻¹ * (deriv (fun y ↦ (T y)⁻¹ + o.l1 * qx y) x - o.ρ * o.m * qt - o.l2 * qVal) =
      onsagerTauQ o * qt + qVal - onsagerMuSq o * q'' + onsagerFourierK o.l2 (T x) * T' := by
  rw [(hasDerivAt_onsagerFlux hT hTx hqx).deriv]
  simp only [onsagerTauQ_def, onsagerMuSq_def, onsagerFourierK_def]
  have hl2 : o.l2 ≠ 0 := o.l2_pos.ne'
  field_simp [hl2, hTx]
  ring

/-- Derivative of the temperature-dependent Onsager coefficient `x ↦ l₁(T(x))` via the chain rule
(`(l₁(T))_x q_x = (dl₁/dT) T_x q_x`). -/
theorem hasDerivAt_onsagerL1_comp {T l1 : ℝ → ℝ} {x T' l1' : ℝ}
    (hT : HasDerivAt T T' x) (hl1 : HasDerivAt l1 l1' (T x)) :
    HasDerivAt (fun y ↦ l1 (T y)) (l1' * T') x :=
  hl1.comp x hT

/-- Equivalence between the temperature-dependent Onsagerian form  (with `l₁ = l₁(T)`)
and the expanded constitutive equation :
`l₂⁻¹ (-1 / T² + (dl₁/dT) q_x) T_x + (l₁(T) / l₂) q_{xx} - (ρ m / l₂) q_t - q = 0`. -/
theorem onsager_tempDep_eq_gke3 {T l1 : ℝ → ℝ} {ρ m l2 x T' q'' l1' qVal qt qxVal : ℝ}
    (hT : HasDerivAt T T' x) (hTx : T x ≠ 0) (hl1 : HasDerivAt l1 l1' (T x))
    (hl2 : l2 ≠ 0) :
    l2⁻¹ * (deriv (fun y ↦ (T y)⁻¹) x + deriv (fun y ↦ l1 (T y)) x * qxVal +
        l1 (T x) * q'' - ρ * m * qt - l2 * qVal) =
      l2⁻¹ * (-(1 / T x ^ 2) + l1' * qxVal) * T' + (l1 (T x) / l2) * q'' -
        (ρ * m / l2) * qt - qVal := by
  have hd1 : deriv (fun y ↦ (T y)⁻¹) x = -T' / T x ^ 2 := by
    simpa [Pi.inv_def] using (hT.inv hTx).deriv
  have hd2 : deriv (fun y ↦ l1 (T y)) x = l1' * T' :=
    (hasDerivAt_onsagerL1_comp hT hl1).deriv
  rw [hd1, hd2]
  field_simp [hl2, hTx]

/-- Rearrangement of  showing that the negative of the left-hand side puts the
effective thermal conductivity `k_eff = (1 / l₂)(1 / T² - (dl₁/dT) q_x)` in front of `T_x`. -/
theorem onsager_tempDep_effective_rearrange {l1Val l1' ρ m l2 T T' q'' qt qVal qxVal : ℝ}
    (hl2 : l2 ≠ 0) :
    -(l2⁻¹ * (-(1 / T ^ 2) + l1' * qxVal) * T' + (l1Val / l2) * q'' -
        (ρ * m / l2) * qt - qVal) =
      (ρ * m / l2) * qt + qVal - (l1Val / l2) * q'' + onsagerEffectiveK l1' l2 T qxVal * T' := by
  simp only [onsagerEffectiveK_def]
  field_simp [hl2]
  ring

/-! ### 3. One-Dimensional Function Spaces on `(0, l)` -/

/-- The open spatial interval `(0, l) ⊂ ℝ`. -/
abbrev gkInterval (l : ℝ) : Opens ℝ := ⟨Set.Ioo 0 l, isOpen_Ioo⟩

theorem coe_gkInterval (l : ℝ) : (gkInterval l : Set ℝ) = Set.Ioo 0 l := rfl

local instance instIsFiniteMeasure_gkInterval (l : ℝ) :
    IsFiniteMeasure (volume.restrict (gkInterval l : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 l

/-- The real Hilbert space `L²(0, l)` of square-integrable functions on `(0, l)`. -/
abbrev L2On (l : ℝ) : Type := Lp ℝ 2 (volume.restrict (gkInterval l : Set ℝ))

/-- The real Hilbert Sobolev space `H¹(0, l) = W^{1,2}(0, l)`. -/
abbrev H1On (l : ℝ) : Type := TauCeti.W1p volume (gkInterval l) 2

/-- The Dirichlet Sobolev space `H₀¹(0, l) = W_0^{1,2}(0, l)`. -/
abbrev H10On (l : ℝ) : Type := TauCeti.W1p0 volume (gkInterval l) 2

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- The total spatial integral `u ↦ ∫_0^l u(x) dx` as a continuous linear functional
on `L²(0, l)`. -/
def meanIntegralCLM (l : ℝ) : L2On l →L[ℝ] ℝ :=
  innerSL ℝ (Lp.const 2 (volume.restrict (gkInterval l : Set ℝ)) (1 : ℝ))

theorem meanIntegralCLM_def (l : ℝ) :
    meanIntegralCLM l =
      innerSL ℝ (Lp.const 2 (volume.restrict (gkInterval l : Set ℝ)) (1 : ℝ)) := rfl

@[simp, grind =]
theorem meanIntegralCLM_apply (l : ℝ) (u : L2On l) :
    meanIntegralCLM l u = ∫ x in Ioo 0 l, u x := by
  rw [meanIntegralCLM_def, innerSL_apply_apply, L2.inner_def]
  have h1 := Lp.coeFn_const 2 (volume.restrict (gkInterval l : Set ℝ)) (1 : ℝ)
  refine (MeasureTheory.integral_congr_ae (h1.mono fun x hx ↦ ?_)).trans rfl
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hx, Function.const_apply, mul_one]

/-- The closed zero-mean subspace `L_*²(0, l) := { u ∈ L²(0, l) | ∫_0^l u dx = 0 }`. -/
def zeroMeanL2Submodule (l : ℝ) : ClosedSubmodule ℝ (L2On l) where
  toSubmodule := (meanIntegralCLM l).ker
  isClosed' := (meanIntegralCLM l).isClosed_ker

theorem zeroMeanL2Submodule_def (l : ℝ) :
    (zeroMeanL2Submodule l : Set (L2On l)) = (meanIntegralCLM l).ker := rfl

@[simp, grind =]
theorem mem_zeroMeanL2Submodule_iff {l : ℝ} (u : L2On l) :
    u ∈ zeroMeanL2Submodule l ↔ ∫ x in Ioo 0 l, u x = 0 := by
  change meanIntegralCLM l u = 0 ↔ _
  rw [meanIntegralCLM_apply]

/-! ### 4. Weighted Hilbert Phase Space `ℋ` and Variational Space `𝒱` -/

/-- The weighted Hilbert phase space `ℋ = L²(0, l) × L²(0, l)` equipped with the energy inner
product `⟪(u₁, v₁), (u₂, v₂)⟫_ℋ = ρ c ⟪u₁, u₂⟫_{L²} + (τ_q / k) ⟪v₁, v₂⟫_{L²}`. -/
@[ext]
structure PhaseSpace (p : GKParams) where
  /-- Temperature component `u = T ∈ L²(0, l)`. -/
  temp : L2On p.l
  /-- Heat-flux component `v = q ∈ L²(0, l)`. -/
  flux : L2On p.l

namespace PhaseSpace

section ImplicitParam
variable {p : GKParams}

instance : Zero (PhaseSpace p) := ⟨⟨0, 0⟩⟩
instance : Add (PhaseSpace p) := ⟨fun U V ↦ ⟨U.temp + V.temp, U.flux + V.flux⟩⟩
instance : Neg (PhaseSpace p) := ⟨fun U ↦ ⟨-U.temp, -U.flux⟩⟩
instance : Sub (PhaseSpace p) := ⟨fun U V ↦ ⟨U.temp - V.temp, U.flux - V.flux⟩⟩
instance : SMul ℝ (PhaseSpace p) := ⟨fun r U ↦ ⟨r • U.temp, r • U.flux⟩⟩
instance : Inhabited (PhaseSpace p) := ⟨0⟩

@[simp] theorem zero_temp : (0 : PhaseSpace p).temp = 0 := rfl
@[simp] theorem zero_flux : (0 : PhaseSpace p).flux = 0 := rfl
@[simp] theorem add_temp (U V : PhaseSpace p) : (U + V).temp = U.temp + V.temp := rfl
@[simp] theorem add_flux (U V : PhaseSpace p) : (U + V).flux = U.flux + V.flux := rfl
@[simp] theorem neg_temp (U : PhaseSpace p) : (-U).temp = -U.temp := rfl
@[simp] theorem neg_flux (U : PhaseSpace p) : (-U).flux = -U.flux := rfl
@[simp] theorem sub_temp (U V : PhaseSpace p) : (U - V).temp = U.temp - V.temp := rfl
@[simp] theorem sub_flux (U V : PhaseSpace p) : (U - V).flux = U.flux - V.flux := rfl
@[simp] theorem smul_temp (r : ℝ) (U : PhaseSpace p) : (r • U).temp = r • U.temp := rfl
@[simp] theorem smul_flux (r : ℝ) (U : PhaseSpace p) : (r • U).flux = r • U.flux := rfl

instance : AddCommGroup (PhaseSpace p) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance : Module ℝ (PhaseSpace p) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [smul_add]
  add_smul r s a := by ext <;> simp [add_smul]
  zero_smul a := by ext <;> simp

end ImplicitParam

/-- Weighted inner-product core on `PhaseSpace p`. -/
@[instance_reducible]
noncomputable def innerCore (p : GKParams) : InnerProductSpace.Core ℝ (PhaseSpace p) where
  inner U V := p.ρ * p.c * ⟪U.temp, V.temp⟫_ℝ + (p.tauQ / p.k) * ⟪U.flux, V.flux⟫_ℝ
  conj_inner_symm U V := by
    rw [starRingEnd_apply, star_trivial, real_inner_comm V.temp U.temp,
      real_inner_comm V.flux U.flux]
  re_inner_nonneg U := by
    rw [RCLike.re_to_real]
    exact add_nonneg (mul_nonneg p.rho_mul_c_pos.le real_inner_self_nonneg)
      (mul_nonneg p.tauQ_div_k_pos.le real_inner_self_nonneg)
  add_left U V W := by
    rw [add_temp, add_flux, inner_add_left, inner_add_left]
    ring
  smul_left U V r := by
    rw [smul_temp, smul_flux, inner_smul_left, inner_smul_left, RCLike.conj_to_real]
    ring
  definite U hU := by
    have h1 : 0 ≤ p.ρ * p.c * ⟪U.temp, U.temp⟫_ℝ :=
      mul_nonneg p.rho_mul_c_pos.le real_inner_self_nonneg
    have h2 : 0 ≤ (p.tauQ / p.k) * ⟪U.flux, U.flux⟫_ℝ :=
      mul_nonneg p.tauQ_div_k_pos.le real_inner_self_nonneg
    have h1z : p.ρ * p.c * ⟪U.temp, U.temp⟫_ℝ = 0 := by linarith
    have h2z : (p.tauQ / p.k) * ⟪U.flux, U.flux⟫_ℝ = 0 := by linarith
    have ht : ⟪U.temp, U.temp⟫_ℝ = 0 :=
      (mul_eq_zero.mp h1z).resolve_left p.rho_mul_c_pos.ne'
    have hf : ⟪U.flux, U.flux⟫_ℝ = 0 :=
      (mul_eq_zero.mp h2z).resolve_left p.tauQ_div_k_pos.ne'
    ext1
    · exact inner_self_eq_zero.mp ht
    · exact inner_self_eq_zero.mp hf

instance (p : GKParams) : NormedAddCommGroup (PhaseSpace p) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (PhaseSpace p) _ _ _ (innerCore p)

instance (p : GKParams) : InnerProductSpace ℝ (PhaseSpace p) :=
  @InnerProductSpace.ofCore ℝ (PhaseSpace p) _ _ _ (innerCore p).toCore

/-- Explicit formula for the weighted Hilbert inner product on `PhaseSpace p`. -/
@[simp]
theorem inner_eq {p : GKParams} (U V : PhaseSpace p) :
    ⟪U, V⟫_ℝ = p.ρ * p.c * ⟪U.temp, V.temp⟫_ℝ + (p.tauQ / p.k) * ⟪U.flux, V.flux⟫_ℝ := rfl

/-- Exact squared Hilbert norm identity on `PhaseSpace p`:
`‖U‖_ℋ² = ρ c ‖u‖² + (τ_q / k) ‖v‖²`. -/
theorem norm_sq_eq {p : GKParams} (U : PhaseSpace p) :
    ‖U‖ ^ 2 = p.ρ * p.c * ‖U.temp‖ ^ 2 + (p.tauQ / p.k) * ‖U.flux‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Algebraic equivalence between `PhaseSpace p` and `WithLp 2 (L2On p.l × L2On p.l)`. -/
def toProdLp (p : GKParams) : PhaseSpace p ≃ₗ[ℝ] WithLp 2 (L2On p.l × L2On p.l) where
  toFun U := WithLp.toLp 2 (U.temp, U.flux)
  invFun W := ⟨(WithLp.ofLp W).1, (WithLp.ofLp W).2⟩
  left_inv U := by ext <;> rfl
  right_inv W := by apply (WithLp.equiv 2 (L2On p.l × L2On p.l)).injective; ext <;> rfl
  map_add' U V := by apply (WithLp.equiv 2 (L2On p.l × L2On p.l)).injective; ext <;> rfl
  map_smul' r U := by apply (WithLp.equiv 2 (L2On p.l × L2On p.l)).injective; ext <;> rfl

/-- Continuous linear equivalence between `PhaseSpace p` and `WithLp 2 (L2On p.l × L2On p.l)`. -/
def equivProdLp (p : GKParams) : PhaseSpace p ≃L[ℝ] WithLp 2 (L2On p.l × L2On p.l) :=
  let c₀ := min (p.ρ * p.c) (p.tauQ / p.k)
  have hc₀ : 0 < c₀ := lt_min p.rho_mul_c_pos p.tauQ_div_k_pos
  let C₀ := max (p.ρ * p.c) (p.tauQ / p.k)
  have hC₀ : 0 ≤ C₀ := le_max_of_le_left p.rho_mul_c_pos.le
  let fwd : PhaseSpace p →L[ℝ] WithLp 2 (L2On p.l × L2On p.l) :=
    (toProdLp p).toLinearMap.mkContinuous (Real.sqrt c₀⁻¹) fun U ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
        (norm_nonneg _)), mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc₀.le)]
      refine Real.sqrt_le_sqrt ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖U.temp‖ ^ 2 + ‖U.flux‖ ^ 2 ≤ c₀⁻¹ * ‖U‖ ^ 2
      rw [norm_sq_eq, le_inv_mul_iff₀ hc₀]
      nlinarith [min_le_left (p.ρ * p.c) (p.tauQ / p.k),
        min_le_right (p.ρ * p.c) (p.tauQ / p.k), sq_nonneg ‖U.temp‖, sq_nonneg ‖U.flux‖]
  let bwd : WithLp 2 (L2On p.l × L2On p.l) →L[ℝ] PhaseSpace p :=
    (toProdLp p).symm.toLinearMap.mkContinuous (Real.sqrt C₀) fun W ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
        (norm_nonneg _)), mul_pow, Real.sq_sqrt hC₀]
      refine Real.sqrt_le_sqrt ?_
      change ‖(toProdLp p).symm W‖ ^ 2 ≤ C₀ * ‖W‖ ^ 2
      rw [norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2]
      change p.ρ * p.c * ‖(WithLp.ofLp W).1‖ ^ 2 + (p.tauQ / p.k) * ‖(WithLp.ofLp W).2‖ ^ 2 ≤
        C₀ * (‖(WithLp.ofLp W).1‖ ^ 2 + ‖(WithLp.ofLp W).2‖ ^ 2)
      nlinarith [le_max_left (p.ρ * p.c) (p.tauQ / p.k),
        le_max_right (p.ρ * p.c) (p.tauQ / p.k),
        sq_nonneg ‖(WithLp.ofLp W).1‖, sq_nonneg ‖(WithLp.ofLp W).2‖]
  ContinuousLinearEquiv.equivOfInverse fwd bwd (fun U ↦ (toProdLp p).left_inv U)
    (fun W ↦ (toProdLp p).right_inv W)

instance (p : GKParams) : CompleteSpace (PhaseSpace p) := by
  let e := equivProdLp p
  let uEq : PhaseSpace p ≃ᵤ WithLp 2 (L2On p.l × L2On p.l) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact uEq.completeSpace_iff.mpr inferInstance

/-- Bounded linear projection from `PhaseSpace p` onto the temperature component `L²(0, l)`. -/
def tempL (p : GKParams) : PhaseSpace p →L[ℝ] L2On p.l :=
  LinearMap.mkContinuous
    { toFun := fun U : PhaseSpace p ↦ U.temp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt (p.ρ * p.c)⁻¹)
    fun U ↦ by
      change ‖U.temp‖ ≤ Real.sqrt (p.ρ * p.c)⁻¹ * ‖U‖
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
        (norm_nonneg _)), mul_pow, Real.sq_sqrt (inv_nonneg.mpr p.rho_mul_c_pos.le)]
      refine Real.sqrt_le_sqrt ?_
      rw [le_inv_mul_iff₀ p.rho_mul_c_pos, PhaseSpace.norm_sq_eq]
      nlinarith [mul_nonneg p.tauQ_div_k_pos.le (sq_nonneg ‖U.flux‖)]

@[simp, grind =]
theorem tempL_apply {p : GKParams} (U : PhaseSpace p) : tempL p U = U.temp := rfl

/-- Bounded linear projection from `PhaseSpace p` onto the heat-flux component `L²(0, l)`. -/
def fluxL (p : GKParams) : PhaseSpace p →L[ℝ] L2On p.l :=
  LinearMap.mkContinuous
    { toFun := fun U : PhaseSpace p ↦ U.flux
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt (p.tauQ / p.k)⁻¹)
    fun U ↦ by
      change ‖U.flux‖ ≤ Real.sqrt (p.tauQ / p.k)⁻¹ * ‖U‖
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
        (norm_nonneg _)), mul_pow, Real.sq_sqrt (inv_nonneg.mpr p.tauQ_div_k_pos.le)]
      refine Real.sqrt_le_sqrt ?_
      rw [le_inv_mul_iff₀ p.tauQ_div_k_pos, PhaseSpace.norm_sq_eq]
      nlinarith [mul_nonneg p.rho_mul_c_pos.le (sq_nonneg ‖U.temp‖)]

@[simp, grind =]
theorem fluxL_apply {p : GKParams} (U : PhaseSpace p) : fluxL p U = U.flux := rfl

end PhaseSpace

/-- The functional energy `E(U) = (ρ c / 2) ∫_0^l u² dx + (τ_q / (2 k)) ∫_0^l v² dx = ½ ‖U‖_ℋ²`. -/
def functionalEnergy (p : GKParams) (U : PhaseSpace p) : ℝ := (1 / 2 : ℝ) * ‖U‖ ^ 2

theorem functionalEnergy_def (p : GKParams) (U : PhaseSpace p) :
    functionalEnergy p U = (1 / 2 : ℝ) * ‖U‖ ^ 2 := rfl

theorem functionalEnergy_nonneg (p : GKParams) (U : PhaseSpace p) :
    0 ≤ functionalEnergy p U := by
  rw [functionalEnergy_def]
  positivity

/-- Explicit integral/norm expansion of `functionalEnergy` matching . -/
theorem functionalEnergy_eq (p : GKParams) (U : PhaseSpace p) :
    functionalEnergy p U =
      (p.ρ * p.c / 2) * ‖U.temp‖ ^ 2 + (p.tauQ / (2 * p.k)) * ‖U.flux‖ ^ 2 := by
  rw [functionalEnergy_def, PhaseSpace.norm_sq_eq]
  ring

/-- The Hilbert variational space `𝒱 = L²(0, l) × H₀¹(0, l)` endowed with the norm
`‖(u, v)‖_𝒱² = ‖u‖² + ‖v‖² + μ² ‖v_x‖²`. -/
@[ext]
structure VarSpace (p : GKParams) where
  /-- Temperature component `u ∈ L²(0, l)`. -/
  temp : L2On p.l
  /-- Heat-flux component `v ∈ H₀¹(0, l)`. -/
  flux : H10On p.l

namespace VarSpace

section ImplicitParam
variable {p : GKParams}

instance : Zero (VarSpace p) := ⟨⟨0, 0⟩⟩
instance : Add (VarSpace p) := ⟨fun U V ↦ ⟨U.temp + V.temp, U.flux + V.flux⟩⟩
instance : Neg (VarSpace p) := ⟨fun U ↦ ⟨-U.temp, -U.flux⟩⟩
instance : Sub (VarSpace p) := ⟨fun U V ↦ ⟨U.temp - V.temp, U.flux - V.flux⟩⟩
instance : SMul ℝ (VarSpace p) := ⟨fun r U ↦ ⟨r • U.temp, r • U.flux⟩⟩
instance : Inhabited (VarSpace p) := ⟨0⟩

@[simp] theorem zero_temp : (0 : VarSpace p).temp = 0 := rfl
@[simp] theorem zero_flux : (0 : VarSpace p).flux = 0 := rfl
@[simp] theorem add_temp (U V : VarSpace p) : (U + V).temp = U.temp + V.temp := rfl
@[simp] theorem add_flux (U V : VarSpace p) : (U + V).flux = U.flux + V.flux := rfl
@[simp] theorem neg_temp (U : VarSpace p) : (-U).temp = -U.temp := rfl
@[simp] theorem neg_flux (U : VarSpace p) : (-U).flux = -U.flux := rfl
@[simp] theorem sub_temp (U V : VarSpace p) : (U - V).temp = U.temp - V.temp := rfl
@[simp] theorem sub_flux (U V : VarSpace p) : (U - V).flux = U.flux - V.flux := rfl
@[simp] theorem smul_temp (r : ℝ) (U : VarSpace p) : (r • U).temp = r • U.temp := rfl
@[simp] theorem smul_flux (r : ℝ) (U : VarSpace p) : (r • U).flux = r • U.flux := rfl

instance : AddCommGroup (VarSpace p) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance : Module ℝ (VarSpace p) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [smul_add]
  add_smul r s a := by ext <;> simp [add_smul]
  zero_smul a := by ext <;> simp

end ImplicitParam

private lemma inner_val_add {l : ℝ} (u v w : H10On l) :
    ⟪TauCeti.W1p0.valueL (u + v), TauCeti.W1p0.valueL w⟫_ℝ =
      ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL w⟫_ℝ +
        ⟪TauCeti.W1p0.valueL v, TauCeti.W1p0.valueL w⟫_ℝ :=
  (congrArg (⟪·, TauCeti.W1p0.valueL w⟫_ℝ) (map_add _ u v)).trans (inner_add_left _ _ _)

private lemma inner_grad_add {l : ℝ} (u v w : H10On l) :
    ⟪TauCeti.W1p0.gradientL (u + v), TauCeti.W1p0.gradientL w⟫_ℝ =
      ⟪TauCeti.W1p0.gradientL u, TauCeti.W1p0.gradientL w⟫_ℝ +
        ⟪TauCeti.W1p0.gradientL v, TauCeti.W1p0.gradientL w⟫_ℝ :=
  (congrArg (⟪·, TauCeti.W1p0.gradientL w⟫_ℝ) (map_add _ u v)).trans (inner_add_left _ _ _)

private lemma inner_val_smul {l : ℝ} (r : ℝ) (u v : H10On l) :
    ⟪TauCeti.W1p0.valueL (r • u), TauCeti.W1p0.valueL v⟫_ℝ =
      r * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ :=
  (congrArg (⟪·, TauCeti.W1p0.valueL v⟫_ℝ) (map_smul _ r u)).trans
    (by simpa only [RCLike.conj_to_real] using inner_smul_left _ _ r)

private lemma inner_grad_smul {l : ℝ} (r : ℝ) (u v : H10On l) :
    ⟪TauCeti.W1p0.gradientL (r • u), TauCeti.W1p0.gradientL v⟫_ℝ =
      r * ⟪TauCeti.W1p0.gradientL u, TauCeti.W1p0.gradientL v⟫_ℝ :=
  (congrArg (⟪·, TauCeti.W1p0.gradientL v⟫_ℝ) (map_smul _ r u)).trans
    (by simpa only [RCLike.conj_to_real] using inner_smul_left _ _ r)

private lemma add_add_mul_eq (a₁ a₂ b₁ b₂ c₁ c₂ m : ℝ) :
    (a₁ + a₂) + (b₁ + b₂) + m * (c₁ + c₂) =
      (a₁ + b₁ + m * c₁) + (a₂ + b₂ + m * c₂) := by ring

private lemma mul_add_mul_eq (r a b c m : ℝ) :
    r * a + r * b + m * (r * c) = starRingEnd ℝ r * (a + b + m * c) := by
  rw [starRingEnd_apply, star_trivial]
  ring

private lemma innerCore_add_left (p : GKParams) (U V W : VarSpace p) :
    ⟪(U + V).temp, W.temp⟫_ℝ +
        ⟪TauCeti.W1p0.valueL (U + V).flux, TauCeti.W1p0.valueL W.flux⟫_ℝ +
        p.muSq * ⟪TauCeti.W1p0.gradientL (U + V).flux, TauCeti.W1p0.gradientL W.flux⟫_ℝ =
      (⟪U.temp, W.temp⟫_ℝ +
        ⟪TauCeti.W1p0.valueL U.flux, TauCeti.W1p0.valueL W.flux⟫_ℝ +
        p.muSq * ⟪TauCeti.W1p0.gradientL U.flux, TauCeti.W1p0.gradientL W.flux⟫_ℝ) +
      (⟪V.temp, W.temp⟫_ℝ +
        ⟪TauCeti.W1p0.valueL V.flux, TauCeti.W1p0.valueL W.flux⟫_ℝ +
        p.muSq * ⟪TauCeti.W1p0.gradientL V.flux, TauCeti.W1p0.gradientL W.flux⟫_ℝ) :=
  (congrArg (fun x ↦ x + _ + p.muSq * _) (inner_add_left U.temp V.temp W.temp)).trans
    ((congrArg (fun x ↦ _ + x + p.muSq * _) (inner_val_add U.flux V.flux W.flux)).trans
      ((congrArg (fun x ↦ _ + _ + p.muSq * x) (inner_grad_add U.flux V.flux W.flux)).trans
        (add_add_mul_eq ..)))

private lemma innerCore_smul_left (p : GKParams) (U V : VarSpace p) (r : ℝ) :
    ⟪(r • U).temp, V.temp⟫_ℝ +
        ⟪TauCeti.W1p0.valueL (r • U).flux, TauCeti.W1p0.valueL V.flux⟫_ℝ +
        p.muSq * ⟪TauCeti.W1p0.gradientL (r • U).flux, TauCeti.W1p0.gradientL V.flux⟫_ℝ =
      starRingEnd ℝ r * (⟪U.temp, V.temp⟫_ℝ +
        ⟪TauCeti.W1p0.valueL U.flux, TauCeti.W1p0.valueL V.flux⟫_ℝ +
        p.muSq * ⟪TauCeti.W1p0.gradientL U.flux, TauCeti.W1p0.gradientL V.flux⟫_ℝ) :=
  (congrArg (fun x ↦ x + _ + p.muSq * _)
      (by simpa only [smul_temp, RCLike.conj_to_real] using inner_smul_left U.temp V.temp r)).trans
    ((congrArg (fun x ↦ _ + x + p.muSq * _) (inner_val_smul r U.flux V.flux)).trans
      ((congrArg (fun x ↦ _ + _ + p.muSq * x) (inner_grad_smul r U.flux V.flux)).trans
        (mul_add_mul_eq ..)))

/-- Inner-product core on `VarSpace p` inducing `‖(u, v)‖_𝒱² = ‖u‖² + ‖v‖² + μ² ‖v_x‖²`. -/
@[instance_reducible]
noncomputable def innerCore (p : GKParams) : InnerProductSpace.Core ℝ (VarSpace p) where
  inner U V :=
    ⟪U.temp, V.temp⟫_ℝ +
      ⟪TauCeti.W1p0.valueL U.flux, TauCeti.W1p0.valueL V.flux⟫_ℝ +
      p.muSq * ⟪TauCeti.W1p0.gradientL U.flux, TauCeti.W1p0.gradientL V.flux⟫_ℝ
  conj_inner_symm U V := by
    rw [starRingEnd_apply, star_trivial, real_inner_comm V.temp U.temp,
      real_inner_comm (TauCeti.W1p0.valueL V.flux) (TauCeti.W1p0.valueL U.flux),
      real_inner_comm (TauCeti.W1p0.gradientL V.flux) (TauCeti.W1p0.gradientL U.flux)]
  re_inner_nonneg U := by
    rw [RCLike.re_to_real]
    exact add_nonneg (add_nonneg real_inner_self_nonneg real_inner_self_nonneg)
      (mul_nonneg p.muSq_pos.le real_inner_self_nonneg)
  add_left U V W := by exact innerCore_add_left p U V W
  smul_left U V r := by exact innerCore_smul_left p U V r
  definite U hU := by
    have h1 : 0 ≤ ⟪U.temp, U.temp⟫_ℝ := real_inner_self_nonneg
    have h2 : 0 ≤ ⟪TauCeti.W1p0.valueL U.flux, TauCeti.W1p0.valueL U.flux⟫_ℝ :=
      real_inner_self_nonneg
    have h3 : 0 ≤ p.muSq * ⟪TauCeti.W1p0.gradientL U.flux, TauCeti.W1p0.gradientL U.flux⟫_ℝ :=
      mul_nonneg p.muSq_pos.le real_inner_self_nonneg
    have ht : ⟪U.temp, U.temp⟫_ℝ = 0 := by linarith
    have hv : ⟪TauCeti.W1p0.valueL U.flux, TauCeti.W1p0.valueL U.flux⟫_ℝ = 0 := by linarith
    have hg : ⟪TauCeti.W1p0.gradientL U.flux, TauCeti.W1p0.gradientL U.flux⟫_ℝ = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left p.muSq_pos.ne'
    ext1
    · exact inner_self_eq_zero.mp ht
    · apply Subtype.ext
      rw [zero_flux, ZeroMemClass.coe_zero]
      apply TauCeti.W1p.ext
      · have hv0 : TauCeti.W1p0.valueL U.flux = 0 := inner_self_eq_zero.mp hv
        have hz : TauCeti.W1p.value (0 : H1On p.l) = 0 := by
          rw [← TauCeti.W1p.valueL_apply, map_zero]
        rw [← TauCeti.W1p0.valueL_apply, hv0, hz]
      · have hg0 : TauCeti.W1p0.gradientL U.flux = 0 := inner_self_eq_zero.mp hg
        have hz : TauCeti.W1p.gradient (0 : H1On p.l) = 0 := by
          rw [← TauCeti.W1p.gradientL_apply, map_zero]
        rw [← TauCeti.W1p0.gradientL_apply, hg0, hz]

instance (p : GKParams) : NormedAddCommGroup (VarSpace p) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (VarSpace p) _ _ _ (innerCore p)

instance (p : GKParams) : InnerProductSpace ℝ (VarSpace p) :=
  @InnerProductSpace.ofCore ℝ (VarSpace p) _ _ _ (innerCore p).toCore

@[simp]
theorem inner_eq {p : GKParams} (U V : VarSpace p) :
    ⟪U, V⟫_ℝ =
      ⟪U.temp, V.temp⟫_ℝ +
        ⟪TauCeti.W1p0.valueL U.flux, TauCeti.W1p0.valueL V.flux⟫_ℝ +
        p.muSq * ⟪TauCeti.W1p0.gradientL U.flux, TauCeti.W1p0.gradientL V.flux⟫_ℝ := rfl

/-- Exact squared norm on `VarSpace p`: `‖(u, v)‖_𝒱² = ‖u‖² + ‖v‖² + μ² ‖v_x‖²`. -/
theorem norm_sq_eq {p : GKParams} (U : VarSpace p) :
    ‖U‖ ^ 2 =
      ‖U.temp‖ ^ 2 + ‖TauCeti.W1p0.valueL U.flux‖ ^ 2 +
        p.muSq * ‖TauCeti.W1p0.gradientL U.flux‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma norm_sq_flux_eq {p : GKParams} (v : H10On p.l) :
    ‖v‖ ^ 2 = ‖TauCeti.W1p0.valueL v‖ ^ 2 + ‖TauCeti.W1p0.gradientL v‖ ^ 2 := by
  rw [← Submodule.norm_coe, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    TauCeti.W1p0.valueL_apply, TauCeti.W1p0.gradientL_apply]

/-- Algebraic equivalence between `VarSpace p` and `WithLp 2 (L2On p.l × H10On p.l)`. -/
def toProdLp (p : GKParams) : VarSpace p ≃ₗ[ℝ] WithLp 2 (L2On p.l × H10On p.l) where
  toFun U := WithLp.toLp 2 (U.temp, U.flux)
  invFun W := ⟨(WithLp.ofLp W).1, (WithLp.ofLp W).2⟩
  left_inv U := by ext <;> rfl
  right_inv W := by apply (WithLp.equiv 2 (L2On p.l × H10On p.l)).injective; ext <;> rfl
  map_add' U V := by apply (WithLp.equiv 2 (L2On p.l × H10On p.l)).injective; ext <;> rfl
  map_smul' r U := by apply (WithLp.equiv 2 (L2On p.l × H10On p.l)).injective; ext <;> rfl

/-- Continuous linear equivalence between `VarSpace p` and `WithLp 2 (L2On p.l × H10On p.l)`. -/
def equivProdLp (p : GKParams) : VarSpace p ≃L[ℝ] WithLp 2 (L2On p.l × H10On p.l) :=
  let c₀ := min 1 p.muSq
  have hc₀ : 0 < c₀ := lt_min zero_lt_one p.muSq_pos
  let C₀ := max 1 p.muSq
  have hC₀ : 0 ≤ C₀ := le_max_of_le_left zero_le_one
  let fwd : VarSpace p →L[ℝ] WithLp 2 (L2On p.l × H10On p.l) :=
    (toProdLp p).toLinearMap.mkContinuous (Real.sqrt c₀⁻¹) fun U ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
        (norm_nonneg _)), mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc₀.le)]
      refine Real.sqrt_le_sqrt ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖U.temp‖ ^ 2 + ‖U.flux‖ ^ 2 ≤ c₀⁻¹ * ‖U‖ ^ 2
      rw [norm_sq_flux_eq, norm_sq_eq, le_inv_mul_iff₀ hc₀]
      nlinarith [min_le_left 1 p.muSq, min_le_right 1 p.muSq,
        sq_nonneg ‖U.temp‖, sq_nonneg ‖TauCeti.W1p0.valueL U.flux‖,
        sq_nonneg ‖TauCeti.W1p0.gradientL U.flux‖]
  let bwd : WithLp 2 (L2On p.l × H10On p.l) →L[ℝ] VarSpace p :=
    (toProdLp p).symm.toLinearMap.mkContinuous (Real.sqrt C₀) fun W ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
        (norm_nonneg _)), mul_pow, Real.sq_sqrt hC₀]
      refine Real.sqrt_le_sqrt ?_
      change ‖(toProdLp p).symm W‖ ^ 2 ≤ C₀ * ‖W‖ ^ 2
      rw [norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2, norm_sq_flux_eq]
      change ‖(WithLp.ofLp W).1‖ ^ 2 + ‖TauCeti.W1p0.valueL (WithLp.ofLp W).2‖ ^ 2 +
          p.muSq * ‖TauCeti.W1p0.gradientL (WithLp.ofLp W).2‖ ^ 2 ≤
        C₀ * (‖(WithLp.ofLp W).1‖ ^ 2 +
          (‖TauCeti.W1p0.valueL (WithLp.ofLp W).2‖ ^ 2 +
            ‖TauCeti.W1p0.gradientL (WithLp.ofLp W).2‖ ^ 2))
      nlinarith [le_max_left 1 p.muSq, le_max_right 1 p.muSq,
        sq_nonneg ‖(WithLp.ofLp W).1‖,
        sq_nonneg ‖TauCeti.W1p0.valueL (WithLp.ofLp W).2‖,
        sq_nonneg ‖TauCeti.W1p0.gradientL (WithLp.ofLp W).2‖]
  ContinuousLinearEquiv.equivOfInverse fwd bwd (fun U ↦ (toProdLp p).left_inv U)
    (fun W ↦ (toProdLp p).right_inv W)

instance (p : GKParams) : CompleteSpace (VarSpace p) := by
  let e := equivProdLp p
  let uEq : VarSpace p ≃ᵤ WithLp 2 (L2On p.l × H10On p.l) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact uEq.completeSpace_iff.mpr inferInstance

/-- Continuous projection `VarSpace p →L[ℝ] L²(0, l)` onto the temperature component `u`. -/
def tempL (p : GKParams) : VarSpace p →L[ℝ] L2On p.l :=
  LinearMap.mkContinuous
    { toFun := fun U : VarSpace p ↦ U.temp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun U ↦ by
      change ‖U.temp‖ ≤ 1 * ‖U‖
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg U)]
      refine Real.sqrt_le_sqrt ?_
      rw [norm_sq_eq]
      nlinarith [sq_nonneg ‖TauCeti.W1p0.valueL U.flux‖,
        mul_nonneg p.muSq_pos.le (sq_nonneg ‖TauCeti.W1p0.gradientL U.flux‖)]

@[simp, grind =]
theorem tempL_apply {p : GKParams} (U : VarSpace p) : tempL p U = U.temp := rfl

/-- Continuous projection `VarSpace p →L[ℝ] L²(0, l)` onto the flux value `v`. -/
def fluxValueL (p : GKParams) : VarSpace p →L[ℝ] L2On p.l :=
  LinearMap.mkContinuous
    { toFun := fun U : VarSpace p ↦ TauCeti.W1p0.valueL U.flux
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
    1
    fun U ↦ by
      change ‖TauCeti.W1p0.valueL U.flux‖ ≤ 1 * ‖U‖
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg U)]
      refine Real.sqrt_le_sqrt ?_
      rw [norm_sq_eq]
      nlinarith [sq_nonneg ‖U.temp‖,
        mul_nonneg p.muSq_pos.le (sq_nonneg ‖TauCeti.W1p0.gradientL U.flux‖)]

@[simp, grind =]
theorem fluxValueL_apply {p : GKParams} (U : VarSpace p) :
    fluxValueL p U = TauCeti.W1p0.valueL U.flux := rfl

/-- Continuous projection `VarSpace p →L[ℝ] L²(0, l)` onto the flux derivative `v_x`. -/
def fluxGradL (p : GKParams) : VarSpace p →L[ℝ] L2On p.l :=
  LinearMap.mkContinuous
    { toFun := fun U : VarSpace p ↦ TauCeti.W1p0.gradientL U.flux
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
    (Real.sqrt p.muSq⁻¹)
    fun U ↦ by
      change ‖TauCeti.W1p0.gradientL U.flux‖ ≤ Real.sqrt p.muSq⁻¹ * ‖U‖
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
        (norm_nonneg _)), mul_pow, Real.sq_sqrt (inv_nonneg.mpr p.muSq_pos.le)]
      refine Real.sqrt_le_sqrt ?_
      rw [le_inv_mul_iff₀ p.muSq_pos, norm_sq_eq]
      nlinarith [sq_nonneg ‖U.temp‖, sq_nonneg ‖TauCeti.W1p0.valueL U.flux‖]

@[simp, grind =]
theorem fluxGradL_apply {p : GKParams} (U : VarSpace p) :
    fluxGradL p U = TauCeti.W1p0.gradientL U.flux := rfl

end VarSpace

/-! ### 5. One-Dimensional Sobolev Calculus Helpers on `(0, l)` -/

/-- Two elements of `H¹(0, l)` with equal `L²` value are equal in `H¹(0, l)`. -/
theorem H1On.ext_value {l : ℝ} {w₁ w₂ : H1On l}
    (h : TauCeti.W1p.value w₁ = TauCeti.W1p.value w₂) : w₁ = w₂ :=
  TauCeti.W1p.ext_value h

/-- Two elements of `H₀¹(0, l)` with equal `L²` value are equal in `H₀¹(0, l)`. -/
theorem H10On.ext_value {l : ℝ} {v₁ v₂ : H10On l}
    (h : TauCeti.W1p0.valueL v₁ = TauCeti.W1p0.valueL v₂) : v₁ = v₂ := by
  apply Subtype.ext
  apply H1On.ext_value
  simpa only [TauCeti.W1p0.valueL_apply] using h

/-- One-dimensional Sobolev integration by parts between `w ∈ H¹(0, l)` and `v ∈ H₀¹(0, l)`:
`⟪w_x, v⟫_{L²(0,l)} = -⟪w, v_x⟫_{L²(0,l)}`. -/
theorem integral_gradient_mul_value_eq_neg {l : ℝ} (hl : 0 < l)
    (w : H1On l) (v : H10On l) :
    ⟪TauCeti.W1p.gradient w, TauCeti.W1p0.valueL v⟫_ℝ =
      -⟪TauCeti.W1p.value w, TauCeti.W1p0.gradientL v⟫_ℝ := by
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hl w (v : H1On l)
  have htr : TauCeti.W1p.intervalTraceL hl (v : H1On l) = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hl v.2
  rw [htr] at hibp
  simp only [Prod.fst_zero, mul_zero, Prod.snd_zero, sub_self, zero_sub] at hibp
  have hLHS : ⟪TauCeti.W1p.gradient w, TauCeti.W1p0.valueL v⟫_ℝ =
      ∫ t in (0 : ℝ)..l, TauCeti.W1p.gradient w t *
        TauCeti.W1p.intervalRepresentativeL hl (v : H1On l) (projIcc 0 l hl.le t) := by
    rw [TauCeti.W1p0.valueL_apply, L2.inner_def, intervalIntegral.integral_of_le hl.le,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hl (v : H1On l)] with t ht
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, ht, mul_comm]
  have hRHS : -⟪TauCeti.W1p.value w, TauCeti.W1p0.gradientL v⟫_ℝ =
      -∫ t in (0 : ℝ)..l, TauCeti.W1p.intervalRepresentativeL hl w (projIcc 0 l hl.le t) *
        TauCeti.W1p.gradient (v : H1On l) t := by
    rw [TauCeti.W1p0.gradientL_apply, L2.inner_def, intervalIntegral.integral_of_le hl.le,
      integral_Ioc_eq_integral_Ioo]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hl w] with t ht
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, ht, mul_comm]
  rw [hLHS, hRHS]
  linarith

/-- Reconstruct an element `w ∈ H¹(0, l)` with `value = u` and `gradient = g` from `u, g ∈ L²(0, l)`
satisfying the distributional integration-by-parts identity against `C_c^∞(0, l)`. -/
theorem exists_h1On_of_testFunction {l : ℝ} (u g : L2On l)
    (hpair : ∀ φ : 𝓓(gkInterval l, ℝ),
      ∫ x in (gkInterval l : Set ℝ), deriv (φ : ℝ → ℝ) x * u x =
        -∫ x in (gkInterval l : Set ℝ), (φ : ℝ → ℝ) x * g x) :
    ∃ w : H1On l, TauCeti.W1p.value w = u ∧ TauCeti.W1p.gradient w = g := by
  have hu_on : IntegrableOn (u : ℝ → ℝ) (Ioo 0 l) volume :=
    (Lp.memLp u).integrable (by norm_num)
  have hg_on : IntegrableOn (g : ℝ → ℝ) (Ioo 0 l) volume :=
    (Lp.memLp g).integrable (by norm_num)
  have hu_int : LocallyIntegrableOn (u : ℝ → ℝ) (Ioo 0 l) volume :=
    hu_on.locallyIntegrableOn
  have hg_int : LocallyIntegrableOn (g : ℝ → ℝ) (Ioo 0 l) volume :=
    hg_on.locallyIntegrableOn
  have hline : TauCeti.HasWeakLineDerivOn volume (gkInterval l) (u : ℝ → ℝ) (g : ℝ → ℝ) 1 := by
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu_int, hg_int, fun φ ↦ ?_⟩
    have hL : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • u x =
        ∫ x in (gkInterval l : Set ℝ), deriv (φ : ℝ → ℝ) x * u x := by
      have hsub : ∀ x ∉ (gkInterval l : Set ℝ), lineDeriv ℝ (φ : ℝ → ℝ) x 1 • u x = 0 := by
        intro x hx
        have hts : x ∉ tsupport (φ : ℝ → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
        rw [TauCeti.lineDeriv_of_notMem_tsupport hts, zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsub]
      refine setIntegral_congr_fun (gkInterval l).isOpen.measurableSet fun x _ ↦ ?_
      rw [TauCeti.lineDeriv_one, smul_eq_mul]
    have hR : ∫ x, (φ : ℝ → ℝ) x • g x =
        ∫ x in (gkInterval l : Set ℝ), (φ : ℝ → ℝ) x * g x := by
      have hsub : ∀ x ∉ (gkInterval l : Set ℝ), (φ : ℝ → ℝ) x • g x = 0 := by
        intro x hx
        have hts : x ∉ tsupport (φ : ℝ → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
        rw [image_eq_zero_of_notMem_tsupport hts, zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsub]
      refine setIntegral_congr_fun (gkInterval l).isOpen.measurableSet fun x _ ↦ ?_
      rw [smul_eq_mul]
    rw [hL, hR]
    exact hpair φ
  have hweak : TauCeti.HasWeakFDerivOn volume (gkInterval l) (u : ℝ → ℝ)
      (fun x ↦ innerSL ℝ (g x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hsmul := hline.smul_direction v
    rw [smul_eq_mul, mul_one] at hsmul
    refine hsmul.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp only [innerSL_apply_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Pi.smul_apply, smul_eq_mul]
  exact ⟨TauCeti.W1p.mk u g hweak, TauCeti.W1p.value_mk u g hweak,
    TauCeti.W1p.gradient_mk u g hweak⟩

/-- The tail primitive `Φ(x) = ∫_x^l u(s) ds` of an `L²(0, l)` function `u` as an element of
`H¹(0, l)` (– and ). -/
def tailPrimitive {l : ℝ} (hl : 0 < l) (u : L2On l) : H1On l := by
  have hu_on : IntegrableOn (u : ℝ → ℝ) (Ioo 0 l) volume :=
    (Lp.memLp u).integrable (by norm_num)
  have hu_ii : IntervalIntegrable (u : ℝ → ℝ) volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).2 hu_on
  let Φ : ℝ → ℝ := fun x ↦ ∫ s in x..l, u s
  have hΦ_cont : ContinuousOn Φ (Icc 0 l) := by
    have heq : EqOn Φ (fun x ↦ (∫ s in (0 : ℝ)..l, u s) - ∫ s in (0 : ℝ)..x, u s) (Icc 0 l) := by
      intro x hx
      dsimp only [Φ]
      have h1 : IntervalIntegrable (u : ℝ → ℝ) volume 0 x :=
        hu_ii.mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le hl.le] using hx))
      have h2 : IntervalIntegrable (u : ℝ → ℝ) volume x l :=
        hu_ii.mono_set (uIcc_subset_uIcc_right (by simpa [uIcc_of_le hl.le] using hx))
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hp : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, u s) (Icc 0 l) := by
      simpa [uIcc_of_le hl.le] using
        intervalIntegral.continuousOn_primitive_interval' hu_ii left_mem_uIcc
    exact (continuousOn_const.sub hp).congr heq
  have hΦ_mem : MemLp Φ 2 (volume.restrict (Ioo 0 l)) :=
    MemLp.of_bound ((hΦ_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      (∫ s in (0 : ℝ)..l, ‖u s‖) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_eq_abs, abs_le]
        have hxIcc : x ∈ Icc 0 l := Ioo_subset_Icc_self hx
        have hnorm : ‖Φ x‖ ≤ ∫ s in x..l, ‖u s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hxIcc.2
        have hmono : ∫ s in x..l, ‖u s‖ ≤ ∫ s in (0 : ℝ)..l, ‖u s‖ :=
          intervalIntegral.integral_mono_interval hxIcc.1 hxIcc.2 le_rfl
            (Eventually.of_forall fun _ ↦ norm_nonneg _) hu_ii.norm
        rw [Real.norm_eq_abs] at hnorm
        exact abs_le.mp (hnorm.trans hmono))
  have hline : TauCeti.HasWeakLineDerivOn volume (gkInterval l)
      (hΦ_mem.toLp Φ) ((-u : L2On l) : ℝ → ℝ) 1 := by
    have hprim := TauCeti.hasWeakLineDerivOn_intervalIntegral_left
      (u' := (u : ℝ → ℝ)) hu_on
    have hconst := TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := gkInterval l) (v := 1)
      (∫ s in (0 : ℝ)..l, u s)
    have hdiff := hconst.sub hprim
    have hval_ae : (hΦ_mem.toLp Φ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
        fun x ↦ (∫ s in (0 : ℝ)..l, u s) - ∫ s in (0 : ℝ)..x, u s := by
      filter_upwards [hΦ_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
      have hxIcc : x ∈ Icc 0 l := Ioo_subset_Icc_self hxIoo
      have h1 : IntervalIntegrable (u : ℝ → ℝ) volume 0 x :=
        hu_ii.mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le hl.le] using hxIcc))
      have h2 : IntervalIntegrable (u : ℝ → ℝ) volume x l :=
        hu_ii.mono_set (uIcc_subset_uIcc_right (by simpa [uIcc_of_le hl.le] using hxIcc))
      rw [hx]
      dsimp only [Φ]
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hgrad_ae : ((-u : L2On l) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
        (0 : ℝ → ℝ) - (u : ℝ → ℝ) := by
      filter_upwards [Lp.coeFn_neg u] with x hx
      rw [hx, Pi.sub_apply, Pi.zero_apply, zero_sub, Pi.neg_apply]
    exact (hdiff.congr_ae hval_ae.symm).congr_ae_deriv hgrad_ae.symm
  have hweak : TauCeti.HasWeakFDerivOn volume (gkInterval l)
      (hΦ_mem.toLp Φ) (fun x ↦ innerSL ℝ ((-u : L2On l) x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hsmul := hline.smul_direction v
    rw [smul_eq_mul, mul_one] at hsmul
    refine hsmul.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp only [innerSL_apply_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Pi.smul_apply, smul_eq_mul]
  exact TauCeti.W1p.mk (hΦ_mem.toLp Φ) (-u) hweak

/-- The weak gradient of `tailPrimitive hl u` is `-u`. -/
@[simp]
theorem gradient_tailPrimitive {l : ℝ} (hl : 0 < l) (u : L2On l) :
    TauCeti.W1p.gradient (tailPrimitive hl u) = -u := by
  dsimp only [tailPrimitive]
  exact TauCeti.W1p.gradient_mk _ _ _

/-- Almost-everywhere evaluation of `tailPrimitive hl u` as `∫_x^l u(s) ds`. -/
theorem value_tailPrimitive_ae {l : ℝ} (hl : 0 < l) (u : L2On l) :
    (TauCeti.W1p.value (tailPrimitive hl u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
      fun x ↦ ∫ s in x..l, u s := by
  dsimp only [tailPrimitive]
  rw [TauCeti.W1p.value_mk]
  exact MemLp.coeFn_toLp _

/-- Continuous representative evaluation of `tailPrimitive hl u` on `[0, l]`. -/
theorem intervalRepresentativeL_tailPrimitive {l : ℝ} (hl : 0 < l) (u : L2On l)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    TauCeti.W1p.intervalRepresentativeL hl (tailPrimitive hl u) ⟨x, hx⟩ =
      ∫ s in x..l, u s := by
  have hu_on : IntegrableOn (u : ℝ → ℝ) (Ioo 0 l) volume :=
    (Lp.memLp u).integrable (by norm_num)
  have hu_ii : IntervalIntegrable (u : ℝ → ℝ) volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).2 hu_on
  let Φ : ℝ → ℝ := fun y ↦ ∫ s in y..l, u s
  have hΦ_cont : ContinuousOn Φ (Icc 0 l) := by
    have heq : EqOn Φ (fun y ↦ (∫ s in (0 : ℝ)..l, u s) - ∫ s in (0 : ℝ)..y, u s) (Icc 0 l) := by
      intro y hy
      dsimp only [Φ]
      have h1 : IntervalIntegrable (u : ℝ → ℝ) volume 0 y :=
        hu_ii.mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le hl.le] using hy))
      have h2 : IntervalIntegrable (u : ℝ → ℝ) volume y l :=
        hu_ii.mono_set (uIcc_subset_uIcc_right (by simpa [uIcc_of_le hl.le] using hy))
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hp : ContinuousOn (fun y ↦ ∫ s in (0 : ℝ)..y, u s) (Icc 0 l) := by
      simpa [uIcc_of_le hl.le] using
        intervalIntegral.continuousOn_primitive_interval' hu_ii left_mem_uIcc
    exact (continuousOn_const.sub hp).congr heq
  exact TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn hl (tailPrimitive hl u)
    hΦ_cont (value_tailPrimitive_ae hl u) hx

/-- At the right endpoint `x = l`, the tail primitive vanishes: `Φ(l) = 0`. -/
theorem intervalRepresentativeL_tailPrimitive_right {l : ℝ} (hl : 0 < l) (u : L2On l) :
    TauCeti.W1p.intervalRepresentativeL hl (tailPrimitive hl u)
      ⟨l, right_mem_Icc.mpr hl.le⟩ = 0 := by
  rw [intervalRepresentativeL_tailPrimitive hl u (right_mem_Icc.mpr hl.le),
    intervalIntegral.integral_same]

/-- At the left endpoint `x = 0`, the tail primitive equals the total integral `∫_0^l u(s) ds`. -/
theorem intervalRepresentativeL_tailPrimitive_left {l : ℝ} (hl : 0 < l) (u : L2On l) :
    TauCeti.W1p.intervalRepresentativeL hl (tailPrimitive hl u) ⟨0, left_mem_Icc.mpr hl.le⟩ =
      ∫ s in Ioo 0 l, u s := by
  rw [intervalRepresentativeL_tailPrimitive hl u (left_mem_Icc.mpr hl.le),
    intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo]

/-- Linearity (`+`) of `tailPrimitive`. -/
@[simp]
theorem tailPrimitive_add {l : ℝ} (hl : 0 < l) (u₁ u₂ : L2On l) :
    tailPrimitive hl (u₁ + u₂) = tailPrimitive hl u₁ + tailPrimitive hl u₂ := by
  apply H1On.ext_value
  apply Lp.ext
  have hint1 : IntervalIntegrable (u₁ : ℝ → ℝ) volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).2 ((Lp.memLp u₁).integrable (by norm_num))
  have hint2 : IntervalIntegrable (u₂ : ℝ → ℝ) volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).2 ((Lp.memLp u₂).integrable (by norm_num))
  filter_upwards [value_tailPrimitive_ae hl (u₁ + u₂),
    TauCeti.W1p.value_add_ae (tailPrimitive hl u₁) (tailPrimitive hl u₂),
    value_tailPrimitive_ae hl u₁, value_tailPrimitive_ae hl u₂,
    ae_restrict_mem measurableSet_Ioo] with x h1 h2 h3 h4 hx
  rw [h1, h2, Pi.add_apply, h3, h4]
  have hxIcc : x ∈ Icc 0 l := Ioo_subset_Icc_self hx
  have hsub : uIcc x l ⊆ uIcc 0 l :=
    uIcc_subset_uIcc_right (by simpa [uIcc_of_le hl.le] using hxIcc)
  have h1' := hint1.mono_set hsub
  have h2' := hint2.mono_set hsub
  calc ∫ s in x..l, (u₁ + u₂ : L2On l) s
      = ∫ s in x..l, (u₁ s + u₂ s) := by
          rw [intervalIntegral.integral_of_le hxIcc.2, intervalIntegral.integral_of_le hxIcc.2,
            ← restrict_Ioo_eq_restrict_Ioc]
          refine MeasureTheory.integral_congr_ae ?_
          have hadd : ((u₁ + u₂ : L2On l) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
              (u₁ : ℝ → ℝ) + (u₂ : ℝ → ℝ) := Lp.coeFn_add u₁ u₂
          exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hx.1.le) hadd
    _ = (∫ s in x..l, u₁ s) + ∫ s in x..l, u₂ s := intervalIntegral.integral_add h1' h2'

/-- Linearity (`•`) of `tailPrimitive`. -/
@[simp]
theorem tailPrimitive_smul {l : ℝ} (hl : 0 < l) (r : ℝ) (u : L2On l) :
    tailPrimitive hl (r • u) = r • tailPrimitive hl u := by
  apply H1On.ext_value
  apply Lp.ext
  filter_upwards [value_tailPrimitive_ae hl (r • u),
    TauCeti.W1p.value_smul_ae r (tailPrimitive hl u),
    value_tailPrimitive_ae hl u, ae_restrict_mem measurableSet_Ioo] with x h1 h2 h3 hx
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, ← intervalIntegral.integral_const_mul]
  have hxIcc : x ∈ Icc 0 l := Ioo_subset_Icc_self hx
  rw [intervalIntegral.integral_of_le hxIcc.2, intervalIntegral.integral_of_le hxIcc.2,
    ← restrict_Ioo_eq_restrict_Ioc]
  refine MeasureTheory.integral_congr_ae ?_
  have hsm : ((r • u : L2On l) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)] r • (u : ℝ → ℝ) :=
    Lp.coeFn_smul r u
  exact (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hx.1.le) hsm).mono
    fun s hs ↦ by simpa [smul_eq_mul] using hs

/-- One-dimensional Poincaré bound for the tail primitive ( / line 425):
`‖∫_x^l u(s) ds‖_{L²(0, l)}² ≤ l² ‖u‖_{L²(0, l)}²`. -/
theorem norm_value_tailPrimitive_sq_le {l : ℝ} (hl : 0 < l) (u : L2On l) :
    ‖TauCeti.W1p.value (tailPrimitive hl u)‖ ^ 2 ≤ l ^ 2 * ‖u‖ ^ 2 := by
  have hu_sq : IntegrableOn (fun s ↦ u s ^ 2) (Ioo 0 l) volume := by
    change Integrable (fun s ↦ u s ^ 2) (volume.restrict (Ioo 0 l))
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp u).integrable_norm_pow two_ne_zero
  have hu_sq_ii : IntervalIntegrable (fun s ↦ u s ^ 2) volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).2 hu_sq
  have hu_norm : ∫ s in (0 : ℝ)..l, u s ^ 2 = ‖u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq u, intervalIntegral.integral_of_le hl.le,
      integral_Ioc_eq_integral_Ioo]
    simp [Real.norm_eq_abs, sq_abs]
  have hval_sq : ‖TauCeti.W1p.value (tailPrimitive hl u)‖ ^ 2 =
      ∫ x in Ioo 0 l, (∫ s in x..l, u s) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [value_tailPrimitive_ae hl u] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  have hpt : ∀ x ∈ Ioo 0 l, (∫ s in x..l, u s) ^ 2 ≤ l * ‖u‖ ^ 2 := by
    intro x hx
    have hxIcc : x ∈ Icc 0 l := Ioo_subset_Icc_self hx
    have hsub : uIcc x l ⊆ uIcc 0 l :=
      uIcc_subset_uIcc_right (by simpa [uIcc_of_le hl.le] using hxIcc)
    have hcs1 := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hxIcc.2 (hu_sq_ii.mono_set hsub)
    have hcs2 := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq (g := fun s ↦ -u s) hxIcc.2
      (by simpa [neg_sq] using hu_sq_ii.mono_set hsub)
    have hcs2' : -∫ s in x..l, u s ≤ √(l - x) * √(∫ s in x..l, u s ^ 2) := by
      calc -∫ s in x..l, u s = ∫ s in x..l, -u s := intervalIntegral.integral_neg.symm
        _ ≤ √(l - x) * √(∫ s in x..l, (-u s) ^ 2) := hcs2
        _ = √(l - x) * √(∫ s in x..l, u s ^ 2) := by simp_rw [neg_sq]
    have habs : |∫ s in x..l, u s| ≤ √(l - x) * √(∫ s in x..l, u s ^ 2) :=
      abs_le.mpr ⟨by linarith [hcs2'], hcs1⟩
    have hsq_xl : (∫ s in x..l, u s) ^ 2 ≤ (l - x) * ∫ s in x..l, u s ^ 2 := by
      have h0 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hxIcc.2),
        Real.sq_sqrt (intervalIntegral.integral_nonneg hxIcc.2 fun _ _ ↦ sq_nonneg _)] at h0
      exact h0
    have hmono : ∫ s in x..l, u s ^ 2 ≤ ∫ s in (0 : ℝ)..l, u s ^ 2 :=
      intervalIntegral.integral_mono_interval hxIcc.1 hxIcc.2 le_rfl
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hu_sq_ii
    have hxl : l - x ≤ l := by linarith [hx.1]
    have hnn : 0 ≤ ∫ s in x..l, u s ^ 2 :=
      intervalIntegral.integral_nonneg hxIcc.2 fun _ _ ↦ sq_nonneg _
    nlinarith [hsq_xl, hmono, hu_norm, sq_nonneg (∫ s in x..l, u s)]
  have hPhi_sq : IntegrableOn (fun x ↦ (∫ s in x..l, u s) ^ 2) (Ioo 0 l) volume := by
    have h1 : IntegrableOn (fun x ↦ TauCeti.W1p.value (tailPrimitive hl u) x ^ 2)
        (Ioo 0 l) volume := by
      change Integrable (fun x ↦ TauCeti.W1p.value (tailPrimitive hl u) x ^ 2)
        (volume.restrict (Ioo 0 l))
      simpa [Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (TauCeti.W1p.value (tailPrimitive hl u))).integrable_norm_pow two_ne_zero
    refine h1.congr ?_
    filter_upwards [value_tailPrimitive_ae hl u] with x hx
    rw [hx]
  rw [hval_sq]
  calc ∫ x in Ioo 0 l, (∫ s in x..l, u s) ^ 2
      ≤ ∫ _x in Ioo 0 l, (l * ‖u‖ ^ 2) :=
        setIntegral_mono_on hPhi_sq (integrableOn_const (by simp)) measurableSet_Ioo hpt
    _ = l ^ 2 * ‖u‖ ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hl.le]
        ring

/-- The tail primitive `u ↦ (x ↦ ∫_x^l u(s) ds)` as a continuous linear map
`L²(0, l) →L[ℝ] H¹(0, l)`. -/
def tailPrimitiveCLM {l : ℝ} (hl : 0 < l) : L2On l →L[ℝ] H1On l :=
  LinearMap.mkContinuous
    { toFun := tailPrimitive hl
      map_add' := tailPrimitive_add hl
      map_smul' := tailPrimitive_smul hl }
    (Real.sqrt (l ^ 2 + 1))
    (fun u ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
        (norm_nonneg _)), mul_pow, Real.sq_sqrt (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      change ‖tailPrimitive hl u‖ ^ 2 ≤ (l ^ 2 + 1) * ‖u‖ ^ 2
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, gradient_tailPrimitive,
        norm_neg]
      nlinarith [norm_value_tailPrimitive_sq_le hl u])

@[simp, grind =]
theorem tailPrimitiveCLM_apply {l : ℝ} (hl : 0 < l) (u : L2On l) :
    tailPrimitiveCLM hl u = tailPrimitive hl u := rfl

/-- The `L²`-valued tail primitive map `u ↦ (x ↦ ∫_x^l u(s) ds) : L²(0, l) →L[ℝ] L²(0, l)`. -/
def tailPrimitiveValueCLM {l : ℝ} (hl : 0 < l) : L2On l →L[ℝ] L2On l :=
  TauCeti.W1p.valueL.comp (tailPrimitiveCLM hl)

@[simp, grind =]
theorem tailPrimitiveValueCLM_apply {l : ℝ} (hl : 0 < l) (u : L2On l) :
    tailPrimitiveValueCLM hl u = TauCeti.W1p.value (tailPrimitive hl u) := by
  rw [tailPrimitiveValueCLM, ContinuousLinearMap.comp_apply, tailPrimitiveCLM_apply,
    TauCeti.W1p.valueL_apply]

end Papers.arxiv_2207_05716
