module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sundar Ganesh, Fabio Nobile,
   "Gradient-based optimisation of the conditional-value-at-risk using the multi-level Monte
   Carlo method", arXiv:2210.03485, https://arxiv.org/abs/2210.03485, DOI:
   https://doi.org/10.1016/j.jcp.2023.112523. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.AtomFreeRisk
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Penalized CVaR Optimization Problem Formulation (`arXiv:2210.03485`)

Formalization of the optimization-under-uncertainty (OUU) problem formulation from Section 1
(`sections/introduction.tex`, Eqs. `(1)`–`(3)`), Section 2
(`sections/ouu_problem_formulation.tex`, Assumption 1 and
Eqs. `(4)`–`(9)` and `(12)`–`(16)`), and the Rockafellar–Uryasev convexity remark from Section 3
(`sections/convergence_analysis.tex`, line 44) of Sundar Ganesh and
Fabio Nobile, *Gradient-based optimisation of the conditional-value-at-risk using the multi-level
Monte Carlo method* (`arXiv:2210.03485`, *J. Comput. Phys.* 495, 112523, 2023).

## Main declarations

* **QoI regularity & problem objectives**: `IsRegularQoI`, `isRegularQoI_def`, `isRegularQoI_iff`,
  `cvarPhiKernel`, `cvarPhi`, `ouuObjective`, `ouuGradTheta`, `ouuGradZ`, `ouuGrad`,
  `cvarPsiKernel`, `parametricSensitivityPsi`, `surrogateObjective`.
* **Variational equivalence & CVaR post-processing**: `var_isMinOn_cvarPhi`,
  `cvarPhi_rvValueAtRisk`, `isLeast_range_cvarPhi`, `cvar_eq_min_cvarPhi`,
  `cvar_eq_tail_integral`, `cvar_eq_setAverage`, `lowerBounds_range_ouuObjective_eq`,
  `bddBelow_range_ouuObjective_iff`, `isMinOn_ouuObjective_iff`,
  `sInf_ouuObjective_eq_sInf_cvar_penalized`.
* **Joint convexity & intended-domain witness**: `convexOn_ouuObjective_of_ae_convexOn`,
  `isRegularQoI_linear_uniform_witness`.

## Source correspondence

* `sections/introduction.tex` (`\label{eq:cvar_pexp_def}`,
  `\label{eq:opt_form_orig}`, `\label{eq:opt_form_combined_spec}`): `cvarPhiKernel`, `cvarPhi`,
  `cvar_eq_min_cvarPhi`, `ouuObjective`, `isMinOn_ouuObjective_iff`,
  `sInf_ouuObjective_eq_sInf_cvar_penalized`.
* `sections/ouu_problem_formulation.tex`:
  `\label{assume:qoi_prop}` (`IsRegularQoI`, `isRegularQoI_iff`, `IsRegularQoI.*`);
  Eqs. `(5)`–`(6)` (`cvar_eq_tail_integral`, `cvar_eq_setAverage`);
  `\label{eq:parest_form}`, `\label{eq:phi_form}`, `\label{eq:stat_defs}` (`cvarPhi`,
  `cvarPhiKernel`, `var_isMinOn_cvarPhi`, `cvar_eq_min_cvarPhi`);
  `\label{eq:opt_form_combined}` (`ouuObjective`);
  `\label{eq:sens_theta}`, `\label{eq:sens_z}`, `\label{eq:psi_def}`, line 99 (`ouuGradTheta`,
  `ouuGradZ`, `ouuGrad`, `cvarPsiKernel`, `parametricSensitivityPsi`, `surrogateObjective`).
* `sections/convergence_analysis.tex` (line 44):
  `convexOn_ouuObjective_of_ae_convexOn`.

## Formalization notes

None in this module (Fréchet differentiability and integrability exponent requirements for `p = 1`
vs. `1 < p < ∞` and `2 ≤ p < ∞` are established in `RiskDifferentiability` and
`ParametricSensitivities`).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_03485

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace

/-! ### 1. Regularity assumptions, parametric expectations, and OUU objective -/

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Regularity assumption on a design-dependent random quantity of interest `Q` and its a.e.
gradient `Qz` on `(Ω, P)` with integrability exponent `p ∈ [1, ∞)`: `1 ≤ p ∧ p ≠ ⊤`, `Q z ∈ L^p(P)`
and atom-free, local integrable Lipschitz dominance around every `z`, `P`-a.e. differentiability
with gradient `Qz z ω`, and `Qz z ∈ L^p(P)`. -/
def IsRegularQoI (P : Measure Ω) (p : ℝ≥0∞) (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (1 ≤ p ∧ p ≠ ⊤) ∧ (∀ z, MemLp (Q z) p P ∧ IsAtomFreeRV P (Q z)) ∧
    (∀ z, ∃ K : Ω → ℝ, (∀ ω, 0 < K ω) ∧ Integrable K P ∧
      ∃ r > 0, ∀ Δz : EuclideanSpace ℝ (Fin d), ‖Δz‖ < r →
        ∀ᵐ ω ∂P, |Q (z + Δz) ω - Q z ω| ≤ K ω * ‖Δz‖) ∧
    (∀ᵐ ω ∂P, ∀ z, HasFDerivAt (fun z' ↦ Q z' ω) (innerSL ℝ (Qz z ω)) z) ∧
    (∀ z, MemLp (Qz z) p P)

lemma isRegularQoI_def (P : Measure Ω) (p : ℝ≥0∞) (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)) :
    IsRegularQoI P p Q Qz =
      ((1 ≤ p ∧ p ≠ ⊤) ∧ (∀ z, MemLp (Q z) p P ∧ IsAtomFreeRV P (Q z)) ∧
        (∀ z, ∃ K : Ω → ℝ, (∀ ω, 0 < K ω) ∧ Integrable K P ∧
          ∃ r > 0, ∀ Δz : EuclideanSpace ℝ (Fin d), ‖Δz‖ < r →
            ∀ᵐ ω ∂P, |Q (z + Δz) ω - Q z ω| ≤ K ω * ‖Δz‖) ∧
        (∀ᵐ ω ∂P, ∀ z, HasFDerivAt (fun z' ↦ Q z' ω) (innerSL ℝ (Qz z ω)) z) ∧
        (∀ z, MemLp (Qz z) p P)) := by rfl

@[simp, grind =] lemma isRegularQoI_iff {P : Measure Ω} {p : ℝ≥0∞}
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)} :
    IsRegularQoI P p Q Qz ↔
      (1 ≤ p ∧ p ≠ ⊤) ∧ (∀ z, MemLp (Q z) p P ∧ IsAtomFreeRV P (Q z)) ∧
        (∀ z, ∃ K : Ω → ℝ, (∀ ω, 0 < K ω) ∧ Integrable K P ∧
          ∃ r > 0, ∀ Δz : EuclideanSpace ℝ (Fin d), ‖Δz‖ < r →
            ∀ᵐ ω ∂P, |Q (z + Δz) ω - Q z ω| ≤ K ω * ‖Δz‖) ∧
        (∀ᵐ ω ∂P, ∀ z, HasFDerivAt (fun z' ↦ Q z' ω) (innerSL ℝ (Qz z ω)) z) ∧
        (∀ z, MemLp (Qz z) p P) := by rfl

namespace IsRegularQoI

variable {P : Measure Ω} {p : ℝ≥0∞} {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
  {Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}

/-- The integrability exponent satisfies `1 ≤ p`. -/
theorem one_le_p (hQ : IsRegularQoI P p Q Qz) : 1 ≤ p := hQ.1.1

/-- The integrability exponent is finite (`p ≠ ⊤`). -/
theorem p_ne_top (hQ : IsRegularQoI P p Q Qz) : p ≠ ⊤ := hQ.1.2

/-- Every `Q z` belongs to `L^p(P)`. -/
theorem memLp (hQ : IsRegularQoI P p Q Qz) (z : EuclideanSpace ℝ (Fin d)) :
    MemLp (Q z) p P := (hQ.2.1 z).1

/-- On a finite measure space, every `Q z` is `P`-integrable. -/
theorem integrable [IsFiniteMeasure P] (hQ : IsRegularQoI P p Q Qz)
    (z : EuclideanSpace ℝ (Fin d)) : Integrable (Q z) P :=
  (hQ.memLp z).integrable hQ.one_le_p

/-- Every `Q z` is `P`-almost everywhere measurable. -/
theorem aemeasurable (hQ : IsRegularQoI P p Q Qz) (z : EuclideanSpace ℝ (Fin d)) :
    AEMeasurable (Q z) P := (hQ.memLp z).aestronglyMeasurable.aemeasurable

/-- Every `Q z` is atom-free under `P`. -/
theorem isAtomFreeRV (hQ : IsRegularQoI P p Q Qz) (z : EuclideanSpace ℝ (Fin d)) :
    IsAtomFreeRV P (Q z) := (hQ.2.1 z).2

/-- Local integrable Lipschitz dominance around every design `z`. -/
theorem local_lipschitz (hQ : IsRegularQoI P p Q Qz) (z : EuclideanSpace ℝ (Fin d)) :
    ∃ K : Ω → ℝ, (∀ ω, 0 < K ω) ∧ Integrable K P ∧
      ∃ r > 0, ∀ Δz : EuclideanSpace ℝ (Fin d), ‖Δz‖ < r →
        ∀ᵐ ω ∂P, |Q (z + Δz) ω - Q z ω| ≤ K ω * ‖Δz‖ := hQ.2.2.1 z

/-- `P`-almost everywhere Fréchet differentiability of `z ↦ Q z ω` with gradient `Qz z ω`. -/
theorem ae_hasFDerivAt (hQ : IsRegularQoI P p Q Qz) :
    ∀ᵐ ω ∂P, ∀ z, HasFDerivAt (fun z' ↦ Q z' ω) (innerSL ℝ (Qz z ω)) z := hQ.2.2.2.1

/-- Every design gradient `Qz z` belongs to `L^p(P)`. -/
theorem memLp_grad (hQ : IsRegularQoI P p Q Qz) (z : EuclideanSpace ℝ (Fin d)) :
    MemLp (Qz z) p P := hQ.2.2.2.2 z

/-- On a finite measure space, every design gradient `Qz z` is `P`-integrable. -/
theorem integrable_grad [IsFiniteMeasure P] (hQ : IsRegularQoI P p Q Qz)
    (z : EuclideanSpace ℝ (Fin d)) : Integrable (Qz z) P :=
  (hQ.memLp_grad z).integrable hQ.one_le_p

/-- Every coordinate component `ω ↦ Qz z ω k` belongs to `L^p(P)`. -/
theorem memLp_grad_coord (hQ : IsRegularQoI P p Q Qz) (z : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : MemLp (fun ω ↦ Qz z ω k) p P := by
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) k
  exact (hQ.memLp_grad z).mono
    (proj.continuous.comp_aestronglyMeasurable (hQ.memLp_grad z).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ PiLp.norm_apply_le (Qz z ω) k)

end IsRegularQoI

/-- Pointwise Rockafellar–Uryasev integrand `φ(θ, q) = θ + (1 - τ)⁻¹ * max (q - θ) 0`. -/
def cvarPhiKernel (τ θ q : ℝ) : ℝ := θ + (1 - τ)⁻¹ * max (q - θ) 0

lemma cvarPhiKernel_def (τ : ℝ) :
    cvarPhiKernel τ = fun θ q ↦ θ + (1 - τ)⁻¹ * max (q - θ) 0 := by rfl

@[simp, grind =] lemma cvarPhiKernel_apply (τ θ q : ℝ) :
    cvarPhiKernel τ θ q = θ + (1 - τ)⁻¹ * max (q - θ) 0 := by rfl

/-- Parametric expectation `Φ(θ; z) = θ + (1 - τ)⁻¹ * ∫ ω, max (Q z ω - θ) 0 ∂P`. -/
def cvarPhi (P : Measure Ω) (τ : ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  θ + (1 - τ)⁻¹ * ∫ ω, max (Q z ω - θ) 0 ∂P

lemma cvarPhi_def (P : Measure Ω) (τ : ℝ) (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ) :
    cvarPhi P τ Q = fun θ z ↦ θ + (1 - τ)⁻¹ * ∫ ω, max (Q z ω - θ) 0 ∂P := by rfl

@[simp, grind =] lemma cvarPhi_apply (P : Measure Ω) (τ : ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    cvarPhi P τ Q θ z = θ + (1 - τ)⁻¹ * ∫ ω, max (Q z ω - θ) 0 ∂P := by rfl

private lemma integrable_max_sub_zero {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (θ : ℝ) : Integrable (fun ω ↦ max (X ω - θ) 0) P :=
  (hX.sub (integrable_const θ)).sup (integrable_zero Ω ℝ P)

/-- On a probability space, `cvarPhi P τ Q θ z = ∫ ω, cvarPhiKernel τ θ (Q z ω) ∂P`. -/
theorem cvarPhi_eq_integral_cvarPhiKernel {P : Measure Ω} [IsProbabilityMeasure P] (τ : ℝ)
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hQ : Integrable (Q z) P) (θ : ℝ) :
    cvarPhi P τ Q θ z = ∫ ω, cvarPhiKernel τ θ (Q z ω) ∂P := by
  have hint := (integrable_max_sub_zero hQ θ).const_mul (1 - τ)⁻¹
  rw [cvarPhi_apply]
  simp only [cvarPhiKernel_apply]
  rw [integral_add (integrable_const θ) hint, integral_const, probReal_univ, one_smul,
    integral_const_mul]

/-- Bridge between `cvarPhi` and `ProbabilityTheory.rockafellarUryasevObj`. -/
theorem cvarPhi_eq_rockafellarUryasevObj (P : Measure Ω) (τ : ℝ)
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hQ : AEMeasurable (Q z) P) (θ : ℝ) :
    cvarPhi P τ Q θ z = rockafellarUryasevObj (P.map (Q z)) τ θ := by
  rw [cvarPhi_apply, rockafellarUryasevObj_apply,
    integral_map hQ (Continuous.aestronglyMeasurable (by fun_prop))]

/-- Penalized OUU combined objective `J(θ, z) = Φ(θ; z) + κ ‖z - zRef‖²` on
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`. -/
def ouuObjective (P : Measure Ω) (τ κ : ℝ)
    (zRef : EuclideanSpace ℝ (Fin d)) (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) : ℝ :=
  cvarPhi P τ Q w.fst w.snd + κ * ‖w.snd - zRef‖ ^ 2

lemma ouuObjective_def (P : Measure Ω) (τ κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ) :
    ouuObjective P τ κ zRef Q =
      fun w ↦ cvarPhi P τ Q w.fst w.snd + κ * ‖w.snd - zRef‖ ^ 2 := by rfl

@[simp, grind =] lemma ouuObjective_apply (P : Measure Ω) (τ κ : ℝ)
    (zRef : EuclideanSpace ℝ (Fin d)) (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    ouuObjective P τ κ zRef Q w =
      cvarPhi P τ Q w.fst w.snd + κ * ‖w.snd - zRef‖ ^ 2 := by rfl

/-- Surrogate objective `Ĵ(θ, z) = Φ̂(θ; z) + κ ‖z - zRef‖²` built from an estimator `PhiHat`
of the parametric expectation `Φ(·; z)`. -/
def surrogateObjective (κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (PhiHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  PhiHat θ z + κ * ‖z - zRef‖ ^ 2

lemma surrogateObjective_def (κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (PhiHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    surrogateObjective κ zRef PhiHat =
      fun θ z ↦ PhiHat θ z + κ * ‖z - zRef‖ ^ 2 := by rfl

@[simp, grind =] lemma surrogateObjective_apply (κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (PhiHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    surrogateObjective κ zRef PhiHat θ z = PhiHat θ z + κ * ‖z - zRef‖ ^ 2 := by rfl

/-- Threshold partial derivative `J_θ(θ, z) = 1 - (1 - τ)⁻¹ * P.real {ω | θ ≤ Q z ω}`. -/
def ouuGradTheta (P : Measure Ω) (τ : ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - (1 - τ)⁻¹ * P.real {ω | θ ≤ Q z ω}

lemma ouuGradTheta_def (P : Measure Ω) (τ : ℝ) (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ) :
    ouuGradTheta P τ Q = fun θ z ↦ 1 - (1 - τ)⁻¹ * P.real {ω | θ ≤ Q z ω} := by rfl

@[simp, grind =] lemma ouuGradTheta_apply (P : Measure Ω) (τ : ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ouuGradTheta P τ Q θ z = 1 - (1 - τ)⁻¹ * P.real {ω | θ ≤ Q z ω} := by rfl

/-- Design gradient
`J_z(θ, z) = (1 - τ)⁻¹ • ∫ ω, 1_{θ ≤ Q z ω} Qz z ω ∂P + (2 * κ) • (z - zRef)`. -/
def ouuGradZ (P : Measure Ω) (τ κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 - τ)⁻¹ • (∫ ω, Set.indicator {ω | θ ≤ Q z ω} (Qz z) ω ∂P) + (2 * κ) • (z - zRef)

lemma ouuGradZ_def (P : Measure Ω) (τ κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)) :
    ouuGradZ P τ κ zRef Q Qz = fun θ z ↦
      (1 - τ)⁻¹ • (∫ ω, Set.indicator {ω | θ ≤ Q z ω} (Qz z) ω ∂P) + (2 * κ) • (z - zRef) := by
  rfl

@[simp, grind =] lemma ouuGradZ_apply (P : Measure Ω) (τ κ : ℝ)
    (zRef : EuclideanSpace ℝ (Fin d)) (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ouuGradZ P τ κ zRef Q Qz θ z =
      (1 - τ)⁻¹ • (∫ ω, Set.indicator {ω | θ ≤ Q z ω} (Qz z) ω ∂P) + (2 * κ) • (z - zRef) := by
  rfl

/-- Joint gradient `(J_θ(θ, z), J_z(θ, z))` in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`. -/
def ouuGrad (P : Measure Ω) (τ κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 (ouuGradTheta P τ Q w.fst w.snd, ouuGradZ P τ κ zRef Q Qz w.fst w.snd)

lemma ouuGrad_def (P : Measure Ω) (τ κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)) :
    ouuGrad P τ κ zRef Q Qz = fun w ↦
      WithLp.toLp 2 (ouuGradTheta P τ Q w.fst w.snd, ouuGradZ P τ κ zRef Q Qz w.fst w.snd) := by
  rfl

@[simp, grind =] lemma ouuGrad_apply (P : Measure Ω) (τ κ : ℝ)
    (zRef : EuclideanSpace ℝ (Fin d)) (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    ouuGrad P τ κ zRef Q Qz w =
      WithLp.toLp 2 (ouuGradTheta P τ Q w.fst w.snd, ouuGradZ P τ κ zRef Q Qz w.fst w.snd) := by
  rfl

/-- Coordinatewise integrand `ψ(θ, q, q_z) = -(1 - τ)⁻¹ * (max (q - θ) 0 * q_z)`. -/
def cvarPsiKernel (τ θ q qz : ℝ) : ℝ := -((1 - τ)⁻¹ * (max (q - θ) 0 * qz))

lemma cvarPsiKernel_def (τ : ℝ) :
    cvarPsiKernel τ = fun θ q qz ↦ -((1 - τ)⁻¹ * (max (q - θ) 0 * qz)) := by rfl

@[simp, grind =] lemma cvarPsiKernel_apply (τ θ q qz : ℝ) :
    cvarPsiKernel τ θ q qz = -((1 - τ)⁻¹ * (max (q - θ) 0 * qz)) := by rfl

/-- Parametric sensitivity expectation
`Ψ(θ; z) = -(1 - τ)⁻¹ • ∫ ω, max (Q z ω - θ) 0 • Qz z ω ∂P`. -/
def parametricSensitivityPsi (P : Measure Ω) (τ : ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(1 - τ)⁻¹ • ∫ ω, max (Q z ω - θ) 0 • Qz z ω ∂P

lemma parametricSensitivityPsi_def (P : Measure Ω) (τ : ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)) :
    parametricSensitivityPsi P τ Q Qz =
      fun θ z ↦ -(1 - τ)⁻¹ • ∫ ω, max (Q z ω - θ) 0 • Qz z ω ∂P := by rfl

@[simp, grind =] lemma parametricSensitivityPsi_apply (P : Measure Ω) (τ : ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    parametricSensitivityPsi P τ Q Qz θ z =
      -(1 - τ)⁻¹ • ∫ ω, max (Q z ω - θ) 0 • Qz z ω ∂P := by rfl

/-- Coordinate representation of `parametricSensitivityPsi` via `cvarPsiKernel`. -/
theorem parametricSensitivityPsi_apply_coord (P : Measure Ω) (τ : ℝ)
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {θ : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun ω ↦ max (Q z ω - θ) 0 • Qz z ω) P) (k : Fin d) :
    parametricSensitivityPsi P τ Q Qz θ z k =
      ∫ ω, cvarPsiKernel τ θ (Q z ω) (Qz z ω k) ∂P := by
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) k
  have hcomm : proj (∫ ω, max (Q z ω - θ) 0 • Qz z ω ∂P) =
      ∫ ω, proj (max (Q z ω - θ) 0 • Qz z ω) ∂P := (proj.integral_comp_comm hint).symm
  rw [parametricSensitivityPsi_apply, neg_smul, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  change -((1 - τ)⁻¹ * proj (∫ ω, max (Q z ω - θ) 0 • Qz z ω ∂P)) =
    ∫ ω, cvarPsiKernel τ θ (Q z ω) (Qz z ω k) ∂P
  rw [hcomm, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [proj, cvarPsiKernel_apply, smul_eq_mul]

end Definitions

/-! ### 2. VaR/CVaR post-processing and penalized OUU equivalence -/

section VariationalEquivalence

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

private lemma isProbabilityMeasure_map_of_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) : IsProbabilityMeasure (P.map X) :=
  (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›

private lemma integrable_id_map_of_integrable {P : Measure Ω} {X : Ω → ℝ}
    (hX : Integrable X P) : Integrable id (P.map X) :=
  (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX

/-- The `τ`-Value-at-Risk `rvValueAtRisk P τ (Q z)` globally minimizes `θ ↦ cvarPhi P τ Q θ z`
on `ℝ` for `τ ∈ Set.Ioo 0 1` and `Integrable (Q z) P`. -/
theorem var_isMinOn_cvarPhi {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hQ : Integrable (Q z) P) :
    IsMinOn (fun θ ↦ cvarPhi P τ Q θ z) Set.univ (rvValueAtRisk P τ (Q z)) := by
  have hprob : IsProbabilityMeasure (P.map (Q z)) := isProbabilityMeasure_map_of_integrable hQ
  have hmin := isMinOn_rockafellarUryasevObj_valueAtRisk (integrable_id_map_of_integrable hQ) hτ
  intro θ hθ
  have hle : rockafellarUryasevObj (P.map (Q z)) τ (valueAtRisk (P.map (Q z)) τ) ≤
      rockafellarUryasevObj (P.map (Q z)) τ θ := hmin hθ
  rw [← rvValueAtRisk_apply, ← cvarPhi_eq_rockafellarUryasevObj P τ hQ.aemeasurable,
    ← cvarPhi_eq_rockafellarUryasevObj P τ hQ.aemeasurable] at hle
  exact hle

/-- Attainment: `cvarPhi P τ Q (rvValueAtRisk P τ (Q z)) z = rvExpectedShortfall P τ (Q z)`. -/
theorem cvarPhi_rvValueAtRisk {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hQ : Integrable (Q z) P) :
    cvarPhi P τ Q (rvValueAtRisk P τ (Q z)) z = rvExpectedShortfall P τ (Q z) := by
  have hprob : IsProbabilityMeasure (P.map (Q z)) := isProbabilityMeasure_map_of_integrable hQ
  rw [cvarPhi_eq_rockafellarUryasevObj P τ hQ.aemeasurable, rvValueAtRisk_apply,
    rvExpectedShortfall_apply]
  exact rockafellarUryasevObj_valueAtRisk (integrable_id_map_of_integrable hQ) hτ

/-- `rvExpectedShortfall P τ (Q z)` is the least element of
`Set.range (fun θ ↦ cvarPhi P τ Q θ z)`. -/
theorem isLeast_range_cvarPhi {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hQ : Integrable (Q z) P) :
    IsLeast (Set.range (fun θ ↦ cvarPhi P τ Q θ z)) (rvExpectedShortfall P τ (Q z)) := by
  refine ⟨⟨rvValueAtRisk P τ (Q z), cvarPhi_rvValueAtRisk hτ hQ⟩, ?_⟩
  rintro _ ⟨θ, rfl⟩
  rw [← cvarPhi_rvValueAtRisk hτ hQ]
  exact var_isMinOn_cvarPhi hτ hQ (Set.mem_univ θ)

/-- Rockafellar–Uryasev variational formula:
`rvExpectedShortfall P τ (Q z) = sInf (Set.range (fun θ ↦ cvarPhi P τ Q θ z))`. -/
theorem cvar_eq_min_cvarPhi {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hQ : Integrable (Q z) P) :
    rvExpectedShortfall P τ (Q z) = sInf (Set.range (fun θ ↦ cvarPhi P τ Q θ z)) :=
  (isLeast_range_cvarPhi hτ hQ).csInf_eq.symm

/-- Conditional tail integral formula for CVaR when `Q z` is integrable and atom-free. -/
theorem cvar_eq_tail_integral {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hQ : Integrable (Q z) P) (hQ_atom : IsAtomFreeRV P (Q z)) :
    rvExpectedShortfall P τ (Q z) =
      (1 - τ)⁻¹ * ∫ ω in {ω | rvValueAtRisk P τ (Q z) ≤ Q z ω}, Q z ω ∂P :=
  rvExpectedShortfall_eq_tail_integral_atomFree hQ ((isAtomFreeRV_iff).mp hQ_atom) hτ

/-- Conditional expectation (`setAverage`) formula for CVaR when `Q z` is integrable and
atom-free. -/
theorem cvar_eq_setAverage {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hQ : Integrable (Q z) P) (hQ_atom : IsAtomFreeRV P (Q z)) :
    rvExpectedShortfall P τ (Q z) =
      ⨍ ω in {ω | rvValueAtRisk P τ (Q z) ≤ Q z ω}, Q z ω ∂P :=
  rvExpectedShortfall_eq_setAverage hQ ((isAtomFreeRV_iff).mp hQ_atom) hτ

/-- The joint objective `ouuObjective P τ κ zRef Q` and the penalized CVaR objective share
identical lower bounds. -/
theorem lowerBounds_range_ouuObjective_eq {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) (κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hQ : ∀ z, Integrable (Q z) P) :
    lowerBounds (Set.range (ouuObjective P τ κ zRef Q)) =
      lowerBounds (Set.range (fun z ↦ rvExpectedShortfall P τ (Q z) + κ * ‖z - zRef‖ ^ 2)) := by
  ext m
  simp only [mem_lowerBounds, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun h z ↦ ?_, fun h w ↦ ?_⟩
  · have hm := h (WithLp.toLp 2 (rvValueAtRisk P τ (Q z), z))
    rw [ouuObjective_apply, WithLp.toLp_fst, WithLp.toLp_snd, cvarPhi_rvValueAtRisk hτ (hQ z)]
      at hm
    exact hm
  · have hmin : rvExpectedShortfall P τ (Q w.snd) ≤ cvarPhi P τ Q w.fst w.snd := by
      rw [← cvarPhi_rvValueAtRisk hτ (hQ w.snd)]
      exact var_isMinOn_cvarPhi hτ (hQ w.snd) (Set.mem_univ w.fst)
    exact (h w.snd).trans (by rw [ouuObjective_apply]; linarith)

/-- `Set.range (ouuObjective P τ κ zRef Q)` is bounded below if and only if
`Set.range (fun z ↦ rvExpectedShortfall P τ (Q z) + κ * ‖z - zRef‖ ^ 2)` is bounded below. -/
theorem bddBelow_range_ouuObjective_iff {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) (κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hQ : ∀ z, Integrable (Q z) P) :
    BddBelow (Set.range (ouuObjective P τ κ zRef Q)) ↔
      BddBelow (Set.range (fun z ↦ rvExpectedShortfall P τ (Q z) + κ * ‖z - zRef‖ ^ 2)) := by
  simp only [BddBelow, lowerBounds_range_ouuObjective_eq hτ κ zRef hQ]

/-- Equivalence of global minimizers between the joint OUU formulation and the two-stage penalized
CVaR formulation. -/
theorem isMinOn_ouuObjective_iff {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) (κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hQ : ∀ z, Integrable (Q z) P)
    (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (ouuObjective P τ κ zRef Q) Set.univ (WithLp.toLp 2 (θ, z)) ↔
      IsMinOn (fun z' ↦ rvExpectedShortfall P τ (Q z') + κ * ‖z' - zRef‖ ^ 2) Set.univ z ∧
        cvarPhi P τ Q θ z = rvExpectedShortfall P τ (Q z) := by
  have hge : rvExpectedShortfall P τ (Q z) ≤ cvarPhi P τ Q θ z := by
    rw [← cvarPhi_rvValueAtRisk hτ (hQ z)]
    exact var_isMinOn_cvarPhi hτ (hQ z) (Set.mem_univ θ)
  refine ⟨fun h ↦ ⟨fun z' _ ↦ ?_, le_antisymm ?_ hge⟩, fun ⟨hz, hθ⟩ w _ ↦ ?_⟩
  · have hstep : ouuObjective P τ κ zRef Q (WithLp.toLp 2 (θ, z)) ≤
        ouuObjective P τ κ zRef Q (WithLp.toLp 2 (rvValueAtRisk P τ (Q z'), z')) :=
      h (Set.mem_univ _)
    rw [ouuObjective_apply, ouuObjective_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      WithLp.toLp_fst, WithLp.toLp_snd, cvarPhi_rvValueAtRisk hτ (hQ z')] at hstep
    change rvExpectedShortfall P τ (Q z) + κ * ‖z - zRef‖ ^ 2 ≤
      rvExpectedShortfall P τ (Q z') + κ * ‖z' - zRef‖ ^ 2
    linarith
  · have hstep : ouuObjective P τ κ zRef Q (WithLp.toLp 2 (θ, z)) ≤
        ouuObjective P τ κ zRef Q (WithLp.toLp 2 (rvValueAtRisk P τ (Q z), z)) :=
      h (Set.mem_univ _)
    rw [ouuObjective_apply, ouuObjective_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      WithLp.toLp_fst, WithLp.toLp_snd, cvarPhi_rvValueAtRisk hτ (hQ z)] at hstep
    linarith
  · have hminz : rvExpectedShortfall P τ (Q z) + κ * ‖z - zRef‖ ^ 2 ≤
        rvExpectedShortfall P τ (Q w.snd) + κ * ‖w.snd - zRef‖ ^ 2 := hz (Set.mem_univ w.snd)
    have hge_w : rvExpectedShortfall P τ (Q w.snd) ≤ cvarPhi P τ Q w.fst w.snd := by
      rw [← cvarPhi_rvValueAtRisk hτ (hQ w.snd)]
      exact var_isMinOn_cvarPhi hτ (hQ w.snd) (Set.mem_univ w.fst)
    change ouuObjective P τ κ zRef Q (WithLp.toLp 2 (θ, z)) ≤ ouuObjective P τ κ zRef Q w
    rw [ouuObjective_apply, ouuObjective_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    linarith

/-- Equivalence of optimal values between the joint OUU problem and the penalized CVaR problem. -/
theorem sInf_ouuObjective_eq_sInf_cvar_penalized {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) (κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hQ : ∀ z, Integrable (Q z) P) :
    sInf (Set.range (ouuObjective P τ κ zRef Q)) =
      sInf (Set.range (fun z ↦ rvExpectedShortfall P τ (Q z) + κ * ‖z - zRef‖ ^ 2)) := by
  by_cases hbdd : BddBelow (Set.range (ouuObjective P τ κ zRef Q))
  · have hbdd₂ := (bddBelow_range_ouuObjective_iff hτ κ zRef hQ).mp hbdd
    have hne₁ : (Set.range (ouuObjective P τ κ zRef Q)).Nonempty := ⟨_, 0, rfl⟩
    have hne₂ :
        (Set.range (fun z ↦ rvExpectedShortfall P τ (Q z) + κ * ‖z - zRef‖ ^ 2)).Nonempty :=
      ⟨_, 0, rfl⟩
    refine le_antisymm (le_csInf hne₂ fun y hy ↦ ?_) (le_csInf hne₁ fun y hy ↦ ?_)
    · have hlb : sInf (Set.range (ouuObjective P τ κ zRef Q)) ∈
          lowerBounds
            (Set.range (fun z ↦ rvExpectedShortfall P τ (Q z) + κ * ‖z - zRef‖ ^ 2)) := by
        rw [← lowerBounds_range_ouuObjective_eq hτ κ zRef hQ]
        exact fun x hx ↦ csInf_le hbdd hx
      exact hlb hy
    · have hlb : sInf (Set.range (fun z ↦ rvExpectedShortfall P τ (Q z) + κ * ‖z - zRef‖ ^ 2)) ∈
          lowerBounds (Set.range (ouuObjective P τ κ zRef Q)) := by
        rw [lowerBounds_range_ouuObjective_eq hτ κ zRef hQ]
        exact fun x hx ↦ csInf_le hbdd₂ hx
      exact hlb hy
  · have hnb₂ :
        ¬ BddBelow (Set.range (fun z ↦ rvExpectedShortfall P τ (Q z) + κ * ‖z - zRef‖ ^ 2)) :=
      fun h ↦ hbdd ((bddBelow_range_ouuObjective_iff hτ κ zRef hQ).mpr h)
    rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow hnb₂]

end VariationalEquivalence

/-! ### 3. Joint convexity of `ouuObjective` -/

section JointConvexity

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Joint convexity of `ouuObjective P τ κ zRef Q` on `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`
when `τ ∈ Set.Ioo 0 1`, `0 ≤ κ`, every `Q z` is `P`-integrable, and `z ↦ Q z ω` is `P`-almost
surely convex on `Set.univ`. -/
theorem convexOn_ouuObjective_of_ae_convexOn {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) {κ : ℝ} (hκ : 0 ≤ κ) (zRef : EuclideanSpace ℝ (Fin d))
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hQ_int : ∀ z, Integrable (Q z) P)
    (hQ_conv : ∀ᵐ ω ∂P, ConvexOn ℝ Set.univ (fun z ↦ Q z ω)) :
    ConvexOn ℝ Set.univ (ouuObjective P τ κ zRef Q) := by
  have hru := convexOn_rockafellarUryasevObj_joint convex_univ hτ (fun z _ ↦ hQ_int z) hQ_conv
  have h_phi_conv : ConvexOn ℝ Set.univ
      (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ cvarPhi P τ Q w.fst w.snd) := by
    refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
    have hstep := hru.2 (x := (w₁.fst, w₁.snd)) ⟨Set.mem_univ _, Set.mem_univ _⟩
      (y := (w₂.fst, w₂.snd)) ⟨Set.mem_univ _, Set.mem_univ _⟩ ha hb hab
    have h1 := cvarPhi_eq_rockafellarUryasevObj P τ (hQ_int w₁.snd).aemeasurable w₁.fst
    have h2 := cvarPhi_eq_rockafellarUryasevObj P τ (hQ_int w₂.snd).aemeasurable w₂.fst
    have hc := cvarPhi_eq_rockafellarUryasevObj P τ
      (hQ_int (a • w₁.snd + b • w₂.snd)).aemeasurable (a • w₁.fst + b • w₂.fst)
    simpa only [Prod.smul_mk, Prod.mk_add_mk, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst,
      WithLp.smul_snd, ← h1, ← h2, ← hc] using hstep
  have hnorm_sq : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : (a • w₁ + b • w₂).snd - zRef = a • (w₁.snd - zRef) + b • (w₂.snd - zRef) := by
    simp only [WithLp.add_snd, WithLp.smul_snd, smul_sub, sub_add_sub_comm]
    rw [← add_smul, hab, one_smul]
  have hq := hnorm_sq.2 (Set.mem_univ (w₁.snd - zRef)) (Set.mem_univ (w₂.snd - zRef)) ha hb hab
  rw [← hlin] at hq
  have hp := h_phi_conv.2 (Set.mem_univ w₁) (Set.mem_univ w₂) ha hb hab
  simp only [ouuObjective_apply, smul_eq_mul] at hp hq ⊢
  nlinarith

end JointConvexity

/-! ### 4. Non-degenerate linear-uniform intended-domain witness -/

section Witness

/-- Non-degenerate intended-domain witness on `P = volume.restrict (Set.Icc (0 : ℝ) 1)` in
dimension `d = 2` with `Q z ω = ⟪c, z⟫_ℝ + ω`, `c = ![1, 2]`, `p = 2`, and `τ = 7 / 10`:
verifies `IsRegularQoI P 2 Q Qz`, explicit non-zero gradient components at `(1 / 2, 0)`, and
joint convexity of `ouuObjective`. -/
theorem isRegularQoI_linear_uniform_witness :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let Q : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun z ω ↦ ⟪c, z⟫_ℝ + ω
    let Qz : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ c
    let w₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (1 / 2, 0)
    IsRegularQoI P 2 Q Qz ∧
      (7 / 10 : ℝ) ∈ Set.Ioo 0 1 ∧
      ouuGrad P (7 / 10) 1 0 Q Qz w₀ ≠ 0 ∧
      ouuGradTheta P (7 / 10) Q (1 / 2) 0 = -(2 / 3 : ℝ) ∧
      ouuGradZ P (7 / 10) 1 0 Q Qz (1 / 2) 0 = (5 / 3 : ℝ) • c ∧
      ConvexOn ℝ Set.univ (ouuObjective P (7 / 10) 1 0 Q) := by
  intro P c Q Qz w₀
  have hprob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hQ_mem : ∀ z, MemLp (Q z) 2 P := by
    intro z
    refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (|⟪c, z⟫_ℝ| + 1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
    rw [Real.norm_eq_abs]
    have hω_abs : |ω| ≤ 1 := by rw [abs_of_nonneg hω.1]; exact hω.2
    exact (abs_add_le _ _).trans (add_le_add_right hω_abs _)
  have h_atom : ∀ z, IsAtomFreeRV P (Q z) := by
    intro z
    have h_eq : Q z = fun ω ↦ id ω - (-⟪c, z⟫_ℝ) := by ext ω; simp [Q, add_comm]
    rw [h_eq]
    exact isAtomFreeRV_sub_const isAtomFreeRV_id_unitInterval (-⟪c, z⟫_ℝ)
  have h_lip : ∀ z, ∃ K : ℝ → ℝ, (∀ ω, 0 < K ω) ∧ Integrable K P ∧
      ∃ r > 0, ∀ Δz : EuclideanSpace ℝ (Fin 2), ‖Δz‖ < r →
        ∀ᵐ ω ∂P, |Q (z + Δz) ω - Q z ω| ≤ K ω * ‖Δz‖ := by
    intro z
    refine ⟨fun _ ↦ ‖c‖ + 1, fun _ ↦ by positivity, integrable_const _, 1, zero_lt_one,
      fun Δz _ ↦ ae_of_all _ fun ω ↦ ?_⟩
    rw [show Q (z + Δz) ω - Q z ω = ⟪c, Δz⟫_ℝ by simp [Q, inner_add_right]]
    exact (abs_real_inner_le_norm c Δz).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg Δz))
  have h_diff : ∀ᵐ ω ∂P, ∀ z, HasFDerivAt (fun z' ↦ Q z' ω) (innerSL ℝ (Qz z ω)) z :=
    ae_of_all _ fun ω z ↦ by simpa [Q, Qz] using (innerSL ℝ c).hasFDerivAt.add_const ω
  have hreg : IsRegularQoI P 2 Q Qz :=
    ⟨⟨by norm_num, ENNReal.ofNat_ne_top⟩, fun z ↦ ⟨hQ_mem z, h_atom z⟩, h_lip, h_diff,
      fun _ ↦ memLp_const c⟩
  have hτ : (7 / 10 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have h_set_eq : {ω : ℝ | (1 / 2 : ℝ) ≤ Q 0 ω} ∩ Set.Icc 0 1 = Set.Icc (1 / 2 : ℝ) 1 := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Q, inner_zero_right, zero_add]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ⟨by linarith [h.1], h.2⟩⟩⟩
  have hP_half : P.real {ω : ℝ | (1 / 2 : ℝ) ≤ Q 0 ω} = 1 / 2 := by
    dsimp only [P]
    have hmeas : MeasurableSet {ω : ℝ | (1 / 2 : ℝ) ≤ Q 0 ω} :=
      measurableSet_le measurable_const (Continuous.measurable (by fun_prop))
    rw [measureReal_def, Measure.restrict_apply hmeas, h_set_eq, Real.volume_Icc]
    norm_num
  have h_theta : ouuGradTheta P (7 / 10) Q (1 / 2) 0 = -(2 / 3 : ℝ) := by
    rw [ouuGradTheta_apply, hP_half]; norm_num
  have h_gradz : ouuGradZ P (7 / 10) 1 0 Q Qz (1 / 2) 0 = (5 / 3 : ℝ) • c := by
    have h_ind : ∫ ω, Set.indicator {ω | (1 / 2 : ℝ) ≤ Q 0 ω} (Qz 0) ω ∂P = (1 / 2 : ℝ) • c := by
      have h_meas : NullMeasurableSet {ω | (1 / 2 : ℝ) ≤ Q 0 ω} P :=
        nullMeasurableSet_le aemeasurable_const (hreg.aemeasurable 0)
      rw [integral_indicator₀ h_meas]
      simp only [Qz, setIntegral_const, hP_half]
    rw [ouuGradZ_apply, h_ind, sub_zero, smul_zero, add_zero, smul_smul]; norm_num
  have h_grad_ne : ouuGrad P (7 / 10) 1 0 Q Qz w₀ ≠ 0 := by
    intro h0
    have h_fst := congrArg WithLp.fst h0
    dsimp only [w₀] at h_fst
    rw [ouuGrad_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_fst, WithLp.zero_fst,
      h_theta] at h_fst
    norm_num at h_fst
  have h_conv : ConvexOn ℝ Set.univ (ouuObjective P (7 / 10) 1 0 Q) := by
    refine convexOn_ouuObjective_of_ae_convexOn hτ zero_le_one 0 (fun z ↦ hreg.integrable z) ?_
    refine ae_of_all _ fun ω ↦ ⟨convex_univ, fun z₁ _ z₂ _ a b _ _ hab ↦ ?_⟩
    simp only [Q, inner_add_right, inner_smul_right, smul_eq_mul]
    have h_ab : a * (⟪c, z₁⟫_ℝ + ω) + b * (⟪c, z₂⟫_ℝ + ω) =
        a * ⟪c, z₁⟫_ℝ + b * ⟪c, z₂⟫_ℝ + (a + b) * ω := by ring
    rw [h_ab, hab, one_mul]
  exact ⟨hreg, hτ, h_grad_ne, h_theta, h_gradz, h_conv⟩

end Witness

end Papers.arxiv_2210_03485
