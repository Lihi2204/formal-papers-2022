module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zulkarnain, H. Susanto, C. G. Antonopoulos,
   "Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices",
   arXiv:2212.05644, https://arxiv.org/abs/2212.05644v1, DOI:
   https://doi.org/10.1016/j.chaos.2022.112850. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Papers.arxiv_2212_05644.EnvelopeInvariants

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polar Coordinate Reduction and Domain Boundaries of the FPUT Envelope ODE

Formalization of the polar coordinate transformation, reduced planar `(Δ, θ)` dynamical system,
forward polar reduction, reverse phase reconstruction, well-defined domain boundary intervals, and
initial-data boundary limits from Section 4.2 of Zulkarnain, H. Susanto, and C. G. Antonopoulos,
*Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices*
(`arXiv:2212.05644v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_05644.polarP`, `Papers.arxiv_2212_05644.polarDelta`,
  `Papers.arxiv_2212_05644.polarConst`, `Papers.arxiv_2212_05644.polarPFromDelta`,
  `Papers.arxiv_2212_05644.reducedDomain`, `Papers.arxiv_2212_05644.reducedOpenDomain`,
  `Papers.arxiv_2212_05644.reducedDeltaRHS`, `Papers.arxiv_2212_05644.reducedThetaRHS`,
  `Papers.arxiv_2212_05644.reducedVectorField`: polar variables, invariant `C`, domain sets, and
  planar reduced vector field.
* `Papers.arxiv_2212_05644.polarConst_eq_invI1`, `Papers.arxiv_2212_05644.polarConst_eq_on`,
  `Papers.arxiv_2212_05644.polarPFromDelta_polarDelta_eq`,
  `Papers.arxiv_2212_05644.hasDerivAt_polar_of_envelope`,
  `Papers.arxiv_2212_05644.exists_envelopeSol_of_reducedSol`: conservation of `C`, forward
  polar reduction, and reverse phase reconstruction.
* `Papers.arxiv_2212_05644.deltaCrit1`, `Papers.arxiv_2212_05644.deltaCrit2`,
  `Papers.arxiv_2212_05644.mem_reducedDomain_iff_of_slope_gt_one`,
  `Papers.arxiv_2212_05644.mem_reducedOpenDomain_iff_of_slope_gt_one`,
  `Papers.arxiv_2212_05644.mem_reducedDomain_iff_of_slope_abs_lt_one`,
  `Papers.arxiv_2212_05644.mem_reducedOpenDomain_iff_of_slope_abs_lt_one`,
  `Papers.arxiv_2212_05644.mem_reducedDomain_iff_of_slope_lt_neg_one`,
  `Papers.arxiv_2212_05644.mem_reducedOpenDomain_iff_of_slope_lt_neg_one`,
  `Papers.arxiv_2212_05644.mem_reducedDomain_iff_of_B_zero`,
  `Papers.arxiv_2212_05644.mem_reducedDomain_iff_of_A_zero`,
  `Papers.arxiv_2212_05644.polarConst_init`, `Papers.arxiv_2212_05644.deltaCrit1_init`,
  `Papers.arxiv_2212_05644.deltaCrit2_init`,
  `Papers.arxiv_2212_05644.tendsto_deltaCrit1_init`,
  `Papers.arxiv_2212_05644.tendsto_deltaCrit2_init_zero`: domain boundary characterizations and
  `Btilde → 0` limits.
* `Papers.arxiv_2212_05644.reducedDomain_boundary_counterexample`,
  `Papers.arxiv_2212_05644.reducedDomain_boundary_counterexample_neg_slope`: boundary witnesses
  demonstrating inclusion of `Δ = deltaCrit2 e C` (`r₁ = 0`) in `reducedDomain`.

## Source correspondence

Covers `fput_csf_arXiv.tex`, Section 4.2 (`lines 406–459, 521–524`):
- `\eqref{transf}`–`\eqref{reduced}` (`lines 408–435`): `polarP`, `polarDelta`, `polarConst`,
  `polarPFromDelta`, `reducedDeltaRHS`, `reducedThetaRHS`, `reducedVectorField`,
  `hasDerivAt_polar_of_envelope`, `exists_envelopeSol_of_reducedSol`.
- Well-defined domain intervals (`lines 444–456`) and limits (`lines 521–524`): `reducedDomain`,
  `reducedOpenDomain`, `deltaCrit1`, `deltaCrit2`, `mem_reducedDomain_iff_of_*`,
  `mem_reducedOpenDomain_iff_of_*`, `tendsto_deltaCrit1_init`, `tendsto_deltaCrit2_init_zero`.

## Formalization Notes

In `fput_csf_arXiv.tex` (`lines 447, 453, 455`), the bulleted inequalities write strict bounds
`Δ > max {Δ_crit^1, Δ_crit^2}` for `(Atilde - Btilde) / (Atilde + Btilde) ≥ 1` and
`Δ < min {Δ_crit^1, Δ_crit^2}` for `(Atilde - Btilde) / (Atilde + Btilde) < -1`, and group the
degenerate slopes `1` (`Btilde = 0`, where `2 * Btilde = 0` in `Δ_crit^1`) and `-1` (`Atilde = 0`,
where `2 * Atilde = 0` in `Δ_crit^2`) with generic nonzero coefficients. Under the paper's own
definition `{Δ | 0 < P - Δ ∧ 0 ≤ P + Δ}` (`lines 435, 444`), the `r₁ = 0` boundary `Δ = Δ_crit^2`
belongs to `reducedDomain` (`reducedDomain_boundary_counterexample`,
`reducedDomain_boundary_counterexample_neg_slope`), whereas the strict `max` and `min` intervals
characterize the open interior `reducedOpenDomain` (`r₁ > 0, r₂ > 0`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_05644

open Filter Set
open scoped Topology

/-! ### 1. Polar Variables, Reduced System, Forward Reduction, and Reverse Reconstruction -/

/-- Sum of squared mode amplitudes `P = ‖q₁‖ ^ 2 + ‖q₂‖ ^ 2`. -/
noncomputable def polarP (q₁ q₂ : ℂ) : ℝ := ‖q₁‖ ^ 2 + ‖q₂‖ ^ 2

/-- Definitional formula for `polarP`. -/
theorem polarP_def : polarP = fun q₁ q₂ : ℂ ↦ ‖q₁‖ ^ 2 + ‖q₂‖ ^ 2 := by rfl

/-- Pointwise evaluation formula for `polarP`. -/
@[simp, grind =] theorem polarP_apply (q₁ q₂ : ℂ) : polarP q₁ q₂ = ‖q₁‖ ^ 2 + ‖q₂‖ ^ 2 := by rfl

/-- Difference of squared mode amplitudes `Δ = ‖q₁‖ ^ 2 - ‖q₂‖ ^ 2`. -/
noncomputable def polarDelta (q₁ q₂ : ℂ) : ℝ := ‖q₁‖ ^ 2 - ‖q₂‖ ^ 2

/-- Definitional formula for `polarDelta`. -/
theorem polarDelta_def : polarDelta = fun q₁ q₂ : ℂ ↦ ‖q₁‖ ^ 2 - ‖q₂‖ ^ 2 := by rfl

/-- Pointwise evaluation formula for `polarDelta`. -/
@[simp, grind =] theorem polarDelta_apply (q₁ q₂ : ℂ) :
    polarDelta q₁ q₂ = ‖q₁‖ ^ 2 - ‖q₂‖ ^ 2 := by rfl

/-- Polar constant of motion `C = P - ((Atilde - Btilde) / (Atilde + Btilde)) * Δ`. -/
noncomputable def polarConst (e : EnvelopeCoeffs) (q₁ q₂ : ℂ) : ℝ :=
  polarP q₁ q₂ - ((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde)) * polarDelta q₁ q₂

/-- Definitional formula for `polarConst`. -/
theorem polarConst_def (e : EnvelopeCoeffs) : polarConst e = fun q₁ q₂ ↦
    polarP q₁ q₂ - ((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde)) * polarDelta q₁ q₂ := by rfl

/-- Pointwise evaluation formula for `polarConst`. -/
@[simp, grind =] theorem polarConst_apply (e : EnvelopeCoeffs) (q₁ q₂ : ℂ) :
    polarConst e q₁ q₂ =
      polarP q₁ q₂ - ((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde)) * polarDelta q₁ q₂ := by rfl

/-- Linear reconstruction `P(Δ) = ((Atilde - Btilde) / (Atilde + Btilde)) * Δ + C`. -/
noncomputable def polarPFromDelta (e : EnvelopeCoeffs) (C Δ : ℝ) : ℝ :=
  ((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde)) * Δ + C

/-- Definitional formula for `polarPFromDelta`. -/
theorem polarPFromDelta_def (e : EnvelopeCoeffs) (C : ℝ) : polarPFromDelta e C =
    fun Δ ↦ ((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde)) * Δ + C := by rfl

/-- Pointwise evaluation formula for `polarPFromDelta`. -/
@[simp, grind =] theorem polarPFromDelta_apply (e : EnvelopeCoeffs) (C Δ : ℝ) :
    polarPFromDelta e C Δ = ((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde)) * Δ + C := by rfl

/-- Well-defined polar domain `{Δ | 0 < P(Δ) - Δ ∧ 0 ≤ P(Δ) + Δ}` where `r₂ > 0` and `r₁ ≥ 0`. -/
def reducedDomain (e : EnvelopeCoeffs) (C : ℝ) : Set ℝ :=
  {Δ : ℝ | 0 < polarPFromDelta e C Δ - Δ ∧ 0 ≤ polarPFromDelta e C Δ + Δ}

/-- Definitional formula for `reducedDomain`. -/
theorem reducedDomain_def (e : EnvelopeCoeffs) (C : ℝ) : reducedDomain e C =
    {Δ : ℝ | 0 < polarPFromDelta e C Δ - Δ ∧ 0 ≤ polarPFromDelta e C Δ + Δ} := by rfl

/-- Membership characterization for `reducedDomain`. -/
@[simp, grind =] theorem mem_reducedDomain_iff {e : EnvelopeCoeffs} {C Δ : ℝ} :
    Δ ∈ reducedDomain e C ↔
      0 < polarPFromDelta e C Δ - Δ ∧ 0 ≤ polarPFromDelta e C Δ + Δ := by rfl

/-- Open interior `{Δ | 0 < P(Δ) - Δ ∧ 0 < P(Δ) + Δ}` where both mode amplitudes are positive. -/
def reducedOpenDomain (e : EnvelopeCoeffs) (C : ℝ) : Set ℝ :=
  {Δ : ℝ | 0 < polarPFromDelta e C Δ - Δ ∧ 0 < polarPFromDelta e C Δ + Δ}

/-- Definitional formula for `reducedOpenDomain`. -/
theorem reducedOpenDomain_def (e : EnvelopeCoeffs) (C : ℝ) : reducedOpenDomain e C =
    {Δ : ℝ | 0 < polarPFromDelta e C Δ - Δ ∧ 0 < polarPFromDelta e C Δ + Δ} := by rfl

/-- Membership characterization for `reducedOpenDomain`. -/
@[simp, grind =] theorem mem_reducedOpenDomain_iff {e : EnvelopeCoeffs} {C Δ : ℝ} :
    Δ ∈ reducedOpenDomain e C ↔
      0 < polarPFromDelta e C Δ - Δ ∧ 0 < polarPFromDelta e C Δ + Δ := by rfl

/-- Inclusion of `reducedOpenDomain` in `reducedDomain`. -/
theorem reducedOpenDomain_subset_reducedDomain (e : EnvelopeCoeffs) (C : ℝ) :
    reducedOpenDomain e C ⊆ reducedDomain e C := fun _ h ↦ ⟨h.1, h.2.le⟩

/-- Right-hand side for `Δ̇` in the `(Δ, θ)` reduced system. -/
noncomputable def reducedDeltaRHS (e : EnvelopeCoeffs) (C Δ θ : ℝ) : ℝ :=
  Real.sqrt (2 * (polarPFromDelta e C Δ - Δ)) * Real.sin (2 * θ) *
    (polarPFromDelta e C Δ + Δ) * (e.Atilde + e.Btilde) / 2

/-- Definitional formula for `reducedDeltaRHS`. -/
theorem reducedDeltaRHS_def (e : EnvelopeCoeffs) (C : ℝ) : reducedDeltaRHS e C = fun Δ θ ↦
    Real.sqrt (2 * (polarPFromDelta e C Δ - Δ)) * Real.sin (2 * θ) *
      (polarPFromDelta e C Δ + Δ) * (e.Atilde + e.Btilde) / 2 := by rfl

/-- Pointwise evaluation formula for `reducedDeltaRHS`. -/
@[simp, grind =] theorem reducedDeltaRHS_apply (e : EnvelopeCoeffs) (C Δ θ : ℝ) :
    reducedDeltaRHS e C Δ θ = Real.sqrt (2 * (polarPFromDelta e C Δ - Δ)) * Real.sin (2 * θ) *
      (polarPFromDelta e C Δ + Δ) * (e.Atilde + e.Btilde) / 2 := by rfl

/-- Right-hand side for `θ̇` in the `(Δ, θ)` reduced system. -/
noncomputable def reducedThetaRHS (e : EnvelopeCoeffs) (C Δ θ : ℝ) : ℝ :=
  -(2 * e.Atilde * Real.cos (2 * θ) * (Δ - polarPFromDelta e C Δ) +
    e.Btilde * Real.cos (2 * θ) * (Δ + polarPFromDelta e C Δ) -
    Real.sqrt (2 * (polarPFromDelta e C Δ - Δ))) /
    (2 * Real.sqrt (2 * (polarPFromDelta e C Δ - Δ)))

/-- Definitional formula for `reducedThetaRHS`. -/
theorem reducedThetaRHS_def (e : EnvelopeCoeffs) (C : ℝ) : reducedThetaRHS e C = fun Δ θ ↦
    -(2 * e.Atilde * Real.cos (2 * θ) * (Δ - polarPFromDelta e C Δ) +
      e.Btilde * Real.cos (2 * θ) * (Δ + polarPFromDelta e C Δ) -
      Real.sqrt (2 * (polarPFromDelta e C Δ - Δ))) /
      (2 * Real.sqrt (2 * (polarPFromDelta e C Δ - Δ))) := by rfl

/-- Pointwise evaluation formula for `reducedThetaRHS`. -/
@[simp, grind =] theorem reducedThetaRHS_apply (e : EnvelopeCoeffs) (C Δ θ : ℝ) :
    reducedThetaRHS e C Δ θ = -(2 * e.Atilde * Real.cos (2 * θ) * (Δ - polarPFromDelta e C Δ) +
      e.Btilde * Real.cos (2 * θ) * (Δ + polarPFromDelta e C Δ) -
      Real.sqrt (2 * (polarPFromDelta e C Δ - Δ))) /
      (2 * Real.sqrt (2 * (polarPFromDelta e C Δ - Δ))) := by rfl

/-- Planar autonomous vector field `(Δ, θ) ↦ (Δ̇, θ̇)` of the reduced polar system. -/
noncomputable def reducedVectorField (e : EnvelopeCoeffs) (C : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (reducedDeltaRHS e C p.1 p.2, reducedThetaRHS e C p.1 p.2)

/-- Definitional formula for `reducedVectorField`. -/
theorem reducedVectorField_def (e : EnvelopeCoeffs) (C : ℝ) : reducedVectorField e C = fun p ↦
    (reducedDeltaRHS e C p.1 p.2, reducedThetaRHS e C p.1 p.2) := by rfl

/-- Pointwise evaluation formula for `reducedVectorField`. -/
@[simp, grind =] theorem reducedVectorField_apply (e : EnvelopeCoeffs) (C : ℝ) (p : ℝ × ℝ) :
    reducedVectorField e C p =
      (reducedDeltaRHS e C p.1 p.2, reducedThetaRHS e C p.1 p.2) := by rfl

/-- Exact proportionality `polarConst = 2 * invI1 / (Atilde + Btilde)` when
`Atilde + Btilde ≠ 0`. -/
theorem polarConst_eq_invI1 (e : EnvelopeCoeffs) (hAB : e.Atilde + e.Btilde ≠ 0) (q₁ q₂ : ℂ) :
    polarConst e q₁ q₂ = 2 * invI1 e q₁ q₂ / (e.Atilde + e.Btilde) := by
  simp only [polarConst_apply, polarP_apply, polarDelta_apply, invI1_apply]
  field_simp [hAB]; ring

/-- Conservation of `polarConst` along any local envelope solution when `Atilde + Btilde ≠ 0`. -/
theorem polarConst_eq_on {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {T : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T) (hAB : e.Atilde + e.Btilde ≠ 0) :
    ∀ t ∈ Ico 0 T, polarConst e (q₁ t) (q₂ t) = polarConst e (q₁ 0) (q₂ 0) := fun t ht ↦ by
  rw [polarConst_eq_invI1 e hAB, polarConst_eq_invI1 e hAB, invI1_eq_on hsol t ht]

/-- Exact reconstruction `P(Δ) = P` from `C = polarConst e q₁ q₂` and `Δ = polarDelta q₁ q₂`. -/
theorem polarPFromDelta_polarDelta_eq (e : EnvelopeCoeffs) (hAB : e.Atilde + e.Btilde ≠ 0)
    (q₁ q₂ : ℂ) : polarPFromDelta e (polarConst e q₁ q₂) (polarDelta q₁ q₂) = polarP q₁ q₂ := by
  simp only [polarPFromDelta_apply, polarConst_apply, polarP_apply, polarDelta_apply]
  field_simp [hAB]; ring

/-- Algebraic formula for `polarPFromDelta e C Δ - Δ` when `Atilde + Btilde ≠ 0`. -/
theorem polarPFromDelta_sub_self (e : EnvelopeCoeffs) (hAB : e.Atilde + e.Btilde ≠ 0)
    (C Δ : ℝ) : polarPFromDelta e C Δ - Δ =
      (C * (e.Atilde + e.Btilde) - 2 * e.Btilde * Δ) / (e.Atilde + e.Btilde) := by
  simp only [polarPFromDelta_apply]; field_simp [hAB]; ring

/-- Algebraic formula for `polarPFromDelta e C Δ + Δ` when `Atilde + Btilde ≠ 0`. -/
theorem polarPFromDelta_add_self (e : EnvelopeCoeffs) (hAB : e.Atilde + e.Btilde ≠ 0)
    (C Δ : ℝ) : polarPFromDelta e C Δ + Δ =
      (C * (e.Atilde + e.Btilde) + 2 * e.Atilde * Δ) / (e.Atilde + e.Btilde) := by
  simp only [polarPFromDelta_apply]; field_simp [hAB]; ring

private lemma norm_sq_polarMode (r ϕ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * (ϕ : ℂ))‖ ^ 2 = r ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I _,
    Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]

private lemma hasDerivAt_polarMode1 {r ϕ : ℝ → ℝ} {r' ϕ' : ℝ} {t : ℝ}
    (hr : HasDerivAt r r' t) (hϕ : HasDerivAt ϕ ϕ' t) :
    HasDerivAt (fun s ↦ (r s : ℂ) * Complex.exp (Complex.I * (ϕ s : ℂ)))
      (((r' : ℂ) + Complex.I * (r t : ℂ) * (ϕ' : ℂ)) * Complex.exp (Complex.I * (ϕ t : ℂ))) t := by
  have hrc : HasDerivAt (fun s ↦ (r s : ℂ)) (r' : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
  have hϕc : HasDerivAt (fun s ↦ Complex.I * (ϕ s : ℂ)) (Complex.I * (ϕ' : ℂ)) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hϕ).const_mul Complex.I
  convert hrc.mul hϕc.cexp using 1; ring

private lemma hasDerivAt_polarMode2 {r ϕ : ℝ → ℝ} {r' ϕ' : ℝ} {t : ℝ}
    (hr : HasDerivAt r r' t) (hϕ : HasDerivAt ϕ ϕ' t) :
    HasDerivAt (fun s ↦ (r s : ℂ) * Complex.exp (2 * Complex.I * (ϕ s : ℂ)))
      (((r' : ℂ) + 2 * Complex.I * (r t : ℂ) * (ϕ' : ℂ)) *
        Complex.exp (2 * Complex.I * (ϕ t : ℂ))) t := by
  have hrc : HasDerivAt (fun s ↦ (r s : ℂ)) (r' : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
  have hϕc : HasDerivAt (fun s ↦ 2 * Complex.I * (ϕ s : ℂ)) (2 * Complex.I * (ϕ' : ℂ)) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hϕ).const_mul (2 * Complex.I)
  convert hrc.mul hϕc.cexp using 1; ring

private lemma conj_polarMode1 (r ϕ : ℝ) : star ((r : ℂ) * Complex.exp (Complex.I * (ϕ : ℂ))) =
    (r : ℂ) * Complex.exp (-Complex.I * (ϕ : ℂ)) := by
  rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp

private lemma envelopeRHS_polarMode1 (e : EnvelopeCoeffs) (r₁ r₂ ϕ₁ ϕ₂ : ℝ) :
    (envelopeRHS e ((r₁ : ℂ) * Complex.exp (Complex.I * (ϕ₁ : ℂ)))
        ((r₂ : ℂ) * Complex.exp (2 * Complex.I * (ϕ₂ : ℂ)))).1 =
      (-Complex.I * (r₁ : ℂ) - Complex.I * (e.Atilde : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) *
        Complex.exp (Complex.I * ((2 * (ϕ₂ - ϕ₁) : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (ϕ₁ : ℂ)) := by
  simp only [envelopeRHS_apply, conj_polarMode1]
  have hE : Complex.exp (-Complex.I * (ϕ₁ : ℂ)) * Complex.exp (2 * Complex.I * (ϕ₂ : ℂ)) =
      Complex.exp (Complex.I * ((2 * (ϕ₂ - ϕ₁) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (ϕ₁ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination (-Complex.I * (e.Atilde : ℂ) * (r₁ : ℂ) * (r₂ : ℂ)) * hE

private lemma envelopeRHS_polarMode2 (e : EnvelopeCoeffs) (r₁ r₂ ϕ₁ ϕ₂ : ℝ) :
    (envelopeRHS e ((r₁ : ℂ) * Complex.exp (Complex.I * (ϕ₁ : ℂ)))
        ((r₂ : ℂ) * Complex.exp (2 * Complex.I * (ϕ₂ : ℂ)))).2 =
      (-Complex.I * (r₂ : ℂ) - Complex.I * (e.Btilde : ℂ) * (r₁ : ℂ) ^ 2 *
        Complex.exp (Complex.I * ((-2 * (ϕ₂ - ϕ₁) : ℝ) : ℂ))) *
        Complex.exp (2 * Complex.I * (ϕ₂ : ℂ)) := by
  simp only [envelopeRHS_apply]
  have hE : (Complex.exp (Complex.I * (ϕ₁ : ℂ))) ^ 2 =
      Complex.exp (Complex.I * ((-2 * (ϕ₂ - ϕ₁) : ℝ) : ℂ)) *
        Complex.exp (2 * Complex.I * (ϕ₂ : ℂ)) := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_pow]; linear_combination (-Complex.I * (e.Btilde : ℂ) * (r₁ : ℂ) ^ 2) * hE

/-- Forward polar reduction: smooth polar representations `q₁ = r₁ exp (i φ₁)` and
`q₂ = r₂ exp (2 i φ₂)` with `0 < r₁ t`, `0 < r₂ t`, and `Atilde + Btilde ≠ 0` satisfy the reduced
system in `(P, Δ, θ)` with `Δ t ∈ reducedOpenDomain e C`. -/
theorem hasDerivAt_polar_of_envelope {e : EnvelopeCoeffs} (hAB : e.Atilde + e.Btilde ≠ 0)
    {r₁ r₂ ϕ₁ ϕ₂ : ℝ → ℝ} {q₁ q₂ : ℝ → ℂ} {t : ℝ} (hr₁_pos : 0 < r₁ t) (hr₂_pos : 0 < r₂ t)
    (hr₁ : DifferentiableAt ℝ r₁ t) (hr₂ : DifferentiableAt ℝ r₂ t)
    (hϕ₁ : DifferentiableAt ℝ ϕ₁ t) (hϕ₂ : DifferentiableAt ℝ ϕ₂ t)
    (hq₁_eq : ∀ᶠ s in 𝓝 t, q₁ s = (r₁ s : ℂ) * Complex.exp (Complex.I * (ϕ₁ s : ℂ)))
    (hq₂_eq : ∀ᶠ s in 𝓝 t, q₂ s = (r₂ s : ℂ) * Complex.exp (2 * Complex.I * (ϕ₂ s : ℂ)))
    (hsol₁ : HasDerivAt q₁ (envelopeRHS e (q₁ t) (q₂ t)).1 t)
    (hsol₂ : HasDerivAt q₂ (envelopeRHS e (q₁ t) (q₂ t)).2 t) :
    let C := polarConst e (q₁ t) (q₂ t); let P := fun s ↦ polarP (q₁ s) (q₂ s)
    let Δ := fun s ↦ polarDelta (q₁ s) (q₂ s); let θ := fun s ↦ ϕ₂ s - ϕ₁ s
    P t = polarPFromDelta e C (Δ t) ∧ Δ t ∈ reducedOpenDomain e C ∧
    HasDerivAt P (((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde)) *
      reducedDeltaRHS e C (Δ t) (θ t)) t ∧
    HasDerivAt Δ (reducedDeltaRHS e C (Δ t) (θ t)) t ∧
    HasDerivAt θ (reducedThetaRHS e C (Δ t) (θ t)) t := by
  intro C P Δ θ
  have hn1_sq : ∀ᶠ s in 𝓝 t, ‖q₁ s‖ ^ 2 = r₁ s ^ 2 := by
    filter_upwards [hq₁_eq] with s hs; rw [hs, norm_sq_polarMode]
  have hn2_sq : ∀ᶠ s in 𝓝 t, ‖q₂ s‖ ^ 2 = r₂ s ^ 2 := by
    filter_upwards [hq₂_eq] with s hs
    rw [hs, show 2 * Complex.I * (ϕ₂ s : ℂ) = Complex.I * ((2 * ϕ₂ s : ℝ) : ℂ) by push_cast; ring,
      norm_sq_polarMode]
  have hP_eq := (polarPFromDelta_polarDelta_eq e hAB (q₁ t) (q₂ t)).symm
  have hP_sub : polarPFromDelta e C (Δ t) - Δ t = 2 * r₂ t ^ 2 := by
    rw [← hP_eq]; dsimp only [P, Δ]
    simp only [polarP_apply, polarDelta_apply, hn1_sq.self_of_nhds, hn2_sq.self_of_nhds]; ring
  have hP_add : polarPFromDelta e C (Δ t) + Δ t = 2 * r₁ t ^ 2 := by
    rw [← hP_eq]; dsimp only [P, Δ]
    simp only [polarP_apply, polarDelta_apply, hn1_sq.self_of_nhds, hn2_sq.self_of_nhds]; ring
  have heq1 := hsol₁.unique
    ((hasDerivAt_polarMode1 hr₁.hasDerivAt hϕ₁.hasDerivAt).congr_of_eventuallyEq hq₁_eq)
  have heq2 := hsol₂.unique
    ((hasDerivAt_polarMode2 hr₂.hasDerivAt hϕ₂.hasDerivAt).congr_of_eventuallyEq hq₂_eq)
  rw [hq₁_eq.self_of_nhds, hq₂_eq.self_of_nhds, envelopeRHS_polarMode1] at heq1
  rw [hq₁_eq.self_of_nhds, hq₂_eq.self_of_nhds, envelopeRHS_polarMode2] at heq2
  have hc1 := mul_right_cancel₀ (Complex.exp_ne_zero _) heq1.symm
  have hc2 := mul_right_cancel₀ (Complex.exp_ne_zero _) heq2.symm
  have hc1' : ((deriv r₁ t : ℝ) : ℂ) + Complex.I * ((r₁ t * deriv ϕ₁ t : ℝ) : ℂ) =
      -Complex.I * (r₁ t : ℂ) - Complex.I * ((e.Atilde * r₁ t * r₂ t : ℝ) : ℂ) *
        ((Real.cos (2 * θ t) : ℂ) + (Real.sin (2 * θ t) : ℂ) * Complex.I) := by
    rw [mul_comm Complex.I ((2 * (ϕ₂ t - ϕ₁ t) : ℝ) : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin] at hc1
    simp only [Complex.ofReal_mul]; dsimp [θ]; linear_combination hc1
  have hc2' : ((deriv r₂ t : ℝ) : ℂ) + Complex.I * ((2 * r₂ t * deriv ϕ₂ t : ℝ) : ℂ) =
      -Complex.I * (r₂ t : ℂ) - Complex.I * ((e.Btilde * r₁ t ^ 2 : ℝ) : ℂ) *
        ((Real.cos (2 * θ t) : ℂ) - (Real.sin (2 * θ t) : ℂ) * Complex.I) := by
    rw [mul_comm Complex.I ((-2 * (ϕ₂ t - ϕ₁ t) : ℝ) : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, show -2 * (ϕ₂ t - ϕ₁ t) = -(2 * (ϕ₂ t - ϕ₁ t)) by ring, Real.cos_neg,
      Real.sin_neg] at hc2
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg,
      Complex.ofReal_pow] at hc2 ⊢
    dsimp [θ]; linear_combination hc2
  have hre1 := congrArg Complex.re hc1'; have him1 := congrArg Complex.im hc1'
  have hre2 := congrArg Complex.re hc2'; have him2 := congrArg Complex.im hc2'
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul, mul_one, sub_zero, add_zero, zero_add,
    zero_sub] at hre1 hre2 him1 him2
  have hdr1 : deriv r₁ t = e.Atilde * r₁ t * r₂ t * Real.sin (2 * θ t) := by linarith
  have hdr2 : deriv r₂ t = -e.Btilde * r₁ t ^ 2 * Real.sin (2 * θ t) := by linarith
  have hdphi1 : deriv ϕ₁ t = -(1 + e.Atilde * r₂ t * Real.cos (2 * θ t)) :=
    mul_left_cancel₀ hr₁_pos.ne'
      (by linarith : r₁ t * deriv ϕ₁ t = r₁ t * -(1 + e.Atilde * r₂ t * Real.cos (2 * θ t)))
  have hdphi2 : deriv ϕ₂ t = -1 / 2 - e.Btilde * r₁ t ^ 2 * Real.cos (2 * θ t) / (2 * r₂ t) := by
    field_simp [hr₂_pos.ne']; linarith
  have hsq1 : HasDerivAt (fun s ↦ ‖q₁ s‖ ^ 2) (2 * r₁ t * deriv r₁ t) t :=
    ((hr₁.hasDerivAt.pow 2).congr_deriv (by ring)).congr_of_eventuallyEq hn1_sq
  have hsq2 : HasDerivAt (fun s ↦ ‖q₂ s‖ ^ 2) (2 * r₂ t * deriv r₂ t) t :=
    ((hr₂.hasDerivAt.pow 2).congr_deriv (by ring)).congr_of_eventuallyEq hn2_sq
  have hsqrt : Real.sqrt (2 * (polarPFromDelta e C (Δ t) - Δ t)) = 2 * r₂ t := by
    rw [hP_sub, show 2 * (2 * r₂ t ^ 2) = (2 * r₂ t) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  exact ⟨hP_eq, ⟨by rw [hP_sub]; positivity, by rw [hP_add]; positivity⟩,
    (hsq1.add hsq2).congr_deriv (by
      simp only [reducedDeltaRHS_apply, hsqrt, hP_add]; rw [hdr1, hdr2]; field_simp [hAB]; ring),
    (hsq1.sub hsq2).congr_deriv (by
      simp only [reducedDeltaRHS_apply, hsqrt, hP_add]; rw [hdr1, hdr2]; ring),
    (hϕ₂.hasDerivAt.sub hϕ₁.hasDerivAt).congr_deriv (by
      rw [reducedThetaRHS_apply, hsqrt,
        show Δ t - polarPFromDelta e C (Δ t) = -(polarPFromDelta e C (Δ t) - Δ t) by ring, hP_sub,
        show Δ t + polarPFromDelta e C (Δ t) = polarPFromDelta e C (Δ t) + Δ t by ring, hP_add,
        hdphi1, hdphi2]
      field_simp [hr₂_pos.ne']; ring)⟩

private lemma hasDerivAt_polar_radii {e : EnvelopeCoeffs} (hAB : e.Atilde + e.Btilde ≠ 0)
    {C : ℝ} {Δ θ : ℝ → ℝ} {t : ℝ}
    (hdom : 0 < polarPFromDelta e C (Δ t) - Δ t ∧ 0 < polarPFromDelta e C (Δ t) + Δ t)
    (hΔ_d : HasDerivAt Δ (reducedDeltaRHS e C (Δ t) (θ t)) t) :
    let P := fun s ↦ polarPFromDelta e C (Δ s)
    let r₁ := fun s ↦ Real.sqrt ((P s + Δ s) / 2); let r₂ := fun s ↦ Real.sqrt ((P s - Δ s) / 2)
    HasDerivAt r₁ (e.Atilde * r₁ t * r₂ t * Real.sin (2 * θ t)) t ∧
      HasDerivAt r₂ (-e.Btilde * r₁ t ^ 2 * Real.sin (2 * θ t)) t := by
  intro P r₁ r₂
  have hr₁_pos : 0 < r₁ t := Real.sqrt_pos.mpr (half_pos hdom.2)
  have hr₂_pos : 0 < r₂ t := Real.sqrt_pos.mpr (half_pos hdom.1)
  have hsqrt : Real.sqrt (2 * (P t - Δ t)) = 2 * r₂ t := by
    rw [show 2 * (P t - Δ t) = (2 * r₂ t) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (half_pos hdom.1).le]; ring, Real.sqrt_sq (by linarith)]
  have hP_d := (hΔ_d.const_mul ((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde))).add_const C
  have hΔ' : reducedDeltaRHS e C (Δ t) (θ t) =
      2 * (e.Atilde + e.Btilde) * r₁ t ^ 2 * r₂ t * Real.sin (2 * θ t) := by
    simp only [reducedDeltaRHS_apply]
    change Real.sqrt (2 * (P t - Δ t)) * Real.sin (2 * θ t) * (P t + Δ t) *
        (e.Atilde + e.Btilde) / 2 = _
    rw [hsqrt, show P t + Δ t = 2 * r₁ t ^ 2 by linarith [Real.sq_sqrt (half_pos hdom.2).le]]; ring
  refine ⟨(((hP_d.add hΔ_d).div_const 2).sqrt (half_pos hdom.2).ne').congr_deriv ?_,
    (((hP_d.sub hΔ_d).div_const 2).sqrt (half_pos hdom.1).ne').congr_deriv ?_⟩
  · rw [hΔ']; change _ / (2 * r₁ t) = _
    rw [show ((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) * (2 * (e.Atilde + e.Btilde) *
        r₁ t ^ 2 * r₂ t * Real.sin (2 * θ t)) + 2 * (e.Atilde + e.Btilde) * r₁ t ^ 2 * r₂ t *
        Real.sin (2 * θ t)) / 2 = 2 * e.Atilde * r₁ t ^ 2 * r₂ t * Real.sin (2 * θ t) by
      field_simp [hAB]; ring]; field_simp [hr₁_pos.ne']
  · rw [hΔ']; change _ / (2 * r₂ t) = _
    rw [show ((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) * (2 * (e.Atilde + e.Btilde) *
        r₁ t ^ 2 * r₂ t * Real.sin (2 * θ t)) - 2 * (e.Atilde + e.Btilde) * r₁ t ^ 2 * r₂ t *
        Real.sin (2 * θ t)) / 2 = -2 * e.Btilde * r₁ t ^ 2 * r₂ t * Real.sin (2 * θ t) by
      field_simp [hAB]; ring]; field_simp [hr₂_pos.ne']

private lemma complex_exp_I_ofReal (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Reverse phase reconstruction: given an open order-connected interval `I` containing `0`,
`Atilde + Btilde ≠ 0`, and `(Δ, θ)` solving the reduced polar ODE in `reducedOpenDomain e C` on
`I`, integrating `ϕ₁'` yields envelopes `q₁, q₂` solving the complex envelope ODE on `I` with
matching `P`, `Δ`, and relative phase `2 * θ`. -/
theorem exists_envelopeSol_of_reducedSol (e : EnvelopeCoeffs) (C : ℝ)
    (hAB : e.Atilde + e.Btilde ≠ 0) {I : Set ℝ} (hI_open : IsOpen I) (hI_ord : I.OrdConnected)
    (h0I : (0 : ℝ) ∈ I) {Δ θ : ℝ → ℝ}
    (hred : ∀ t ∈ I, Δ t ∈ reducedOpenDomain e C ∧
      HasDerivAt Δ (reducedDeltaRHS e C (Δ t) (θ t)) t ∧
      HasDerivAt θ (reducedThetaRHS e C (Δ t) (θ t)) t) :
    ∃ q₁ q₂ : ℝ → ℂ, ∀ t ∈ I, HasDerivAt q₁ (envelopeRHS e (q₁ t) (q₂ t)).1 t ∧
      HasDerivAt q₂ (envelopeRHS e (q₁ t) (q₂ t)).2 t ∧
      polarP (q₁ t) (q₂ t) = polarPFromDelta e C (Δ t) ∧ polarDelta (q₁ t) (q₂ t) = Δ t ∧
      0 < ‖q₁ t‖ ∧ 0 < ‖q₂ t‖ ∧ star (q₁ t) ^ 2 * q₂ t =
        ((‖q₁ t‖ ^ 2 * ‖q₂ t‖ : ℝ) : ℂ) * Complex.exp (2 * Complex.I * (θ t : ℂ)) := by
  let P := fun s ↦ polarPFromDelta e C (Δ s)
  let r₁ := fun s ↦ Real.sqrt ((P s + Δ s) / 2); let r₂ := fun s ↦ Real.sqrt ((P s - Δ s) / 2)
  let f₁ := fun s ↦ -(1 + e.Atilde * r₂ s * Real.cos (2 * θ s))
  let ϕ₁ := fun t ↦ ∫ s in (0 : ℝ)..t, f₁ s; let ϕ₂ := fun t ↦ ϕ₁ t + θ t
  let q₁ := fun t ↦ (r₁ t : ℂ) * Complex.exp (Complex.I * (ϕ₁ t : ℂ))
  let q₂ := fun t ↦ (r₂ t : ℂ) * Complex.exp (2 * Complex.I * (ϕ₂ t : ℂ))
  have hP_cont : ContinuousOn P I := (continuousOn_const.mul
    (fun t ht ↦ (hred t ht).2.1.continuousAt.continuousWithinAt)).add continuousOn_const
  have hf₁_cont : ContinuousOn f₁ I := (continuousOn_const.add ((continuousOn_const.mul
    (((hP_cont.sub fun t ht ↦ (hred t ht).2.1.continuousAt.continuousWithinAt).div_const
      2).sqrt)).mul (Real.continuous_cos.comp_continuousOn (continuousOn_const.mul fun t ht ↦
      (hred t ht).2.2.continuousAt.continuousWithinAt)))).neg
  refine ⟨q₁, q₂, fun t ht ↦ ?_⟩
  have hdom := (mem_reducedOpenDomain_iff).mp (hred t ht).1
  have hr₁_pos : 0 < r₁ t := Real.sqrt_pos.mpr (half_pos hdom.2)
  have hr₂_pos : 0 < r₂ t := Real.sqrt_pos.mpr (half_pos hdom.1)
  have hr₁_sq : r₁ t ^ 2 = (P t + Δ t) / 2 := Real.sq_sqrt (half_pos hdom.2).le
  have hr₂_sq : r₂ t ^ 2 = (P t - Δ t) / 2 := Real.sq_sqrt (half_pos hdom.1).le
  have hsqrt_eq : Real.sqrt (2 * (P t - Δ t)) = 2 * r₂ t := by
    rw [show 2 * (P t - Δ t) = (2 * r₂ t) ^ 2 by rw [mul_pow, hr₂_sq]; ring,
      Real.sqrt_sq (by linarith)]
  obtain ⟨hr₁_d, hr₂_d⟩ := hasDerivAt_polar_radii hAB hdom (hred t ht).2.1
  have hϕ₁_d := intervalIntegral.integral_hasDerivAt_right ((hf₁_cont.mono
    (hI_ord.uIcc_subset h0I ht)).intervalIntegrable) (hf₁_cont.stronglyMeasurableAtFilter
    hI_open t ht) ((hf₁_cont t ht).continuousAt (hI_open.mem_nhds ht))
  have hϕ₂_d : HasDerivAt ϕ₂
      (-1 / 2 - e.Btilde * r₁ t ^ 2 * Real.cos (2 * θ t) / (2 * r₂ t)) t := by
    refine (hϕ₁_d.add (hred t ht).2.2).congr_deriv ?_
    dsimp only [f₁]; simp only [reducedThetaRHS_apply]
    change -(1 + e.Atilde * r₂ t * Real.cos (2 * θ t)) + -(2 * e.Atilde * Real.cos (2 * θ t) *
        (Δ t - P t) + e.Btilde * Real.cos (2 * θ t) * (Δ t + P t) - Real.sqrt (2 * (P t - Δ t))) /
        (2 * Real.sqrt (2 * (P t - Δ t))) = _
    rw [hsqrt_eq, show Δ t - P t = -(2 * r₂ t ^ 2) by linarith [hr₂_sq],
      show Δ t + P t = 2 * r₁ t ^ 2 by linarith [hr₁_sq]]; field_simp [hr₂_pos.ne']; ring
  have hq₁_d : HasDerivAt q₁ (envelopeRHS e (q₁ t) (q₂ t)).1 t := by
    refine (hasDerivAt_polarMode1 hr₁_d hϕ₁_d).congr_deriv ?_
    dsimp only [q₁, q₂]; rw [envelopeRHS_polarMode1, show ϕ₂ t - ϕ₁ t = θ t by dsimp [ϕ₂]; ring,
      complex_exp_I_ofReal (2 * θ t)]; dsimp only [f₁]
    simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
    linear_combination (e.Atilde * r₁ t * r₂ t * Real.sin (2 * θ t)) *
      Complex.exp (Complex.I * (ϕ₁ t : ℂ)) * Complex.I_sq
  have hq₂_d : HasDerivAt q₂ (envelopeRHS e (q₁ t) (q₂ t)).2 t := by
    refine (hasDerivAt_polarMode2 hr₂_d hϕ₂_d).congr_deriv ?_
    dsimp only [q₁, q₂]; rw [envelopeRHS_polarMode2, show ϕ₂ t - ϕ₁ t = θ t by dsimp [ϕ₂]; ring,
      show (-2 * θ t) = -(2 * θ t) by ring, complex_exp_I_ofReal (-(2 * θ t)), Real.cos_neg,
      Real.sin_neg]
    have hcancel := congrArg (fun x : ℝ ↦ Complex.I * (x : ℂ))
      (show (r₂ t : ℝ) * (2 * (-1 / 2 - e.Btilde * r₁ t ^ 2 * Real.cos (2 * θ t) / (2 * r₂ t))) =
        -(r₂ t + e.Btilde * r₁ t ^ 2 * Real.cos (2 * θ t)) by field_simp [hr₂_pos.ne']; ring)
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_pow] at hcancel ⊢
    linear_combination hcancel * Complex.exp (2 * Complex.I * (ϕ₂ t : ℂ)) -
      (e.Btilde * r₁ t ^ 2 * Real.sin (2 * θ t)) *
        Complex.exp (2 * Complex.I * (ϕ₂ t : ℂ)) * Complex.I_sq
  have hn1 : ‖q₁ t‖ = r₁ t := by
    dsimp only [q₁]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le,
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hn2 : ‖q₂ t‖ = r₂ t := by
    dsimp only [q₂]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂_pos.le,
      show 2 * Complex.I * (ϕ₂ t : ℂ) = ((2 * ϕ₂ t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hphase : star (q₁ t) ^ 2 * q₂ t =
      ((‖q₁ t‖ ^ 2 * ‖q₂ t‖ : ℝ) : ℂ) * Complex.exp (2 * Complex.I * (θ t : ℂ)) := by
    rw [hn1, hn2]; dsimp only [q₁, q₂]; rw [conj_polarMode1, mul_pow, ← Complex.exp_nat_mul]
    have hE : Complex.exp (↑(2 : ℕ) * (-Complex.I * (ϕ₁ t : ℂ))) *
        Complex.exp (2 * Complex.I * (ϕ₂ t : ℂ)) = Complex.exp (2 * Complex.I * (θ t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [ϕ₂]; push_cast; ring
    push_cast; linear_combination ((r₁ t : ℂ) ^ 2 * (r₂ t : ℂ)) * hE
  exact ⟨hq₁_d, hq₂_d, by simp only [polarP_apply, hn1, hn2, hr₁_sq, hr₂_sq]; ring,
    by simp only [polarDelta_apply, hn1, hn2, hr₁_sq, hr₂_sq]; ring,
    by rw [hn1]; exact hr₁_pos, by rw [hn2]; exact hr₂_pos, hphase⟩

/-! ### 2. Well-Defined Domain Boundaries, Initial-Condition Limits, and Boundary Witnesses -/

/-- First critical boundary `Δ_crit^1 = C * (Atilde + Btilde) / (2 * Btilde)` where `P(Δ) = Δ`. -/
noncomputable def deltaCrit1 (e : EnvelopeCoeffs) (C : ℝ) : ℝ :=
  C * (e.Atilde + e.Btilde) / (2 * e.Btilde)
/-- Definitional formula for `deltaCrit1`. -/
theorem deltaCrit1_def (e : EnvelopeCoeffs) :
    deltaCrit1 e = fun C ↦ C * (e.Atilde + e.Btilde) / (2 * e.Btilde) := by rfl
/-- Pointwise evaluation formula for `deltaCrit1`. -/
@[simp, grind =] theorem deltaCrit1_apply (e : EnvelopeCoeffs) (C : ℝ) :
    deltaCrit1 e C = C * (e.Atilde + e.Btilde) / (2 * e.Btilde) := by rfl

/-- Second critical boundary `Δ_crit^2 = -(C * (Atilde + Btilde) / (2 * Atilde))` where
`P(Δ) = -Δ`. -/
noncomputable def deltaCrit2 (e : EnvelopeCoeffs) (C : ℝ) : ℝ :=
  -(C * (e.Atilde + e.Btilde) / (2 * e.Atilde))
/-- Definitional formula for `deltaCrit2`. -/
theorem deltaCrit2_def (e : EnvelopeCoeffs) :
    deltaCrit2 e = fun C ↦ -(C * (e.Atilde + e.Btilde) / (2 * e.Atilde)) := by rfl
/-- Pointwise evaluation formula for `deltaCrit2`. -/
@[simp, grind =] theorem deltaCrit2_apply (e : EnvelopeCoeffs) (C : ℝ) :
    deltaCrit2 e C = -(C * (e.Atilde + e.Btilde) / (2 * e.Atilde)) := by rfl

/-- Linear factorization of `polarPFromDelta e C Δ - Δ` around `deltaCrit1 e C`. -/
theorem polar_diff_factor {e : EnvelopeCoeffs} (hB : e.Btilde ≠ 0)
    (hAB : e.Atilde + e.Btilde ≠ 0) (C Δ : ℝ) :
    polarPFromDelta e C Δ - Δ = (-2 * e.Btilde / (e.Atilde + e.Btilde)) * (Δ - deltaCrit1 e C) := by
  simp only [polarPFromDelta_apply, deltaCrit1_apply]; field_simp [hB, hAB]; ring

/-- Linear factorization of `polarPFromDelta e C Δ + Δ` around `deltaCrit2 e C`. -/
theorem polar_sum_factor {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0)
    (hAB : e.Atilde + e.Btilde ≠ 0) (C Δ : ℝ) :
    polarPFromDelta e C Δ + Δ = (2 * e.Atilde / (e.Atilde + e.Btilde)) * (Δ - deltaCrit2 e C) := by
  simp only [polarPFromDelta_apply, deltaCrit2_apply]; field_simp [hA, hAB]; ring

private lemma slope_sub_one (e : EnvelopeCoeffs) (hAB : e.Atilde + e.Btilde ≠ 0) :
    (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) - 1 = -2 * e.Btilde / (e.Atilde + e.Btilde) := by
  field_simp [hAB]; ring
private lemma slope_add_one (e : EnvelopeCoeffs) (hAB : e.Atilde + e.Btilde ≠ 0) :
    (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) + 1 = 2 * e.Atilde / (e.Atilde + e.Btilde) := by
  field_simp [hAB]; ring
private lemma mul_sub_pos_of_pos {a x c : ℝ} (ha : 0 < a) : 0 < a * (x - c) ↔ c < x :=
  (mul_pos_iff_of_pos_left ha).trans sub_pos
private lemma mul_sub_pos_of_neg {a x c : ℝ} (ha : a < 0) : 0 < a * (x - c) ↔ x < c :=
  ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos_of_neg_of_neg ha (sub_neg.mpr h)⟩
private lemma mul_sub_nonneg_of_pos {a x c : ℝ} (ha : 0 < a) : 0 ≤ a * (x - c) ↔ c ≤ x :=
  ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonneg ha.le (sub_nonneg.mpr h)⟩
private lemma mul_sub_nonneg_of_neg {a x c : ℝ} (ha : a < 0) : 0 ≤ a * (x - c) ↔ x ≤ c :=
  ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonneg_of_nonpos_of_nonpos ha.le (sub_nonpos.mpr h)⟩

/-- Characterization of `reducedDomain` when `(Atilde - Btilde) / (Atilde + Btilde) > 1`. -/
theorem mem_reducedDomain_iff_of_slope_gt_one {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0)
    (hB : e.Btilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0)
    (hslope : 1 < (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde)) (C Δ : ℝ) :
    Δ ∈ reducedDomain e C ↔ deltaCrit1 e C < Δ ∧ deltaCrit2 e C ≤ Δ := by
  rw [mem_reducedDomain_iff, polar_diff_factor hB hAB, polar_sum_factor hA hAB,
    mul_sub_pos_of_pos (by rw [← slope_sub_one e hAB]; linarith),
    mul_sub_nonneg_of_pos (by rw [← slope_add_one e hAB]; linarith)]

/-- Characterization of `reducedOpenDomain` when `(Atilde - Btilde) / (Atilde + Btilde) > 1`. -/
theorem mem_reducedOpenDomain_iff_of_slope_gt_one {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0)
    (hB : e.Btilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0)
    (hslope : 1 < (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde)) (C Δ : ℝ) :
    Δ ∈ reducedOpenDomain e C ↔ max (deltaCrit1 e C) (deltaCrit2 e C) < Δ := by
  rw [mem_reducedOpenDomain_iff, polar_diff_factor hB hAB, polar_sum_factor hA hAB, max_lt_iff,
    mul_sub_pos_of_pos (by rw [← slope_sub_one e hAB]; linarith),
    mul_sub_pos_of_pos (by rw [← slope_add_one e hAB]; linarith)]

/-- Characterization of `reducedDomain` when `-1 < (Atilde - Btilde) / (Atilde + Btilde) < 1`. -/
theorem mem_reducedDomain_iff_of_slope_abs_lt_one {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0)
    (hB : e.Btilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0)
    (hlo : -1 < (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde))
    (hhi : (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) < 1) (C Δ : ℝ) :
    Δ ∈ reducedDomain e C ↔ deltaCrit2 e C ≤ Δ ∧ Δ < deltaCrit1 e C := by
  rw [mem_reducedDomain_iff, polar_diff_factor hB hAB, polar_sum_factor hA hAB,
    mul_sub_pos_of_neg (by rw [← slope_sub_one e hAB]; linarith),
    mul_sub_nonneg_of_pos (by rw [← slope_add_one e hAB]; linarith), and_comm]

/-- Characterization of `reducedOpenDomain` when
`-1 < (Atilde - Btilde) / (Atilde + Btilde) < 1`. -/
theorem mem_reducedOpenDomain_iff_of_slope_abs_lt_one {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0)
    (hB : e.Btilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0)
    (hlo : -1 < (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde))
    (hhi : (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) < 1) (C Δ : ℝ) :
    Δ ∈ reducedOpenDomain e C ↔ deltaCrit2 e C < Δ ∧ Δ < deltaCrit1 e C := by
  rw [mem_reducedOpenDomain_iff, polar_diff_factor hB hAB, polar_sum_factor hA hAB,
    mul_sub_pos_of_neg (by rw [← slope_sub_one e hAB]; linarith),
    mul_sub_pos_of_pos (by rw [← slope_add_one e hAB]; linarith), and_comm]

/-- Characterization of `reducedDomain` when `(Atilde - Btilde) / (Atilde + Btilde) < -1`. -/
theorem mem_reducedDomain_iff_of_slope_lt_neg_one {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0)
    (hB : e.Btilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0)
    (hslope : (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) < -1) (C Δ : ℝ) :
    Δ ∈ reducedDomain e C ↔ Δ < deltaCrit1 e C ∧ Δ ≤ deltaCrit2 e C := by
  rw [mem_reducedDomain_iff, polar_diff_factor hB hAB, polar_sum_factor hA hAB,
    mul_sub_pos_of_neg (by rw [← slope_sub_one e hAB]; linarith),
    mul_sub_nonneg_of_neg (by rw [← slope_add_one e hAB]; linarith)]

/-- Characterization of `reducedOpenDomain` when `(Atilde - Btilde) / (Atilde + Btilde) < -1`. -/
theorem mem_reducedOpenDomain_iff_of_slope_lt_neg_one {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0)
    (hB : e.Btilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0)
    (hslope : (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) < -1) (C Δ : ℝ) :
    Δ ∈ reducedOpenDomain e C ↔ Δ < min (deltaCrit1 e C) (deltaCrit2 e C) := by
  rw [mem_reducedOpenDomain_iff, polar_diff_factor hB hAB, polar_sum_factor hA hAB, lt_min_iff,
    mul_sub_pos_of_neg (by rw [← slope_sub_one e hAB]; linarith),
    mul_sub_pos_of_neg (by rw [← slope_add_one e hAB]; linarith)]

private lemma polarPFromDelta_of_B_zero {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0) (hB : e.Btilde = 0)
    (C Δ : ℝ) : polarPFromDelta e C Δ = Δ + C ∧ deltaCrit2 e C = -C / 2 := by
  rw [polarPFromDelta_apply, deltaCrit2_apply, hB, sub_zero, add_zero, div_self hA, one_mul]
  exact ⟨rfl, by field_simp [hA]⟩

private lemma polarPFromDelta_of_A_zero {e : EnvelopeCoeffs} (hA : e.Atilde = 0) (hB : e.Btilde ≠ 0)
    (C Δ : ℝ) : polarPFromDelta e C Δ = -Δ + C ∧ deltaCrit1 e C = C / 2 := by
  rw [polarPFromDelta_apply, deltaCrit1_apply, hA, zero_sub, zero_add, neg_div, div_self hB]
  exact ⟨by ring, by field_simp [hB]⟩

/-- Boundary characterization of `reducedDomain` at `Btilde = 0` (`slope = 1`, `P - Δ = C`). -/
theorem mem_reducedDomain_iff_of_B_zero {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0)
    (hB : e.Btilde = 0) (C Δ : ℝ) : Δ ∈ reducedDomain e C ↔ 0 < C ∧ deltaCrit2 e C ≤ Δ := by
  obtain ⟨hP, hd⟩ := polarPFromDelta_of_B_zero hA hB C Δ; rw [mem_reducedDomain_iff, hP, hd]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Boundary characterization of `reducedOpenDomain` at `Btilde = 0` (`slope = 1`). -/
theorem mem_reducedOpenDomain_iff_of_B_zero {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0)
    (hB : e.Btilde = 0) (C Δ : ℝ) : Δ ∈ reducedOpenDomain e C ↔ 0 < C ∧ deltaCrit2 e C < Δ := by
  obtain ⟨hP, hd⟩ := polarPFromDelta_of_B_zero hA hB C Δ; rw [mem_reducedOpenDomain_iff, hP, hd]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Boundary characterization of `reducedDomain` at `Atilde = 0` (`slope = -1`, `P + Δ = C`). -/
theorem mem_reducedDomain_iff_of_A_zero {e : EnvelopeCoeffs} (hA : e.Atilde = 0)
    (hB : e.Btilde ≠ 0) (C Δ : ℝ) : Δ ∈ reducedDomain e C ↔ 0 ≤ C ∧ Δ < deltaCrit1 e C := by
  obtain ⟨hP, hd⟩ := polarPFromDelta_of_A_zero hA hB C Δ; rw [mem_reducedDomain_iff, hP, hd]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Boundary characterization of `reducedOpenDomain` at `Atilde = 0` (`slope = -1`). -/
theorem mem_reducedOpenDomain_iff_of_A_zero {e : EnvelopeCoeffs} (hA : e.Atilde = 0)
    (hB : e.Btilde ≠ 0) (C Δ : ℝ) : Δ ∈ reducedOpenDomain e C ↔ 0 < C ∧ Δ < deltaCrit1 e C := by
  obtain ⟨hP, hd⟩ := polarPFromDelta_of_A_zero hA hB C Δ; rw [mem_reducedOpenDomain_iff, hP, hd]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Initial value of `polarConst` for `q₂ 0 = 0` and `‖q₁ 0‖ = r₁`. -/
theorem polarConst_init (e : EnvelopeCoeffs) (hAB : e.Atilde + e.Btilde ≠ 0)
    {q₁₀ : ℂ} {r₁ : ℝ} (hq₁ : ‖q₁₀‖ = r₁) :
    polarConst e q₁₀ 0 = 2 * e.Btilde * r₁ ^ 2 / (e.Atilde + e.Btilde) := by
  simp only [polarConst_apply, polarP_apply, polarDelta_apply, hq₁, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero]
  field_simp [hAB]; ring

/-- Value of `deltaCrit1` at the single-mode initial condition `q₂ 0 = 0`, `‖q₁ 0‖ = r₁`. -/
theorem deltaCrit1_init (e : EnvelopeCoeffs) (hB : e.Btilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0)
    {q₁₀ : ℂ} {r₁ : ℝ} (hq₁ : ‖q₁₀‖ = r₁) : deltaCrit1 e (polarConst e q₁₀ 0) = r₁ ^ 2 := by
  rw [deltaCrit1_apply, polarConst_init e hAB hq₁]; field_simp [hB, hAB]

/-- Value of `deltaCrit2` at the single-mode initial condition `q₂ 0 = 0`, `‖q₁ 0‖ = r₁`. -/
theorem deltaCrit2_init (e : EnvelopeCoeffs) (hA : e.Atilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0)
    {q₁₀ : ℂ} {r₁ : ℝ} (hq₁ : ‖q₁₀‖ = r₁) :
    deltaCrit2 e (polarConst e q₁₀ 0) = -(e.Btilde / e.Atilde) * r₁ ^ 2 := by
  rw [deltaCrit2_apply, polarConst_init e hAB hq₁]; field_simp [hA, hAB]

/-- Limit `Δ_crit^1 → r₁ ^ 2` as `Btilde → 0` for `q₂ 0 = 0`, `‖q₁₀‖ = r₁`. -/
theorem tendsto_deltaCrit1_init (A : ℝ) {q₁₀ : ℂ} {r₁ : ℝ} (hq₁ : ‖q₁₀‖ = r₁) :
    Tendsto (fun B : ℝ ↦ deltaCrit1 ⟨A, B⟩ (polarConst ⟨A, B⟩ q₁₀ 0))
      (𝓝[{B : ℝ | B ≠ 0 ∧ A + B ≠ 0}] 0) (𝓝 (r₁ ^ 2)) := tendsto_const_nhds.congr' <| by
  filter_upwards [self_mem_nhdsWithin] with B hB; exact (deltaCrit1_init ⟨A, B⟩ hB.1 hB.2 hq₁).symm

/-- Limit `Δ_crit^2 → 0` as `Btilde → 0` for fixed `Atilde ≠ 0` and `q₂ 0 = 0`, `‖q₁₀‖ = r₁`. -/
theorem tendsto_deltaCrit2_init_zero {A : ℝ} (hA : A ≠ 0) {q₁₀ : ℂ} {r₁ : ℝ} (hq₁ : ‖q₁₀‖ = r₁) :
    Tendsto (fun B : ℝ ↦ deltaCrit2 ⟨A, B⟩ (polarConst ⟨A, B⟩ q₁₀ 0))
      (𝓝[{B : ℝ | B ≠ 0 ∧ A + B ≠ 0}] 0) (𝓝 0) := by
  have hlim : Tendsto (fun B : ℝ ↦ -(B / A) * r₁ ^ 2)
      (𝓝[{B : ℝ | B ≠ 0 ∧ A + B ≠ 0}] 0) (𝓝 (-(0 / A) * r₁ ^ 2)) :=
    (((continuous_id.div_const A).neg.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_div, neg_zero, zero_mul] at hlim; exact hlim.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with B hB; exact (deltaCrit2_init ⟨A, B⟩ hA hB.2 hq₁).symm

/-- Genuine envelope-amplitude witness `(q₁, q₂) = (0, 1)` at `e = ⟨2, -1⟩` (`slope = 3 > 1`)
showing that `Δ = polarDelta 0 1 = deltaCrit2 e C` belongs to `reducedDomain e C` (`P - Δ = 2 > 0`,
`P + Δ = 0 ≥ 0`) while violating the strict inequality
`max (deltaCrit1 e C) (deltaCrit2 e C) < Δ`. -/
theorem reducedDomain_boundary_counterexample :
    let e : EnvelopeCoeffs := ⟨2, -1⟩; let C : ℝ := polarConst e 0 1; let Δ : ℝ := polarDelta 0 1
    1 < (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) ∧ Δ ∈ reducedDomain e C ∧
      Δ = deltaCrit2 e C ∧ ¬ max (deltaCrit1 e C) (deltaCrit2 e C) < Δ := by
  dsimp only; simp only [mem_reducedDomain_iff, polarPFromDelta_apply, polarConst_apply,
    polarP_apply, polarDelta_apply, deltaCrit1_apply, deltaCrit2_apply, norm_zero, norm_one]
  norm_num

/-- Symmetric genuine envelope-amplitude witness `(q₁, q₂) = (0, 1)` at `e = ⟨1, -2⟩`
(`slope = -3 < -1`) showing that `Δ = polarDelta 0 1 = deltaCrit2 e C` belongs to
`reducedDomain e C` while violating `Δ < min (deltaCrit1 e C) (deltaCrit2 e C)`. -/
theorem reducedDomain_boundary_counterexample_neg_slope :
    let e : EnvelopeCoeffs := ⟨1, -2⟩; let C : ℝ := polarConst e 0 1; let Δ : ℝ := polarDelta 0 1
    (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) < -1 ∧ Δ ∈ reducedDomain e C ∧
      Δ = deltaCrit2 e C ∧ ¬ Δ < min (deltaCrit1 e C) (deltaCrit2 e C) := by
  dsimp only; simp only [mem_reducedDomain_iff, polarPFromDelta_apply, polarConst_apply,
    polarP_apply, polarDelta_apply, deltaCrit1_apply, deltaCrit2_apply, norm_zero, norm_one]
  norm_num

end Papers.arxiv_2212_05644
