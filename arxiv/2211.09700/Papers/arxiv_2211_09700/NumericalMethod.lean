module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abha Tripathi, S. P. Tiwari, J. Kavikumar,
   "Granular F-transform and its application", arXiv:2211.09700 (v1),
   https://arxiv.org/abs/2211.09700. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09700.Defs
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Granular $F$-Transform Numerical Method for the Fuzzy Prey-Predator Dynamics

Formalization of the granular $F$-transform central-difference (FT-Euler midpoint) numerical
scheme, matrix inversion formulas, consistency bound, root mean square error functional, and
triangular-parameter benchmark for `arXiv:2211.09700v1` (*Granular $F$-transform and its
application* by Abha Tripathi, S. P. Tiwari, and J. Kavikumar), stated on canonical
`NumericalAnalysis.FuzzyNumber`, `NumericalAnalysis.FuzzyPartition`, and `Matrix` carriers under
standard Lean axioms.

## Main declarations

- **Granular and classical $F$-transform ODE equations**: `grFTransformComp_congr_on_Icc`,
  `grFTransform_congr_on_Icc`, `fTransformComp_congr_on_Icc`, `grFTransform_ode_eqs`,
  `grFTransform_ode_hmf_eqs`, `fTransform_derivWithin_ode_hmf_eqs`, `fTransform_deriv_ode_hmf_eqs`.
- **Central-difference matrices and explicit inverse**: `centralDiffMatrix`,
  `centralDiffMatrix_mulVec`, `completedDiffMatrix`, `completedDiffInvMatrix`,
  `completedDiffMatrix_mul_inv`, `completedDiffInvMatrix_mul`, `isUnit_completedDiffMatrix`,
  `completedDiffInvMatrix_last_row_of_even`, `completedDiffInvMatrix_last_row_of_odd`,
  `completedDiffRhs`, `completedDiffMatrix_mulVec_eq_iff_inv`,
  `completedDiffMatrix_mulVec_eq_rhs_iff_recurrence`.
- **FT-Euler midpoint scheme, granular recurrence, reconstruction, and consistency**:
  `fTransformComp_autonomous_const`, `ftEulerMidpointSeq`,
  `hmfFtEulerMidpointSeq`, `completedDiffMatrix_mulVec_ftEulerMidpointSeq`,
  `grMidpointRecurrence_iff_hmf`, `ftEulerMidpointApprox`, `ftEulerMidpointApprox_nodes`,
  `grNodalApprox`, `grNodalApprox_nodes`, `centralDiff_truncation_bound`.
- **Root mean square error and triangular-parameter benchmark**: `rmsError`, `rmsError_nonneg`,
  `rmsError_eq_zero_iff`, `ex5FuzzyRates`, `ex5InitFuzzy`, `ex5FuzzyRates_isPositive`,
  `ex5FuzzyRates_hmf`, `ex5FuzzyRates_hmf_alpha_one`, `ex5_hmfFtEulerMidpointSeq_alpha_one_indep`,
  `ex5_initial_slope_signs_and_step_one`, `ex5_initial_slope_signs_decoupled`.

## Source correspondence

From Section 5 of `abb.tex` (`arXiv:2211.09700v1`, lines 792–1156):
- $F$-transform ODE equations (`abb.tex:794-833`): `grFTransform_ode_eqs`,
  `grFTransform_ode_hmf_eqs`, `fTransform_derivWithin_ode_hmf_eqs`, `fTransform_deriv_ode_hmf_eqs`.
- Central-difference matrices `D`, `D'`, `(D')⁻¹` and midpoint recurrence
  (`abb.tex:840-922`): `centralDiffMatrix` through
  `completedDiffMatrix_mulVec_eq_rhs_iff_recurrence`.
- Autonomous substitution (`abb.tex:924-928`), FT-Euler midpoint recurrences (`abb.tex:930-964`),
  and inverse reconstruction (`abb.tex:965-972`): `fTransformComp_autonomous_const`,
  `ftEulerMidpointSeq`, `hmfFtEulerMidpointSeq`,
  `completedDiffMatrix_mulVec_ftEulerMidpointSeq`, `grMidpointRecurrence_iff_hmf`,
  `ftEulerMidpointApprox`, `grNodalApprox`, `centralDiff_truncation_bound`.
- Example 5.1 (`abb.tex:974-985`) and Tables 5–8 (`abb.tex:1002-1155`): `rmsError` through
  `ex5_initial_slope_signs_decoupled`.

## Formalization Notes

1. Typographical slips in `abb.tex:808-809` (`\widehat{p}` for `\widehat{q}, \widehat{r}`),
   `abb.tex:874` (`g_2` for `F_2`), and `abb.tex:960-961` (unmatched `)`) are formalized in their
   unambiguous intended mathematical form.
2. Tables 5–8 (`abb.tex:1002-1155`) report 4-decimal floating-point trajectory values and RMS
   errors at `h = 0.01`; all underlying discrete recurrences, matrix inversions, `O(h²)`
   consistency, RMS error definitions, and Example 5.1 initial dynamics (both coupled and decoupled
   in RDM coordinates) are formalized symbolically.
-/

public section

namespace Papers.arxiv_2211_09700

open NumericalAnalysis
open scoped Matrix

/-! ### Exact granular and classical $F$-transform ODE equations -/

/-- Congruence of `grFTransformComp` under pointwise equality on `[a₁, a₂]`, without integrability
side conditions since partition basis functions vanish outside `[a₁, a₂]`. -/
theorem grFTransformComp_congr_on_Icc {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g₁ g₂ : ℝ → FuzzyNumber}
    (h : ∀ u ∈ Set.Icc a₁ a₂, g₁ u = g₂ u) (i : Fin m) :
    grFTransformComp P g₁ i = grFTransformComp P g₂ i := by
  have hfun : (fun u ↦ P.basis i u • g₁ u) = (fun u ↦ P.basis i u • g₂ u) := by
    funext u
    by_cases hu : u ∈ Set.Icc a₁ a₂
    · rw [h u hu]
    · rw [P.eq_zero_outside i u hu, FuzzyNumber.zero_smul_fuzzy, FuzzyNumber.zero_smul_fuzzy]
  rw [grFTransformComp_def, grFTransformComp_def, hfun]

/-- Congruence of `grFTransform` under pointwise equality on `[a₁, a₂]`. -/
theorem grFTransform_congr_on_Icc {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g₁ g₂ : ℝ → FuzzyNumber}
    (h : ∀ u ∈ Set.Icc a₁ a₂, g₁ u = g₂ u) :
    grFTransform P g₁ = grFTransform P g₂ :=
  funext fun i ↦ by
    rw [grFTransform_apply, grFTransform_apply]
    exact grFTransformComp_congr_on_Icc P h i

/-- Congruence of `fTransformComp` under pointwise equality on `[a₁, a₂]`. -/
theorem fTransformComp_congr_on_Icc {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g₁ g₂ : ℝ → ℝ}
    (h : ∀ u ∈ Set.Icc a₁ a₂, g₁ u = g₂ u) (i : Fin m) :
    fTransformComp P g₁ i = fTransformComp P g₂ i := by
  rw [fTransformComp_def, fTransformComp_def]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le P.hab.le] at hu; rw [h u hu]

/-- Applying three direct granular $F$-transforms `(PF, PG, PH)` to a coupled three-component
granular differential equation `dp = g₁`, `dq = g₂`, `dr = g₃` on `[a₁, a₂]` equates the left and
right granular $F$-transform tuples. -/
theorem grFTransform_ode_eqs {a₁ a₂ : ℝ} {mF mG mH : ℕ}
    (PF : FuzzyPartition a₁ a₂ mF) (PG : FuzzyPartition a₁ a₂ mG) (PH : FuzzyPartition a₁ a₂ mH)
    {dp dq dr g₁ g₂ g₃ : ℝ → FuzzyNumber}
    (hode : ∀ u ∈ Set.Icc a₁ a₂, dp u = g₁ u ∧ dq u = g₂ u ∧ dr u = g₃ u) :
    grFTransform PF dp = grFTransform PF g₁ ∧
      grFTransform PG dq = grFTransform PG g₂ ∧
      grFTransform PH dr = grFTransform PH g₃ :=
  ⟨grFTransform_congr_on_Icc PF (fun u hu ↦ (hode u hu).1),
    grFTransform_congr_on_Icc PG (fun u hu ↦ (hode u hu).2.1),
    grFTransform_congr_on_Icc PH (fun u hu ↦ (hode u hu).2.2)⟩

/-- HMF specialization of the granular $F$-transform ODE equations across three fuzzy partitions
`(PF, PG, PH)` on `[a₁, a₂]`. -/
theorem grFTransform_ode_hmf_eqs {a₁ a₂ : ℝ} {mF mG mH : ℕ}
    (PF : FuzzyPartition a₁ a₂ mF) (PG : FuzzyPartition a₁ a₂ mG) (PH : FuzzyPartition a₁ a₂ mH)
    {dp dq dr g₁ g₂ g₃ : ℝ → FuzzyNumber}
    (hode : ∀ u ∈ Set.Icc a₁ a₂, dp u = g₁ u ∧ dq u = g₂ u ∧ dr u = g₃ u) (α μ : ℝ) :
    (∀ i : Fin mF, (grFTransform PF dp i).hmf α μ = (grFTransform PF g₁ i).hmf α μ) ∧
      (∀ j : Fin mG, (grFTransform PG dq j).hmf α μ = (grFTransform PG g₂ j).hmf α μ) ∧
      (∀ k : Fin mH, (grFTransform PH dr k).hmf α μ = (grFTransform PH g₃ k).hmf α μ) := by
  obtain ⟨hF, hG, hH⟩ := grFTransform_ode_eqs PF PG PH hode
  exact ⟨fun i ↦ by rw [hF], fun j ↦ by rw [hG], fun k ↦ by rw [hH]⟩

private lemma fTransform_derivWithin_comp_eq {a₁ a₂ : ℝ} {m : ℕ} (P : FuzzyPartition a₁ a₂ m)
    {p dp g : ℝ → FuzzyNumber}
    (hp : ∀ u ∈ Set.Icc a₁ a₂, HasGrDerivWithinAt p (dp u) (Set.Icc a₁ a₂) u)
    (heq : ∀ u ∈ Set.Icc a₁ a₂, dp u = g u) (hg : GrIntegrableOn g a₁ a₂)
    {α μ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (i : Fin m) :
    fTransformComp P (fun u ↦ derivWithin (fun t ↦ (p t).hmf α μ) (Set.Icc a₁ a₂) u) i =
        fTransformComp P (fun u ↦ (g u).hmf α μ) i ∧
      (grFTransformComp P dp i).hmf α μ = fTransformComp P (fun u ↦ (g u).hmf α μ) i :=
  ⟨fTransformComp_congr_on_Icc P (fun u hu ↦ by
      rw [(hasDerivWithinAt_hmf_of_hasGrDerivWithinAt (hp u hu) hα hμ).derivWithin
        (uniqueDiffOn_Icc P.hab u hu), heq u hu]) i,
    by rw [grFTransformComp_congr_on_Icc P heq i, grFTransformComp_hmf P hg i hα μ]⟩

/-- Classical $F$-transform HMF ODE and initial-value equations on `[a₁, a₂]` for trajectories
`(p, q, r)` having within-interval granular derivatives `(dp, dq, dr)` equal to integrable fuzzy
right-hand sides `(g₁, g₂, g₃)`. -/
theorem fTransform_derivWithin_ode_hmf_eqs {a₁ a₂ : ℝ} {m : ℕ} (PF PG PH : FuzzyPartition a₁ a₂ m)
    {p q r dp dq dr g₁ g₂ g₃ : ℝ → FuzzyNumber} {p₀ q₀ r₀ : FuzzyNumber}
    (hp : ∀ u ∈ Set.Icc a₁ a₂, HasGrDerivWithinAt p (dp u) (Set.Icc a₁ a₂) u)
    (hq : ∀ u ∈ Set.Icc a₁ a₂, HasGrDerivWithinAt q (dq u) (Set.Icc a₁ a₂) u)
    (hr : ∀ u ∈ Set.Icc a₁ a₂, HasGrDerivWithinAt r (dr u) (Set.Icc a₁ a₂) u)
    (hode : ∀ u ∈ Set.Icc a₁ a₂, dp u = g₁ u ∧ dq u = g₂ u ∧ dr u = g₃ u)
    (hg₁ : GrIntegrableOn g₁ a₁ a₂) (hg₂ : GrIntegrableOn g₂ a₁ a₂)
    (hg₃ : GrIntegrableOn g₃ a₁ a₂) (hinit : p a₁ = p₀ ∧ q a₁ = q₀ ∧ r a₁ = r₀)
    {α μ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    (∀ i : Fin m,
      fTransformComp PF (fun u ↦ derivWithin (fun t ↦ (p t).hmf α μ) (Set.Icc a₁ a₂) u) i =
        fTransformComp PF (fun u ↦ (g₁ u).hmf α μ) i ∧
      (grFTransformComp PF dp i).hmf α μ = fTransformComp PF (fun u ↦ (g₁ u).hmf α μ) i) ∧
    (∀ i : Fin m,
      fTransformComp PG (fun u ↦ derivWithin (fun t ↦ (q t).hmf α μ) (Set.Icc a₁ a₂) u) i =
        fTransformComp PG (fun u ↦ (g₂ u).hmf α μ) i ∧
      (grFTransformComp PG dq i).hmf α μ = fTransformComp PG (fun u ↦ (g₂ u).hmf α μ) i) ∧
    (∀ i : Fin m,
      fTransformComp PH (fun u ↦ derivWithin (fun t ↦ (r t).hmf α μ) (Set.Icc a₁ a₂) u) i =
        fTransformComp PH (fun u ↦ (g₃ u).hmf α μ) i ∧
      (grFTransformComp PH dr i).hmf α μ = fTransformComp PH (fun u ↦ (g₃ u).hmf α μ) i) ∧
    ((p a₁).hmf α μ = p₀.hmf α μ ∧ (q a₁).hmf α μ = q₀.hmf α μ ∧
      (r a₁).hmf α μ = r₀.hmf α μ) :=
  ⟨fTransform_derivWithin_comp_eq PF hp (fun u hu ↦ (hode u hu).1) hg₁ hα hμ,
    fTransform_derivWithin_comp_eq PG hq (fun u hu ↦ (hode u hu).2.1) hg₂ hα hμ,
    fTransform_derivWithin_comp_eq PH hr (fun u hu ↦ (hode u hu).2.2) hg₃ hα hμ,
    by rw [hinit.1, hinit.2.1, hinit.2.2]; exact ⟨rfl, rfl, rfl⟩⟩

private lemma fTransform_deriv_comp_eq {a₁ a₂ : ℝ} {m : ℕ} (P : FuzzyPartition a₁ a₂ m)
    {p dp g : ℝ → FuzzyNumber} (hp : ∀ u ∈ Set.Icc a₁ a₂, HasGrDerivAt p (dp u) u)
    (heq : ∀ u ∈ Set.Icc a₁ a₂, dp u = g u)
    {α μ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    fTransform P (fun u ↦ deriv (fun t ↦ (p t).hmf α μ) u) =
      fTransform P (fun u ↦ (g u).hmf α μ) :=
  funext fun i ↦ by
    rw [fTransform_apply, fTransform_apply]
    exact fTransformComp_congr_on_Icc P (fun u hu ↦ by
      rw [(hasDerivAt_hmf_of_hasGrDerivAt (hp u hu) hα hμ).deriv, heq u hu]) i

/-- Two-sided derivative version of the classical $F$-transform HMF ODE equations on `[a₁, a₂]`
when `(p, q, r)` satisfy `HasGrDerivAt` at each point of `[a₁, a₂]`. -/
theorem fTransform_deriv_ode_hmf_eqs {a₁ a₂ : ℝ} {m : ℕ}
    (PF PG PH : FuzzyPartition a₁ a₂ m) {p q r dp dq dr g₁ g₂ g₃ : ℝ → FuzzyNumber}
    (hp : ∀ u ∈ Set.Icc a₁ a₂, HasGrDerivAt p (dp u) u)
    (hq : ∀ u ∈ Set.Icc a₁ a₂, HasGrDerivAt q (dq u) u)
    (hr : ∀ u ∈ Set.Icc a₁ a₂, HasGrDerivAt r (dr u) u)
    (hode : ∀ u ∈ Set.Icc a₁ a₂, dp u = g₁ u ∧ dq u = g₂ u ∧ dr u = g₃ u)
    {α μ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    fTransform PF (fun u ↦ deriv (fun t ↦ (p t).hmf α μ) u) =
        fTransform PF (fun u ↦ (g₁ u).hmf α μ) ∧
      fTransform PG (fun u ↦ deriv (fun t ↦ (q t).hmf α μ) u) =
        fTransform PG (fun u ↦ (g₂ u).hmf α μ) ∧
      fTransform PH (fun u ↦ deriv (fun t ↦ (r t).hmf α μ) u) =
        fTransform PH (fun u ↦ (g₃ u).hmf α μ) :=
  ⟨fTransform_deriv_comp_eq PF hp (fun u hu ↦ (hode u hu).1) hα hμ,
    fTransform_deriv_comp_eq PG hq (fun u hu ↦ (hode u hu).2.1) hα hμ,
    fTransform_deriv_comp_eq PH hr (fun u hu ↦ (hode u hu).2.2) hα hμ⟩

/-! ### Central-difference matrices and explicit inverse -/

/-- Rectangular `(m - 2) × m` central-difference matrix `D` with entries `-1 / (2h)` at column `i`
and `1 / (2h)` at column `i + 2`. -/
noncomputable def centralDiffMatrix (m : ℕ) (h : ℝ) : Matrix (Fin (m - 2)) (Fin m) ℝ :=
  Matrix.of fun (i : Fin (m - 2)) (j : Fin m) ↦
    (2 * h)⁻¹ * if (j : ℕ) = (i : ℕ) + 2 then 1 else if (j : ℕ) = (i : ℕ) then -1 else 0

theorem centralDiffMatrix_def (m : ℕ) (h : ℝ) :
    centralDiffMatrix m h =
      Matrix.of fun (i : Fin (m - 2)) (j : Fin m) ↦
        (2 * h)⁻¹ * if (j : ℕ) = (i : ℕ) + 2 then 1 else if (j : ℕ) = (i : ℕ) then -1 else 0 := by
  rfl

@[simp, grind =]
theorem centralDiffMatrix_apply (m : ℕ) (h : ℝ) (i : Fin (m - 2)) (j : Fin m) :
    centralDiffMatrix m h i j =
      (2 * h)⁻¹ * if (j : ℕ) = (i : ℕ) + 2 then 1 else if (j : ℕ) = (i : ℕ) then -1 else 0 := by
  rfl

/-- Square `m × m` completed central-difference matrix `D'` obtained by prepending the two initial
value rows `(2h)⁻¹ e₀ᵀ` and `(2h)⁻¹ e₁ᵀ` to `centralDiffMatrix m h`. -/
noncomputable def completedDiffMatrix (m : ℕ) (h : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (i j : Fin m) ↦
    (2 * h)⁻¹ * if (j : ℕ) = (i : ℕ) then 1 else if (j : ℕ) + 2 = (i : ℕ) then -1 else 0

theorem completedDiffMatrix_def (m : ℕ) (h : ℝ) :
    completedDiffMatrix m h =
      Matrix.of fun (i j : Fin m) ↦
        (2 * h)⁻¹ * if (j : ℕ) = (i : ℕ) then 1 else if (j : ℕ) + 2 = (i : ℕ) then -1 else 0 := by
  rfl

@[simp, grind =]
theorem completedDiffMatrix_apply (m : ℕ) (h : ℝ) (i j : Fin m) :
    completedDiffMatrix m h i j =
      (2 * h)⁻¹ * if (j : ℕ) = (i : ℕ) then 1 else if (j : ℕ) + 2 = (i : ℕ) then -1 else 0 := by
  rfl

/-- Row `0` of `completedDiffMatrix` has `(2 * h)⁻¹` at column `0` and `0` elsewhere. -/
theorem completedDiffMatrix_row_zero {m : ℕ} (hm : 1 ≤ m) (h : ℝ) (j : Fin m) :
    completedDiffMatrix m h ⟨0, hm⟩ j = if (j : ℕ) = 0 then (2 * h)⁻¹ else 0 := by
  rw [completedDiffMatrix_apply]
  dsimp only
  have hne : (j : ℕ) + 2 ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne]
  split_ifs <;> ring

/-- Row `1` of `completedDiffMatrix` has `(2 * h)⁻¹` at column `1` and `0` elsewhere. -/
theorem completedDiffMatrix_row_one {m : ℕ} (hm : 2 ≤ m) (h : ℝ) (j : Fin m) :
    completedDiffMatrix m h ⟨1, hm⟩ j = if (j : ℕ) = 1 then (2 * h)⁻¹ else 0 := by
  rw [completedDiffMatrix_apply]
  dsimp only
  have hne : (j : ℕ) + 2 ≠ 1 := by omega
  rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne]
  split_ifs <;> ring

/-- Rows `2, ..., m - 1` of `completedDiffMatrix` coincide with `centralDiffMatrix`. -/
theorem completedDiffMatrix_submatrix_eq_centralDiffMatrix (m : ℕ) (h : ℝ)
    (i : Fin (m - 2)) (j : Fin m) :
    completedDiffMatrix m h ⟨(i : ℕ) + 2, by omega⟩ j = centralDiffMatrix m h i j := by
  rw [completedDiffMatrix_apply, centralDiffMatrix_apply]; dsimp only
  by_cases h2 : (j : ℕ) = (i : ℕ) + 2
  · simp only [h2, ↓reduceIte]
  · by_cases h0 : (j : ℕ) = (i : ℕ)
    · simp only [h0, ↓reduceIte]
    · have h0' : (j : ℕ) + 2 ≠ (i : ℕ) + 2 := by omega
      simp only [h2, h0, h0', ↓reduceIte]

private lemma completedDiffMatrix_split {m : ℕ} (h : ℝ) (i j : Fin m) :
    completedDiffMatrix m h i j =
      (if j = i then (2 * h)⁻¹ else 0) - (if (j : ℕ) + 2 = (i : ℕ) then (2 * h)⁻¹ else 0) := by
  rw [completedDiffMatrix_apply]
  by_cases hji : j = i
  · subst hji; have hne : (j : ℕ) + 2 ≠ (j : ℕ) := by omega
    simp only [↓reduceIte, hne]; ring
  · have hval : (j : ℕ) ≠ (i : ℕ) := fun hv ↦ hji (Fin.ext hv)
    by_cases h2 : (j : ℕ) + 2 = (i : ℕ) <;> simp only [hji, hval, h2, ↓reduceIte] <;> ring

private lemma completedDiffMatrix_mulVec_apply {m : ℕ} (h : ℝ) (X : Fin m → ℝ) (i : Fin m) :
    (completedDiffMatrix m h *ᵥ X) i =
      if 2 ≤ (i : ℕ) then (X i - X ⟨(i : ℕ) - 2, by omega⟩) / (2 * h) else X i / (2 * h) := by
  simp only [Matrix.mulVec, dotProduct, completedDiffMatrix_split, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hi : 2 ≤ (i : ℕ)
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨(i : ℕ) - 2, by omega⟩]
    · have heq : ((⟨(i : ℕ) - 2, by omega⟩ : Fin m) : ℕ) + 2 = (i : ℕ) := by dsimp; omega
      simp only [heq, ↓reduceIte]; ring
    · intro j _ hji; have hne : (j : ℕ) + 2 ≠ (i : ℕ) := fun hv ↦ hji (Fin.ext (by dsimp; omega))
      simp only [hne, ↓reduceIte]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_zero (fun j _ ↦ by
      have hne : (j : ℕ) + 2 ≠ (i : ℕ) := by omega
      simp only [hne, ↓reduceIte])]; ring

/-- Action of `centralDiffMatrix m h` on a vector `X : Fin m → ℝ`: row `i` computes the two-step
central difference `(X (i + 2) - X i) / (2 * h)`. -/
theorem centralDiffMatrix_mulVec {m : ℕ} (h : ℝ) (X : Fin m → ℝ) (i : Fin (m - 2)) :
    (centralDiffMatrix m h *ᵥ X) i =
      (X ⟨(i : ℕ) + 2, by omega⟩ - X ⟨(i : ℕ), by omega⟩) / (2 * h) := by
  have hsub : (centralDiffMatrix m h *ᵥ X) i =
      (completedDiffMatrix m h *ᵥ X) ⟨(i : ℕ) + 2, by omega⟩ := by
    simp only [Matrix.mulVec, dotProduct, completedDiffMatrix_submatrix_eq_centralDiffMatrix]
  have hge : 2 ≤ ((⟨(i : ℕ) + 2, by omega⟩ : Fin m) : ℕ) := by dsimp; omega
  rw [hsub, completedDiffMatrix_mulVec_apply, ite_eq_left_iff.mpr fun hc ↦ absurd hge hc]
  congr 2

/-- Explicit lower-triangular parity-checkerboard inverse matrix `(D')⁻¹`, with entry `2h` when
`j ≤ i` and `i ≡ j (mod 2)` and `0` otherwise. -/
noncomputable def completedDiffInvMatrix (m : ℕ) (h : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (i j : Fin m) ↦
    if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) % 2 = (j : ℕ) % 2 then 2 * h else 0

theorem completedDiffInvMatrix_def (m : ℕ) (h : ℝ) :
    completedDiffInvMatrix m h =
      Matrix.of fun (i j : Fin m) ↦
        if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) % 2 = (j : ℕ) % 2 then 2 * h else 0 := by rfl

@[simp, grind =]
theorem completedDiffInvMatrix_apply (m : ℕ) (h : ℝ) (i j : Fin m) :
    completedDiffInvMatrix m h i j =
      if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) % 2 = (j : ℕ) % 2 then 2 * h else 0 := by rfl

/-- Right-inverse identity `D' * (D')⁻¹ = 1` for every dimension `m : ℕ` and nonzero step
`h ≠ 0`. -/
theorem completedDiffMatrix_mul_inv (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    completedDiffMatrix m h * completedDiffInvMatrix m h = 1 := by
  have h2h : 2 * h ≠ 0 := mul_ne_zero two_ne_zero hh
  ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [completedDiffMatrix_split, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hik_iff : i = k ↔ (i : ℕ) = (k : ℕ) := Fin.ext_iff
  by_cases hi2 : 2 ≤ (i : ℕ)
  · set i₂ : Fin m := ⟨(i : ℕ) - 2, by omega⟩
    rw [Finset.sum_eq_single i₂]
    · have heq : (i₂ : ℕ) + 2 = (i : ℕ) := by dsimp [i₂]; omega
      simp only [heq, ↓reduceIte, completedDiffInvMatrix_apply, hik_iff]; dsimp only [i₂]
      split_ifs <;> solve | (field_simp; ring) | (exfalso; omega)
    · intro j _ hji₂
      have hne : (j : ℕ) + 2 ≠ (i : ℕ) := fun hv ↦ hji₂ (Fin.ext (by dsimp [i₂]; omega))
      simp only [hne, ↓reduceIte]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_zero (fun j _ ↦ by
      have hne : (j : ℕ) + 2 ≠ (i : ℕ) := by omega
      simp only [hne, ↓reduceIte])]
    simp only [sub_zero, completedDiffInvMatrix_apply]
    by_cases hik : i = k
    · subst hik; simp; field_simp
    · have hne_val : (i : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hik
      have hcond : ¬ ((k : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) % 2 = (k : ℕ) % 2) := by omega
      simp only [hik, ↓reduceIte]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond, mul_zero]

/-- Left-inverse identity `(D')⁻¹ * D' = 1` for every dimension `m : ℕ` and nonzero step `h ≠ 0`. -/
theorem completedDiffInvMatrix_mul (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    completedDiffInvMatrix m h * completedDiffMatrix m h = 1 := by
  have h2h : 2 * h ≠ 0 := mul_ne_zero two_ne_zero hh
  ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ j : Fin m,
      completedDiffInvMatrix m h i j * completedDiffMatrix m h j k =
        (if j = k then completedDiffInvMatrix m h i j * (2 * h)⁻¹ else 0) -
          (if (k : ℕ) + 2 = (j : ℕ) then completedDiffInvMatrix m h i j * (2 * h)⁻¹ else 0) := by
    intro j; rw [completedDiffMatrix_split, mul_sub]
    congr 1 <;> [by_cases h1 : k = j; by_cases h2 : (k : ℕ) + 2 = (j : ℕ)]
    · subst h1; simp only [↓reduceIte]
    · have h1' : j ≠ k := Ne.symm h1; simp only [h1, h1', ↓reduceIte, mul_zero]
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte, mul_zero]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hik_iff : i = k ↔ (i : ℕ) = (k : ℕ) := Fin.ext_iff
  by_cases hk2 : (k : ℕ) + 2 < m
  · set k₂ : Fin m := ⟨(k : ℕ) + 2, hk2⟩
    rw [Finset.sum_eq_single k₂]
    · have heq : (k : ℕ) + 2 = (k₂ : ℕ) := rfl
      simp only [heq, ↓reduceIte, completedDiffInvMatrix_apply, hik_iff]; dsimp only [k₂]
      split_ifs <;> solve | (field_simp; ring) | (exfalso; omega)
    · intro j _ hjk₂; have hne : (k : ℕ) + 2 ≠ (j : ℕ) := fun hv ↦ hjk₂ (Fin.ext hv.symm)
      simp only [hne, ↓reduceIte]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_zero (fun j _ ↦ by
      have hne : (k : ℕ) + 2 ≠ (j : ℕ) := by omega
      simp only [hne, ↓reduceIte])]
    simp only [sub_zero, completedDiffInvMatrix_apply]
    by_cases hik : i = k
    · subst hik; simp; field_simp
    · have hne_val : (i : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hik
      have hi_lt : (i : ℕ) < m := i.isLt
      have hcond : ¬ ((k : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) % 2 = (k : ℕ) % 2) := by omega
      simp only [hik, ↓reduceIte]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond, zero_mul]

/-- Non-singularity of `completedDiffMatrix m h` for every `m : ℕ` and `h ≠ 0`. -/
theorem isUnit_completedDiffMatrix (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    IsUnit (completedDiffMatrix m h) :=
  ⟨⟨completedDiffMatrix m h, completedDiffInvMatrix m h,
    completedDiffMatrix_mul_inv m hh, completedDiffInvMatrix_mul m hh⟩, rfl⟩

/-- Explicit last-row formula of `completedDiffInvMatrix m h` when `m` is even (`2 ≤ m`): row
`m - 1` has `2h` at odd 0-based column indices (`j = 1, 3, ..., m - 1`) and `0` at even indices
(in particular `0` at column `0`). -/
theorem completedDiffInvMatrix_last_row_of_even {m : ℕ} (hm_even : Even m) (hm2 : 2 ≤ m)
    (h : ℝ) (j : Fin m) :
    completedDiffInvMatrix m h ⟨m - 1, by omega⟩ j =
      if (j : ℕ) % 2 = 1 then 2 * h else 0 := by
  obtain ⟨k, rfl⟩ := hm_even; rw [completedDiffInvMatrix_apply]; dsimp only
  have hle : (j : ℕ) ≤ k + k - 1 := by omega
  have hmod : (k + k - 1) % 2 = 1 := by omega
  simp only [hle, hmod, true_and, eq_comm]

/-- Explicit last-row formula of `completedDiffInvMatrix m h` when `m` is odd (`1 ≤ m`): row
`m - 1` has `2h` at even 0-based column indices (`j = 0, 2, ..., m - 1`) and `0` at odd indices
(in particular `2h` at column `0`). -/
theorem completedDiffInvMatrix_last_row_of_odd {m : ℕ} (hm_odd : Odd m) (hm1 : 1 ≤ m)
    (h : ℝ) (j : Fin m) :
    completedDiffInvMatrix m h ⟨m - 1, by omega⟩ j =
      if (j : ℕ) % 2 = 0 then 2 * h else 0 := by
  obtain ⟨k, rfl⟩ := hm_odd; rw [completedDiffInvMatrix_apply]; dsimp only
  have hle : (j : ℕ) ≤ 2 * k + 1 - 1 := by omega
  have hmod : (2 * k + 1 - 1) % 2 = 0 := by omega
  simp only [hle, hmod, true_and, eq_comm]

/-- Expanded right-hand side vector `(x₁ / (2h), x₂ / (2h), F₁, ..., F_{m-2})ᵀ` pairing two
initial values `x₁, x₂` with interior $F$-transform right-hand side components. -/
noncomputable def completedDiffRhs {m : ℕ} (h x₁ x₂ : ℝ) (F : Fin m → ℝ) : Fin m → ℝ :=
  fun i : Fin m ↦
    if (i : ℕ) = 0 then x₁ / (2 * h)
    else if (i : ℕ) = 1 then x₂ / (2 * h)
    else F ⟨(i : ℕ) - 1, by omega⟩

theorem completedDiffRhs_def {m : ℕ} (h x₁ x₂ : ℝ) (F : Fin m → ℝ) :
    completedDiffRhs h x₁ x₂ F =
      fun i : Fin m ↦
        if (i : ℕ) = 0 then x₁ / (2 * h)
        else if (i : ℕ) = 1 then x₂ / (2 * h)
        else F ⟨(i : ℕ) - 1, by omega⟩ := by rfl

/-- Linear-algebraic equivalence `D' *ᵥ X = rhs ↔ X = (D')⁻¹ *ᵥ rhs` for `h ≠ 0`. -/
theorem completedDiffMatrix_mulVec_eq_iff_inv {m : ℕ} {h : ℝ} (hh : h ≠ 0) (X rhs : Fin m → ℝ) :
    completedDiffMatrix m h *ᵥ X = rhs ↔ X = completedDiffInvMatrix m h *ᵥ rhs :=
  ⟨fun heq ↦ by
    rw [← heq, Matrix.mulVec_mulVec, completedDiffInvMatrix_mul m hh, Matrix.one_mulVec],
   fun heq ↦ by
    rw [heq, Matrix.mulVec_mulVec, completedDiffMatrix_mul_inv m hh, Matrix.one_mulVec]⟩

/-- Equivalence between the completed matrix equation `D' *ᵥ X = completedDiffRhs h x₁ x₂ F`
and the two-step central-difference recurrence `X₀ = x₁`, `X₁ = x₂`, and
`X_{i+1} = X_{i-1} + 2h F_i` for `1 ≤ i` with `i + 1 < m` (`3 ≤ m`, `h ≠ 0`). -/
theorem completedDiffMatrix_mulVec_eq_rhs_iff_recurrence {m : ℕ} (hm : 3 ≤ m) {h : ℝ}
    (hh : h ≠ 0) (X F : Fin m → ℝ) (x₁ x₂ : ℝ) :
    completedDiffMatrix m h *ᵥ X = completedDiffRhs h x₁ x₂ F ↔
      X ⟨0, by omega⟩ = x₁ ∧ X ⟨1, by omega⟩ = x₂ ∧
        ∀ (i : ℕ), 1 ≤ i → ∀ (hi2 : i + 1 < m),
          X ⟨i + 1, hi2⟩ = X ⟨i - 1, by omega⟩ + 2 * h * F ⟨i, by omega⟩ := by
  have h2h : 2 * h ≠ 0 := mul_ne_zero two_ne_zero hh
  refine ⟨fun heq ↦ ⟨?_, ?_, fun i hi1 hi2 ↦ ?_⟩, fun ⟨hx0, hx1, hrec⟩ ↦ ?_⟩
  · have h0 := congrFun heq ⟨0, by omega⟩
    rw [completedDiffMatrix_mulVec_apply, completedDiffRhs_def] at h0
    dsimp only at h0; norm_num at h0; exact (div_left_inj₀ h2h).mp h0
  · have h1 := congrFun heq ⟨1, by omega⟩
    rw [completedDiffMatrix_mulVec_apply, completedDiffRhs_def] at h1
    dsimp only at h1; norm_num at h1; exact (div_left_inj₀ h2h).mp h1
  · have hr := congrFun heq ⟨i + 1, hi2⟩
    rw [completedDiffMatrix_mulVec_apply, completedDiffRhs_def] at hr; dsimp only at hr
    have hge : 2 ≤ i + 1 := by omega
    have hn0 : i + 1 ≠ 0 := by omega
    have hn1 : i + 1 ≠ 1 := by omega
    simp only [hge, hn0, hn1, ↓reduceIte] at hr; rw [div_eq_iff h2h] at hr
    have hidx1 : (⟨i + 1 - 2, by omega⟩ : Fin m) = ⟨i - 1, by omega⟩ := by ext; dsimp; omega
    have hidx2 : (⟨i + 1 - 1, by omega⟩ : Fin m) = ⟨i, by omega⟩ := rfl
    rw [hidx1, hidx2] at hr; linarith
  · ext ⟨r, hrm⟩; rcases r with _ | _ | k
    · rw [completedDiffMatrix_mulVec_apply, hx0, completedDiffRhs_def]; norm_num
    · rw [completedDiffMatrix_mulVec_apply, hx1, completedDiffRhs_def]; norm_num
    · rw [completedDiffMatrix_mulVec_apply, completedDiffRhs_def]; dsimp only
      have hge : 2 ≤ k + 2 := by omega
      have hn0 : k + 2 ≠ 0 := by omega
      have hn1 : k + 2 ≠ 1 := by omega
      simp only [hge, hn0, hn1, ↓reduceIte]
      have hstep := hrec (k + 1) (by omega) hrm
      have hidx1 : (⟨k + 2 - 2, by omega⟩ : Fin m) = ⟨k + 1 - 1, by omega⟩ := rfl
      have hidx2 : (⟨k + 2 - 1, by omega⟩ : Fin m) = ⟨k + 1, by omega⟩ := rfl
      rw [hidx1, hidx2, hstep]; field_simp; ring

/-! ### FT-Euler midpoint scheme, continuous reconstruction, and consistency -/

/-- Exact evaluation of the autonomous $F$-transform right-hand side substitution: since
`preyPredatorField` does not depend explicitly on time `u`, its `i`-th $F$-transform component at
constant nodal state `state` equals `preyPredatorField r₁ r₂ r₃ r₄ r₅ state c`. -/
theorem fTransformComp_autonomous_const {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (r₁ r₂ r₃ r₄ r₅ : ℝ) (state : Fin 3 → ℝ)
    (i : Fin m) (c : Fin 3) :
    fTransformComp P (fun _ ↦ preyPredatorField r₁ r₂ r₃ r₄ r₅ state c) i =
      preyPredatorField r₁ r₂ r₃ r₄ r₅ state c :=
  fTransformComp_const P (preyPredatorField r₁ r₂ r₃ r₄ r₅ state c) i

/-- Discrete FT-Euler midpoint sequence `(X_k, Y_k, Z_k)` with forward-Euler startup step
`x₁ = x₀ + h • F(x₀)` and two-step central-difference recurrence
`x_{k+2} = x_k + (2h) • F(x_{k+1})`. -/
def ftEulerMidpointSeq (r₁ r₂ r₃ r₄ r₅ h : ℝ) (x₀ : Fin 3 → ℝ) : ℕ → Fin 3 → ℝ
  | 0 => x₀
  | 1 => x₀ + h • preyPredatorField r₁ r₂ r₃ r₄ r₅ x₀
  | k + 2 =>
    ftEulerMidpointSeq r₁ r₂ r₃ r₄ r₅ h x₀ k +
      (2 * h) • preyPredatorField r₁ r₂ r₃ r₄ r₅
        (ftEulerMidpointSeq r₁ r₂ r₃ r₄ r₅ h x₀ (k + 1))

@[simp, grind =]
theorem ftEulerMidpointSeq_zero (r₁ r₂ r₃ r₄ r₅ h : ℝ) (x₀ : Fin 3 → ℝ) :
    ftEulerMidpointSeq r₁ r₂ r₃ r₄ r₅ h x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem ftEulerMidpointSeq_one (r₁ r₂ r₃ r₄ r₅ h : ℝ) (x₀ : Fin 3 → ℝ) :
    ftEulerMidpointSeq r₁ r₂ r₃ r₄ r₅ h x₀ 1 =
      x₀ + h • preyPredatorField r₁ r₂ r₃ r₄ r₅ x₀ := by rfl

@[simp, grind =] theorem ftEulerMidpointSeq_add_two (r₁ r₂ r₃ r₄ r₅ h : ℝ) (x₀ : Fin 3 → ℝ)
    (k : ℕ) :
    ftEulerMidpointSeq r₁ r₂ r₃ r₄ r₅ h x₀ (k + 2) =
      ftEulerMidpointSeq r₁ r₂ r₃ r₄ r₅ h x₀ k +
        (2 * h) • preyPredatorField r₁ r₂ r₃ r₄ r₅
          (ftEulerMidpointSeq r₁ r₂ r₃ r₄ r₅ h x₀ (k + 1)) := by rfl

/-- HMF specialization of `ftEulerMidpointSeq` at membership level `α`, fuzzy rate vector
`a : Fin 5 → FuzzyNumber`, RDM rate vector `μa : Fin 5 → ℝ`, fuzzy initial state
`x₀ : Fin 3 → FuzzyNumber`, and initial RDM vector `μ₀ : Fin 3 → ℝ`. -/
def hmfFtEulerMidpointSeq (a : Fin 5 → FuzzyNumber) (α : ℝ) (μa : Fin 5 → ℝ) (h : ℝ)
    (x₀ : Fin 3 → FuzzyNumber) (μ₀ : Fin 3 → ℝ) : ℕ → Fin 3 → ℝ :=
  ftEulerMidpointSeq ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
    ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4)) h (fun c ↦ (x₀ c).hmf α (μ₀ c))

theorem hmfFtEulerMidpointSeq_def (a : Fin 5 → FuzzyNumber) (α : ℝ) (μa : Fin 5 → ℝ) (h : ℝ)
    (x₀ : Fin 3 → FuzzyNumber) (μ₀ : Fin 3 → ℝ) :
    hmfFtEulerMidpointSeq a α μa h x₀ μ₀ =
      ftEulerMidpointSeq ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
        ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4)) h (fun c ↦ (x₀ c).hmf α (μ₀ c)) := by rfl

/-- Restricting `ftEulerMidpointSeq` to `Fin m` (`3 ≤ m`, `h ≠ 0`) solves the completed matrix
equation `D' *ᵥ X = completedDiffRhs` with $F$-transform right-hand side components for every
species `c : Fin 3`. -/
theorem completedDiffMatrix_mulVec_ftEulerMidpointSeq {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (hm : 3 ≤ m) (r₁ r₂ r₃ r₄ r₅ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (x₀ : Fin 3 → ℝ) (c : Fin 3) :
    completedDiffMatrix m h *ᵥ
        (fun i : Fin m ↦ ftEulerMidpointSeq r₁ r₂ r₃ r₄ r₅ h x₀ (i : ℕ) c) =
      completedDiffRhs h (x₀ c) (x₀ c + h * preyPredatorField r₁ r₂ r₃ r₄ r₅ x₀ c)
        (fun i : Fin m ↦ fTransformComp P (fun _ ↦ preyPredatorField r₁ r₂ r₃ r₄ r₅
          (ftEulerMidpointSeq r₁ r₂ r₃ r₄ r₅ h x₀ (i : ℕ)) c) i) := by
  rw [completedDiffMatrix_mulVec_eq_rhs_iff_recurrence hm hh]
  refine ⟨by simp, by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul], fun i hi1 _ ↦ ?_⟩
  rcases i with _ | k
  · omega
  · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Equivalence between the granular fuzzy midpoint recurrence and its HMF form for nonnegative
step size `0 ≤ h`: a sequence of fuzzy nodal components
`comp : Fin m → Fin 3 → FuzzyNumber` (`3 ≤ m`) satisfies the initial, Euler-startup, and two-step
fuzzy recurrence equations with granular right-hand side components `rhs : Fin m → Fin 3 →
FuzzyNumber` if and only if their HMFs satisfy the scalar recurrence at every `(α, μ) ∈ [0, 1]²`. -/
theorem grMidpointRecurrence_iff_hmf {m : ℕ} (hm : 3 ≤ m) {h : ℝ} (hh : 0 ≤ h)
    (comp rhs : Fin m → Fin 3 → FuzzyNumber) (x₀ : Fin 3 → FuzzyNumber) :
    ((∀ c, comp ⟨0, by omega⟩ c = x₀ c) ∧
      (∀ c, comp ⟨1, by omega⟩ c = x₀ c + h • rhs ⟨0, by omega⟩ c) ∧
      (∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < m) (c : Fin 3),
        comp ⟨i + 1, hi2⟩ c = comp ⟨i - 1, by omega⟩ c + (2 * h) • rhs ⟨i, by omega⟩ c)) ↔
    ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      (∀ c, (comp ⟨0, by omega⟩ c).hmf α μ = (x₀ c).hmf α μ) ∧
      (∀ c, (comp ⟨1, by omega⟩ c).hmf α μ =
        (x₀ c).hmf α μ + h * (rhs ⟨0, by omega⟩ c).hmf α μ) ∧
      (∀ (i : ℕ) (_hi1 : 1 ≤ i) (hi2 : i + 1 < m) (c : Fin 3),
        (comp ⟨i + 1, hi2⟩ c).hmf α μ =
          (comp ⟨i - 1, by omega⟩ c).hmf α μ + 2 * h * (rhs ⟨i, by omega⟩ c).hmf α μ) := by
  have h2h : 0 ≤ 2 * h := mul_nonneg zero_le_two hh
  refine ⟨fun ⟨h0, h1, hrec⟩ α _ μ _ ↦ ⟨fun c ↦ by rw [h0 c],
    fun c ↦ by rw [h1 c, FuzzyNumber.hmf_add, FuzzyNumber.hmf_smul_of_nonneg hh],
    fun i hi1 hi2 c ↦ by
      rw [hrec i hi1 hi2 c, FuzzyNumber.hmf_add, FuzzyNumber.hmf_smul_of_nonneg h2h]⟩,
    fun h ↦ ⟨fun c ↦ FuzzyNumber.ext_hmf fun α hα μ hμ ↦ (h α hα μ hμ).1 c,
      fun c ↦ FuzzyNumber.ext_hmf fun α hα μ hμ ↦ by
        rw [FuzzyNumber.hmf_add, FuzzyNumber.hmf_smul_of_nonneg hh]; exact (h α hα μ hμ).2.1 c,
      fun i hi1 hi2 c ↦ FuzzyNumber.ext_hmf fun α hα μ hμ ↦ by
        rw [FuzzyNumber.hmf_add, FuzzyNumber.hmf_smul_of_nonneg h2h]
        exact (h α hα μ hμ).2.2 i hi1 hi2 c⟩⟩

/-- Continuous inverse-$F$-transform approximate trajectory reconstructed from the first `m`
FT-Euler midpoint iterates with respect to a fuzzy partition `P`. -/
noncomputable def ftEulerMidpointApprox {a₁ a₂ : ℝ} {m : ℕ} (P : FuzzyPartition a₁ a₂ m)
    (r₁ r₂ r₃ r₄ r₅ h : ℝ) (x₀ : Fin 3 → ℝ) (u : ℝ) (c : Fin 3) : ℝ :=
  ∑ i : Fin m, ftEulerMidpointSeq r₁ r₂ r₃ r₄ r₅ h x₀ (i : ℕ) c * P.basis i u

theorem ftEulerMidpointApprox_def {a₁ a₂ : ℝ} {m : ℕ} (P : FuzzyPartition a₁ a₂ m)
    (r₁ r₂ r₃ r₄ r₅ h : ℝ) (x₀ : Fin 3 → ℝ) (u : ℝ) (c : Fin 3) :
    ftEulerMidpointApprox P r₁ r₂ r₃ r₄ r₅ h x₀ u c =
      ∑ i : Fin m, ftEulerMidpointSeq r₁ r₂ r₃ r₄ r₅ h x₀ (i : ℕ) c * P.basis i u := by rfl

/-- Exact nodal interpolation of `ftEulerMidpointApprox`: at node `P.nodes j`, the reconstructed
trajectory equals the `j`-th FT-Euler midpoint iterate. -/
@[simp, grind =] theorem ftEulerMidpointApprox_nodes {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (r₁ r₂ r₃ r₄ r₅ h : ℝ) (x₀ : Fin 3 → ℝ) (j : Fin m)
    (c : Fin 3) :
    ftEulerMidpointApprox P r₁ r₂ r₃ r₄ r₅ h x₀ (P.nodes j) c =
      ftEulerMidpointSeq r₁ r₂ r₃ r₄ r₅ h x₀ (j : ℕ) c := by
  rw [ftEulerMidpointApprox_def, Finset.sum_eq_single j]
  · rw [P.basis_nodes, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, mul_one]
  · intro i _ hij; rw [P.basis_nodes, ite_eq_right_iff.mpr fun heq ↦ absurd heq hij, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

/-- Continuity of `ftEulerMidpointApprox` on `[a₁, a₂]` for each species `c : Fin 3`. -/
theorem continuousOn_ftEulerMidpointApprox {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (r₁ r₂ r₃ r₄ r₅ h : ℝ) (x₀ : Fin 3 → ℝ) (c : Fin 3) :
    ContinuousOn (fun u ↦ ftEulerMidpointApprox P r₁ r₂ r₃ r₄ r₅ h x₀ u c) (Set.Icc a₁ a₂) := by
  rw [show (fun u ↦ ftEulerMidpointApprox P r₁ r₂ r₃ r₄ r₅ h x₀ u c) =
      ∑ i : Fin m, fun u ↦ ftEulerMidpointSeq r₁ r₂ r₃ r₄ r₅ h x₀ (i : ℕ) c * P.basis i u from
    funext fun u ↦ by simp [ftEulerMidpointApprox_def]]
  exact Finset.sum_induction _ (fun f ↦ ContinuousOn f (Set.Icc a₁ a₂))
    (fun _ _ hf hg ↦ hf.add hg) continuousOn_const fun i _ ↦
      continuousOn_const.mul (P.continuousOn_basis i)

/-- Granular inverse-$F$-transform fuzzy trajectory reconstructed from fuzzy nodal components
`comp : Fin m → Fin 3 → FuzzyNumber`. -/
noncomputable def grNodalApprox {a₁ a₂ : ℝ} {m : ℕ} (P : FuzzyPartition a₁ a₂ m)
    (comp : Fin m → Fin 3 → FuzzyNumber) (u : ℝ) (c : Fin 3) : FuzzyNumber :=
  ∑ i : Fin m, P.basis i u • comp i c

/-- Exact nodal interpolation of `grNodalApprox` at every partition node `P.nodes j`, together
with granular continuity on `[a₁, a₂]` and HMF commutation with `ftEulerMidpointApprox`. -/
theorem grNodalApprox_nodes_and_hmf {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (comp : Fin m → Fin 3 → FuzzyNumber) (c : Fin 3) :
    (∀ j : Fin m, grNodalApprox P comp (P.nodes j) c = comp j c) ∧
      GrContinuousOn (fun u ↦ grNodalApprox P comp u c) (Set.Icc a₁ a₂) ∧
      ∀ {r₁ r₂ r₃ r₄ r₅ h : ℝ} {x₀ : Fin 3 → ℝ} {α μ : ℝ},
        (∀ i : Fin m, (comp i c).hmf α μ =
          ftEulerMidpointSeq r₁ r₂ r₃ r₄ r₅ h x₀ (i : ℕ) c) →
        ∀ u ∈ Set.Icc a₁ a₂,
          (grNodalApprox P comp u c).hmf α μ =
            ftEulerMidpointApprox P r₁ r₂ r₃ r₄ r₅ h x₀ u c := by
  refine ⟨fun j ↦ ?_, ?_, fun hcomp u hu ↦ ?_⟩
  · rw [grNodalApprox, Finset.sum_eq_single j]
    · rw [P.basis_nodes, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, one_smul]
    · intro i _ hij
      rw [P.basis_nodes, ite_eq_right_iff.mpr fun heq ↦ absurd heq hij,
        FuzzyNumber.zero_smul_fuzzy]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  · exact GrContinuousOn.finset_sum Finset.univ fun i _ ↦
      GrContinuousOn.smul_nonneg (P.continuousOn_basis i) (fun u hu ↦ P.nonneg i u hu)
        (grContinuousOn_const (comp i c))
  · rw [grNodalApprox, FuzzyNumber.hmf_sum, ftEulerMidpointApprox_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FuzzyNumber.hmf_smul_of_nonneg (P.nonneg i u hu), hcomp i, mul_comm]

@[simp, grind =] theorem grNodalApprox_nodes {a₁ a₂ : ℝ} {m : ℕ} (P : FuzzyPartition a₁ a₂ m)
    (comp : Fin m → Fin 3 → FuzzyNumber) (j : Fin m) (c : Fin 3) :
    grNodalApprox P comp (P.nodes j) c = comp j c :=
  (grNodalApprox_nodes_and_hmf P comp c).1 j

private lemma hasDerivAt_congr_fun {f g : ℝ → ℝ} {f' g' s : ℝ}
    (hf : HasDerivAt f f' s) (hfg : ∀ r, g r = f r) (hfg' : g' = f') : HasDerivAt g g' s := by
  subst hfg'; exact hf.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)

private lemma nonneg_on_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {h : ℝ} (hf0 : f 0 = 0)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt f (f' s) s)
    (hf_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) h, 0 ≤ f' s) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) h) :
    0 ≤ f s := by
  have hmono : MonotoneOn f (Set.Icc 0 h) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 h)
      (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ hf_nonneg x (interior_subset hx))
  simpa [hf0] using hmono ⟨le_rfl, le_trans hs.1 hs.2⟩ hs hs.1

private lemma centralDiff_cubic_upper {φ φ' φ'' φ''' : ℝ → ℝ} {t h M₃ : ℝ} (hh : 0 ≤ h)
    (hφ : ∀ x ∈ Set.Icc (t - h) (t + h), HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc (t - h) (t + h), HasDerivAt φ' (φ'' x) x)
    (hφ'' : ∀ x ∈ Set.Icc (t - h) (t + h), HasDerivAt φ'' (φ''' x) x)
    (hM₃ : ∀ x ∈ Set.Icc (t - h) (t + h), φ''' x ≤ M₃) :
    (φ (t + h) - φ (t - h)) - 2 * h * φ' t ≤ M₃ * h ^ 3 / 3 := by
  have hmem_add : ∀ s ∈ Set.Icc (0 : ℝ) h, t + s ∈ Set.Icc (t - h) (t + h) :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmem_sub : ∀ s ∈ Set.Icc (0 : ℝ) h, t - s ∈ Set.Icc (t - h) (t + h) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hid_add : ∀ s : ℝ, HasDerivAt (fun r ↦ t + r) 1 s := fun s ↦
    hasDerivAt_congr_fun ((hasDerivAt_const s t).add (hasDerivAt_id s)) (fun _ ↦ rfl) (by ring)
  have hid_sub : ∀ s : ℝ, HasDerivAt (fun r ↦ t - r) (-1) s := fun s ↦
    hasDerivAt_congr_fun ((hasDerivAt_const s t).sub (hasDerivAt_id s)) (fun _ ↦ rfl) (by ring)
  let g₂ : ℝ → ℝ := fun s ↦ 2 * M₃ * s - (φ'' (t + s) - φ'' (t - s))
  let g₁ : ℝ → ℝ := fun s ↦ M₃ * s ^ 2 - (φ' (t + s) + φ' (t - s) - 2 * φ' t)
  let g₀ : ℝ → ℝ := fun s ↦ M₃ * s ^ 3 / 3 - ((φ (t + s) - φ (t - s)) - 2 * s * φ' t)
  have hg₂_deriv : ∀ s ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt g₂ (2 * M₃ - (φ''' (t + s) + φ''' (t - s))) s := fun s hs ↦
    hasDerivAt_congr_fun (((hasDerivAt_id s).const_mul (2 * M₃)).sub
      (((hφ'' (t + s) (hmem_add s hs)).comp s (hid_add s)).sub
        ((hφ'' (t - s) (hmem_sub s hs)).comp s (hid_sub s)))) (fun r ↦ by dsimp [g₂]) (by ring)
  have hg₂_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) h, 0 ≤ g₂ s := fun s hs ↦
    nonneg_on_Icc_of_hasDerivAt_nonneg (by simp [g₂]) hg₂_deriv
      (fun r hr ↦ by linarith [hM₃ (t + r) (hmem_add r hr), hM₃ (t - r) (hmem_sub r hr)]) hs
  have hg₁_deriv : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt g₁ (g₂ s) s := fun s hs ↦
    hasDerivAt_congr_fun (((hasDerivAt_pow 2 s).const_mul M₃).sub
      ((((hφ' (t + s) (hmem_add s hs)).comp s (hid_add s)).add
          ((hφ' (t - s) (hmem_sub s hs)).comp s (hid_sub s))).sub
        (hasDerivAt_const s (2 * φ' t)))) (fun r ↦ by dsimp [g₁]) (by dsimp [g₂]; ring)
  have hg₁_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) h, 0 ≤ g₁ s := fun s hs ↦
    nonneg_on_Icc_of_hasDerivAt_nonneg (by simp only [g₁, add_zero, sub_zero]; ring)
      hg₁_deriv hg₂_nonneg hs
  have hg₀_deriv : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt g₀ (g₁ s) s := fun s hs ↦
    hasDerivAt_congr_fun ((((hasDerivAt_pow 3 s).const_mul M₃).mul_const (3 : ℝ)⁻¹).sub
      ((((hφ (t + s) (hmem_add s hs)).comp s (hid_add s)).sub
          ((hφ (t - s) (hmem_sub s hs)).comp s (hid_sub s))).sub
        (((hasDerivAt_id s).const_mul 2).mul_const (φ' t))))
      (fun r ↦ by dsimp [g₀]; ring) (by dsimp [g₁]; ring)
  have hg₀_h : 0 ≤ g₀ h :=
    nonneg_on_Icc_of_hasDerivAt_nonneg (by simp [g₀]) hg₀_deriv hg₁_nonneg ⟨hh, le_rfl⟩
  dsimp only [g₀] at hg₀_h; linarith

/-- Second-order consistency bound for the central-difference operator: for any thrice
differentiable trajectory `φ : ℝ → ℝ` on `[t - h, t + h]` (`h > 0`) with `|φ'''| ≤ M₃`,
`|(φ (t + h) - φ (t - h)) / (2 * h) - φ' t| ≤ (M₃ / 6) * h ^ 2`. -/
theorem centralDiff_truncation_bound {φ φ' φ'' φ''' : ℝ → ℝ} {t h M₃ : ℝ} (hh : 0 < h)
    (hφ : ∀ x ∈ Set.Icc (t - h) (t + h), HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc (t - h) (t + h), HasDerivAt φ' (φ'' x) x)
    (hφ'' : ∀ x ∈ Set.Icc (t - h) (t + h), HasDerivAt φ'' (φ''' x) x)
    (hM₃ : ∀ x ∈ Set.Icc (t - h) (t + h), |φ''' x| ≤ M₃) :
    |(φ (t + h) - φ (t - h)) / (2 * h) - φ' t| ≤ M₃ / 6 * h ^ 2 := by
  have hup := centralDiff_cubic_upper hh.le hφ hφ' hφ'' (fun x hx ↦ (abs_le.mp (hM₃ x hx)).2)
  have hlo_raw := centralDiff_cubic_upper (φ := fun x ↦ -φ x) (φ' := fun x ↦ -φ' x)
    (φ'' := fun x ↦ -φ'' x) (φ''' := fun x ↦ -φ''' x) hh.le
    (fun x hx ↦ (hφ x hx).neg) (fun x hx ↦ (hφ' x hx).neg) (fun x hx ↦ (hφ'' x hx).neg)
    (fun x hx ↦ by linarith [(abs_le.mp (hM₃ x hx)).1])
  have h2h : 0 < 2 * h := by positivity
  have habs : |(φ (t + h) - φ (t - h)) - 2 * h * φ' t| ≤ M₃ * h ^ 3 / 3 :=
    abs_le.mpr ⟨by linarith, hup⟩
  have hdiv : ((φ (t + h) - φ (t - h)) / (2 * h) - φ' t) =
      ((φ (t + h) - φ (t - h)) - 2 * h * φ' t) / (2 * h) := by field_simp
  rw [hdiv, abs_div, abs_of_pos h2h, div_le_iff₀ h2h]
  exact le_trans habs (by linarith)

/-! ### Root mean square error and triangular-parameter numerical benchmark -/

/-- Root mean square (RMS) error `sqrt ((1 / m) * ∑ i, (yExact i - yNum i)²)` comparing exact and
numerical nodal trajectories over `Fin m`. -/
noncomputable def rmsError {m : ℕ} (yExact yNum : Fin m → ℝ) : ℝ :=
  Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m, (yExact i - yNum i) ^ 2)

theorem rmsError_def {m : ℕ} (yExact yNum : Fin m → ℝ) :
    rmsError yExact yNum = Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m, (yExact i - yNum i) ^ 2) := by
  rfl

/-- Nonnegativity of `rmsError`. -/
theorem rmsError_nonneg {m : ℕ} (yExact yNum : Fin m → ℝ) : 0 ≤ rmsError yExact yNum :=
  Real.sqrt_nonneg _

/-- Symmetry of `rmsError`. -/
theorem rmsError_comm {m : ℕ} (yExact yNum : Fin m → ℝ) :
    rmsError yExact yNum = rmsError yNum yExact := by
  rw [rmsError_def, rmsError_def]; congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Definiteness of `rmsError` for `0 < m`: the root mean square error vanishes if and only if
`yExact = yNum`. -/
theorem rmsError_eq_zero_iff {m : ℕ} (hm : 0 < m) (yExact yNum : Fin m → ℝ) :
    rmsError yExact yNum = 0 ↔ yExact = yNum := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hprod_nonneg : 0 ≤ (1 / (m : ℝ)) * ∑ i : Fin m, (yExact i - yNum i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [rmsError_def, Real.sqrt_eq_zero hprod_nonneg, mul_eq_zero,
    or_iff_right (one_div_ne_zero hm_pos.ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))),
    fun h i _ ↦ by subst h; simp⟩

/-- Five positive triangular fuzzy rate parameters
`((0.01, 0.02, 0.03), (2, 4, 6), (0.1, 0.2, 0.3), (3, 4, 5), (1, 2, 3))` for the numerical
prey-predator benchmark. -/
noncomputable def ex5FuzzyRates : Fin 5 → FuzzyNumber :=
  ![FuzzyNumber.triangular (1 / 100) (2 / 100) (3 / 100) (by norm_num) (by norm_num),
    FuzzyNumber.triangular 2 4 6 (by norm_num) (by norm_num),
    FuzzyNumber.triangular (1 / 10) (2 / 10) (3 / 10) (by norm_num) (by norm_num),
    FuzzyNumber.triangular 3 4 5 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num)]

/-- Crisp fuzzy initial populations `(0.1, 0.2, 0.3)` for the numerical prey-predator benchmark. -/
noncomputable def ex5InitFuzzy : Fin 3 → FuzzyNumber :=
  ![FuzzyNumber.ofReal (1 / 10), FuzzyNumber.ofReal (2 / 10), FuzzyNumber.ofReal (3 / 10)]

/-- Scalar initial population vector `!(1 / 10, 2 / 10, 3 / 10)`. -/
noncomputable def ex5InitState : Fin 3 → ℝ := ![1 / 10, 2 / 10, 3 / 10]

/-- Strict positivity of all five fuzzy rate parameters and all three initial fuzzy populations in
the numerical benchmark. -/
theorem ex5FuzzyRates_isPositive :
    (∀ k : Fin 5, (ex5FuzzyRates k).IsPositive) ∧ (∀ c : Fin 3, (ex5InitFuzzy c).IsPositive) :=
  ⟨fun k ↦ by fin_cases k <;> simp [ex5FuzzyRates],
   fun c ↦ by fin_cases c <;> simp [ex5InitFuzzy]⟩

/-- Exact horizontal membership formulas on `α ∈ [0, 1]` for all five triangular fuzzy rate
parameters and all three initial populations. -/
theorem ex5FuzzyRates_hmf {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μa : Fin 5 → ℝ)
    (μ₀ : Fin 3 → ℝ) :
    (ex5FuzzyRates 0).hmf α (μa 0) = 1 / 100 + 1 / 100 * α + μa 0 * (2 / 100 - 2 / 100 * α) ∧
      (ex5FuzzyRates 1).hmf α (μa 1) = 2 + 2 * α + μa 1 * (4 - 4 * α) ∧
      (ex5FuzzyRates 2).hmf α (μa 2) = 1 / 10 + 1 / 10 * α + μa 2 * (2 / 10 - 2 / 10 * α) ∧
      (ex5FuzzyRates 3).hmf α (μa 3) = 3 + α + μa 3 * (2 - 2 * α) ∧
      (ex5FuzzyRates 4).hmf α (μa 4) = 1 + α + μa 4 * (2 - 2 * α) ∧
      (∀ c : Fin 3, (ex5InitFuzzy c).hmf α (μ₀ c) = ex5InitState c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun c ↦ by fin_cases c <;> simp [ex5InitFuzzy, ex5InitState]⟩ <;>
    (dsimp [ex5FuzzyRates]; rw [FuzzyNumber.hmf_triangular_of_mem_Icc _ _ hα]; ring)

/-- Crisp core specialization at membership level `α = 1`: all five triangular parameter HMFs take
their modal values `(0.02, 4, 0.2, 4, 2)` independently of the RDM vector `μa`. -/
theorem ex5FuzzyRates_hmf_alpha_one (μa : Fin 5 → ℝ) :
    (ex5FuzzyRates 0).hmf 1 (μa 0) = 2 / 100 ∧ (ex5FuzzyRates 1).hmf 1 (μa 1) = 4 ∧
      (ex5FuzzyRates 2).hmf 1 (μa 2) = 2 / 10 ∧ (ex5FuzzyRates 3).hmf 1 (μa 3) = 4 ∧
      (ex5FuzzyRates 4).hmf 1 (μa 4) = 2 := by
  obtain ⟨h0, h1, h2, h3, h4, _⟩ := ex5FuzzyRates_hmf ⟨zero_le_one, le_rfl⟩ μa (fun _ ↦ 0)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- At `α = 1`, the entire HMF-specialized FT-Euler midpoint trajectory is independent of the RDM
parameter vectors `μa` and `μ₀`. -/
theorem ex5_hmfFtEulerMidpointSeq_alpha_one_indep (h : ℝ) (μa μa' : Fin 5 → ℝ)
    (μ₀ μ₀' : Fin 3 → ℝ) :
    hmfFtEulerMidpointSeq ex5FuzzyRates 1 μa h ex5InitFuzzy μ₀ =
      hmfFtEulerMidpointSeq ex5FuzzyRates 1 μa' h ex5InitFuzzy μ₀' := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ex5FuzzyRates_hmf_alpha_one μa
  obtain ⟨h0', h1', h2', h3', h4'⟩ := ex5FuzzyRates_hmf_alpha_one μa'
  have hinit : (fun c ↦ (ex5InitFuzzy c).hmf 1 (μ₀ c)) = ex5InitState := by
    ext c; fin_cases c <;> simp [ex5InitFuzzy, ex5InitState]
  have hinit' : (fun c ↦ (ex5InitFuzzy c).hmf 1 (μ₀' c)) = ex5InitState := by
    ext c; fin_cases c <;> simp [ex5InitFuzzy, ex5InitState]
  rw [hmfFtEulerMidpointSeq_def, hmfFtEulerMidpointSeq_def, h0, h1, h2, h3, h4,
    h0', h1', h2', h3', h4', hinit, hinit']

/-- Initial-slope sign behavior and exact first step at `h = 1 / 100`: for every `(α, μ) ∈ [0, 1]²`,
the first prey density strictly decreases at `u = 0` while the second prey and predator densities
strictly increase, and at `α = 1` the first step equals
`!(49889 / 500000, 10293 / 50000, 15111 / 50000)`. -/
theorem ex5_initial_slope_signs_and_step_one {α μ : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    let seq := hmfFtEulerMidpointSeq ex5FuzzyRates α (fun _ ↦ μ) (1 / 100)
      ex5InitFuzzy (fun _ ↦ μ)
    hmfPreyPredatorField ex5FuzzyRates α (fun _ ↦ μ) ex5InitState 0 < 0 ∧
      0 < hmfPreyPredatorField ex5FuzzyRates α (fun _ ↦ μ) ex5InitState 1 ∧
      0 < hmfPreyPredatorField ex5FuzzyRates α (fun _ ↦ μ) ex5InitState 2 ∧
      seq 1 0 < seq 0 0 ∧ seq 0 1 < seq 1 1 ∧ seq 0 2 < seq 1 2 ∧
      hmfFtEulerMidpointSeq ex5FuzzyRates 1 (fun _ ↦ μ) (1 / 100)
        ex5InitFuzzy (fun _ ↦ μ) 1 = ![49889 / 500000, 10293 / 50000, 15111 / 50000] := by
  obtain ⟨ha0, ha1, ha2, ha3, ha4, hinit⟩ := ex5FuzzyRates_hmf hα (fun _ ↦ μ) (fun _ ↦ μ)
  have hinit_eq : (fun c ↦ (ex5InitFuzzy c).hmf α μ) = ex5InitState := funext hinit
  have hs0 : hmfPreyPredatorField ex5FuzzyRates α (fun _ ↦ μ) ex5InitState 0 < 0 := by
    rw [hmfPreyPredatorField_def, preyPredatorField_zero, ha0]
    dsimp [ex5InitState]; nlinarith [hα.1, hα.2, hμ.1, hμ.2]
  have hs1 : 0 < hmfPreyPredatorField ex5FuzzyRates α (fun _ ↦ μ) ex5InitState 1 := by
    rw [hmfPreyPredatorField_def, preyPredatorField_one, ha1]
    dsimp [ex5InitState]; nlinarith [hα.1, hα.2, hμ.1, hμ.2]
  have hs2 : 0 < hmfPreyPredatorField ex5FuzzyRates α (fun _ ↦ μ) ex5InitState 2 := by
    rw [hmfPreyPredatorField_def, preyPredatorField_two, ha2, ha3, ha4]
    dsimp [ex5InitState]; nlinarith [hα.1, hα.2, hμ.1, hμ.2]
  refine ⟨hs0, hs1, hs2, ?_, ?_, ?_, ?_⟩
  · rw [hmfPreyPredatorField_def] at hs0
    rw [hmfFtEulerMidpointSeq_def, hinit_eq, ftEulerMidpointSeq_zero, ftEulerMidpointSeq_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · rw [hmfPreyPredatorField_def] at hs1
    rw [hmfFtEulerMidpointSeq_def, hinit_eq, ftEulerMidpointSeq_zero, ftEulerMidpointSeq_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · rw [hmfPreyPredatorField_def] at hs2
    rw [hmfFtEulerMidpointSeq_def, hinit_eq, ftEulerMidpointSeq_zero, ftEulerMidpointSeq_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := ex5FuzzyRates_hmf_alpha_one (fun _ ↦ μ)
    have hinit1 : (fun c ↦ (ex5InitFuzzy c).hmf 1 μ) = ex5InitState := by
      ext c; fin_cases c <;> simp [ex5InitFuzzy, ex5InitState]
    rw [hmfFtEulerMidpointSeq_def, hb0, hb1, hb2, hb3, hb4, hinit1, ftEulerMidpointSeq_one]
    ext c; fin_cases c <;> (simp [ex5InitState]; norm_num)

/-- Decoupled-RDM initial-slope signs and step-one monotonicity for Example 5.1: for every
`α ∈ [0, 1]` and arbitrary independent parameter RDM vector `μa : Fin 5 → [0, 1]` and initial
RDM vector `μ₀ : Fin 3 → ℝ`, the first prey density decreases while the second prey and predator
densities increase at step `1` (`h = 1 / 100`). -/
theorem ex5_initial_slope_signs_decoupled {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {μa : Fin 5 → ℝ} (hμa : ∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) (μ₀ : Fin 3 → ℝ) :
    let seq := hmfFtEulerMidpointSeq ex5FuzzyRates α μa (1 / 100) ex5InitFuzzy μ₀
    hmfPreyPredatorField ex5FuzzyRates α μa ex5InitState 0 < 0 ∧
      0 < hmfPreyPredatorField ex5FuzzyRates α μa ex5InitState 1 ∧
      0 < hmfPreyPredatorField ex5FuzzyRates α μa ex5InitState 2 ∧
      seq 1 0 < seq 0 0 ∧ seq 0 1 < seq 1 1 ∧ seq 0 2 < seq 1 2 := by
  obtain ⟨ha0, ha1, ha2, ha3, ha4, hinit⟩ := ex5FuzzyRates_hmf hα μa μ₀
  have hinit_eq : (fun c ↦ (ex5InitFuzzy c).hmf α (μ₀ c)) = ex5InitState := funext hinit
  have hs0 : hmfPreyPredatorField ex5FuzzyRates α μa ex5InitState 0 < 0 := by
    rw [hmfPreyPredatorField_def, preyPredatorField_zero, ha0]
    dsimp [ex5InitState]; nlinarith [hα.1, hα.2, (hμa 0).1, (hμa 0).2]
  have hs1 : 0 < hmfPreyPredatorField ex5FuzzyRates α μa ex5InitState 1 := by
    rw [hmfPreyPredatorField_def, preyPredatorField_one, ha1]
    dsimp [ex5InitState]; nlinarith [hα.1, hα.2, (hμa 1).1, (hμa 1).2]
  have hs2 : 0 < hmfPreyPredatorField ex5FuzzyRates α μa ex5InitState 2 := by
    rw [hmfPreyPredatorField_def, preyPredatorField_two, ha2, ha3, ha4]
    dsimp [ex5InitState]
    nlinarith [hα.1, hα.2, (hμa 2).1, (hμa 2).2, (hμa 3).1, (hμa 3).2, (hμa 4).1, (hμa 4).2]
  refine ⟨hs0, hs1, hs2, ?_, ?_, ?_⟩
  · rw [hmfPreyPredatorField_def] at hs0
    rw [hmfFtEulerMidpointSeq_def, hinit_eq, ftEulerMidpointSeq_zero, ftEulerMidpointSeq_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · rw [hmfPreyPredatorField_def] at hs1
    rw [hmfFtEulerMidpointSeq_def, hinit_eq, ftEulerMidpointSeq_zero, ftEulerMidpointSeq_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · rw [hmfPreyPredatorField_def] at hs2
    rw [hmfFtEulerMidpointSeq_def, hinit_eq, ftEulerMidpointSeq_zero, ftEulerMidpointSeq_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

end Papers.arxiv_2211_09700
