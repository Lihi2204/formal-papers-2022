module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasmita Mukherjee, Sishu Shankar Muni,
   Hammed Olawale Fatoyinbo, "Dynamical Model of Mild Atherosclerosis: Applied Mathematical
   Aspects", arXiv:2205.14982, https://arxiv.org/abs/2205.14982. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14982.ModelAndPDE

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Divergence Analysis, Equilibrium Classification, and Stability of the Reduced Planar ODE

Formalization of the phase-space divergence analysis, complete equilibrium classification, and
linear and nonlinear stability analysis of the quasi-steady-state reduced planar atherosclerosis
ODE system of Mukherjee, Muni, and Fatoyinbo, *Dynamical Model of Mild Atherosclerosis: Applied
Mathematical Aspects* (`arXiv:2205.14982`), proved in Lean with standard axioms. On
`admissibleDom p`, the planar divergence equals `(reducedJacobian p m M).trace`
(`planarDivergence_reducedField_eq`, contrasted with `paperDivergenceFormula` on `fig31Params`);
every monocyte-free boundary equilibrium `(0, M₁)` with `0 < p.f`, `0 < M₁ * p.e + 1`,
`0 < 1 + p.σ`, and `0 < p.ε + p.c` is nonlinearly Lyapunov stable while failing local asymptotic
stability (`isLyapunovStable_boundaryEquil`, `not_isLocallyAsymptoticallyStable_boundaryEquil`,
`theorem1_refuted`); and at every positive interior equilibrium `reducedJacobian p m₂ M₂ 0 0 > 0`
(`not_thm2Cond1_at_pos_interior_equil`), so local asymptotic stability is governed sharply by the
Routh–Hurwitz criterion `trace < 0 ∧ 0 < det` (`isLocallyAsymptoticallyStable_of_routhHurwitz`,
`isLocallyAsymptoticallyStable_upperEquil_of_trace_neg`). See
`Papers/arxiv_2205_14982/README.md` for source-discrepancy notes.

## Main declarations

* **Jacobian matrix and divergence analysis**: `reducedJacobian`, `hasDerivAt_reducedField1_fst`,
  `hasDerivAt_reducedField1_snd`, `hasDerivAt_reducedField2_fst`, `hasDerivAt_reducedField2_snd`,
  `hasFDerivAt_reducedField`, `planarDivergence_reducedField_eq`,
  `planarDivergence_reducedField_zero_fst`, `planarDivergence_reducedField_zero_fst_neg`,
  `paperDivergenceFormula`, `fig31Params`, `isPositive_fig31Params`,
  `paperDivergenceFormula_fig31_zero_ne`, `paperDivergenceFormula_fig31_one_ne`.
* **Equilibrium classification and quadratic roots**: `quadA`, `quadB`, `quadC`, `quadA_eq`,
  `quadB_eq`, `quadDisc`, `interiorMonocyte`, `upperEquilM`, `lowerEquilM`, `upperEquil`,
  `lowerEquil`, `reducedField_eq_zero_iff`, `reducedDenom_at_interior_equil`,
  `monocyte_ratio_at_interior_equil`, `qssaLDL_at_interior_equil`,
  `no_interior_equil_of_quadDisc_neg`, `eps_add_c_mul_lt_a_of_quadB_neg`,
  `upperEquil_pos_and_isEquil`, `lowerEquil_pos_and_isEquil`, `lowerEquil_lt_upperEquil`.
* **Boundary equilibria `(0, M₁)`**: `reducedJacobian_zero_fst`,
  `charpoly_reducedJacobian_zero_fst`, `isLyapunovStable_boundaryEquil`,
  `not_isLocallyAsymptoticallyStable_boundaryEquil`, `tendsto_monocyte_zero_near_boundaryEquil`,
  `isLyapunovStable_defaultTable1_boundary`, `theorem1_standing_hypotheses_nonvacuous`,
  `theorem1_refuted`.
* **Interior equilibria `(m₂, M₂)` and Routh–Hurwitz stability**: `thm2Cond1`, `thm2Cond2`,
  `reducedJacobian_hurwitz_of_thm2Cond`, `exists_thm2Cond_off_equil`,
  `reducedJacobian_00_at_interior_equil`, `not_thm2Cond1_at_pos_interior_equil`,
  `reducedJacobian_det_at_interior_equil`, `reducedJacobian_det_upperEquil_pos`,
  `reducedJacobian_det_lowerEquil_neg`, `not_isLyapunovStable_lowerEquil`,
  `isLocallyAsymptoticallyStable_of_routhHurwitz`, `not_isLyapunovStable_of_trace_pos_det_pos`,
  `isLocallyAsymptoticallyStable_upperEquil_of_trace_neg`, `fig32jParams`,
  `isPositive_fig32jParams`, `upperEquil_fig32j_stable_and_not_thm2Cond1`,
  `upperEquil_fig32j_ode_and_pde_witness`.

## Source correspondence

* `Athero.tex`:
  - Section 3 (Dynamics of the reduced ODE model), divergence formula Eq. (10) and Fig. 3.1
    (local divergence evolution): `planarDivergence_reducedField_eq`, `paperDivergenceFormula`,
    `fig31Params`, `paperDivergenceFormula_fig31_zero_ne`, `paperDivergenceFormula_fig31_one_ne`.
  - Section 3.1 (Linear stability analysis), quadratic Eq. (11), Jacobian matrix Eq. (13),
    and roots Eqs. (15)–(17): `quadA`, `quadB`, `quadC`, `quadDisc`, `interiorMonocyte`,
    `upperEquilM`, `lowerEquilM`, `upperEquil`, `lowerEquil`, `reducedField_eq_zero_iff`,
    `reducedJacobian`, `hasFDerivAt_reducedField`.
  - Section 3.1, Theorem 1 (boundary equilibrium `E₁ = (0, M₁)`): `reducedJacobian_zero_fst`,
    `charpoly_reducedJacobian_zero_fst`, `isLyapunovStable_boundaryEquil`,
    `not_isLocallyAsymptoticallyStable_boundaryEquil`, `isLyapunovStable_defaultTable1_boundary`,
    `theorem1_standing_hypotheses_nonvacuous`, `theorem1_refuted`.
  - Section 3.1, Theorem 2 (interior equilibrium `E₂ = (m₂, M₂)`), Fig. 3.2(j)–(l)
    (phase-plane series), and Fig. 3.3 (`(b, d)` stability plane): `thm2Cond1`, `thm2Cond2`,
    `reducedJacobian_hurwitz_of_thm2Cond`, `exists_thm2Cond_off_equil`,
    `not_thm2Cond1_at_pos_interior_equil`, `reducedJacobian_det_at_interior_equil`,
    `reducedJacobian_det_upperEquil_pos`, `reducedJacobian_det_lowerEquil_neg`,
    `not_isLyapunovStable_lowerEquil`, `isLocallyAsymptoticallyStable_of_routhHurwitz`,
    `isLocallyAsymptoticallyStable_upperEquil_of_trace_neg`, `fig32jParams`,
    `upperEquil_fig32j_stable_and_not_thm2Cond1`, `upperEquil_fig32j_ode_and_pde_witness`.
-/

public section

namespace Papers.arxiv_2205_14982

open Filter Matrix MeasureTheory Metric ODE Polynomial Set
open scoped ContDiff NNReal Topology

/-! ### 1. Jacobian Matrix, Fréchet Derivative, and Phase-Space Divergence -/

/-- The `2 × 2` Jacobian matrix of the reduced planar atherosclerosis system at `(m, M)`, written
in the exact rational form of the source paper. -/
@[expose]
noncomputable def reducedJacobian (p : AtheroParams) (m M : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then
        p.a * p.d * m * (2 * M * p.e * p.f + M * p.e * m + p.d * m + 2 * p.f + m) /
          ((M * p.e * p.f + M * p.e * m + p.d * m + p.f + m) ^ 2 * (1 + p.σ)) - p.ε - p.c
      else
        -(p.d * p.a * m ^ 2 * p.e * (p.f + m) /
          ((1 + p.σ) * ((M * p.e + p.d + 1) * m + p.f * (M * p.e + 1)) ^ 2))
    else
      if j = 0 then
        p.c - p.b * M * p.d * p.f * (M * p.e + 1) /
          (p.e * (p.f + m) * M + p.f + (p.d + 1) * m) ^ 2
      else
        -(p.d * m * p.b * (p.d * m + p.f + m) /
          (M * p.e * p.f + M * p.e * m + p.d * m + p.f + m) ^ 2)

/-- Explicit defining formula for `reducedJacobian`. -/
theorem reducedJacobian_def (p : AtheroParams) (m M : ℝ) :
    reducedJacobian p m M = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then
          p.a * p.d * m * (2 * M * p.e * p.f + M * p.e * m + p.d * m + 2 * p.f + m) /
            ((M * p.e * p.f + M * p.e * m + p.d * m + p.f + m) ^ 2 * (1 + p.σ)) - p.ε - p.c
        else
          -(p.d * p.a * m ^ 2 * p.e * (p.f + m) /
            ((1 + p.σ) * ((M * p.e + p.d + 1) * m + p.f * (M * p.e + 1)) ^ 2))
      else
        if j = 0 then
          p.c - p.b * M * p.d * p.f * (M * p.e + 1) /
            (p.e * (p.f + m) * M + p.f + (p.d + 1) * m) ^ 2
        else
          -(p.d * m * p.b * (p.d * m + p.f + m) /
            (M * p.e * p.f + M * p.e * m + p.d * m + p.f + m) ^ 2) := rfl

/-- `(0, 0)` entry of `reducedJacobian p m M`. -/
@[simp, grind =] theorem reducedJacobian_00 (p : AtheroParams) (m M : ℝ) :
    reducedJacobian p m M 0 0 =
      p.a * p.d * m * (2 * M * p.e * p.f + M * p.e * m + p.d * m + 2 * p.f + m) /
        ((M * p.e * p.f + M * p.e * m + p.d * m + p.f + m) ^ 2 * (1 + p.σ)) - p.ε - p.c := rfl

/-- `(0, 1)` entry of `reducedJacobian p m M`. -/
@[simp, grind =] theorem reducedJacobian_01 (p : AtheroParams) (m M : ℝ) :
    reducedJacobian p m M 0 1 =
      -(p.d * p.a * m ^ 2 * p.e * (p.f + m) /
        ((1 + p.σ) * ((M * p.e + p.d + 1) * m + p.f * (M * p.e + 1)) ^ 2)) := rfl

/-- `(1, 0)` entry of `reducedJacobian p m M`. -/
@[simp, grind =] theorem reducedJacobian_10 (p : AtheroParams) (m M : ℝ) :
    reducedJacobian p m M 1 0 =
      p.c - p.b * M * p.d * p.f * (M * p.e + 1) /
        (p.e * (p.f + m) * M + p.f + (p.d + 1) * m) ^ 2 := rfl

/-- `(1, 1)` entry of `reducedJacobian p m M`. -/
@[simp, grind =] theorem reducedJacobian_11 (p : AtheroParams) (m M : ℝ) :
    reducedJacobian p m M 1 1 =
      -(p.d * m * p.b * (p.d * m + p.f + m) /
        (M * p.e * p.f + M * p.e * m + p.d * m + p.f + m) ^ 2) := rfl

private lemma reducedJacobian_entries_reducedDenom (p : AtheroParams) (m M : ℝ) :
    reducedJacobian p m M 0 0 =
      p.a * p.d * m * (2 * M * p.e * p.f + M * p.e * m + p.d * m + 2 * p.f + m) /
        (reducedDenom p m M ^ 2 * (1 + p.σ)) - p.ε - p.c ∧
    reducedJacobian p m M 0 1 =
      -(p.d * p.a * m ^ 2 * p.e * (p.f + m) / ((1 + p.σ) * reducedDenom p m M ^ 2)) ∧
    reducedJacobian p m M 1 0 =
      p.c - p.b * M * p.d * p.f * (M * p.e + 1) / reducedDenom p m M ^ 2 ∧
    reducedJacobian p m M 1 1 =
      -(p.d * m * p.b * (p.d * m + p.f + m) / reducedDenom p m M ^ 2) := by
  simp only [reducedJacobian_00, reducedJacobian_01, reducedJacobian_10, reducedJacobian_11,
    reducedDenom_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring_nf

private lemma hasFDerivAt_reducedDenom (p : AtheroParams) (q : ℝ × ℝ) :
    HasFDerivAt (fun r : ℝ × ℝ ↦ reducedDenom p r.1 r.2)
      ((q.2 * p.e + 1 + p.d) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((p.f + q.1) * p.e) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)
  have h1 : HasFDerivAt (fun r : ℝ × ℝ ↦ p.f + r.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    simpa using (hasFDerivAt_const p.f q).fun_add hfst
  have h2 : HasFDerivAt (fun r : ℝ × ℝ ↦ r.2 * p.e + 1)
      (p.e • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    simpa [mul_comm] using (hsnd.mul_const p.e).add_const (1 : ℝ)
  have h3 : HasFDerivAt (fun r : ℝ × ℝ ↦ p.d * r.1)
      (p.d • ContinuousLinearMap.fst ℝ ℝ ℝ) q := hfst.const_mul p.d
  refine ((h1.fun_mul h2).fun_add h3).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

private lemma hasFDerivAt_div_real {u v : ℝ × ℝ → ℝ} {u' v' : (ℝ × ℝ) →L[ℝ] ℝ} {q : ℝ × ℝ}
    (hu : HasFDerivAt u u' q) (hv : HasFDerivAt v v' q) (hv0 : v q ≠ 0) :
    HasFDerivAt (fun r ↦ u r / v r) ((v q)⁻¹ • u' - (u q / v q ^ 2) • v') q := by
  have hinv : HasFDerivAt (fun r ↦ (v r)⁻¹) (-(v q ^ 2)⁻¹ • v') q :=
    (hasDerivAt_inv hv0).comp_hasFDerivAt q hv
  simpa only [div_eq_mul_inv] using (hu.fun_mul hinv).congr_fderiv (by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    field_simp [hv0]; ring)

/-- **Exact Fréchet derivative of `reducedField p`** at every point `q ∈ admissibleDom p` whenever
`1 + p.σ ≠ 0`: its linearization is `ODE.prodMatrixCLM (reducedJacobian p q.1 q.2)`. -/
theorem hasFDerivAt_reducedField {p : AtheroParams} {q : ℝ × ℝ}
    (hσ : 1 + p.σ ≠ 0) (hq : q ∈ admissibleDom p) :
    HasFDerivAt (reducedField p) (ODE.prodMatrixCLM (reducedJacobian p q.1 q.2)) q := by
  let g₁ : ℝ × ℝ → ℝ := fun r ↦
    (p.a * p.d * r.1 / ((1 + p.σ) * reducedDenom p r.1 r.2) - p.ε - p.c) * r.1
  let g₂ : ℝ × ℝ → ℝ := fun r ↦
    p.c * r.1 - p.b * r.2 * p.d * r.1 / reducedDenom p r.1 r.2
  have hcongr : reducedField p =ᶠ[𝓝 q] fun r ↦ (g₁ r, g₂ r) := by
    filter_upwards [(isOpen_admissibleDom p).mem_nhds hq] with r hr
    exact Prod.ext (reducedField1_eq_div_reducedDenom hr.1.ne' hr.2.1.ne')
      (reducedField2_eq_div_reducedDenom hr.1.ne' hr.2.1.ne')
  have hD := hasFDerivAt_reducedDenom p q
  have hD_ne : reducedDenom p q.1 q.2 ≠ 0 := hq.2.2.ne'
  have hσD_ne : (1 + p.σ) * reducedDenom p q.1 q.2 ≠ 0 := mul_ne_zero hσ hD_ne
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := q) (E := ℝ) (F := ℝ)
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := q) (E := ℝ) (F := ℝ)
  have hg₁ : HasFDerivAt g₁
      (reducedJacobian p q.1 q.2 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        reducedJacobian p q.1 q.2 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have hnum : HasFDerivAt (fun r : ℝ × ℝ ↦ p.a * p.d * (r.1 * r.1))
        ((p.a * p.d) • (q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
      (hfst.fun_mul hfst).const_mul (p.a * p.d)
    have hden : HasFDerivAt (fun r : ℝ × ℝ ↦ (1 + p.σ) * reducedDenom p r.1 r.2)
        ((1 + p.σ) • ((q.2 * p.e + 1 + p.d) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((p.f + q.1) * p.e) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      hD.const_mul (1 + p.σ)
    have hlin : HasFDerivAt (fun r : ℝ × ℝ ↦ (p.ε + p.c) * r.1)
        ((p.ε + p.c) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := hfst.const_mul (p.ε + p.c)
    have hsub := (hasFDerivAt_div_real hnum hden hσD_ne).fun_sub hlin
    have hg₁_eq : g₁ = fun r : ℝ × ℝ ↦
        p.a * p.d * (r.1 * r.1) / ((1 + p.σ) * reducedDenom p r.1 r.2) - (p.ε + p.c) * r.1 := by
      funext r; dsimp [g₁]; ring
    rw [hg₁_eq]
    refine hsub.congr_fderiv ?_
    obtain ⟨h00, h01, -, -⟩ := reducedJacobian_entries_reducedDenom p q.1 q.2
    rw [h00, h01]
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hσ, hD_ne]
    rw [reducedDenom_apply]
    ring
  have hg₂ : HasFDerivAt g₂
      (reducedJacobian p q.1 q.2 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        reducedJacobian p q.1 q.2 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have hnum2 : HasFDerivAt (fun r : ℝ × ℝ ↦ (p.b * p.d) * (r.2 * r.1))
        ((p.b * p.d) • (q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          q.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      (hsnd.fun_mul hfst).const_mul (p.b * p.d)
    have hsub2 := (hfst.const_mul p.c).fun_sub (hasFDerivAt_div_real hnum2 hD hD_ne)
    have hg₂_eq : g₂ = fun r : ℝ × ℝ ↦
        p.c * r.1 - (p.b * p.d) * (r.2 * r.1) / reducedDenom p r.1 r.2 := by
      funext r; dsimp [g₂]; ring
    rw [hg₂_eq]
    refine hsub2.congr_fderiv ?_
    obtain ⟨-, -, h10, h11⟩ := reducedJacobian_entries_reducedDenom p q.1 q.2
    rw [h10, h11]
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hD_ne]
    rw [reducedDenom_apply]
    ring
  exact (hg₁.prodMk hg₂).congr_of_eventuallyEq hcongr

/-- Partial derivative of `reducedField1 p` with respect to `m` on `admissibleDom p`. -/
theorem hasDerivAt_reducedField1_fst {p : AtheroParams} {m M : ℝ}
    (hσ : 1 + p.σ ≠ 0) (hq : (m, M) ∈ admissibleDom p) :
    HasDerivAt (fun s ↦ reducedField1 p s M) (reducedJacobian p m M 0 0) m := by
  have hf := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (m, M)
    (hasFDerivAt_reducedField hσ hq)).comp_hasDerivAt m
    ((hasDerivAt_id m).prodMk (hasDerivAt_const m M))
  simpa [Function.comp_def] using hf

/-- Partial derivative of `reducedField1 p` with respect to `M` on `admissibleDom p`. -/
theorem hasDerivAt_reducedField1_snd {p : AtheroParams} {m M : ℝ}
    (hσ : 1 + p.σ ≠ 0) (hq : (m, M) ∈ admissibleDom p) :
    HasDerivAt (fun t ↦ reducedField1 p m t) (reducedJacobian p m M 0 1) M := by
  have hf := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (m, M)
    (hasFDerivAt_reducedField hσ hq)).comp_hasDerivAt M
    ((hasDerivAt_const M m).prodMk (hasDerivAt_id M))
  simpa [Function.comp_def] using hf

/-- Partial derivative of `reducedField2 p` with respect to `m` on `admissibleDom p`. -/
theorem hasDerivAt_reducedField2_fst {p : AtheroParams} {m M : ℝ}
    (hσ : 1 + p.σ ≠ 0) (hq : (m, M) ∈ admissibleDom p) :
    HasDerivAt (fun s ↦ reducedField2 p s M) (reducedJacobian p m M 1 0) m := by
  have hf := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (m, M)
    (hasFDerivAt_reducedField hσ hq)).comp_hasDerivAt m
    ((hasDerivAt_id m).prodMk (hasDerivAt_const m M))
  simpa [Function.comp_def] using hf

/-- Partial derivative of `reducedField2 p` with respect to `M` on `admissibleDom p`. -/
theorem hasDerivAt_reducedField2_snd {p : AtheroParams} {m M : ℝ}
    (hσ : 1 + p.σ ≠ 0) (hq : (m, M) ∈ admissibleDom p) :
    HasDerivAt (fun t ↦ reducedField2 p m t) (reducedJacobian p m M 1 1) M := by
  have hf := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (m, M)
    (hasFDerivAt_reducedField hσ hq)).comp_hasDerivAt M
    ((hasDerivAt_const M m).prodMk (hasDerivAt_id M))
  simpa [Function.comp_def] using hf

/-- **Exact planar divergence identity**: at every `(m, M) ∈ admissibleDom p` (`1 + p.σ ≠ 0`),
`ODE.planarDivergence (reducedField1 p) (reducedField2 p) m M` equals the trace of
`reducedJacobian p m M`. -/
theorem planarDivergence_reducedField_eq {p : AtheroParams} {m M : ℝ}
    (hσ : 1 + p.σ ≠ 0) (hq : (m, M) ∈ admissibleDom p) :
    ODE.planarDivergence (reducedField1 p) (reducedField2 p) m M =
      (reducedJacobian p m M).trace := by
  rw [ODE.planarDivergence_eq_add (hasDerivAt_reducedField1_fst hσ hq)
    (hasDerivAt_reducedField2_snd hσ hq), Matrix.trace_fin_two]

/-- Along the macrophage axis `m = 0` inside `admissibleDom p`, the planar divergence equals
`-(p.ε + p.c)`. -/
theorem planarDivergence_reducedField_zero_fst {p : AtheroParams} {M : ℝ}
    (hσ : 1 + p.σ ≠ 0) (hq : (0, M) ∈ admissibleDom p) :
    ODE.planarDivergence (reducedField1 p) (reducedField2 p) 0 M = -(p.ε + p.c) := by
  rw [planarDivergence_reducedField_eq hσ hq, Matrix.trace_fin_two,
    reducedJacobian_00, reducedJacobian_11]
  ring

/-- Along the macrophage axis `m = 0` inside `admissibleDom p`, the planar divergence is strictly
negative whenever `0 < p.ε + p.c`. -/
theorem planarDivergence_reducedField_zero_fst_neg {p : AtheroParams} {M : ℝ}
    (hσ : 1 + p.σ ≠ 0) (hεc : 0 < p.ε + p.c) (hq : (0, M) ∈ admissibleDom p) :
    ODE.planarDivergence (reducedField1 p) (reducedField2 p) 0 M < 0 := by
  rw [planarDivergence_reducedField_zero_fst hσ hq]
  linarith

/-- Literal divergence formula printed in the source paper's phase-space divergence section. -/
@[expose] noncomputable def paperDivergenceFormula (p : AtheroParams) (m M : ℝ) : ℝ :=
  -p.ε - p.c + p.a * p.d * p.f * (1 + p.σ) * (M * p.e + 1) /
    ((1 + p.σ) ^ 2 * reducedDenom p m M ^ 2) -
    p.b * p.d * ((p.f + m) * m + (p.f + m) * p.d * m ^ 2) / reducedDenom p m M ^ 2

/-- Explicit defining formula for `paperDivergenceFormula`. -/
theorem paperDivergenceFormula_def (p : AtheroParams) (m M : ℝ) :
    paperDivergenceFormula p m M =
      -p.ε - p.c + p.a * p.d * p.f * (1 + p.σ) * (M * p.e + 1) /
        ((1 + p.σ) ^ 2 * reducedDenom p m M ^ 2) -
        p.b * p.d * ((p.f + m) * m + (p.f + m) * p.d * m ^ 2) / reducedDenom p m M ^ 2 := rfl

/-- Equational unfolding of `paperDivergenceFormula`. -/
@[simp, grind =] theorem paperDivergenceFormula_apply (p : AtheroParams) (m M : ℝ) :
    paperDivergenceFormula p m M =
      -p.ε - p.c + p.a * p.d * p.f * (1 + p.σ) * (M * p.e + 1) /
        ((1 + p.σ) ^ 2 * reducedDenom p m M ^ 2) -
        p.b * p.d * ((p.f + m) * m + (p.f + m) * p.d * m ^ 2) / reducedDenom p m M ^ 2 := rfl

/-- Benchmark parameter tuple `a = 1, b = 0.318, c = 0.05, d = 0.9, e = 1, f = 1, ε = 0.01, σ = 1`
used in the paper's local divergence plot. -/
@[expose] noncomputable def fig31Params : AtheroParams := table1Params (318 / 1000) (9 / 10) 1

/-- Explicit defining formula for `fig31Params`. -/
theorem fig31Params_def : fig31Params = table1Params (318 / 1000) (9 / 10) 1 := rfl

/-- Strict positivity of all eight parameters in `fig31Params`. -/
theorem isPositive_fig31Params : fig31Params.IsPositive :=
  isPositive_table1Params (by norm_num) (by norm_num) (by norm_num)

/-- **Divergence erratum counterexample at `(0, 0)`**: for `fig31Params`, `paperDivergenceFormula`
evaluates to `39 / 100 > 0`, whereas the true divergence of `reducedField` at `(0, 0)` is
`-3 / 50 < 0`. -/
theorem paperDivergenceFormula_fig31_zero_ne :
    paperDivergenceFormula fig31Params 0 0 ≠
      ODE.planarDivergence (reducedField1 fig31Params) (reducedField2 fig31Params) 0 0 := by
  have hq : ((0 : ℝ), (0 : ℝ)) ∈ admissibleDom fig31Params :=
    nonneg_quadrant_subset_admissibleDom isPositive_fig31Params ⟨le_rfl, le_rfl⟩
  rw [planarDivergence_reducedField_zero_fst isPositive_fig31Params.one_add_σ_pos.ne' hq]
  norm_num [fig31Params, paperDivergenceFormula_apply, reducedDenom_apply]

/-- **Divergence erratum counterexample at the strictly positive interior state `(1, 1)`**:
`(1, 1) ∈ admissibleDom fig31Params` with `0 < 1` in both components, and `paperDivergenceFormula`
disagrees with the true divergence `ODE.planarDivergence` of `reducedField fig31Params` at `(1, 1)`.
-/
theorem paperDivergenceFormula_fig31_one_ne :
    ((1 : ℝ), (1 : ℝ)) ∈ admissibleDom fig31Params ∧
      paperDivergenceFormula fig31Params 1 1 ≠
        ODE.planarDivergence (reducedField1 fig31Params) (reducedField2 fig31Params) 1 1 := by
  have hq : ((1 : ℝ), (1 : ℝ)) ∈ admissibleDom fig31Params :=
    nonneg_quadrant_subset_admissibleDom isPositive_fig31Params ⟨zero_le_one, zero_le_one⟩
  refine ⟨hq, ?_⟩
  rw [planarDivergence_reducedField_eq isPositive_fig31Params.one_add_σ_pos.ne' hq,
    Matrix.trace_fin_two]
  norm_num [fig31Params, paperDivergenceFormula_apply, reducedDenom_apply,
    reducedJacobian_00, reducedJacobian_11]

/-! ### 2. Equilibrium Classification and Quadratic Roots -/

/-- Leading coefficient `A` of the macrophage equilibrium quadratic `A * M ^ 2 + B * M + C = 0`,
written in literal expanded source form. -/
@[expose] def quadA (p : AtheroParams) : ℝ :=
  p.b * p.c * p.e * p.σ + p.b * p.e * p.ε * p.σ + p.b * p.c * p.e + p.b * p.e * p.ε
/-- Explicit defining formula for `quadA`. -/
theorem quadA_def (p : AtheroParams) :
    quadA p =
      p.b * p.c * p.e * p.σ + p.b * p.e * p.ε * p.σ + p.b * p.c * p.e + p.b * p.e * p.ε := rfl
/-- Factored form `quadA p = p.b * p.e * (p.ε + p.c) * (1 + p.σ)`. -/
theorem quadA_eq (p : AtheroParams) :
    quadA p = p.b * p.e * (p.ε + p.c) * (1 + p.σ) := by dsimp [quadA]; ring

/-- Linear coefficient `B` of the macrophage equilibrium quadratic `A * M ^ 2 + B * M + C = 0`,
written in literal expanded source form. -/
@[expose] def quadB (p : AtheroParams) : ℝ :=
  p.a * p.c * p.e * p.f + p.b * p.c * p.d * p.σ + p.b * p.d * p.ε * p.σ - p.a * p.b * p.d +
    p.b * p.c * p.d + p.b * p.c * p.σ + p.b * p.d * p.ε + p.b * p.ε * p.σ + p.b * p.c +
    p.b * p.ε
/-- Explicit defining formula for `quadB`. -/
theorem quadB_def (p : AtheroParams) :
    quadB p =
      p.a * p.c * p.e * p.f + p.b * p.c * p.d * p.σ + p.b * p.d * p.ε * p.σ - p.a * p.b * p.d +
        p.b * p.c * p.d + p.b * p.c * p.σ + p.b * p.d * p.ε + p.b * p.ε * p.σ + p.b * p.c +
        p.b * p.ε := rfl
/-- Factored form `quadB p = p.a * p.c * p.e * p.f - p.a * p.b * p.d +
p.b * (p.d + 1) * (p.ε + p.c) * (1 + p.σ)`. -/
theorem quadB_eq (p : AtheroParams) :
    quadB p =
      p.a * p.c * p.e * p.f - p.a * p.b * p.d + p.b * (p.d + 1) * (p.ε + p.c) * (1 + p.σ) := by
  dsimp [quadB]; ring

/-- Constant coefficient `C = a * c * f` of the macrophage equilibrium quadratic. -/
@[expose] def quadC (p : AtheroParams) : ℝ := p.a * p.c * p.f
/-- Explicit defining formula for `quadC`. -/
theorem quadC_def (p : AtheroParams) : quadC p = p.a * p.c * p.f := rfl
/-- Equational unfolding of `quadC`. -/
@[simp, grind =] theorem quadC_apply (p : AtheroParams) : quadC p = p.a * p.c * p.f := rfl

/-- Discriminant `B ^ 2 - 4 * A * C` of the macrophage equilibrium quadratic. -/
@[expose] def quadDisc (p : AtheroParams) : ℝ := quadB p ^ 2 - 4 * quadA p * quadC p
/-- Explicit defining formula for `quadDisc`. -/
theorem quadDisc_def (p : AtheroParams) : quadDisc p = quadB p ^ 2 - 4 * quadA p * quadC p := rfl

/-- Rational formula expressing the interior equilibrium monocyte concentration `m` in terms of the
macrophage concentration `M`. -/
@[expose] noncomputable def interiorMonocyte (p : AtheroParams) (M : ℝ) : ℝ :=
  (-M * p.c * p.e * p.f + M * p.b * p.d - p.c * p.f) / (p.c * (M * p.e + p.d + 1))
/-- Explicit defining formula for `interiorMonocyte`. -/
theorem interiorMonocyte_def (p : AtheroParams) (M : ℝ) :
    interiorMonocyte p M =
      (-M * p.c * p.e * p.f + M * p.b * p.d - p.c * p.f) / (p.c * (M * p.e + p.d + 1)) := rfl

/-- Upper macrophage root `M_p = (-B + √(B^2 - 4AC)) / (2A)` of the interior equilibrium
quadratic. -/
@[expose] noncomputable def upperEquilM (p : AtheroParams) : ℝ :=
  (-quadB p + Real.sqrt (quadDisc p)) / (2 * quadA p)
/-- Explicit defining formula for `upperEquilM`. -/
theorem upperEquilM_def (p : AtheroParams) :
    upperEquilM p = (-quadB p + Real.sqrt (quadDisc p)) / (2 * quadA p) := rfl

/-- Lower macrophage root `M_n = (-B - √(B^2 - 4AC)) / (2A)` of the interior equilibrium
quadratic. -/
@[expose] noncomputable def lowerEquilM (p : AtheroParams) : ℝ :=
  (-quadB p - Real.sqrt (quadDisc p)) / (2 * quadA p)
/-- Explicit defining formula for `lowerEquilM`. -/
theorem lowerEquilM_def (p : AtheroParams) :
    lowerEquilM p = (-quadB p - Real.sqrt (quadDisc p)) / (2 * quadA p) := rfl

/-- Upper interior equilibrium `(m_p, M_p)` of the reduced planar atherosclerosis system. -/
@[expose] noncomputable def upperEquil (p : AtheroParams) : ℝ × ℝ :=
  (interiorMonocyte p (upperEquilM p), upperEquilM p)
/-- Explicit defining formula for `upperEquil`. -/
theorem upperEquil_def (p : AtheroParams) :
    upperEquil p = (interiorMonocyte p (upperEquilM p), upperEquilM p) := rfl
/-- First component of `upperEquil p`. -/
@[simp, grind =] theorem upperEquil_fst (p : AtheroParams) :
    (upperEquil p).1 = interiorMonocyte p (upperEquilM p) := rfl
/-- Second component of `upperEquil p`. -/
@[simp, grind =] theorem upperEquil_snd (p : AtheroParams) :
    (upperEquil p).2 = upperEquilM p := rfl

/-- Lower interior equilibrium `(m_n, M_n)` of the reduced planar atherosclerosis system. -/
@[expose] noncomputable def lowerEquil (p : AtheroParams) : ℝ × ℝ :=
  (interiorMonocyte p (lowerEquilM p), lowerEquilM p)
/-- Explicit defining formula for `lowerEquil`. -/
theorem lowerEquil_def (p : AtheroParams) :
    lowerEquil p = (interiorMonocyte p (lowerEquilM p), lowerEquilM p) := rfl
/-- First component of `lowerEquil p`. -/
@[simp, grind =] theorem lowerEquil_fst (p : AtheroParams) :
    (lowerEquil p).1 = interiorMonocyte p (lowerEquilM p) := rfl
/-- Second component of `lowerEquil p`. -/
@[simp, grind =] theorem lowerEquil_snd (p : AtheroParams) :
    (lowerEquil p).2 = lowerEquilM p := rfl

private lemma quadA_pos {p : AtheroParams} (hp : p.IsPositive) : 0 < quadA p := by
  rw [quadA_eq]
  exact mul_pos (mul_pos (mul_pos hp.b_pos hp.e_pos) (add_pos hp.ε_pos hp.c_pos)) hp.one_add_σ_pos

private lemma quadC_pos {p : AtheroParams} (hp : p.IsPositive) : 0 < quadC p :=
  mul_pos (mul_pos hp.a_pos hp.c_pos) hp.f_pos

/-- **Complete equilibrium classification on `admissibleDom p`**: under `p.IsPositive`, a state
`(m, M) ∈ admissibleDom p` is an equilibrium of `reducedField p` if and only if either `m = 0`
(the boundary line of equilibria) or `m = interiorMonocyte p M` with `M` solving
`quadA p * M ^ 2 + quadB p * M + quadC p = 0`. -/
theorem reducedField_eq_zero_iff {p : AtheroParams} {m M : ℝ}
    (hp : p.IsPositive) (hq : (m, M) ∈ admissibleDom p) :
    reducedField p (m, M) = (0, 0) ↔
      m = 0 ∨ (m = interiorMonocyte p M ∧ quadA p * M ^ 2 + quadB p * M + quadC p = 0) := by
  have hD_ne : reducedDenom p m M ≠ 0 := hq.2.2.ne'
  have hσ_ne : 1 + p.σ ≠ 0 := hp.one_add_σ_pos.ne'
  have hσD_ne : (1 + p.σ) * reducedDenom p m M ≠ 0 := mul_ne_zero hσ_ne hD_ne
  have hMed_pos : 0 < M * p.e + p.d + 1 := by linarith [hq.2.1, hp.d_pos]
  have hcMed_ne : p.c * (M * p.e + p.d + 1) ≠ 0 := mul_ne_zero hp.c_pos.ne' hMed_pos.ne'
  rw [reducedField_apply, Prod.mk.injEq,
    reducedField1_eq_div_reducedDenom hq.1.ne' hq.2.1.ne',
    reducedField2_eq_div_reducedDenom hq.1.ne' hq.2.1.ne']
  set E1 : ℝ :=
    p.c * (M * p.e + p.d + 1) * m - (-M * p.c * p.e * p.f + M * p.b * p.d - p.c * p.f)
  have hE1_denom : p.c * reducedDenom p m M - p.b * p.d * M = E1 := by
    rw [reducedDenom_apply]; dsimp [E1]; ring
  have hE1_quad :
      p.c * (M * p.e + p.d + 1) *
          (p.a * p.d * m - (p.ε + p.c) * (1 + p.σ) * reducedDenom p m M) +
        p.d * (quadA p * M ^ 2 + quadB p * M + quadC p) =
      (p.a * p.d - (p.ε + p.c) * (1 + p.σ) * (M * p.e + p.d + 1)) * E1 := by
    rw [quadA_eq, quadB_eq, quadC_apply, reducedDenom_apply]
    dsimp [E1]; ring
  have hm_iff_E1 : m = interiorMonocyte p M ↔ E1 = 0 := by
    rw [interiorMonocyte_def, eq_div_iff hcMed_ne]
    exact ⟨fun h ↦ by dsimp [E1]; linear_combination h,
      fun h ↦ by dsimp [E1] at h; linear_combination h⟩
  constructor
  · rintro ⟨hf1, hf2⟩
    by_cases hm : m = 0
    · exact Or.inl hm
    · refine Or.inr ?_
      have h1 := (mul_eq_zero.mp hf1).resolve_right hm
      have h1' : p.a * p.d * m - (p.ε + p.c) * (1 + p.σ) * reducedDenom p m M = 0 := by
        have hdiv : p.a * p.d * m / ((1 + p.σ) * reducedDenom p m M) = p.ε + p.c := by linarith
        rw [div_eq_iff hσD_ne] at hdiv; linarith
      have h2 : p.c - p.b * M * p.d / reducedDenom p m M = 0 := by
        have hmul : m * (p.c - p.b * M * p.d / reducedDenom p m M) = 0 := by
          field_simp [hD_ne] at hf2 ⊢; linarith
        exact (mul_eq_zero.mp hmul).resolve_left hm
      have hE1 : E1 = 0 := by
        rw [← hE1_denom]
        have hdiv : p.b * M * p.d / reducedDenom p m M = p.c := by linarith
        rw [div_eq_iff hD_ne] at hdiv; linarith
      refine ⟨hm_iff_E1.mpr hE1, ?_⟩
      rw [h1', hE1, mul_zero, zero_add, mul_zero] at hE1_quad
      exact (mul_eq_zero.mp hE1_quad).resolve_left hp.d_pos.ne'
  · rintro (rfl | ⟨hm_eq, hquad⟩)
    · simp
    · have hE1 : E1 = 0 := hm_iff_E1.mp hm_eq
      have hcD : p.c * reducedDenom p m M = p.b * p.d * M := by linarith [hE1_denom]
      have hadm : p.a * p.d * m = (p.ε + p.c) * (1 + p.σ) * reducedDenom p m M := by
        rw [hE1, hquad, mul_zero, add_zero, mul_zero] at hE1_quad
        linarith [(mul_eq_zero.mp hE1_quad).resolve_left hcMed_ne]
      refine ⟨?_, by field_simp [hD_ne]; linear_combination m * hcD⟩
      suffices p.a * p.d * m / ((1 + p.σ) * reducedDenom p m M) - p.ε - p.c = 0 by
        rw [this, zero_mul]
      field_simp [hσD_ne]; linarith

/-- At any interior equilibrium `(m, M) ∈ admissibleDom p` (`m ≠ 0`) under `p.IsPositive`,
`reducedDenom p m M = p.b * p.d * M / p.c`. -/
theorem reducedDenom_at_interior_equil {p : AtheroParams} {m M : ℝ}
    (hp : p.IsPositive) (hq : (m, M) ∈ admissibleDom p) (hm : m ≠ 0)
    (heq : reducedField p (m, M) = (0, 0)) :
    reducedDenom p m M = p.b * p.d * M / p.c := by
  have hf2 : reducedField2 p m M = 0 := (Prod.mk.inj heq).2
  rw [reducedField2_eq_div_reducedDenom hq.1.ne' hq.2.1.ne'] at hf2
  have hD_ne : reducedDenom p m M ≠ 0 := hq.2.2.ne'
  have hmul : m * (p.c * reducedDenom p m M - p.b * p.d * M) = 0 := by
    field_simp [hD_ne] at hf2; linear_combination hf2
  have hcD := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hm)
  rw [eq_div_iff hp.c_pos.ne']
  linarith

/-- Linear proportionality `p.a * p.c * m = (p.ε + p.c) * (1 + p.σ) * p.b * M` between monocyte
and macrophage concentrations at any interior equilibrium (`m ≠ 0`). -/
theorem monocyte_ratio_at_interior_equil {p : AtheroParams} {m M : ℝ}
    (hp : p.IsPositive) (hq : (m, M) ∈ admissibleDom p) (hm : m ≠ 0)
    (heq : reducedField p (m, M) = (0, 0)) :
    p.a * p.c * m = (p.ε + p.c) * (1 + p.σ) * p.b * M := by
  have hf1 : reducedField1 p m M = 0 := (Prod.mk.inj heq).1
  rw [reducedField1_eq_div_reducedDenom hq.1.ne' hq.2.1.ne'] at hf1
  have h1 := (mul_eq_zero.mp hf1).resolve_right hm
  have hσD_ne : (1 + p.σ) * reducedDenom p m M ≠ 0 :=
    mul_ne_zero hp.one_add_σ_pos.ne' hq.2.2.ne'
  have hadm : p.a * p.d * m = (p.ε + p.c) * (1 + p.σ) * reducedDenom p m M := by
    have hdiv : p.a * p.d * m / ((1 + p.σ) * reducedDenom p m M) = p.ε + p.c := by linarith
    rw [div_eq_iff hσD_ne] at hdiv; linarith
  have hD := reducedDenom_at_interior_equil hp hq hm heq
  rw [hD] at hadm
  have hc_ne : p.c ≠ 0 := hp.c_pos.ne'
  have hmul : p.d * (p.a * p.c * m - (p.ε + p.c) * (1 + p.σ) * p.b * M) = 0 := by
    field_simp [hc_ne] at hadm; linear_combination hadm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hp.d_pos.ne')

/-- At any positive interior equilibrium (`0 < m`), `(p.ε + p.c) * (1 + p.σ) < p.a` and the
quasi-steady-state LDL concentration equals the parameter-only constant
`(p.ε + p.c) * (1 + p.σ) / (p.a - (p.ε + p.c) * (1 + p.σ))`. -/
theorem qssaLDL_at_interior_equil {p : AtheroParams} {m M : ℝ}
    (hp : p.IsPositive) (hq : (m, M) ∈ admissibleDom p) (hm : 0 < m)
    (heq : reducedField p (m, M) = (0, 0)) :
    (p.ε + p.c) * (1 + p.σ) < p.a ∧
      qssaLDL p m M = (p.ε + p.c) * (1 + p.σ) / (p.a - (p.ε + p.c) * (1 + p.σ)) := by
  have hf1 : reducedField1 p m M = 0 := (Prod.mk.inj heq).1
  rw [reducedField1_eq_div_reducedDenom hq.1.ne' hq.2.1.ne'] at hf1
  have h1 := (mul_eq_zero.mp hf1).resolve_right hm.ne'
  have hσ_pos : 0 < 1 + p.σ := hp.one_add_σ_pos
  have hadm : p.a * p.d * m = (p.ε + p.c) * (1 + p.σ) * reducedDenom p m M := by
    have hdiv : p.a * p.d * m / ((1 + p.σ) * reducedDenom p m M) = p.ε + p.c := by linarith
    rw [div_eq_iff (mul_ne_zero hσ_pos.ne' hq.2.2.ne')] at hdiv; linarith
  have hU_pos : 0 < (p.f + m) * (M * p.e + 1) := mul_pos hq.1 hq.2.1
  have hD_gt : p.d * m < reducedDenom p m M := by
    rw [reducedDenom_apply]; linarith
  have hεc_pos : 0 < (p.ε + p.c) * (1 + p.σ) := mul_pos (add_pos hp.ε_pos hp.c_pos) hσ_pos
  have hlt : (p.ε + p.c) * (1 + p.σ) < p.a := by
    have hmul : (p.ε + p.c) * (1 + p.σ) * (p.d * m) < p.a * (p.d * m) := by
      calc (p.ε + p.c) * (1 + p.σ) * (p.d * m)
          < (p.ε + p.c) * (1 + p.σ) * reducedDenom p m M :=
            mul_lt_mul_of_pos_left hD_gt hεc_pos
        _ = p.a * (p.d * m) := by linarith
    exact lt_of_mul_lt_mul_right hmul (mul_pos hp.d_pos hm).le
  refine ⟨hlt, ?_⟩
  have hdiff_ne : p.a - (p.ε + p.c) * (1 + p.σ) ≠ 0 := (sub_pos.mpr hlt).ne'
  rw [qssaLDL_apply, div_eq_div_iff hU_pos.ne' hdiff_ne]
  have hU_eq : (p.f + m) * (M * p.e + 1) = reducedDenom p m M - p.d * m := by
    rw [reducedDenom_apply]; ring
  rw [hU_eq]
  linear_combination hadm

/-- **Nonexistence of interior equilibria for negative discriminant** (grey region of the stability
plane): if `quadDisc p < 0`, the only equilibria in `admissibleDom p` lie on `m = 0`. -/
theorem no_interior_equil_of_quadDisc_neg {p : AtheroParams} {m M : ℝ}
    (hp : p.IsPositive) (hdisc : quadDisc p < 0) (hq : (m, M) ∈ admissibleDom p) :
    reducedField p (m, M) = (0, 0) ↔ m = 0 := by
  rw [reducedField_eq_zero_iff hp hq]
  refine ⟨fun h ↦ h.elim id fun ⟨_, hquad⟩ ↦ ?_, Or.inl⟩
  exfalso
  have hA : 0 < quadA p := quadA_pos hp
  have hsq : 0 ≤ (2 * quadA p * M + quadB p) ^ 2 := sq_nonneg _
  have hid : (2 * quadA p * M + quadB p) ^ 2 - quadDisc p =
      4 * quadA p * (quadA p * M ^ 2 + quadB p * M + quadC p) := by
    dsimp [quadDisc]; ring
  rw [hquad, mul_zero] at hid
  linarith

/-- Whenever `p.IsPositive` and `quadB p < 0`, the threshold inequality
`(p.ε + p.c) * (1 + p.σ) < p.a` holds automatically. -/
theorem eps_add_c_mul_lt_a_of_quadB_neg {p : AtheroParams}
    (hp : p.IsPositive) (hB : quadB p < 0) :
    (p.ε + p.c) * (1 + p.σ) < p.a := by
  have h1 : 0 < p.a * p.c * p.e * p.f :=
    mul_pos (mul_pos (mul_pos hp.a_pos hp.c_pos) hp.e_pos) hp.f_pos
  have h2 : 0 < p.b * (p.ε + p.c) * (1 + p.σ) :=
    mul_pos (mul_pos hp.b_pos (add_pos hp.ε_pos hp.c_pos)) hp.one_add_σ_pos
  have hB' : p.b * p.d * ((p.ε + p.c) * (1 + p.σ) - p.a) < 0 := by
    have hid : quadB p = p.a * p.c * p.e * p.f + p.b * (p.ε + p.c) * (1 + p.σ) +
        p.b * p.d * ((p.ε + p.c) * (1 + p.σ) - p.a) := by rw [quadB_eq]; ring
    linarith
  have hbd : 0 < p.b * p.d := mul_pos hp.b_pos hp.d_pos
  have hneg : (p.ε + p.c) * (1 + p.σ) - p.a < 0 := by nlinarith
  linarith

private lemma pos_and_isEquil_of_quadRoot {p : AtheroParams} {M : ℝ}
    (hp : p.IsPositive) (hM : 0 < M) (hquad : quadA p * M ^ 2 + quadB p * M + quadC p = 0) :
    interiorMonocyte p M = (p.ε + p.c) * (1 + p.σ) * p.b * M / (p.a * p.c) ∧
      0 < interiorMonocyte p M ∧
      (interiorMonocyte p M, M) ∈ admissibleDom p ∧
      reducedField p (interiorMonocyte p M, M) = (0, 0) := by
  have hMed_pos : 0 < M * p.e + p.d + 1 := by
    linarith [mul_pos hM hp.e_pos, hp.d_pos]
  have hid : p.a * (-M * p.c * p.e * p.f + M * p.b * p.d - p.c * p.f) +
      (quadA p * M ^ 2 + quadB p * M + quadC p) =
      (p.ε + p.c) * (1 + p.σ) * p.b * M * (M * p.e + p.d + 1) := by
    rw [quadA_eq, quadB_eq, quadC_apply]; ring
  rw [hquad, add_zero] at hid
  have hac_pos : 0 < p.a * p.c := mul_pos hp.a_pos hp.c_pos
  have hcMed_pos : 0 < p.c * (M * p.e + p.d + 1) := mul_pos hp.c_pos hMed_pos
  have hm_eq : interiorMonocyte p M = (p.ε + p.c) * (1 + p.σ) * p.b * M / (p.a * p.c) := by
    rw [interiorMonocyte_def, div_eq_div_iff hcMed_pos.ne' hac_pos.ne']
    linear_combination p.c * hid
  have hm_pos : 0 < interiorMonocyte p M := by
    rw [hm_eq]
    exact div_pos (mul_pos (mul_pos (mul_pos (add_pos hp.ε_pos hp.c_pos) hp.one_add_σ_pos)
      hp.b_pos) hM) hac_pos
  have hdom : (interiorMonocyte p M, M) ∈ admissibleDom p :=
    nonneg_quadrant_subset_admissibleDom hp ⟨hm_pos.le, hM.le⟩
  exact ⟨hm_eq, hm_pos, hdom, (reducedField_eq_zero_iff hp hdom).mpr (Or.inr ⟨rfl, hquad⟩)⟩

/-- **Positivity and equilibrium property of the upper root `(m_p, M_p)`**: when `p.IsPositive`,
`quadB p < 0`, and `0 ≤ quadDisc p`, `upperEquil p` lies strictly in the first quadrant (hence in
`admissibleDom p`) and is an equilibrium of `reducedField p`. -/
theorem upperEquil_pos_and_isEquil {p : AtheroParams}
    (hp : p.IsPositive) (hB : quadB p < 0) (hdisc : 0 ≤ quadDisc p) :
    0 < (upperEquil p).1 ∧ 0 < (upperEquil p).2 ∧
      upperEquil p ∈ admissibleDom p ∧ reducedField p (upperEquil p) = (0, 0) ∧
      quadA p * (upperEquilM p) ^ 2 + quadB p * upperEquilM p + quadC p = 0 := by
  have hA : 0 < quadA p := quadA_pos hp
  have hM_pos : 0 < upperEquilM p := by
    rw [upperEquilM_def]
    exact div_pos (by linarith [Real.sqrt_nonneg (quadDisc p)]) (by linarith)
  have hsq : Real.sqrt (quadDisc p) ^ 2 = quadB p ^ 2 - 4 * quadA p * quadC p :=
    Real.sq_sqrt hdisc
  have hquad : quadA p * (upperEquilM p) ^ 2 + quadB p * upperEquilM p + quadC p = 0 := by
    rw [upperEquilM_def]
    have hA_ne : quadA p ≠ 0 := hA.ne'
    field_simp [hA_ne]
    linear_combination hsq
  obtain ⟨-, hm_pos, hdom, heq⟩ := pos_and_isEquil_of_quadRoot hp hM_pos hquad
  exact ⟨hm_pos, hM_pos, hdom, heq, hquad⟩

/-- **Positivity and equilibrium property of the lower root `(m_n, M_n)`**: when `p.IsPositive`,
`quadB p < 0`, and `0 ≤ quadDisc p`, `lowerEquil p` lies strictly in the first quadrant (hence in
`admissibleDom p`) and is an equilibrium of `reducedField p`. -/
theorem lowerEquil_pos_and_isEquil {p : AtheroParams}
    (hp : p.IsPositive) (hB : quadB p < 0) (hdisc : 0 ≤ quadDisc p) :
    0 < (lowerEquil p).1 ∧ 0 < (lowerEquil p).2 ∧
      lowerEquil p ∈ admissibleDom p ∧ reducedField p (lowerEquil p) = (0, 0) ∧
      quadA p * (lowerEquilM p) ^ 2 + quadB p * lowerEquilM p + quadC p = 0 := by
  have hA : 0 < quadA p := quadA_pos hp
  have hC : 0 < quadC p := quadC_pos hp
  have hsqrt_lt : Real.sqrt (quadDisc p) < -quadB p := by
    have hlt : quadDisc p < (-quadB p) ^ 2 := by
      rw [quadDisc_def]; nlinarith
    exact (Real.sqrt_lt_sqrt hdisc hlt).trans_eq (Real.sqrt_sq (by linarith))
  have hM_pos : 0 < lowerEquilM p := by
    rw [lowerEquilM_def]
    exact div_pos (by linarith) (by linarith)
  have hsq : Real.sqrt (quadDisc p) ^ 2 = quadB p ^ 2 - 4 * quadA p * quadC p :=
    Real.sq_sqrt hdisc
  have hquad : quadA p * (lowerEquilM p) ^ 2 + quadB p * lowerEquilM p + quadC p = 0 := by
    rw [lowerEquilM_def]
    have hA_ne : quadA p ≠ 0 := hA.ne'
    field_simp [hA_ne]
    linear_combination hsq
  obtain ⟨-, hm_pos, hdom, heq⟩ := pos_and_isEquil_of_quadRoot hp hM_pos hquad
  exact ⟨hm_pos, hM_pos, hdom, heq, hquad⟩

/-- Strict componentwise ordering `(lowerEquil p).1 < (upperEquil p).1` and
`lowerEquilM p < upperEquilM p` whenever `p.IsPositive`, `quadB p < 0`, and `0 < quadDisc p`. -/
theorem lowerEquil_lt_upperEquil {p : AtheroParams}
    (hp : p.IsPositive) (hB : quadB p < 0) (hdisc : 0 < quadDisc p) :
    (lowerEquil p).1 < (upperEquil p).1 ∧ lowerEquilM p < upperEquilM p := by
  have hA : 0 < quadA p := quadA_pos hp
  have hs : 0 < Real.sqrt (quadDisc p) := Real.sqrt_pos.mpr hdisc
  have hM_lt : lowerEquilM p < upperEquilM p := by
    rw [lowerEquilM_def, upperEquilM_def]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  obtain ⟨_, hMu, _, _, hqu⟩ := upperEquil_pos_and_isEquil hp hB hdisc.le
  obtain ⟨_, hMl, _, _, hql⟩ := lowerEquil_pos_and_isEquil hp hB hdisc.le
  simp only [upperEquil_snd, lowerEquil_snd] at hMu hMl
  obtain ⟨hmu_eq, -, -, -⟩ := pos_and_isEquil_of_quadRoot hp hMu hqu
  obtain ⟨hml_eq, -, -, -⟩ := pos_and_isEquil_of_quadRoot hp hMl hql
  refine ⟨?_, hM_lt⟩
  rw [lowerEquil_fst, upperEquil_fst, hml_eq, hmu_eq]
  have hcoef : 0 < (p.ε + p.c) * (1 + p.σ) * p.b :=
    mul_pos (mul_pos (add_pos hp.ε_pos hp.c_pos) hp.one_add_σ_pos) hp.b_pos
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hM_lt hcoef) (mul_pos hp.a_pos hp.c_pos)

/-! ### 3. Boundary Equilibria `(0, M₁)` and Nonlinear Lyapunov Stability -/

/-- Exact simplified form of the Jacobian matrix `reducedJacobian p 0 M₁` along the macrophage axis
`m = 0`. -/
theorem reducedJacobian_zero_fst (p : AtheroParams) (M₁ : ℝ) :
    reducedJacobian p 0 M₁ = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then -p.ε - p.c else 0
      else
        if j = 0 then
          p.c - p.b * M₁ * p.d * p.f * (M₁ * p.e + 1) / (M₁ * p.e * p.f + p.f) ^ 2
        else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- Characteristic roots of `reducedJacobian p 0 M₁`: the complexified characteristic polynomial
vanishes at `μ` if and only if `μ = -(p.ε + p.c)` or `μ = 0`. -/
theorem charpoly_reducedJacobian_zero_fst (p : AtheroParams) (M₁ : ℝ) (μ : ℂ) :
    ((reducedJacobian p 0 M₁).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((-(p.ε + p.c) : ℝ) : ℂ) ∨ μ = 0 := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    reducedJacobian_00, reducedJacobian_01, reducedJacobian_11]
  have hfac :
      μ ^ 2 - (((p.a * p.d * 0 * (2 * M₁ * p.e * p.f + M₁ * p.e * 0 + p.d * 0 + 2 * p.f + 0) /
          ((M₁ * p.e * p.f + M₁ * p.e * 0 + p.d * 0 + p.f + 0) ^ 2 * (1 + p.σ)) - p.ε - p.c +
          -(p.d * 0 * p.b * (p.d * 0 + p.f + 0) /
            (M₁ * p.e * p.f + M₁ * p.e * 0 + p.d * 0 + p.f + 0) ^ 2)) : ℝ) : ℂ) * μ +
        ((((p.a * p.d * 0 * (2 * M₁ * p.e * p.f + M₁ * p.e * 0 + p.d * 0 + 2 * p.f + 0) /
            ((M₁ * p.e * p.f + M₁ * p.e * 0 + p.d * 0 + p.f + 0) ^ 2 * (1 + p.σ)) - p.ε - p.c) *
          -(p.d * 0 * p.b * (p.d * 0 + p.f + 0) /
            (M₁ * p.e * p.f + M₁ * p.e * 0 + p.d * 0 + p.f + 0) ^ 2) -
          -(p.d * p.a * 0 ^ 2 * p.e * (p.f + 0) /
            ((1 + p.σ) * ((M₁ * p.e + p.d + 1) * 0 + p.f * (M₁ * p.e + 1)) ^ 2)) *
          reducedJacobian p 0 M₁ 1 0) : ℝ) : ℂ) =
      (μ - ((-(p.ε + p.c) : ℝ) : ℂ)) * μ := by
    push_cast; ring
  rw [hfac, mul_eq_zero, sub_eq_zero]

private lemma boundaryEquil_ball_bounds {p : AtheroParams} {M₁ : ℝ}
    (hf : 0 < p.f) (hMe : 0 < M₁ * p.e + 1) (hσ : 0 < 1 + p.σ) (hεc : 0 < p.ε + p.c) :
    ∃ (r K : ℝ), 0 < r ∧ 0 < K ∧
      ∀ q : ℝ × ℝ, ‖q - (0, M₁)‖ ≤ r →
        q ∈ admissibleDom p ∧
        p.a * p.d * q.1 / ((1 + p.σ) * reducedDenom p q.1 q.2) - p.ε - p.c ≤
          -((p.ε + p.c) / 2) ∧
        |p.c - p.b * q.2 * p.d / reducedDenom p q.1 q.2| ≤ K := by
  have hdom0 : ((0 : ℝ), M₁) ∈ admissibleDom p := zero_fst_mem_admissibleDom hf hMe
  have hD_cont : ContinuousAt (fun q : ℝ × ℝ ↦ reducedDenom p q.1 q.2) (0, M₁) := by
    rw [show (fun q : ℝ × ℝ ↦ reducedDenom p q.1 q.2) =
      fun q : ℝ × ℝ ↦ (p.f + q.1) * (q.2 * p.e + 1) + p.d * q.1 from rfl]
    fun_prop
  let φ : ℝ × ℝ → ℝ := fun q ↦
    p.a * p.d * q.1 / ((1 + p.σ) * reducedDenom p q.1 q.2) - p.ε - p.c
  let ψ : ℝ × ℝ → ℝ := fun q ↦ p.c - p.b * q.2 * p.d / reducedDenom p q.1 q.2
  have hφ_cont : ContinuousAt φ (0, M₁) :=
    (((continuousAt_const.mul continuousAt_fst).div
      (continuousAt_const.mul hD_cont) (mul_ne_zero hσ.ne' hdom0.2.2.ne')).sub
      continuousAt_const).sub continuousAt_const
  have hψ_cont : ContinuousAt ψ (0, M₁) :=
    continuousAt_const.sub (((continuousAt_const.mul continuousAt_snd).mul continuousAt_const).div
      hD_cont hdom0.2.2.ne')
  have hφ0 : φ (0, M₁) < -((p.ε + p.c) / 2) := by
    dsimp [φ]; rw [mul_zero, zero_div]; linarith
  let K : ℝ := |ψ (0, M₁)| + 1
  have hK : 0 < K := by positivity
  have hψ0 : |ψ (0, M₁)| < K := by dsimp [K]; linarith
  have hnhds : admissibleDom p ∩ ({q | φ q < -((p.ε + p.c) / 2)} ∩ {q | |ψ q| < K}) ∈
      𝓝 ((0 : ℝ), M₁) :=
    Filter.inter_mem ((isOpen_admissibleDom p).mem_nhds hdom0)
      (Filter.inter_mem (hφ_cont.eventually (gt_mem_nhds hφ0))
        ((continuous_abs.continuousAt.comp hψ_cont).eventually (gt_mem_nhds hψ0)))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨r₀ / 2, K, half_pos hr₀, hK, fun q hq ↦ ?_⟩
  have hmem := hball (show q ∈ ball (0, M₁) r₀ by
    rw [mem_ball, dist_eq_norm]; exact hq.trans_lt (half_lt_self hr₀))
  exact ⟨hmem.1, hmem.2.1.le, hmem.2.2.le⟩

private lemma monocyte_exp_decay_on_Icc {p : AtheroParams} {M₁ r γ τ : ℝ} {x : ℝ → ℝ × ℝ}
    (hσ : 0 < 1 + p.σ)
    (hball : ∀ q : ℝ × ℝ, ‖q - (0, M₁)‖ ≤ r →
      q ∈ admissibleDom p ∧
      p.a * p.d * q.1 / ((1 + p.σ) * reducedDenom p q.1 q.2) - p.ε - p.c ≤ -γ)
    (hx : IsLocalForwardODESol (reducedField p) univ (x 0) τ x)
    (hle : ∀ s ∈ Icc 0 τ, ‖x s - (0, M₁)‖ ≤ r) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    |(x t).1| ≤ |(x 0).1| * Real.exp (-γ * t) := by
  have hx_dom : IsLocalForwardODESol (reducedField p) (admissibleDom p) ((x 0).1, (x 0).2) τ x :=
    ⟨hx.nonneg, Prod.eta (x 0), fun s hs ↦ (hball (x s) (hle s hs)).1,
      fun s hs ↦ hx.hasDerivWithinAt hs⟩
  rw [reducedField_monocyte_eq_exp_integral hσ.ne' hx_dom ht, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  let φ : ℝ → ℝ := fun u ↦
    p.a * p.d * (x u).1 / ((1 + p.σ) * reducedDenom p (x u).1 (x u).2) - p.ε - p.c
  have hm_cont : ContinuousOn (fun u ↦ (x u).1) (Icc 0 t) :=
    (continuous_fst.comp_continuousOn hx.continuousOn).mono (Icc_subset_Icc_right ht.2)
  have hM_cont : ContinuousOn (fun u ↦ (x u).2) (Icc 0 t) :=
    (continuous_snd.comp_continuousOn hx.continuousOn).mono (Icc_subset_Icc_right ht.2)
  have hD_cont : ContinuousOn (fun u ↦ reducedDenom p (x u).1 (x u).2) (Icc 0 t) :=
    ((continuousOn_const.add hm_cont).mul
      ((hM_cont.mul continuousOn_const).add continuousOn_const)).add
      (continuousOn_const.mul hm_cont)
  have hφ_cont : ContinuousOn φ (Icc 0 t) :=
    (((continuousOn_const.mul hm_cont).div (continuousOn_const.mul hD_cont)
      (fun u hu ↦ mul_ne_zero hσ.ne'
        (hball (x u) (hle u ⟨hu.1, hu.2.trans ht.2⟩)).1.2.2.ne')).sub
      continuousOn_const).sub continuousOn_const
  calc ∫ u in (0 : ℝ)..t, φ u
      ≤ ∫ _ in (0 : ℝ)..t, -γ :=
        intervalIntegral.integral_mono_on ht.1 (hφ_cont.intervalIntegrable_of_Icc ht.1)
          intervalIntegrable_const fun u hu ↦
          (hball (x u) (hle u ⟨hu.1, hu.2.trans ht.2⟩)).2
    _ = -γ * t := by simp [mul_comm]

/-- **Nonlinear Lyapunov stability of every boundary equilibrium `(0, M₁)`** satisfying `0 < p.f`,
`0 < M₁ * p.e + 1`, `0 < 1 + p.σ`, and `0 < p.ε + p.c`: despite the zero eigenvalue along `{0} × ℝ`,
exponential decay of `m(t)` bounds macrophage drift by `O(|m(0)|)`, keeping all nearby trajectories
uniformly close to `(0, M₁)`. -/
theorem isLyapunovStable_boundaryEquil {p : AtheroParams} {M₁ : ℝ}
    (hf : 0 < p.f) (hMe : 0 < M₁ * p.e + 1) (hσ : 0 < 1 + p.σ) (hεc : 0 < p.ε + p.c) :
    ODE.IsLyapunovStable (reducedField p) (0, M₁) := by
  refine ⟨reducedField_zero_fst p M₁, fun ε hε ↦ ?_⟩
  obtain ⟨r, K, hr, hK, hball⟩ := boundaryEquil_ball_bounds hf hMe hσ hεc
  let γ : ℝ := (p.ε + p.c) / 2
  have hγ : 0 < γ := half_pos hεc
  let R : ℝ := min (ε / 2) r
  have hR : 0 < R := lt_min (half_pos hε) hr
  have hR_lt_ε : R < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hR_le_r : R ≤ r := min_le_right _ _
  let δ : ℝ := min (R / 2) (γ * R / (4 * K))
  have hδ : 0 < δ := lt_min (half_pos hR) (div_pos (mul_pos hγ hR) (by positivity))
  refine ⟨δ, hδ, fun T hT x hx hinit t ht ↦ ?_⟩
  suffices hlt_R : ‖x t - (0, M₁)‖ < R from hlt_R.trans hR_lt_ε
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | R ≤ ‖x s - (0, M₁)‖}
  have hnorm_cont : ContinuousOn (fun s ↦ ‖x s - (0, M₁)‖) (Icc 0 t) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).comp_continuousOn
      (hx.continuousOn.mono (Icc_subset_Icc_right ht.2))
  have hbdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hτ_mem : sInf S ∈ S :=
    (hnorm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ hbdd
  set τ : ℝ := sInf S
  have hδ_lt_R : δ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1.1 fun h0 ↦ by
    have hge : R ≤ ‖x 0 - (0, M₁)‖ := by simpa [← h0] using hτ_mem.2
    linarith
  have hIco_le : ∀ s ∈ Ico 0 τ, ‖x s - (0, M₁)‖ ≤ R := fun s hs ↦ by
    by_contra hgt; push Not at hgt
    exact not_le_of_gt hs.2 (csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩, hgt.le⟩)
  have hclosed_le : IsClosed {s ∈ Icc 0 τ | ‖x s - (0, M₁)‖ ≤ R} :=
    (hnorm_cont.mono (Icc_subset_Icc_right hτ_mem.1.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hsub_le : Icc 0 τ ⊆ {s ∈ Icc 0 τ | ‖x s - (0, M₁)‖ ≤ R} :=
    calc Icc 0 τ = closure (Ico 0 τ) := (closure_Ico hτ_pos.ne).symm
      _ ⊆ {s ∈ Icc 0 τ | ‖x s - (0, M₁)‖ ≤ R} :=
        hclosed_le.closure_subset_iff.mpr fun s hs ↦ ⟨Ico_subset_Icc_self hs, hIco_le s hs⟩
  have hle_r : ∀ s ∈ Icc 0 τ, ‖x s - (0, M₁)‖ ≤ r :=
    fun s hs ↦ (hsub_le hs).2.trans hR_le_r
  have hτ_le_T : τ ≤ T := hτ_mem.1.2.trans ht.2
  have hx_τ : IsLocalForwardODESol (reducedField p) univ (x 0) τ x :=
    ⟨hτ_pos.le, hx.apply_zero, fun _ _ ↦ mem_univ _,
      fun s hs ↦ (hx.hasDerivWithinAt ⟨hs.1, hs.2.trans hτ_le_T⟩).mono
        (Icc_subset_Icc_right hτ_le_T)⟩
  have hm0_le : |(x 0).1| ≤ δ := by
    have h1 : |(x 0 - (0, M₁)).1| ≤ ‖x 0 - (0, M₁)‖ := le_max_left _ _
    simpa using h1.trans hinit.le
  have hM0_lt : |(x 0).2 - M₁| < δ := by
    have h2 : |(x 0 - (0, M₁)).2| ≤ ‖x 0 - (0, M₁)‖ := le_max_right _ _
    simpa using h2.trans_lt hinit
  have hm_decay : ∀ s ∈ Icc 0 τ, |(x s).1| ≤ δ * Real.exp (-γ * s) := fun s hs ↦
    (monocyte_exp_decay_on_Icc hσ (fun q hq ↦ ⟨(hball q hq).1, (hball q hq).2.1⟩) hx_τ hle_r
      hs).trans (mul_le_mul_of_nonneg_right hm0_le (Real.exp_pos _).le)
  let w : ℝ → ℝ := fun s ↦ -(K * δ / γ) * Real.exp (-γ * s)
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (K * δ * Real.exp (-γ * s)) s := fun s ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -γ * u) (-γ) s := by
      simpa using (hasDerivAt_id s).const_mul (-γ)
    exact (hlin.exp.const_mul (-(K * δ / γ))).congr_deriv (by field_simp [hγ.ne'])
  have hM_deriv : ∀ s ∈ Ico 0 τ,
      HasDerivWithinAt (fun u ↦ (x u).2) (reducedField2 p (x s).1 (x s).2) (Ici s) s :=
    fun s hs ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hx_τ.hasDerivWithinAt_Ici hs)
  have hf2_bound : ∀ s ∈ Ico 0 τ,
      |reducedField2 p (x s).1 (x s).2| ≤ K * δ * Real.exp (-γ * s) := fun s hs ↦ by
    have hsI : s ∈ Icc 0 τ := Ico_subset_Icc_self hs
    obtain ⟨hdom_s, -, hψ_s⟩ := hball (x s) (hle_r s hsI)
    rw [reducedField2_eq_div_reducedDenom hdom_s.1.ne' hdom_s.2.1.ne',
      show p.c * (x s).1 - p.b * (x s).2 * p.d * (x s).1 / reducedDenom p (x s).1 (x s).2 =
        (x s).1 * (p.c - p.b * (x s).2 * p.d / reducedDenom p (x s).1 (x s).2) by ring,
      abs_mul]
    calc |(x s).1| * |p.c - p.b * (x s).2 * p.d / reducedDenom p (x s).1 (x s).2|
        ≤ (δ * Real.exp (-γ * s)) * K :=
          mul_le_mul (hm_decay s hsI) hψ_s (abs_nonneg _) (by positivity)
      _ = K * δ * Real.exp (-γ * s) := by ring
  have hM_cont : ContinuousOn (fun u ↦ (x u).2) (Icc 0 τ) :=
    continuous_snd.comp_continuousOn hx_τ.continuousOn
  have hw_cont : ContinuousOn w (Icc 0 τ) := by dsimp [w]; fun_prop
  have hup := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hM_cont.sub hw_cont)
    (fun s hs ↦ (hM_deriv s hs).sub (hw_deriv s).hasDerivWithinAt)
    (fun s hs ↦ by linarith [(abs_le.mp (hf2_bound s hs)).2])
    ⟨hτ_pos.le, le_rfl⟩
  have hlo := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hM_cont.neg.sub hw_cont)
    (fun s hs ↦ ((hM_deriv s hs).neg).sub (hw_deriv s).hasDerivWithinAt)
    (fun s hs ↦ by linarith [(abs_le.mp (hf2_bound s hs)).1])
    ⟨hτ_pos.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, Pi.sub_apply, Pi.neg_apply] at hup hlo
  have hdiff_w : w τ - w 0 ≤ K * δ / γ := by
    dsimp [w]
    rw [mul_zero, Real.exp_zero, mul_one]
    have hexp_pos : 0 < Real.exp (-γ * τ) := Real.exp_pos _
    have hcoef_nn : 0 ≤ K * δ / γ := by positivity
    nlinarith
  have hKδ : K * δ / γ ≤ R / 4 := by
    have hδ2 : δ ≤ γ * R / (4 * K) := min_le_right _ _
    calc K * δ / γ ≤ K * (γ * R / (4 * K)) / γ := by gcongr
      _ = R / 4 := by field_simp [hK.ne', hγ.ne']
  have hMτ_diff : |(x τ).2 - (x 0).2| ≤ R / 4 :=
    (abs_le.mpr ⟨by linarith, by linarith⟩).trans (hdiff_w.trans hKδ)
  have hMτ_lt : |(x τ).2 - M₁| < R := by
    have htri := abs_sub_le (x τ).2 (x 0).2 M₁
    have hδ1 : δ ≤ R / 2 := min_le_left _ _
    linarith
  have hmτ_lt : |(x τ).1 - 0| < R := by
    rw [sub_zero]
    have hexp_le : Real.exp (-γ * τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 := (hm_decay τ ⟨hτ_pos.le, le_rfl⟩).trans
      (mul_le_of_le_one_right hδ.le hexp_le)
    linarith [min_le_left (R / 2) (γ * R / (4 * K)), half_lt_self hR]
  have hnorm_lt : ‖x τ - (0, M₁)‖ < R := max_lt hmτ_lt hMτ_lt
  linarith [hτ_mem.2]

/-- **Failure of local asymptotic stability at every boundary equilibrium `(0, M₁)`**: arbitrarily
close equilibria `(0, M₁ + δ / 2)` stay constant and never converge to `(0, M₁)`. -/
theorem not_isLocallyAsymptoticallyStable_boundaryEquil (p : AtheroParams) (M₁ : ℝ) :
    ¬ ODE.IsLocallyAsymptoticallyStable (reducedField p) (0, M₁) := by
  rintro ⟨_, δ, hδ, hattr⟩
  let y : ℝ → ℝ × ℝ := fun _ ↦ (0, M₁ + δ / 2)
  have hy_sol : IsGlobalForwardODESol (reducedField p) univ (y 0) y :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
      change HasDerivWithinAt (fun _ ↦ (0, M₁ + δ / 2))
        (reducedField p (0, M₁ + δ / 2)) (Ici 0) t
      rw [reducedField_zero_fst]
      exact hasDerivWithinAt_const t (Ici 0) (0, M₁ + δ / 2)⟩
  have hy_init : ‖y 0 - (0, M₁)‖ < δ := by
    change max |(0 : ℝ) - 0| |(M₁ + δ / 2) - M₁| < δ
    rw [sub_self, abs_zero, add_sub_cancel_left, abs_of_pos (half_pos hδ),
      max_eq_right (half_pos hδ).le]
    exact half_lt_self hδ
  have hlim := hattr y hy_sol hy_init
  have heq : ((0 : ℝ), M₁ + δ / 2) = (0, M₁) := tendsto_nhds_unique tendsto_const_nhds hlim
  have h2 := (Prod.mk.inj heq).2
  linarith

/-- **Exponential convergence of monocytes `m(t) → 0` near `(0, M₁)`**: there exists `δ > 0` such
that every global forward trajectory starting within `δ` of `(0, M₁)` satisfies
`Tendsto (fun t ↦ (x t).1) atTop (𝓝 0)`. -/
theorem tendsto_monocyte_zero_near_boundaryEquil {p : AtheroParams} {M₁ : ℝ}
    (hf : 0 < p.f) (hMe : 0 < M₁ * p.e + 1) (hσ : 0 < 1 + p.σ) (hεc : 0 < p.ε + p.c) :
    ∃ δ > 0, ∀ x : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (reducedField p) univ (x 0) x → ‖x 0 - (0, M₁)‖ < δ →
      Tendsto (fun t ↦ (x t).1) atTop (𝓝 0) := by
  obtain ⟨r, _, hr, _, hball⟩ := boundaryEquil_ball_bounds hf hMe hσ hεc
  have hstab := isLyapunovStable_boundaryEquil hf hMe hσ hεc
  obtain ⟨δ, hδ, hglob⟩ := hstab.norm_lt_of_global hr
  let γ : ℝ := (p.ε + p.c) / 2
  have hγ : 0 < γ := half_pos hεc
  refine ⟨δ, hδ, fun x hx hinit ↦ ?_⟩
  have hbound : ∀ᶠ t in atTop, |(x t).1| ≤ |(x 0).1| * Real.exp (-γ * t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact monocyte_exp_decay_on_Icc hσ (fun q hq ↦ ⟨(hball q hq).1, (hball q hq).2.1⟩)
      (hx.restrict_Icc ht) (fun s hs ↦ (hglob x hx hinit s hs.1).le) ⟨ht, le_rfl⟩
  have hexp : Tendsto (fun t : ℝ ↦ |(x 0).1| * Real.exp (-γ * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(γ * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hγ)
    simpa only [mul_zero, neg_mul] using tendsto_const_nhds.mul h1
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hbound)

/-- **Concrete counterexample to boundary instability on `defaultTable1Params`**: for every
nonnegative macrophage level `M₁ ≥ 0`, `(0, M₁)` is Lyapunov stable for
`reducedField defaultTable1Params`. -/
theorem isLyapunovStable_defaultTable1_boundary {M₁ : ℝ} (hM₁ : 0 ≤ M₁) :
    ODE.IsLyapunovStable (reducedField defaultTable1Params) (0, M₁) :=
  isLyapunovStable_boundaryEquil isPositive_defaultTable1Params.f_pos
    (by simp [defaultTable1Params_e]; linarith)
    isPositive_defaultTable1Params.one_add_σ_pos
    (add_pos isPositive_defaultTable1Params.ε_pos isPositive_defaultTable1Params.c_pos)

/-- **Non-vacuity of the standing hypotheses for boundary equilibria `(0, M₁)`**: there exist
strictly positive parameters `p` and `M₁ > 0` with `(0, M₁) ∈ admissibleDom p`,
`reducedField p (0, M₁) = (0, 0)`, and `ODE.IsLyapunovStable (reducedField p) (0, M₁)`. -/
theorem theorem1_standing_hypotheses_nonvacuous :
    ∃ (p : AtheroParams) (M₁ : ℝ), p.IsPositive ∧ 0 < M₁ ∧ (0, M₁) ∈ admissibleDom p ∧
      reducedField p (0, M₁) = (0, 0) ∧ ODE.IsLyapunovStable (reducedField p) (0, M₁) :=
  ⟨defaultTable1Params, 1, isPositive_defaultTable1Params, zero_lt_one,
    nonneg_quadrant_subset_admissibleDom isPositive_defaultTable1Params ⟨le_rfl, zero_le_one⟩,
    reducedField_zero_fst _ _, isLyapunovStable_defaultTable1_boundary zero_le_one⟩

/-- **Disproof of universal boundary-equilibrium instability**: the claim that every boundary
equilibrium `(0, M₁)` (`M₁ ≥
  0`) under strictly positive parameters is Lyapunov unstable is false. -/
theorem theorem1_refuted :
    ¬ (∀ p : AtheroParams, p.IsPositive → ∀ M₁ ≥ 0,
      ¬ ODE.IsLyapunovStable (reducedField p) (0, M₁)) :=
  fun h ↦ h defaultTable1Params isPositive_defaultTable1Params 1 zero_le_one
    (isLyapunovStable_defaultTable1_boundary zero_le_one)

/-! ### 4. Interior Equilibria `(m₂, M₂)` and Sharp Routh–Hurwitz Stability -/

/-- First sufficient-stability inequality stated in the source paper for an interior equilibrium
`(m₂, M₂)` (equivalent to negativity of the `(0, 0)` Jacobian entry). -/
@[expose] def thm2Cond1 (p : AtheroParams) (m₂ M₂ : ℝ) : Prop :=
  p.d * p.a * m₂ * (2 * M₂ * p.e * p.f + M₂ * p.e * m₂ + p.d * m₂ + 2 * p.f + m₂) /
    ((M₂ * p.e * p.f + M₂ * p.e * m₂ + p.d * m₂ + p.f + m₂) ^ 2 * (1 + p.σ)) < p.ε + p.c

/-- Explicit defining formula for `thm2Cond1`. -/
theorem thm2Cond1_def (p : AtheroParams) (m₂ M₂ : ℝ) :
    thm2Cond1 p m₂ M₂ =
      (p.d * p.a * m₂ * (2 * M₂ * p.e * p.f + M₂ * p.e * m₂ + p.d * m₂ + 2 * p.f + m₂) /
        ((M₂ * p.e * p.f + M₂ * p.e * m₂ + p.d * m₂ + p.f + m₂) ^ 2 * (1 + p.σ)) < p.ε + p.c) :=
  rfl

/-- Equational unfolding of `thm2Cond1`. -/
@[simp, grind =] theorem thm2Cond1_iff {p : AtheroParams} {m₂ M₂ : ℝ} :
    thm2Cond1 p m₂ M₂ ↔
      p.d * p.a * m₂ * (2 * M₂ * p.e * p.f + M₂ * p.e * m₂ + p.d * m₂ + 2 * p.f + m₂) /
        ((M₂ * p.e * p.f + M₂ * p.e * m₂ + p.d * m₂ + p.f + m₂) ^ 2 * (1 + p.σ)) < p.ε + p.c :=
  Iff.rfl

/-- Second sufficient-stability inequality stated in the source paper for an interior equilibrium
`(m₂, M₂)` (equivalent to positivity of the `(1, 0)` Jacobian entry). -/
@[expose] def thm2Cond2 (p : AtheroParams) (m₂ M₂ : ℝ) : Prop :=
  M₂ * p.b * p.d * p.f * (M₂ * p.e + 1) /
    (p.e * (p.f + m₂) * M₂ + p.f + (p.d + 1) * m₂) ^ 2 < p.c

/-- Explicit defining formula for `thm2Cond2`. -/
theorem thm2Cond2_def (p : AtheroParams) (m₂ M₂ : ℝ) :
    thm2Cond2 p m₂ M₂ =
      (M₂ * p.b * p.d * p.f * (M₂ * p.e + 1) /
        (p.e * (p.f + m₂) * M₂ + p.f + (p.d + 1) * m₂) ^ 2 < p.c) := rfl

/-- Equational unfolding of `thm2Cond2`. -/
@[simp, grind =] theorem thm2Cond2_iff {p : AtheroParams} {m₂ M₂ : ℝ} :
    thm2Cond2 p m₂ M₂ ↔
      M₂ * p.b * p.d * p.f * (M₂ * p.e + 1) /
        (p.e * (p.f + m₂) * M₂ + p.f + (p.d + 1) * m₂) ^ 2 < p.c := Iff.rfl

/-- **Algebraic Routh–Hurwitz step off equilibrium**: whenever `p.IsPositive`, `0 < m₂`, `0 ≤ M₂`,
`thm2Cond1 p m₂ M₂`, and `thm2Cond2 p m₂ M₂`, the Jacobian `reducedJacobian p m₂ M₂` satisfies the
Hurwitz sign conditions `trace < 0` and `0 < det`. (As proved in
`not_thm2Cond1_at_pos_interior_equil` below, `thm2Cond1` fails at every positive interior
equilibrium, so the sharp non-vacuous equilibrium criterion is
`isLocallyAsymptoticallyStable_of_routhHurwitz`.) -/
theorem reducedJacobian_hurwitz_of_thm2Cond {p : AtheroParams} {m₂ M₂ : ℝ}
    (hp : p.IsPositive) (hm₂ : 0 < m₂) (hM₂ : 0 ≤ M₂)
    (hc1 : thm2Cond1 p m₂ M₂) (hc2 : thm2Cond2 p m₂ M₂) :
    (reducedJacobian p m₂ M₂).trace < 0 ∧ 0 < (reducedJacobian p m₂ M₂).det := by
  have hq : (m₂, M₂) ∈ admissibleDom p :=
    nonneg_quadrant_subset_admissibleDom hp ⟨hm₂.le, hM₂⟩
  obtain ⟨-, h01, -, h11⟩ := reducedJacobian_entries_reducedDenom p m₂ M₂
  have hJ00 : reducedJacobian p m₂ M₂ 0 0 < 0 := by
    rw [reducedJacobian_00, show p.a * p.d = p.d * p.a from mul_comm _ _]
    linarith [thm2Cond1_iff.mp hc1]
  have hJ10 : 0 < reducedJacobian p m₂ M₂ 1 0 := by
    rw [reducedJacobian_10, show p.b * M₂ = M₂ * p.b from mul_comm _ _]
    linarith [thm2Cond2_iff.mp hc2]
  have hJ01 : reducedJacobian p m₂ M₂ 0 1 < 0 := by
    rw [h01]
    have hpos : 0 < p.d * p.a * m₂ ^ 2 * p.e * (p.f + m₂) /
        ((1 + p.σ) * reducedDenom p m₂ M₂ ^ 2) :=
      div_pos (mul_pos (mul_pos (mul_pos (mul_pos hp.d_pos hp.a_pos) (sq_pos_of_pos hm₂))
        hp.e_pos) hq.1) (mul_pos hp.one_add_σ_pos (sq_pos_of_pos hq.2.2))
    linarith
  have hJ11 : reducedJacobian p m₂ M₂ 1 1 < 0 := by
    rw [h11]
    have hdm : 0 < p.d * m₂ + p.f + m₂ := by linarith [mul_pos hp.d_pos hm₂, hp.f_pos]
    have hpos : 0 < p.d * m₂ * p.b * (p.d * m₂ + p.f + m₂) / reducedDenom p m₂ M₂ ^ 2 :=
      div_pos (mul_pos (mul_pos (mul_pos hp.d_pos hm₂) hp.b_pos) hdm) (sq_pos_of_pos hq.2.2)
    linarith
  exact ⟨by rw [Matrix.trace_fin_two]; linarith, by rw [Matrix.det_fin_two]; nlinarith⟩

/-- **Non-vacuity witness for `reducedJacobian_hurwitz_of_thm2Cond`**: there exist strictly
positive parameters `p` and a strictly positive state `(m₂, M₂)` satisfying both `thm2Cond1` and
`thm2Cond2`, and hence having Hurwitz Jacobian `trace < 0 ∧ 0 < det`. -/
theorem exists_thm2Cond_off_equil :
    ∃ (p : AtheroParams) (m₂ M₂ : ℝ), p.IsPositive ∧ 0 < m₂ ∧ 0 < M₂ ∧
      thm2Cond1 p m₂ M₂ ∧ thm2Cond2 p m₂ M₂ ∧
      (reducedJacobian p m₂ M₂).trace < 0 ∧ 0 < (reducedJacobian p m₂ M₂).det := by
  let p : AtheroParams := ⟨1, 1, 10, 1, 1, 1, 10, 1⟩
  have hp : p.IsPositive := by simp only [p, AtheroParams.isPositive_iff]; norm_num
  have hc1 : thm2Cond1 p 1 1 := by simp only [p, thm2Cond1_iff]; norm_num
  have hc2 : thm2Cond2 p 1 1 := by simp only [p, thm2Cond2_iff]; norm_num
  obtain ⟨htr, hdet⟩ := reducedJacobian_hurwitz_of_thm2Cond hp zero_lt_one zero_le_one hc1 hc2
  exact ⟨p, 1, 1, hp, zero_lt_one, zero_lt_one, hc1, hc2, htr, hdet⟩

/-- **Exact `(0, 0)` Jacobian entry at any interior equilibrium**: whenever
`(m₂, M₂) ∈ admissibleDom p` has `m₂ ≠ 0` and `reducedField p (m₂, M₂) = (0, 0)` under
`p.IsPositive`,
`reducedJacobian p m₂ M₂ 0 0 = (p.ε + p.c) * p.f * (M₂ * p.e + 1) / reducedDenom p m₂ M₂`. -/
theorem reducedJacobian_00_at_interior_equil {p : AtheroParams} {m₂ M₂ : ℝ}
    (hp : p.IsPositive) (hq : (m₂, M₂) ∈ admissibleDom p) (hm₂ : m₂ ≠ 0)
    (heq : reducedField p (m₂, M₂) = (0, 0)) :
    reducedJacobian p m₂ M₂ 0 0 =
      (p.ε + p.c) * p.f * (M₂ * p.e + 1) / reducedDenom p m₂ M₂ := by
  have hf1 : reducedField1 p m₂ M₂ = 0 := (Prod.mk.inj heq).1
  rw [reducedField1_eq_div_reducedDenom hq.1.ne' hq.2.1.ne'] at hf1
  have h1 := (mul_eq_zero.mp hf1).resolve_right hm₂
  have hσ_ne : 1 + p.σ ≠ 0 := hp.one_add_σ_pos.ne'
  have hD_ne : reducedDenom p m₂ M₂ ≠ 0 := hq.2.2.ne'
  have hadm : p.a * p.d * m₂ = (p.ε + p.c) * (1 + p.σ) * reducedDenom p m₂ M₂ := by
    have hdiv : p.a * p.d * m₂ / ((1 + p.σ) * reducedDenom p m₂ M₂) = p.ε + p.c := by linarith
    rw [div_eq_iff (mul_ne_zero hσ_ne hD_ne)] at hdiv; linarith
  obtain ⟨h00, -, -, -⟩ := reducedJacobian_entries_reducedDenom p m₂ M₂
  rw [h00, hadm]
  field_simp [hσ_ne, hD_ne]
  rw [reducedDenom_apply]
  ring

/-- **Positivity of `J 0 0` and refutation of `thm2Cond1` at every positive interior equilibrium**:
for any `p.IsPositive`, `0 < m₂`, `0 ≤ M₂`, and `reducedField p (m₂, M₂) = (0, 0)`, one has
`0 < reducedJacobian p m₂ M₂ 0 0` and `¬ thm2Cond1 p m₂ M₂`. -/
theorem not_thm2Cond1_at_pos_interior_equil {p : AtheroParams} {m₂ M₂ : ℝ}
    (hp : p.IsPositive) (hm₂ : 0 < m₂) (hM₂ : 0 ≤ M₂)
    (heq : reducedField p (m₂, M₂) = (0, 0)) :
    0 < reducedJacobian p m₂ M₂ 0 0 ∧ ¬ thm2Cond1 p m₂ M₂ := by
  have hq : (m₂, M₂) ∈ admissibleDom p :=
    nonneg_quadrant_subset_admissibleDom hp ⟨hm₂.le, hM₂⟩
  have hpos : 0 < reducedJacobian p m₂ M₂ 0 0 := by
    rw [reducedJacobian_00_at_interior_equil hp hq hm₂.ne' heq]
    exact div_pos (mul_pos (mul_pos (add_pos hp.ε_pos hp.c_pos) hp.f_pos) hq.2.1) hq.2.2
  refine ⟨hpos, fun hc1 ↦ ?_⟩
  rw [reducedJacobian_00] at hpos
  have hmul : p.a * p.d = p.d * p.a := mul_comm _ _
  rw [hmul] at hpos
  linarith [thm2Cond1_iff.mp hc1]

/-- **Exact Jacobian determinant factorization at an interior equilibrium**: at any interior
equilibrium `(m₂, M₂) ∈ admissibleDom p` (`m₂ ≠ 0`), `(reducedJacobian p m₂ M₂).det` factors both in
terms of `p.f - M₂ * p.e * m₂` and in terms of `2 * quadA p * M₂ + quadB p`. -/
theorem reducedJacobian_det_at_interior_equil {p : AtheroParams} {m₂ M₂ : ℝ}
    (hp : p.IsPositive) (hq : (m₂, M₂) ∈ admissibleDom p) (hm₂ : m₂ ≠ 0)
    (heq : reducedField p (m₂, M₂) = (0, 0)) :
    (reducedJacobian p m₂ M₂).det =
      -p.a * p.b * p.d ^ 2 * m₂ ^ 2 * (p.f - M₂ * p.e * m₂) /
        ((1 + p.σ) * reducedDenom p m₂ M₂ ^ 3) ∧
    (2 * quadA p * M₂ + quadB p) * M₂ = quadA p * M₂ ^ 2 - quadC p ∧
    quadA p * M₂ ^ 2 - quadC p = p.a * p.c * (M₂ * p.e * m₂ - p.f) ∧
    (reducedJacobian p m₂ M₂).det =
      p.b * p.d ^ 2 * m₂ ^ 2 * M₂ * (2 * quadA p * M₂ + quadB p) /
        (p.c * (1 + p.σ) * reducedDenom p m₂ M₂ ^ 3) := by
  have hσ_ne : 1 + p.σ ≠ 0 := hp.one_add_σ_pos.ne'
  have hD_ne : reducedDenom p m₂ M₂ ≠ 0 := hq.2.2.ne'
  have hc_ne : p.c ≠ 0 := hp.c_pos.ne'
  have hf1 : reducedField1 p m₂ M₂ = 0 := (Prod.mk.inj heq).1
  rw [reducedField1_eq_div_reducedDenom hq.1.ne' hq.2.1.ne'] at hf1
  have h1 := (mul_eq_zero.mp hf1).resolve_right hm₂
  have hεc_eq : p.ε + p.c = p.a * p.d * m₂ / ((1 + p.σ) * reducedDenom p m₂ M₂) := by linarith
  have hD_eq := reducedDenom_at_interior_equil hp hq hm₂ heq
  have hc_eq : p.c = p.b * p.d * M₂ / reducedDenom p m₂ M₂ := by
    rw [eq_div_iff hD_ne]
    rw [eq_div_iff hc_ne] at hD_eq
    linarith
  obtain ⟨_, h01, h10, h11⟩ := reducedJacobian_entries_reducedDenom p m₂ M₂
  have hdet1 : (reducedJacobian p m₂ M₂).det =
      -p.a * p.b * p.d ^ 2 * m₂ ^ 2 * (p.f - M₂ * p.e * m₂) /
        ((1 + p.σ) * reducedDenom p m₂ M₂ ^ 3) := by
    rw [Matrix.det_fin_two, reducedJacobian_00_at_interior_equil hp hq hm₂ heq,
      hεc_eq, h01, h10, hc_eq, h11]
    field_simp [hσ_ne, hD_ne]
    rw [reducedDenom_apply]
    ring
  have hquad : quadA p * M₂ ^ 2 + quadB p * M₂ + quadC p = 0 :=
    (((reducedField_eq_zero_iff hp hq).mp heq).resolve_left hm₂).2
  have hq1 : (2 * quadA p * M₂ + quadB p) * M₂ = quadA p * M₂ ^ 2 - quadC p := by
    linear_combination hquad
  have hratio := monocyte_ratio_at_interior_equil hp hq hm₂ heq
  have hq2 : quadA p * M₂ ^ 2 - quadC p = p.a * p.c * (M₂ * p.e * m₂ - p.f) := by
    rw [quadA_eq, quadC_apply]
    linear_combination -p.e * M₂ * hratio
  refine ⟨hdet1, hq1, hq2, ?_⟩
  rw [hdet1, show p.b * p.d ^ 2 * m₂ ^ 2 * M₂ * (2 * quadA p * M₂ + quadB p) =
      p.b * p.d ^ 2 * m₂ ^ 2 * ((2 * quadA p * M₂ + quadB p) * M₂) by ring, hq1, hq2]
  field_simp [hc_ne, hσ_ne, hD_ne]
  ring

/-- Strict positivity of `(reducedJacobian p (upperEquil p).1 (upperEquil p).2).det` whenever
`p.IsPositive`, `quadB p < 0`, and `0 < quadDisc p`. -/
theorem reducedJacobian_det_upperEquil_pos {p : AtheroParams}
    (hp : p.IsPositive) (hB : quadB p < 0) (hdisc : 0 < quadDisc p) :
    0 < (reducedJacobian p (upperEquil p).1 (upperEquil p).2).det := by
  obtain ⟨hmu, hMu, hdom, heq, _⟩ := upperEquil_pos_and_isEquil hp hB hdisc.le
  obtain ⟨-, -, -, hdet⟩ := reducedJacobian_det_at_interior_equil hp hdom hmu.ne' heq
  simp only [upperEquil_fst, upperEquil_snd] at hmu hMu ⊢
  rw [hdet]
  have hA : 0 < quadA p := quadA_pos hp
  have h2AB : 2 * quadA p * upperEquilM p + quadB p = Real.sqrt (quadDisc p) := by
    rw [upperEquilM_def]; field_simp [hA.ne']; ring
  rw [h2AB]
  exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos hp.b_pos (sq_pos_of_pos hp.d_pos))
    (sq_pos_of_pos hmu)) hMu) (Real.sqrt_pos.mpr hdisc))
    (mul_pos (mul_pos hp.c_pos hp.one_add_σ_pos) (pow_pos hdom.2.2 3))

/-- Strict negativity of `(reducedJacobian p (lowerEquil p).1 (lowerEquil p).2).det` whenever
`p.IsPositive`, `quadB p < 0`, and `0 < quadDisc p`. -/
theorem reducedJacobian_det_lowerEquil_neg {p : AtheroParams}
    (hp : p.IsPositive) (hB : quadB p < 0) (hdisc : 0 < quadDisc p) :
    (reducedJacobian p (lowerEquil p).1 (lowerEquil p).2).det < 0 := by
  obtain ⟨hml, hMl, hdom, heq, _⟩ := lowerEquil_pos_and_isEquil hp hB hdisc.le
  obtain ⟨-, -, -, hdet⟩ := reducedJacobian_det_at_interior_equil hp hdom hml.ne' heq
  simp only [lowerEquil_fst, lowerEquil_snd] at hml hMl ⊢
  rw [hdet]
  have hA : 0 < quadA p := quadA_pos hp
  have h2AB : 2 * quadA p * lowerEquilM p + quadB p = -Real.sqrt (quadDisc p) := by
    rw [lowerEquilM_def]; field_simp [hA.ne']; ring
  rw [h2AB]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (mul_pos hp.b_pos (sq_pos_of_pos hp.d_pos)) (sq_pos_of_pos hml)) hMl)
      (neg_neg_of_pos (Real.sqrt_pos.mpr hdisc)))
    (mul_pos (mul_pos hp.c_pos hp.one_add_σ_pos) (pow_pos hdom.2.2 3))

/-- **Nonlinear saddle instability of the lower interior equilibrium `lowerEquil p`** (yellow region
of the two-parameter stability plane): whenever `p.IsPositive`, `quadB p < 0`, and
`0 < quadDisc p`, `lowerEquil p` is not Lyapunov stable. -/
theorem not_isLyapunovStable_lowerEquil {p : AtheroParams}
    (hp : p.IsPositive) (hB : quadB p < 0) (hdisc : 0 < quadDisc p) :
    ¬ ODE.IsLyapunovStable (reducedField p) (lowerEquil p) := by
  obtain ⟨_, _, hdom, heq, _⟩ := lowerEquil_pos_and_isEquil hp hB hdisc.le
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg heq
    (((contDiffOn_reducedField hp.one_add_σ_pos.ne').contDiffAt
      ((isOpen_admissibleDom p).mem_nhds hdom)).of_le le_top)
    (hasFDerivAt_reducedField hp.one_add_σ_pos.ne' hdom)
    (reducedJacobian_det_lowerEquil_neg hp hB hdisc)

/-- **Sharp Routh–Hurwitz local asymptotic stability theorem**: any equilibrium
`(m₂, M₂) ∈ admissibleDom p` (`1 + p.σ ≠ 0`) with `(reducedJacobian p m₂ M₂).trace < 0` and
`0 < (reducedJacobian p m₂ M₂).det` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_of_routhHurwitz {p : AtheroParams} {m₂ M₂ : ℝ}
    (hσ : 1 + p.σ ≠ 0) (hq : (m₂, M₂) ∈ admissibleDom p)
    (heq : reducedField p (m₂, M₂) = (0, 0))
    (htr : (reducedJacobian p m₂ M₂).trace < 0)
    (hdet : 0 < (reducedJacobian p m₂ M₂).det) :
    ODE.IsLocallyAsymptoticallyStable (reducedField p) (m₂, M₂) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz heq
    (hasFDerivAt_reducedField hσ hq) htr hdet

/-- **Repelling nonlinear instability for positive trace and positive determinant** (red region of
the two-parameter stability plane): any equilibrium `(m₂, M₂) ∈ admissibleDom p` (`1 + p.σ ≠ 0`)
with `0 < (reducedJacobian p m₂ M₂).trace` and `0 < (reducedJacobian p m₂ M₂).det` is not Lyapunov
stable. -/
theorem not_isLyapunovStable_of_trace_pos_det_pos {p : AtheroParams} {m₂ M₂ : ℝ}
    (hσ : 1 + p.σ ≠ 0) (hq : (m₂, M₂) ∈ admissibleDom p)
    (heq : reducedField p (m₂, M₂) = (0, 0))
    (htr : 0 < (reducedJacobian p m₂ M₂).trace)
    (hdet : 0 < (reducedJacobian p m₂ M₂).det) :
    ¬ ODE.IsLyapunovStable (reducedField p) (m₂, M₂) :=
  ODE.not_isLyapunovStable_of_contDiffAt_trace_pos_det_pos heq
    (((contDiffOn_reducedField hσ).contDiffAt
      ((isOpen_admissibleDom p).mem_nhds hq)).of_le le_top)
    (hasFDerivAt_reducedField hσ hq) htr hdet

/-- **Sharp upper-equilibrium stability criterion**: when `p.IsPositive`, `quadB p < 0`, and
`0 < quadDisc p`, `upperEquil p` is locally asymptotically stable whenever
`(reducedJacobian p (upperEquil p).1 (upperEquil p).2).trace < 0`. -/
theorem isLocallyAsymptoticallyStable_upperEquil_of_trace_neg {p : AtheroParams}
    (hp : p.IsPositive) (hB : quadB p < 0) (hdisc : 0 < quadDisc p)
    (htr : (reducedJacobian p (upperEquil p).1 (upperEquil p).2).trace < 0) :
    ODE.IsLocallyAsymptoticallyStable (reducedField p) (upperEquil p) := by
  obtain ⟨_, _, hdom, heq, _⟩ := upperEquil_pos_and_isEquil hp hB hdisc.le
  exact isLocallyAsymptoticallyStable_of_routhHurwitz hp.one_add_σ_pos.ne' hdom heq htr
    (reducedJacobian_det_upperEquil_pos hp hB hdisc)

/-- Benchmark parameter tuple `table1Params (3 / 2) 3 1` (`b = 1.5, d = 3, e = 1`) from the
phase-plane stability series. -/
@[expose] noncomputable def fig32jParams : AtheroParams := table1Params (3 / 2) 3 1

/-- Explicit defining formula for `fig32jParams`. -/
theorem fig32jParams_def : fig32jParams = table1Params (3 / 2) 3 1 := rfl

/-- Strict positivity of all eight parameters in `fig32jParams`. -/
theorem isPositive_fig32jParams : fig32jParams.IsPositive :=
  isPositive_table1Params (by norm_num) (by norm_num) (by norm_num)

/-- **Concrete stability and erratum witness at `b = 3 / 2` (`fig32jParams`)**: `upperEquil` lies
strictly in the positive quadrant, is locally asymptotically stable under `reducedField`, and yet
violates `thm2Cond1`. -/
theorem upperEquil_fig32j_stable_and_not_thm2Cond1 :
    0 < (upperEquil fig32jParams).1 ∧
      0 < (upperEquil fig32jParams).2 ∧
      ODE.IsLocallyAsymptoticallyStable (reducedField fig32jParams) (upperEquil fig32jParams) ∧
      ¬ thm2Cond1 fig32jParams (upperEquil fig32jParams).1 (upperEquil fig32jParams).2 := by
  have hp : fig32jParams.IsPositive := isPositive_fig32jParams
  have hA : quadA fig32jParams = 9 / 50 := by norm_num [fig32jParams, quadA_def]
  have hB_eq : quadB fig32jParams = -373 / 100 := by norm_num [fig32jParams, quadB_def]
  have hB : quadB fig32jParams < 0 := by linarith
  have hdisc_eq : quadDisc fig32jParams = 138769 / 10000 := by
    norm_num [fig32jParams, quadDisc_def, quadA_def, quadB_def, quadC_def]
  have hdisc : 0 < quadDisc fig32jParams := by linarith
  obtain ⟨hm, hM, hdom, heq, _⟩ := upperEquil_pos_and_isEquil hp hB hdisc.le
  set m : ℝ := interiorMonocyte fig32jParams (upperEquilM fig32jParams)
  set M : ℝ := upperEquilM fig32jParams
  change 0 < m at hm
  change 0 < M at hM
  change (m, M) ∈ admissibleDom fig32jParams at hdom
  change reducedField fig32jParams (m, M) = (0, 0) at heq
  have hM_gt_one : 1 < M := by
    rw [show M = upperEquilM fig32jParams from rfl, upperEquilM_def, hA, hB_eq,
      lt_div_iff₀ (by norm_num)]
    have hs : 0 ≤ Real.sqrt (quadDisc fig32jParams) := Real.sqrt_nonneg _
    linarith
  have hm_eq : m = (18 / 5) * M := by
    have hrat := monocyte_ratio_at_interior_equil hp hdom hm.ne' heq
    simp only [fig32jParams_def, table1Params_a, table1Params_b, table1Params_c,
      table1Params_ε, table1Params_σ] at hrat
    linarith
  have hD_eq : reducedDenom fig32jParams m M = 90 * M := by
    rw [reducedDenom_at_interior_equil hp hdom hm.ne' heq]
    simp only [fig32jParams_def, table1Params_b, table1Params_d, table1Params_c]
    ring
  have hJ00_lt : reducedJacobian fig32jParams m M 0 0 < 1 / 750 := by
    rw [reducedJacobian_00_at_interior_equil hp hdom hm.ne' heq, hD_eq]
    simp only [fig32jParams_def, table1Params_ε, table1Params_c, table1Params_f, table1Params_e]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hJ11_lt : reducedJacobian fig32jParams m M 1 1 < -18 / 625 := by
    obtain ⟨-, -, -, h11⟩ := reducedJacobian_entries_reducedDenom fig32jParams m M
    rw [h11, hD_eq, hm_eq]
    simp only [fig32jParams_def, table1Params_d, table1Params_b, table1Params_f]
    have hden_pos : 0 < (90 * M) ^ 2 := sq_pos_of_pos (by linarith)
    have hpos : (18 / 625 : ℝ) <
        3 * (18 / 5 * M) * (3 / 2) * (3 * (18 / 5 * M) + 1 + 18 / 5 * M) / (90 * M) ^ 2 := by
      rw [lt_div_iff₀ hden_pos]
      nlinarith [sq_pos_of_pos hM]
    linarith
  have htr : (reducedJacobian fig32jParams (upperEquil fig32jParams).1
      (upperEquil fig32jParams).2).trace < 0 := by
    change (reducedJacobian fig32jParams m M).trace < 0
    rw [Matrix.trace_fin_two]
    linarith
  exact ⟨hm, hM, isLocallyAsymptoticallyStable_upperEquil_of_trace_neg hp hB hdisc htr,
    (not_thm2Cond1_at_pos_interior_equil hp hm hM.le heq).2⟩

/-- **Non-degenerate positive interior-equilibrium ODE and PDE witness at `fig32jParams`**: at
`(m, M) := upperEquil fig32jParams` and `L := qssaLDL fig32jParams m M`, the constant profile
solves the reduced 2D ODE and 1D reaction-diffusion PDE on `[-1, 1]`, while `(m, M, L, r * t)` with
`r := fig32jParams.b * L * M / (1 + L) > 0` is a strictly increasing foam-cell global solution of
the full 4D ODE. -/
theorem upperEquil_fig32j_ode_and_pde_witness :
    let m := (upperEquil fig32jParams).1
    let M := (upperEquil fig32jParams).2
    let L := qssaLDL fig32jParams m M
    let r := fig32jParams.b * L * M / (1 + L)
    0 < m ∧ 0 < M ∧ 0 < L ∧ 0 < r ∧
      IsGlobalForwardODESol (reducedField fig32jParams) (admissibleDom fig32jParams)
        (m, M) (fun _ ↦ (m, M)) ∧
      IsAtheroPDESol fig32jParams 1e-4 1e-5 (-1) 1 univ (fun _ _ ↦ m) (fun _ _ ↦ M) ∧
      IsGlobalForwardODESol (fullField4D fig32jParams) (admissibleDom4D fig32jParams)
        (m, M, L, 0) (fun t ↦ (m, M, L, r * t)) := by
  have hp : fig32jParams.IsPositive := isPositive_fig32jParams
  have hB : quadB fig32jParams < 0 := by norm_num [fig32jParams, quadB_def]
  have hdisc : 0 < quadDisc fig32jParams := by
    norm_num [fig32jParams, quadDisc_def, quadA_def, quadB_def, quadC_def]
  obtain ⟨hm, hM, hdom, heq, _⟩ := upperEquil_pos_and_isEquil hp hB hdisc.le
  dsimp only
  set m : ℝ := (upperEquil fig32jParams).1
  set M : ℝ := (upperEquil fig32jParams).2
  set L : ℝ := qssaLDL fig32jParams m M
  set r : ℝ := fig32jParams.b * L * M / (1 + L)
  have hL : 0 < L := div_pos (mul_pos hp.d_pos hm) (mul_pos hdom.1 hdom.2.1)
  have hr : 0 < r := div_pos (mul_pos (mul_pos hp.b_pos hL) hM) (by linarith)
  have h3_12 : (fullField3D fig32jParams (m, M, L)).1 = 0 ∧
      (fullField3D fig32jParams (m, M, L)).2.1 = 0 := by
    have hqssa := (reducedField_eq_fullField3D_qssa fig32jParams m M).symm.trans heq
    exact Prod.mk.inj hqssa
  have h3_3 : (fullField3D fig32jParams (m, M, L)).2.2 = 0 :=
    (fullField3D_ldl_eq_zero_iff hdom.2.1.ne').mpr rfl
  refine ⟨hm, hM, hL, hr,
    ⟨rfl, fun _ _ ↦ hdom, fun t _ ↦ by rw [heq]; exact hasDerivWithinAt_const t (Ici 0) (m, M)⟩,
    (isAtheroPDESol_const_iff (by norm_num) univ_nonempty).mpr heq,
    ⟨by simp, fun _ _ ↦ ⟨hdom.1, by linarith⟩, fun t _ ↦ ?_⟩⟩
  have h4 : fullField4D fig32jParams (m, M, L, r * t) = (0, 0, 0, r) := by
    have h3_1 := h3_12.1
    have h3_2 := h3_12.2
    rw [fullField3D_apply] at h3_1 h3_2 h3_3
    rw [fullField4D_apply]
    exact Prod.ext h3_1 (Prod.ext h3_2 (Prod.ext h3_3 rfl))
  rw [h4]
  exact (hasDerivWithinAt_const t (Ici 0) m).prodMk ((hasDerivWithinAt_const t (Ici 0) M).prodMk
    ((hasDerivWithinAt_const t (Ici 0) L).prodMk
      (by simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul r)))

end Papers.arxiv_2205_14982

end
