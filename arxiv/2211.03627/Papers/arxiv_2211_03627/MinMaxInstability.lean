module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Uriarte, David Pardo, Ignacio Muga,
   Judit Muñoz-Matute, "A Deep Double Ritz Method (D$^2$RM) for solving Partial Differential
   Equations using Neural Networks", arXiv:2211.03627 (v3), https://arxiv.org/abs/2211.03627v3, DOI:
   https://doi.org/10.1016/j.cma.2023.115892. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2211_03627.DoubleRitz

/-!
# Numerical Instability of the Min–Max Saddle-Point Approach

This module formalizes Appendix A and the limit non-uniqueness remark from Section 2.2 of Carlos
Uriarte, David Pardo, Ignacio Muga, and Judit Muñoz-Matute, *A Deep Double Ritz Method (D²RM) for
solving Partial Differential Equations using Neural Networks* (`arXiv:2211.03627v3`,
`main.tex`, line 201 and lines 1134–1171):

1. **Residual Riesz representative and unit-sphere test maximizer**: for a continuous bilinear form
   `b : U →L[ℝ] V →L[ℝ] ℝ`, continuous linear functional `l : StrongDual ℝ V`, and trial vector
   `u : U`, we define the residual Riesz representative `residualRieszRep b l u = (rieszOp V).symm
   (b u - l)` and the normalized test maximizer `testMaximizer b l u = ‖r_u‖⁻¹ • r_u`. We prove
   the defining Riesz variational and isometric identities, nonvanishing when `u ≠ pgSolution`,
   and equivalence with `(‖trialToTest b (u - u*)‖)⁻¹ • trialToTest b (u - u*)`.
2. **Unique attainment away from `u*` and limit non-uniqueness at `u*`**: whenever `b u ≠ l` (in
   particular whenever `u ≠ pgSolution b hγ hnd l`), `testMaximizer b l u` is the unique element of
   `Metric.sphere (0 : V) 1` attaining `saddleJ b l u w = ‖b u - l‖` (equivalently
   `sSup ((saddleJ b l u) '' Metric.sphere 0 1)`, or
   `IsMaxOn (saddleJ b l u) (Metric.sphere 0 1) w`), proved via Cauchy–Schwarz equality
   (`inner_eq_norm_mul_iff_real`). At `u* = pgSolution b hγ hnd l`,
   the residual vanishes, `testMaximizer b l u* = 0 ∉ Metric.sphere (0 : V) 1`, every unit vector
   maximizes `saddleJ b l u*` on the unit sphere, and when `[Nontrivial V]` there exist at least
   two distinct unit-sphere maximizers (`v` and `-v`).
3. **Failure of Lipschitz continuity around `u*` and sharpness of `[Nontrivial U]`**: using the
   antipodal reflection `u₂ = 2 • u* - u₁` (which gives `testMaximizer b l u₂ = -testMaximizer b l
   u₁` and `‖testMaximizer b l u₁ - testMaximizer b l u₂‖ = 2` whenever `u₁ ≠ u*`), we prove under
   `[Nontrivial U]` that `testMaximizer b l` fails every Lipschitz bound both globally on
   `{u | u ≠ u*}` and locally on every punctured ball `Metric.ball u* δ \ {u*}` (`δ > 0`). We also
   exhibit a `PUnit` Hilbert witness satisfying `SatisfiesInfSupWith 1` and `IsAdjointNondegenerate`
   where `{u | u ≠ u*} = ∅` and the Lipschitz bound holds vacuously for `C = 1`.
4. **Domain-authentic non-vacuity witness**: we instantiate both results on
   `ContinuousLinearMap.indefiniteInfSupWitness` and `witnessTarget` on
   `EuclideanSpace ℝ (Fin 2)`, computing `testMaximizer` explicitly and exhibiting the unit-sphere
   jump `‖J (witnessSolution + r • e₀) - J (witnessSolution - r • e₀)‖ = 2` against `2 * r`.

## Main declarations

- **Residual Riesz representative & test maximizer**: `residualRieszRep`,
  `residualRieszRep_def`, `residualRieszRep_inner`,
  `residualRieszRep_inner_eq_saddleJ`, `norm_residualRieszRep`,
  `residualRieszRep_eq_zero_iff`, `nontrivial_of_apply_ne`,
  `norm_residualRieszRep_eq_sSup_sphere`,
  `isGreatest_sphere_saddleJ_norm_residualRieszRep`,
  `sSup_sphere_saddleJ_of_apply_ne`, `isGreatest_sphere_saddleJ_of_apply_ne`,
  `residualRieszRep_reflect_of_apply_eq`, `testMaximizer`,
  `testMaximizer_def`, `testMaximizer_eq_smul_rieszOp_symm`,
  `testMaximizer_eq_zero_of_apply_eq`, `norm_testMaximizer_eq_one`,
  `testMaximizer_mem_sphere`, `saddleJ_testMaximizer`.
- **Unique attainment & trial-to-test formula**:
  `mem_sphere_and_apply_sub_eq_norm_iff`,
  `mem_sphere_and_saddleJ_eq_norm_iff`,
  `mem_sphere_and_saddleJ_eq_sSup_iff`,
  `mem_sphere_and_isMaxOn_saddleJ_iff`,
  `existsUnique_mem_sphere_saddleJ_eq_norm`,
  `existsUnique_mem_sphere_isMaxOn_saddleJ`,
  `testMaximizer_reflect_of_apply_eq`,
  `norm_testMaximizer_sub_reflect_of_apply_eq`,
  `residualRieszRep_eq_trialToTest_sub`, `testMaximizer_eq_trialToTest_sub`,
  `residualRieszRep_eq_trialToTest_sub_pgSolution`,
  `apply_ne_of_ne_pgSolution`, `residualRieszRep_ne_zero_of_ne_pgSolution`,
  `trialToTest_sub_pgSolution_ne_zero`,
  `testMaximizer_eq_trialToTest_sub_pgSolution`,
  `norm_testMaximizer_of_ne_pgSolution`,
  `testMaximizer_mem_sphere_of_ne_pgSolution`,
  `mem_sphere_and_saddleJ_eq_sSup_iff_of_ne_pgSolution`,
  `existsUnique_sphere_saddleJ_of_ne_pgSolution`,
  `testMaximizer_unique_and_eq_trialToTest`.
- **Limit non-uniqueness at `pgSolution`**:
  `apply_pgSolution_sub_eq_zero`, `testMaximizer_pgSolution_eq_zero`,
  `testMaximizer_pgSolution_not_mem_sphere`,
  `forall_mem_sphere_isMaxOn_saddleJ_pgSolution`,
  `exists_ne_sphere_maximizers_pgSolution`.
- **Non-Lipschitz continuity & `[Nontrivial U]` sharpness**:
  `reflect_sub_pgSolution`, `reflect_ne_pgSolution`,
  `trialToTest_reflect_sub_pgSolution`, `testMaximizer_reflect_pgSolution`,
  `norm_testMaximizer_sub_reflect_pgSolution`,
  `norm_sub_reflect_pgSolution`,
  `exists_mem_ball_punctured_lt_norm_sub_testMaximizer`,
  `not_lipschitzOnWith_ball_punctured_testMaximizer`,
  `not_exists_lipschitz_testMaximizer`,
  `not_exists_pos_lipschitz_testMaximizer`,
  `not_lipschitzOnWith_testMaximizer`,
  `lipschitzOnWith_testMaximizer_of_subsingleton`,
  `punit_testMaximizer_lipschitz_witness`.
- **Non-vacuity witness**:
  `trialToTest_indefiniteInfSupWitness`,
  `norm_trialToTest_indefiniteInfSupWitness`,
  `testMaximizer_witnessTarget_eq`,
  `testMaximizer_witnessTarget_add_smul_e0`,
  `testMaximizer_witnessTarget_sub_smul_e0`,
  `norm_testMaximizer_witnessTarget_jump`,
  `minMaxInstability_witness_joint`.

## Source correspondence

- `main.tex`:
  - Section 2.2 (line 201) and Appendix A (`\label{appendix}`, line 1140): limit non-uniqueness at
    `u*` (`forall_mem_sphere_isMaxOn_saddleJ_pgSolution`,
    `exists_ne_sphere_maximizers_pgSolution`,
    `testMaximizer_pgSolution_not_mem_sphere`).
  - Appendix A, Proposition 1 (`\label{appendix0}`, lines 1142–1158):
    Riesz representative properties, unique unit-sphere attainment, and `trialToTest` formula
    (`residualRieszRep_inner`, `norm_residualRieszRep_eq_sSup_sphere`,
    `mem_sphere_and_saddleJ_eq_norm_iff`,
    `testMaximizer_unique_and_eq_trialToTest`).
  - Appendix A, Proposition 2 (`\label{appendix continuity}`, lines 1160–1171): antipodal
    reflection jump and failure of global and local Lipschitz continuity around `u*`
    (`norm_testMaximizer_sub_reflect_pgSolution`,
    `exists_mem_ball_punctured_lt_norm_sub_testMaximizer`,
    `not_exists_pos_lipschitz_testMaximizer`,
    `not_lipschitzOnWith_testMaximizer`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03627

open scoped InnerProductSpace

/-! ### 1. Residual Riesz Representative and Unit-Sphere Test Maximizer -/

section ResidualRepAndMaximizer

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The Riesz representative `r_u := (rieszOp V).symm (b u - l)` in `V` of the residual
functional `b u - l : StrongDual ℝ V`. -/
def residualRieszRep (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) : V :=
  (rieszOp V).symm (b u - l)

/-- Definitional unfolding of `residualRieszRep`. -/
lemma residualRieszRep_def (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) :
    residualRieszRep b l u = (rieszOp V).symm (b u - l) := by
  rfl

/-- Variational Riesz identity `⟪residualRieszRep b l u, v⟫_ℝ = (b u - l) v` for all `v : V`. -/
@[simp, grind =]
lemma residualRieszRep_inner (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) (v : V) :
    ⟪residualRieszRep b l u, v⟫_ℝ = (b u - l) v := by rw [residualRieszRep_def, rieszOp_symm_inner]

/-- Inner-product representation of the saddle functional:
`⟪residualRieszRep b l u, v⟫_ℝ = saddleJ b l u v`. -/
theorem residualRieszRep_inner_eq_saddleJ (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U)
    (v : V) : ⟪residualRieszRep b l u, v⟫_ℝ = saddleJ b l u v := by
  rw [residualRieszRep_inner, saddleJ_def]

/-- Isometric norm equality `‖residualRieszRep b l u‖ = ‖b u - l‖`. -/
@[simp, grind =]
lemma norm_residualRieszRep (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) :
    ‖residualRieszRep b l u‖ = ‖b u - l‖ := by rw [residualRieszRep_def, norm_rieszOp_symm]

/-- Zero characterization of `residualRieszRep`: `residualRieszRep b l u = 0` if and only if
`b u = l`. -/
theorem residualRieszRep_eq_zero_iff (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) :
    residualRieszRep b l u = 0 ↔ b u = l := by
  rw [residualRieszRep_def, (rieszOp V).symm.map_eq_zero_iff, sub_eq_zero]

/-- If `b u ≠ l`, then the test space `V` is nontrivial (witnessed by `residualRieszRep b l u`). -/
theorem nontrivial_of_apply_ne {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V} {u : U}
    (hbu : b u ≠ l) : Nontrivial V :=
  ⟨⟨residualRieszRep b l u, 0, fun h ↦ hbu ((residualRieszRep_eq_zero_iff b l u).mp h)⟩⟩

/-- Combined Riesz–dual-norm–unit-sphere supremum identity on any nontrivial test Hilbert space
`V`: `‖residualRieszRep b l u‖ = ‖b u - l‖` and
`‖b u - l‖ = sSup ((saddleJ b l u) '' Metric.sphere 0 1)`. -/
theorem norm_residualRieszRep_eq_sSup_sphere [Nontrivial V] (b : U →L[ℝ] V →L[ℝ] ℝ)
    (l : StrongDual ℝ V) (u : U) :
    ‖residualRieszRep b l u‖ = ‖b u - l‖ ∧
      ‖b u - l‖ = sSup ((saddleJ b l u) '' Metric.sphere 0 1) :=
  ⟨norm_residualRieszRep b l u, (sSup_sphere_saddleJ b l u).symm⟩

/-- On any nontrivial test Hilbert space `V`, `‖residualRieszRep b l u‖` is attained as the
greatest value of `saddleJ b l u` on the unit sphere `Metric.sphere 0 1`. -/
theorem isGreatest_sphere_saddleJ_norm_residualRieszRep [Nontrivial V] (b : U →L[ℝ] V →L[ℝ] ℝ)
    (l : StrongDual ℝ V) (u : U) :
    IsGreatest ((saddleJ b l u) '' Metric.sphere 0 1) ‖residualRieszRep b l u‖ := by
  rw [norm_residualRieszRep]
  exact isGreatest_sphere_saddleJ b l u

/-- Whenever `b u ≠ l`, `sSup ((saddleJ b l u) '' Metric.sphere 0 1) = ‖b u - l‖` holds without an
explicit `[Nontrivial V]` hypothesis. -/
theorem sSup_sphere_saddleJ_of_apply_ne {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V} {u : U}
    (hbu : b u ≠ l) :
    sSup ((saddleJ b l u) '' Metric.sphere 0 1) = ‖b u - l‖ := by
  have : Nontrivial V := nontrivial_of_apply_ne hbu
  exact sSup_sphere_saddleJ b l u

/-- Whenever `b u ≠ l`, `‖b u - l‖` is the greatest value of `saddleJ b l u` on the unit sphere
`Metric.sphere 0 1`. -/
theorem isGreatest_sphere_saddleJ_of_apply_ne {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V} {u : U}
    (hbu : b u ≠ l) :
    IsGreatest ((saddleJ b l u) '' Metric.sphere 0 1) ‖b u - l‖ := by
  have : Nontrivial V := nontrivial_of_apply_ne hbu
  exact isGreatest_sphere_saddleJ b l u

/-- Reflection symmetry of `residualRieszRep` around any solution `b uStar = l`:
`residualRieszRep b l (2 • uStar - u) = -residualRieszRep b l u`. -/
theorem residualRieszRep_reflect_of_apply_eq {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    {uStar : U} (huStar : b uStar = l) (u : U) :
    residualRieszRep b l (2 • uStar - u) = -residualRieszRep b l u := by
  rw [residualRieszRep_def, residualRieszRep_def, ← map_neg]
  congr 1
  rw [map_sub, map_nsmul, huStar, two_smul]
  abel

/-- The unit-sphere test maximizer `J(u) := ‖r_u‖⁻¹ • r_u`, where `r_u = residualRieszRep b l u`.
At points with `b u = l`, this totalizes to `0 : V`. -/
def testMaximizer (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) : V :=
  (‖residualRieszRep b l u‖)⁻¹ • residualRieszRep b l u

/-- Definitional unfolding of `testMaximizer`. -/
lemma testMaximizer_def (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) :
    testMaximizer b l u = (‖residualRieszRep b l u‖)⁻¹ • residualRieszRep b l u := by
  rfl

/-- Explicit Riesz-inverse expression for `testMaximizer`:
`testMaximizer b l u = ‖(rieszOp V).symm (b u - l)‖⁻¹ • (rieszOp V).symm (b u - l)`. -/
theorem testMaximizer_eq_smul_rieszOp_symm (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) :
    testMaximizer b l u =
      (‖(rieszOp V).symm (b u - l)‖)⁻¹ • (rieszOp V).symm (b u - l) := by
  rw [testMaximizer_def, residualRieszRep_def]

/-- Whenever `b u = l`, the totalized `testMaximizer b l u` vanishes. -/
theorem testMaximizer_eq_zero_of_apply_eq {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V} {u : U}
    (hbu : b u = l) : testMaximizer b l u = 0 := by
  rw [testMaximizer_def, (residualRieszRep_eq_zero_iff b l u).mpr hbu, smul_zero]

/-- Whenever `b u ≠ l`, `testMaximizer b l u` has unit norm `1`. -/
theorem norm_testMaximizer_eq_one {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V} {u : U}
    (hbu : b u ≠ l) :
    ‖testMaximizer b l u‖ = 1 := by
  have hr_ne : residualRieszRep b l u ≠ 0 := by
    intro h0
    exact hbu ((residualRieszRep_eq_zero_iff b l u).mp h0)
  have hr_pos : 0 < ‖residualRieszRep b l u‖ := norm_pos_iff.mpr hr_ne
  rw [testMaximizer_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
    inv_mul_cancel₀ hr_pos.ne']

/-- Whenever `b u ≠ l`, `testMaximizer b l u` lies on the unit sphere `Metric.sphere (0 : V) 1`. -/
theorem testMaximizer_mem_sphere {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V} {u : U}
    (hbu : b u ≠ l) : testMaximizer b l u ∈ Metric.sphere (0 : V) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact norm_testMaximizer_eq_one hbu

/-- Evaluating `saddleJ b l u` at `testMaximizer b l u` returns `‖b u - l‖`. -/
@[grind =]
theorem saddleJ_testMaximizer (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) :
    saddleJ b l u (testMaximizer b l u) = ‖b u - l‖ := by
  by_cases hbu : b u = l
  · rw [testMaximizer_eq_zero_of_apply_eq hbu, saddleJ_def, hbu, sub_self, norm_zero, zero_apply]
  · have hr_ne : residualRieszRep b l u ≠ 0 := by
      intro h0
      exact hbu ((residualRieszRep_eq_zero_iff b l u).mp h0)
    have hr_norm_ne : ‖residualRieszRep b l u‖ ≠ 0 := norm_ne_zero_iff.mpr hr_ne
    rw [← residualRieszRep_inner_eq_saddleJ, testMaximizer_def, inner_smul_right,
      real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ hr_norm_ne, one_mul,
      norm_residualRieszRep]

/-- Unique unit-sphere attainment in dual-functional form: whenever `b u ≠ l`, a test function
`w : V` satisfies `‖w‖ = 1` and `(b u - l) w = ‖b u - l‖` if and only if
`w = testMaximizer b l u`. -/
theorem mem_sphere_and_apply_sub_eq_norm_iff {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    {u : U} (hbu : b u ≠ l) (w : V) :
    (w ∈ Metric.sphere (0 : V) 1 ∧ (b u - l) w = ‖b u - l‖) ↔ w = testMaximizer b l u := by
  constructor
  · rintro ⟨hw_sphere, hw_eq⟩
    have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sphere
    have hr_ne : residualRieszRep b l u ≠ 0 := by
      intro h0
      exact hbu ((residualRieszRep_eq_zero_iff b l u).mp h0)
    have hr_norm_ne : ‖residualRieszRep b l u‖ ≠ 0 := norm_ne_zero_iff.mpr hr_ne
    have hcs : ⟪residualRieszRep b l u, w⟫_ℝ = ‖residualRieszRep b l u‖ * ‖w‖ := by
      rw [residualRieszRep_inner, hw_eq, norm_residualRieszRep, hw_norm, mul_one]
    have halign : ‖w‖ • residualRieszRep b l u = ‖residualRieszRep b l u‖ • w :=
      (inner_eq_norm_mul_iff_real).mp hcs
    rw [hw_norm, one_smul] at halign
    calc
      w = (‖residualRieszRep b l u‖⁻¹ * ‖residualRieszRep b l u‖) • w := by
        rw [inv_mul_cancel₀ hr_norm_ne, one_smul]
      _ = ‖residualRieszRep b l u‖⁻¹ • (‖residualRieszRep b l u‖ • w) := by
        rw [mul_smul]
      _ = ‖residualRieszRep b l u‖⁻¹ • residualRieszRep b l u := by rw [← halign]
      _ = testMaximizer b l u := (testMaximizer_def b l u).symm
  · rintro rfl
    refine ⟨testMaximizer_mem_sphere hbu, ?_⟩
    rw [← saddleJ_def]
    exact saddleJ_testMaximizer b l u

/-- Unique unit-sphere attainment for `saddleJ`: whenever `b u ≠ l`, `w ∈ Metric.sphere (0 : V) 1`
and `saddleJ b l u w = ‖b u - l‖` if and only if `w = testMaximizer b l u`. -/
theorem mem_sphere_and_saddleJ_eq_norm_iff {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    {u : U} (hbu : b u ≠ l) (w : V) :
    (w ∈ Metric.sphere (0 : V) 1 ∧ saddleJ b l u w = ‖b u - l‖) ↔ w = testMaximizer b l u := by
  simpa only [saddleJ_def] using mem_sphere_and_apply_sub_eq_norm_iff hbu w

/-- Unique unit-sphere supremum attainment: whenever `b u ≠ l`, `w ∈ Metric.sphere (0 : V) 1` and
`saddleJ b l u w = sSup ((saddleJ b l u) '' Metric.sphere 0 1)` if and only if
`w = testMaximizer b l u`. -/
theorem mem_sphere_and_saddleJ_eq_sSup_iff {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    {u : U} (hbu : b u ≠ l) (w : V) :
    (w ∈ Metric.sphere (0 : V) 1 ∧
        saddleJ b l u w = sSup ((saddleJ b l u) '' Metric.sphere 0 1)) ↔
      w = testMaximizer b l u := by
  rw [sSup_sphere_saddleJ_of_apply_ne hbu]
  exact mem_sphere_and_saddleJ_eq_norm_iff hbu w

/-- Unique `IsMaxOn` characterization on the unit sphere: whenever `b u ≠ l`,
`w ∈ Metric.sphere (0 : V) 1` maximizes `saddleJ b l u` over `Metric.sphere (0 : V) 1` if and only
if `w = testMaximizer b l u`. -/
theorem mem_sphere_and_isMaxOn_saddleJ_iff {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    {u : U} (hbu : b u ≠ l) (w : V) :
    (w ∈ Metric.sphere (0 : V) 1 ∧ IsMaxOn (saddleJ b l u) (Metric.sphere (0 : V) 1) w) ↔
      w = testMaximizer b l u := by
  have hmax : IsGreatest ((saddleJ b l u) '' Metric.sphere 0 1) ‖b u - l‖ :=
    isGreatest_sphere_saddleJ_of_apply_ne hbu
  rw [← mem_sphere_and_saddleJ_eq_norm_iff hbu w]
  refine and_congr_right fun hw ↦ ?_
  constructor
  · intro hisMax
    have hle : saddleJ b l u w ≤ ‖b u - l‖ := hmax.2 ⟨w, hw, rfl⟩
    have hge : ‖b u - l‖ ≤ saddleJ b l u w := by
      rw [← saddleJ_testMaximizer b l u]
      exact hisMax (testMaximizer_mem_sphere hbu)
    exact le_antisymm hle hge
  · intro heq v hv
    rw [heq]
    exact hmax.2 ⟨v, hv, rfl⟩

/-- Existence and uniqueness of the unit-sphere maximizer attaining `saddleJ b l u w = ‖b u - l‖`
when `b u ≠ l`. -/
theorem existsUnique_mem_sphere_saddleJ_eq_norm {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    {u : U} (hbu : b u ≠ l) :
    ∃! w : V, w ∈ Metric.sphere (0 : V) 1 ∧ saddleJ b l u w = ‖b u - l‖ :=
  ⟨testMaximizer b l u, (mem_sphere_and_saddleJ_eq_norm_iff hbu _).mpr rfl,
    fun _ hw ↦ (mem_sphere_and_saddleJ_eq_norm_iff hbu _).mp hw⟩

/-- Existence and uniqueness of the unit-sphere maximizer in `IsMaxOn` form when `b u ≠ l`. -/
theorem existsUnique_mem_sphere_isMaxOn_saddleJ {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    {u : U} (hbu : b u ≠ l) :
    ∃! w : V, w ∈ Metric.sphere (0 : V) 1 ∧ IsMaxOn (saddleJ b l u) (Metric.sphere (0 : V) 1) w :=
  ⟨testMaximizer b l u, (mem_sphere_and_isMaxOn_saddleJ_iff hbu _).mpr rfl,
    fun _ hw ↦ (mem_sphere_and_isMaxOn_saddleJ_iff hbu _).mp hw⟩

/-- Antipodal reflection symmetry of `testMaximizer` around any solution `b uStar = l`:
`testMaximizer b l (2 • uStar - u) = -testMaximizer b l u`. -/
theorem testMaximizer_reflect_of_apply_eq {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    {uStar : U} (huStar : b uStar = l) (u : U) :
    testMaximizer b l (2 • uStar - u) = -testMaximizer b l u := by
  rw [testMaximizer_def, testMaximizer_def, residualRieszRep_reflect_of_apply_eq huStar u,
    norm_neg, smul_neg]

/-- Unit-sphere jump under antipodal reflection around any solution `b uStar = l`: whenever
`b u ≠ l`, `‖testMaximizer b l u - testMaximizer b l (2 • uStar - u)‖ = 2`. -/
theorem norm_testMaximizer_sub_reflect_of_apply_eq {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    {uStar : U} (huStar : b uStar = l) {u : U} (hbu : b u ≠ l) :
    ‖testMaximizer b l u - testMaximizer b l (2 • uStar - u)‖ = 2 := by
  rw [testMaximizer_reflect_of_apply_eq huStar u, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
    Real.norm_of_nonneg (by norm_num), norm_testMaximizer_eq_one hbu, mul_one]

end ResidualRepAndMaximizer

/-! ### 2. Trial-to-Test Representation and Hilbert-Space Proposition 1 -/

section TrialToTestMaximizer

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Identification of `residualRieszRep b l u` with `trialToTest b (u - uStar)` whenever
`b uStar = l`. -/
theorem residualRieszRep_eq_trialToTest_sub {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    {uStar : U} (huStar : b uStar = l) (u : U) :
    residualRieszRep b l u = trialToTest b (u - uStar) := by
  rw [residualRieszRep_def, trialToTest_sub_eq_rieszOp_symm_residual huStar u]

/-- Formula expressing `testMaximizer b l u` in terms of `trialToTest b (u - uStar)` whenever
`b uStar = l`: `testMaximizer b l u = ‖trialToTest b (u - uStar)‖⁻¹ • trialToTest b (u - uStar)`. -/
theorem testMaximizer_eq_trialToTest_sub {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    {uStar : U} (huStar : b uStar = l) (u : U) :
    testMaximizer b l u = (‖trialToTest b (u - uStar)‖)⁻¹ • trialToTest b (u - uStar) := by
  rw [testMaximizer_def, residualRieszRep_eq_trialToTest_sub huStar u]

end TrialToTestMaximizer

section PropositionOneHilbert

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Error–residual Riesz representation for `residualRieszRep` at `pgSolution b hγ hnd l`:
`residualRieszRep b l u = trialToTest b (u - pgSolution b hγ hnd l)`. -/
theorem residualRieszRep_eq_trialToTest_sub_pgSolution (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) (u : U) :
    residualRieszRep b l u = trialToTest b (u - pgSolution b hγ hnd l) :=
  residualRieszRep_eq_trialToTest_sub (apply_pgSolution b hγ hnd l) u

/-- Whenever `u ≠ pgSolution b hγ hnd l`, the residual `b u - l` is nonzero (i.e., `b u ≠ l`). -/
theorem apply_ne_of_ne_pgSolution {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} (hu : u ≠ pgSolution b hγ hnd l) : b u ≠ l :=
  fun hbu ↦ hu ((apply_eq_iff_eq_pgSolution hγ hnd).mp hbu)

/-- Whenever `u ≠ pgSolution b hγ hnd l`, `residualRieszRep b l u ≠ 0`. -/
theorem residualRieszRep_ne_zero_of_ne_pgSolution {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} (hu : u ≠ pgSolution b hγ hnd l) :
    residualRieszRep b l u ≠ 0 :=
  fun hr0 ↦ apply_ne_of_ne_pgSolution hγ hnd hu ((residualRieszRep_eq_zero_iff b l u).mp hr0)

/-- Whenever `u ≠ pgSolution b hγ hnd l`, `trialToTest b (u - pgSolution b hγ hnd l) ≠ 0`. -/
theorem trialToTest_sub_pgSolution_ne_zero {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} (hu : u ≠ pgSolution b hγ hnd l) :
    trialToTest b (u - pgSolution b hγ hnd l) ≠ 0 := by
  rw [← residualRieszRep_eq_trialToTest_sub_pgSolution b hγ hnd l u]
  exact residualRieszRep_ne_zero_of_ne_pgSolution hγ hnd hu

/-- Representation of `testMaximizer b l u` in terms of `trialToTest b` and
`pgSolution b hγ hnd l`. -/
theorem testMaximizer_eq_trialToTest_sub_pgSolution (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) (u : U) :
    testMaximizer b l u =
      (‖trialToTest b (u - pgSolution b hγ hnd l)‖)⁻¹ •
        trialToTest b (u - pgSolution b hγ hnd l) :=
  testMaximizer_eq_trialToTest_sub (apply_pgSolution b hγ hnd l) u

/-- Whenever `u ≠ pgSolution b hγ hnd l`, `‖testMaximizer b l u‖ = 1`. -/
theorem norm_testMaximizer_of_ne_pgSolution {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} (hu : u ≠ pgSolution b hγ hnd l) :
    ‖testMaximizer b l u‖ = 1 :=
  norm_testMaximizer_eq_one (apply_ne_of_ne_pgSolution hγ hnd hu)

/-- Whenever `u ≠ pgSolution b hγ hnd l`, `testMaximizer b l u ∈ Metric.sphere (0 : V) 1`. -/
theorem testMaximizer_mem_sphere_of_ne_pgSolution {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} (hu : u ≠ pgSolution b hγ hnd l) :
    testMaximizer b l u ∈ Metric.sphere (0 : V) 1 :=
  testMaximizer_mem_sphere (apply_ne_of_ne_pgSolution hγ hnd hu)

/-- Characterization of unit-sphere maximizers of `saddleJ b l u` at `u ≠ pgSolution b hγ hnd l`:
`w ∈ Metric.sphere (0 : V) 1 ∧ saddleJ b l u w = sSup ((saddleJ b l u) '' Metric.sphere 0 1)` if
and only if `w = testMaximizer b l u`. -/
theorem mem_sphere_and_saddleJ_eq_sSup_iff_of_ne_pgSolution {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} (hu : u ≠ pgSolution b hγ hnd l) (w : V) :
    (w ∈ Metric.sphere (0 : V) 1 ∧
        saddleJ b l u w = sSup ((saddleJ b l u) '' Metric.sphere 0 1)) ↔
      w = testMaximizer b l u :=
  mem_sphere_and_saddleJ_eq_sSup_iff (apply_ne_of_ne_pgSolution hγ hnd hu) w

/-- Existence and uniqueness of the unit-sphere maximizer of `saddleJ b l u` whenever
`u ≠ pgSolution b hγ hnd l`. -/
theorem existsUnique_sphere_saddleJ_of_ne_pgSolution {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} (hu : u ≠ pgSolution b hγ hnd l) :
    ∃! w : V, w ∈ Metric.sphere (0 : V) 1 ∧ saddleJ b l u w = ‖b u - l‖ :=
  existsUnique_mem_sphere_saddleJ_eq_norm (apply_ne_of_ne_pgSolution hγ hnd hu)

/-- Combined uniqueness and trial-to-test formula for the unit-sphere test maximizer away from
`u* = pgSolution b hγ hnd l`: `trialToTest b (u - u*) ≠ 0`, `testMaximizer b l u` is the unique
unit-sphere maximizer of `saddleJ b l u`, and
`testMaximizer b l u = ‖trialToTest b (u - u*)‖⁻¹ • trialToTest b (u - u*)`. -/
theorem testMaximizer_unique_and_eq_trialToTest {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} (hu : u ≠ pgSolution b hγ hnd l) :
    (∃! w : V, w ∈ Metric.sphere (0 : V) 1 ∧
        IsMaxOn (saddleJ b l u) (Metric.sphere (0 : V) 1) w) ∧
      (∀ w : V, (w ∈ Metric.sphere (0 : V) 1 ∧
          saddleJ b l u w = sSup ((saddleJ b l u) '' Metric.sphere 0 1)) ↔
        w = testMaximizer b l u) ∧
      trialToTest b (u - pgSolution b hγ hnd l) ≠ 0 ∧
      testMaximizer b l u =
        (‖trialToTest b (u - pgSolution b hγ hnd l)‖)⁻¹ •
          trialToTest b (u - pgSolution b hγ hnd l) :=
  ⟨existsUnique_mem_sphere_isMaxOn_saddleJ (apply_ne_of_ne_pgSolution hγ hnd hu),
    mem_sphere_and_saddleJ_eq_sSup_iff_of_ne_pgSolution hγ hnd hu,
    trialToTest_sub_pgSolution_ne_zero hγ hnd hu,
    testMaximizer_eq_trialToTest_sub_pgSolution b hγ hnd l u⟩

/-! ### 3. Limit Non-Uniqueness at `u*` -/

/-- At `u* = pgSolution b hγ hnd l`, the residual operator `b u* - l` vanishes. -/
theorem apply_pgSolution_sub_eq_zero (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    b (pgSolution b hγ hnd l) - l = 0 := by
  rw [apply_pgSolution, sub_self]

/-- At `u* = pgSolution b hγ hnd l`, the totalized `testMaximizer b l u*` equals `0`. -/
theorem testMaximizer_pgSolution_eq_zero (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    testMaximizer b l (pgSolution b hγ hnd l) = 0 :=
  testMaximizer_eq_zero_of_apply_eq (apply_pgSolution b hγ hnd l)

/-- At `u* = pgSolution b hγ hnd l`, the totalized `testMaximizer b l u*` is not on the unit
sphere `Metric.sphere (0 : V) 1`. -/
theorem testMaximizer_pgSolution_not_mem_sphere (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    testMaximizer b l (pgSolution b hγ hnd l) ∉ Metric.sphere (0 : V) 1 := by
  rw [testMaximizer_pgSolution_eq_zero, mem_sphere_zero_iff_norm, norm_zero]
  exact zero_ne_one

/-- Limit degeneracy on a nontrivial test space `V`: at `u* = pgSolution b hγ hnd l`, every unit
vector `v ∈ Metric.sphere (0 : V) 1` attains `saddleJ b l u* v = 0`, matches the unit-sphere
supremum, and maximizes `saddleJ b l u*` over `Metric.sphere (0 : V) 1`. -/
theorem forall_mem_sphere_isMaxOn_saddleJ_pgSolution [Nontrivial V] (b : U →L[ℝ] V →L[ℝ] ℝ)
    {γ : ℝ} (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) :
    ∀ v ∈ Metric.sphere (0 : V) 1,
      saddleJ b l (pgSolution b hγ hnd l) v = 0 ∧
        saddleJ b l (pgSolution b hγ hnd l) v =
          sSup ((saddleJ b l (pgSolution b hγ hnd l)) '' Metric.sphere 0 1) ∧
        IsMaxOn (saddleJ b l (pgSolution b hγ hnd l)) (Metric.sphere (0 : V) 1) v := by
  intro v _
  have hval : saddleJ b l (pgSolution b hγ hnd l) v = 0 := saddleJ_pgSolution b hγ hnd l v
  have hsup :
      sSup ((saddleJ b l (pgSolution b hγ hnd l)) '' Metric.sphere 0 1) = 0 :=
    sSup_sphere_saddleJ_pgSolution b hγ hnd l
  refine ⟨hval, hval.trans hsup.symm, fun w _ ↦ ?_⟩
  change saddleJ b l (pgSolution b hγ hnd l) w ≤ saddleJ b l (pgSolution b hγ hnd l) v
  rw [saddleJ_pgSolution b hγ hnd l w, hval]

/-- Non-uniqueness in the limit on any nontrivial test Hilbert space `V`: at
`u* = pgSolution b hγ hnd l`, there exist at least two distinct unit-sphere maximizers (`v` and
`-v`) of `saddleJ b l u*`. -/
theorem exists_ne_sphere_maximizers_pgSolution [Nontrivial V] (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧
      v₁ ∈ Metric.sphere (0 : V) 1 ∧ v₂ ∈ Metric.sphere (0 : V) 1 ∧
      saddleJ b l (pgSolution b hγ hnd l) v₁ =
        sSup ((saddleJ b l (pgSolution b hγ hnd l)) '' Metric.sphere 0 1) ∧
      saddleJ b l (pgSolution b hγ hnd l) v₂ =
        sSup ((saddleJ b l (pgSolution b hγ hnd l)) '' Metric.sphere 0 1) ∧
      IsMaxOn (saddleJ b l (pgSolution b hγ hnd l)) (Metric.sphere (0 : V) 1) v₁ ∧
      IsMaxOn (saddleJ b l (pgSolution b hγ hnd l)) (Metric.sphere (0 : V) 1) v₂ := by
  obtain ⟨v, hv⟩ :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one : (Metric.sphere (0 : V) 1).Nonempty)
  have hv_neg : -v ∈ Metric.sphere (0 : V) 1 := by
    simpa only [mem_sphere_zero_iff_norm, norm_neg] using hv
  have hne : v ≠ -v := by
    intro heq
    have h2 : (2 : ℝ) • v = 0 := by
      calc
        (2 : ℝ) • v = v + v := two_smul ℝ v
        _ = v + -v := by nth_rw 2 [heq]
        _ = 0 := add_neg_cancel v
    have hnorm0 : ‖(2 : ℝ) • v‖ = 0 := by rw [h2, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp hv,
      mul_one] at hnorm0
    norm_num at hnorm0
  have h1 := forall_mem_sphere_isMaxOn_saddleJ_pgSolution b hγ hnd l v hv
  have h2 := forall_mem_sphere_isMaxOn_saddleJ_pgSolution b hγ hnd l (-v) hv_neg
  exact ⟨v, -v, hne, hv, hv_neg, h1.2.1, h2.2.1, h1.2.2, h2.2.2⟩

end PropositionOneHilbert

/-! ### 4. Non-Lipschitz Continuity Around `u*` and Sharpness of `[Nontrivial U]` -/

section PropositionTwoHilbert

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Displacement identity for the antipodal reflection `u₂ = 2 • u* - u₁` around
`u* = pgSolution b hγ hnd l`: `u₂ - u* = -(u₁ - u*)`. -/
theorem reflect_sub_pgSolution (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (u : U) :
    2 • pgSolution b hγ hnd l - u - pgSolution b hγ hnd l = -(u - pgSolution b hγ hnd l) := by
  rw [two_smul]
  abel

/-- Antipodal reflection preserves punctured trial domain membership: if
`u ≠ pgSolution b hγ hnd l`, then `2 • pgSolution b hγ hnd l - u ≠ pgSolution b hγ hnd l`. -/
theorem reflect_ne_pgSolution {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} (hu : u ≠ pgSolution b hγ hnd l) :
    2 • pgSolution b hγ hnd l - u ≠ pgSolution b hγ hnd l := by
  intro hrefl
  apply hu
  have hdiff : 2 • pgSolution b hγ hnd l - u - pgSolution b hγ hnd l = 0 := sub_eq_zero.mpr hrefl
  rw [reflect_sub_pgSolution] at hdiff
  exact sub_eq_zero.mp (neg_eq_zero.mp hdiff)

/-- Optimal test antisymmetry under antipodal reflection around `u* = pgSolution b hγ hnd l`:
`trialToTest b (2 • u* - u - u*) = -trialToTest b (u - u*)`. -/
theorem trialToTest_reflect_sub_pgSolution (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (u : U) :
    trialToTest b (2 • pgSolution b hγ hnd l - u - pgSolution b hγ hnd l) =
      -trialToTest b (u - pgSolution b hγ hnd l) := by
  rw [reflect_sub_pgSolution, map_neg]

/-- Antisymmetry of `testMaximizer b l` under antipodal reflection around
`u* = pgSolution b hγ hnd l`: `testMaximizer b l (2 • u* - u) = -testMaximizer b l u`. -/
theorem testMaximizer_reflect_pgSolution (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (u : U) :
    testMaximizer b l (2 • pgSolution b hγ hnd l - u) = -testMaximizer b l u :=
  testMaximizer_reflect_of_apply_eq (apply_pgSolution b hγ hnd l) u

/-- Constant unit-sphere jump `‖testMaximizer b l u - testMaximizer b l (2 • u* - u)‖ = 2` for
every `u ≠ pgSolution b hγ hnd l`. -/
theorem norm_testMaximizer_sub_reflect_pgSolution {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} (hu : u ≠ pgSolution b hγ hnd l) :
    ‖testMaximizer b l u - testMaximizer b l (2 • pgSolution b hγ hnd l - u)‖ = 2 :=
  norm_testMaximizer_sub_reflect_of_apply_eq (apply_pgSolution b hγ hnd l)
    (apply_ne_of_ne_pgSolution hγ hnd hu)

/-- Trial-space distance between `u` and its antipodal reflection `2 • u* - u` around
`u* = pgSolution b hγ hnd l`: `‖u - (2 • u* - u)‖ = 2 * ‖u - u*‖`. -/
theorem norm_sub_reflect_pgSolution (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (u : U) :
    ‖u - (2 • pgSolution b hγ hnd l - u)‖ = 2 * ‖u - pgSolution b hγ hnd l‖ := by
  have hsub : u - (2 • pgSolution b hγ hnd l - u) = (2 : ℝ) • (u - pgSolution b hγ hnd l) := by
    rw [two_smul, two_smul]
    abel
  rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- Local failure of every Lipschitz constant on every punctured neighborhood of
`u* = pgSolution b hγ hnd l`: when `[Nontrivial U]`, for every `δ > 0` and every `C : ℝ` there
exist `u₁, u₂ ∈ Metric.ball u* δ \ {u*}` with
`C * ‖u₁ - u₂‖ < ‖testMaximizer b l u₁ - testMaximizer b l u₂‖`. -/
theorem exists_mem_ball_punctured_lt_norm_sub_testMaximizer [Nontrivial U]
    (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ} (hγ : b.SatisfiesInfSupWith γ)
    (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∃ u₁ ∈ Metric.ball (pgSolution b hγ hnd l) δ \ {pgSolution b hγ hnd l},
      ∃ u₂ ∈ Metric.ball (pgSolution b hγ hnd l) δ \ {pgSolution b hγ hnd l},
        C * ‖u₁ - u₂‖ < ‖testMaximizer b l u₁ - testMaximizer b l u₂‖ := by
  let uStar : U := pgSolution b hγ hnd l
  obtain ⟨e, he⟩ := exists_ne (0 : U)
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let r : ℝ := min (δ / (2 * ‖e‖)) (1 / (2 * M * ‖e‖))
  have hr_pos : 0 < r :=
    lt_min (div_pos hδ (by positivity)) (div_pos zero_lt_one (by positivity))
  let u₁ : U := uStar + r • e
  let u₂ : U := 2 • uStar - u₁
  have hu₁_norm : ‖u₁ - uStar‖ = r * ‖e‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le]
  have hu₁_ne : u₁ ≠ uStar := sub_ne_zero.mp (norm_pos_iff.mp (by rw [hu₁_norm]; positivity))
  have hr_le_delta : r * ‖e‖ ≤ δ / 2 := by
    calc r * ‖e‖ ≤ (δ / (2 * ‖e‖)) * ‖e‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) he_pos.le
      _ = δ / 2 := by field_simp [he_pos.ne']
  have hu₁_dist_lt : dist u₁ uStar < δ := by rw [dist_eq_norm, hu₁_norm]; linarith
  have hu₁_mem : u₁ ∈ Metric.ball uStar δ \ {uStar} := ⟨hu₁_dist_lt, hu₁_ne⟩
  have hu₂_ne : u₂ ≠ uStar := reflect_ne_pgSolution hγ hnd hu₁_ne
  have hu₂_dist_lt : dist u₂ uStar < δ := by
    rw [dist_eq_norm, reflect_sub_pgSolution, norm_neg, ← dist_eq_norm]
    exact hu₁_dist_lt
  have hu₂_mem : u₂ ∈ Metric.ball uStar δ \ {uStar} := ⟨hu₂_dist_lt, hu₂_ne⟩
  have hjump : ‖testMaximizer b l u₁ - testMaximizer b l u₂‖ = 2 :=
    norm_testMaximizer_sub_reflect_pgSolution hγ hnd hu₁_ne
  have hdist : ‖u₁ - u₂‖ = 2 * (r * ‖e‖) := by rw [norm_sub_reflect_pgSolution, hu₁_norm]
  have hr_le_M : r * ‖e‖ ≤ 1 / (2 * M) := by
    calc r * ‖e‖ ≤ (1 / (2 * M * ‖e‖)) * ‖e‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) he_pos.le
      _ = 1 / (2 * M) := by field_simp [hM_pos.ne', he_pos.ne']
  have hbound : C * ‖u₁ - u₂‖ ≤ 1 := by
    calc C * ‖u₁ - u₂‖ ≤ M * ‖u₁ - u₂‖ :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _)
      _ = 2 * M * (r * ‖e‖) := by rw [hdist]; ring
      _ ≤ 2 * M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hr_le_M (by positivity)
      _ = 1 := by field_simp [hM_pos.ne']
  refine ⟨u₁, hu₁_mem, u₂, hu₂_mem, ?_⟩
  rw [hjump]
  linarith

/-- On any nontrivial real Hilbert trial space `U`, `testMaximizer b l` is not `LipschitzOnWith C`
on any punctured ball `Metric.ball (pgSolution b hγ hnd l) δ \ {pgSolution b hγ hnd l}` (`δ > 0`)
for any `C : NNReal`. -/
theorem not_lipschitzOnWith_ball_punctured_testMaximizer [Nontrivial U]
    (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ} (hγ : b.SatisfiesInfSupWith γ)
    (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) {δ : ℝ} (hδ : 0 < δ) (C : NNReal) :
    ¬ LipschitzOnWith C (testMaximizer b l)
      (Metric.ball (pgSolution b hγ hnd l) δ \ {pgSolution b hγ hnd l}) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro hLip
  obtain ⟨u₁, hu₁, u₂, hu₂, hlt⟩ :=
    exists_mem_ball_punctured_lt_norm_sub_testMaximizer b hγ hnd l hδ (C : ℝ)
  exact (not_lt_of_ge (hLip hu₁ hu₂)) hlt

/-- Global failure of Lipschitz continuity on `U \ {pgSolution b hγ hnd l}` for any real
constant `C : ℝ` when `[Nontrivial U]`. -/
theorem not_exists_lipschitz_testMaximizer [Nontrivial U] (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    ¬ ∃ C : ℝ, ∀ u₁ u₂ : U,
      u₁ ≠ pgSolution b hγ hnd l → u₂ ≠ pgSolution b hγ hnd l →
        ‖testMaximizer b l u₁ - testMaximizer b l u₂‖ ≤ C * ‖u₁ - u₂‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, hlt⟩ :=
    exists_mem_ball_punctured_lt_norm_sub_testMaximizer b hγ hnd l zero_lt_one C
  exact (not_lt_of_ge (hC u₁ u₂ hu₁.2 hu₂.2)) hlt

/-- Global failure of Lipschitz continuity with a positive constant `C > 0` on
`U \ {pgSolution b hγ hnd l}` when `[Nontrivial U]`. -/
theorem not_exists_pos_lipschitz_testMaximizer [Nontrivial U] (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ u₁ u₂ : U,
      u₁ ≠ pgSolution b hγ hnd l → u₂ ≠ pgSolution b hγ hnd l →
        ‖testMaximizer b l u₁ - testMaximizer b l u₂‖ ≤ C * ‖u₁ - u₂‖ := by
  rintro ⟨C, -, hC⟩
  exact not_exists_lipschitz_testMaximizer b hγ hnd l ⟨C, hC⟩

/-- When `[Nontrivial U]`, `testMaximizer b l` is not `LipschitzOnWith C` on
`{u : U | u ≠ pgSolution b hγ hnd l}` for any `C : NNReal`. -/
theorem not_lipschitzOnWith_testMaximizer [Nontrivial U] (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (C : NNReal) :
    ¬ LipschitzOnWith C (testMaximizer b l) {u : U | u ≠ pgSolution b hγ hnd l} := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro hLip
  obtain ⟨u₁, hu₁, u₂, hu₂, hlt⟩ :=
    exists_mem_ball_punctured_lt_norm_sub_testMaximizer b hγ hnd l zero_lt_one (C : ℝ)
  exact (not_lt_of_ge (hLip hu₁.2 hu₂.2)) hlt

end PropositionTwoHilbert

section NontrivialSharpness

/-- When the trial Hilbert space `U` is a subsingleton, `{u : U | u ≠ pgSolution b hγ hnd l}` is
empty, so `testMaximizer b l` is vacuously `LipschitzOnWith C` on `{u : U | u ≠ u*}` for every
`C : NNReal`. -/
theorem lipschitzOnWith_testMaximizer_of_subsingleton {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [Subsingleton U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (C : NNReal) :
    LipschitzOnWith C (testMaximizer b l) {u : U | u ≠ pgSolution b hγ hnd l} := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro u₁ hu₁
  exact False.elim (hu₁ (Subsingleton.elim u₁ (pgSolution b hγ hnd l)))

/-- Sharpness of `[Nontrivial U]`: on the subsingleton real Hilbert spaces `U = V = PUnit` with
`b = 0` and `l = 0`, both `b.SatisfiesInfSupWith 1` and `b.IsAdjointNondegenerate` hold,
`{u : PUnit | u ≠ pgSolution b hγ hnd l} = ∅`, and the Lipschitz bound holds vacuously with
`C = 1`. -/
theorem punit_testMaximizer_lipschitz_witness :
    let b : PUnit →L[ℝ] PUnit →L[ℝ] ℝ := 0
    let l : StrongDual ℝ PUnit := 0
    ∃ (hγ : b.SatisfiesInfSupWith 1) (hnd : b.IsAdjointNondegenerate),
      {u : PUnit | u ≠ pgSolution b hγ hnd l} = ∅ ∧
      (∃ C : ℝ, 0 < C ∧ ∀ u₁ u₂ : PUnit,
        u₁ ≠ pgSolution b hγ hnd l → u₂ ≠ pgSolution b hγ hnd l →
          ‖testMaximizer b l u₁ - testMaximizer b l u₂‖ ≤ C * ‖u₁ - u₂‖) ∧
      LipschitzOnWith 1 (testMaximizer b l) {u : PUnit | u ≠ pgSolution b hγ hnd l} := by
  intro b l
  have hγ : b.SatisfiesInfSupWith 1 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun u ↦ ?_⟩
    simp [Subsingleton.elim u 0]
  have hnd : b.IsAdjointNondegenerate := by
    rw [ContinuousLinearMap.isAdjointNondegenerate_iff]
    intro v _
    exact Subsingleton.elim v 0
  refine ⟨hγ, hnd, ?_, ?_, lipschitzOnWith_testMaximizer_of_subsingleton b hγ hnd l 1⟩
  · ext u
    simp [Subsingleton.elim u (pgSolution b hγ hnd l)]
  · refine ⟨1, zero_lt_one, fun u₁ _ hu₁ _ ↦ ?_⟩
    exact False.elim (hu₁ (Subsingleton.elim u₁ (pgSolution b hγ hnd l)))

end NontrivialSharpness

/-! ### 5. Domain-Authentic Non-Vacuity Witness -/

section NonVacuityWitness

/-- Explicit trial-to-test map for `ContinuousLinearMap.indefiniteInfSupWitness`:
`trialToTest indefiniteInfSupWitness x = x 0 • e₀ - x 1 • e₁`. -/
theorem trialToTest_indefiniteInfSupWitness (x : EuclideanSpace ℝ (Fin 2)) :
    trialToTest ContinuousLinearMap.indefiniteInfSupWitness x =
      EuclideanSpace.single (0 : Fin 2) (x 0) - EuclideanSpace.single (1 : Fin 2) (x 1) := by
  symm
  refine eq_trialToTest_of_inner fun y ↦ ?_
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [ContinuousLinearMap.indefiniteInfSupWitness_apply, mul_comm]
  ring

/-- `trialToTest indefiniteInfSupWitness` is an isometry:
`‖trialToTest indefiniteInfSupWitness x‖ = ‖x‖`. -/
theorem norm_trialToTest_indefiniteInfSupWitness (x : EuclideanSpace ℝ (Fin 2)) :
    ‖trialToTest ContinuousLinearMap.indefiniteInfSupWitness x‖ = ‖x‖ := by
  have hsq : ‖trialToTest ContinuousLinearMap.indefiniteInfSupWitness x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [trialToTest_indefiniteInfSupWitness, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  nlinarith [norm_nonneg (trialToTest ContinuousLinearMap.indefiniteInfSupWitness x),
    norm_nonneg x, sq_nonneg (‖trialToTest ContinuousLinearMap.indefiniteInfSupWitness x‖ - ‖x‖)]

private lemma indefiniteInfSupWitness_witnessSolution :
    ContinuousLinearMap.indefiniteInfSupWitness witnessSolution = witnessTarget := by
  ext y
  simp [witnessSolution_def]

/-- Explicit formula for `testMaximizer ContinuousLinearMap.indefiniteInfSupWitness witnessTarget`
at every `u : EuclideanSpace ℝ (Fin 2)`:
`‖u - witnessSolution‖⁻¹ • ((u 0 - 1) • e₀ - (u 1 + 2) • e₁)`. -/
theorem testMaximizer_witnessTarget_eq (u : EuclideanSpace ℝ (Fin 2)) :
    testMaximizer ContinuousLinearMap.indefiniteInfSupWitness witnessTarget u =
      ‖u - witnessSolution‖⁻¹ •
        (EuclideanSpace.single (0 : Fin 2) (u 0 - 1) -
          EuclideanSpace.single (1 : Fin 2) (u 1 + 2)) := by
  rw [testMaximizer_eq_trialToTest_sub indefiniteInfSupWitness_witnessSolution u,
    norm_trialToTest_indefiniteInfSupWitness, trialToTest_indefiniteInfSupWitness]
  have h0 : (u - witnessSolution) 0 = u 0 - 1 := by
    simp [witnessSolution_def]
  have h1 : (u - witnessSolution) 1 = u 1 + 2 := by simp [witnessSolution_def]
  rw [h0, h1]

private lemma norm_witness_e0 :
    ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)),
    sq_nonneg (‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ - 1)]

/-- Evaluation of `testMaximizer` along the positive `e₀`-ray `witnessSolution + r • e₀` (`r > 0`)
equals `e₀`. -/
theorem testMaximizer_witnessTarget_add_smul_e0 {r : ℝ} (hr : 0 < r) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    testMaximizer ContinuousLinearMap.indefiniteInfSupWitness witnessTarget
        (witnessSolution + r • e₀) =
      e₀ := by
  intro e₀
  have he₀_norm : ‖e₀‖ = 1 := norm_witness_e0
  have hdiff : witnessSolution + r • e₀ - witnessSolution = r • e₀ :=
    add_sub_cancel_left witnessSolution (r • e₀)
  have hnorm : ‖witnessSolution + r • e₀ - witnessSolution‖ = r := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hr.le, he₀_norm, mul_one]
  have hcoord0 : (witnessSolution + r • e₀) 0 - 1 = r := by
    simp [e₀, witnessSolution_def]
  have hcoord1 : (witnessSolution + r • e₀) 1 + 2 = 0 := by
    simp [e₀, witnessSolution_def]
  rw [testMaximizer_witnessTarget_eq, hnorm, hcoord0, hcoord1]
  ext i
  fin_cases i
  · simp [e₀, hr.ne']
  · simp [e₀]

/-- Evaluation of `testMaximizer` along the negative `e₀`-ray `witnessSolution - r • e₀` (`r > 0`)
equals `-e₀`. -/
theorem testMaximizer_witnessTarget_sub_smul_e0 {r : ℝ} (hr : 0 < r) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    testMaximizer ContinuousLinearMap.indefiniteInfSupWitness witnessTarget
        (witnessSolution - r • e₀) =
      -e₀ := by
  intro e₀
  have hrefl :
      2 • witnessSolution - (witnessSolution + r • e₀) = witnessSolution - r • e₀ := by
    rw [two_smul]
    abel
  rw [← hrefl, testMaximizer_reflect_of_apply_eq indefiniteInfSupWitness_witnessSolution,
    testMaximizer_witnessTarget_add_smul_e0 hr]

/-- Explicit jump `‖J u₁ - J u₂‖ = 2` vs `‖u₁ - u₂‖ = 2 * r` along the antipodal points
`u₁ = witnessSolution + r • e₀` and `u₂ = witnessSolution - r • e₀` (`r > 0`). -/
theorem norm_testMaximizer_witnessTarget_jump {r : ℝ} (hr : 0 < r) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let u₁ := witnessSolution + r • e₀
    let u₂ := witnessSolution - r • e₀
    u₁ ≠ witnessSolution ∧ u₂ ≠ witnessSolution ∧ ‖u₁ - u₂‖ = 2 * r ∧
      ‖testMaximizer ContinuousLinearMap.indefiniteInfSupWitness witnessTarget u₁ -
          testMaximizer ContinuousLinearMap.indefiniteInfSupWitness witnessTarget u₂‖ =
        2 := by
  intro e₀ u₁ u₂
  have he₀_norm : ‖e₀‖ = 1 := norm_witness_e0
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he₀_norm
    exact zero_ne_one he₀_norm
  have hu₁_ne : u₁ ≠ witnessSolution := by
    intro heq
    have hzero : r • e₀ = 0 := by
      calc
        r • e₀ = u₁ - witnessSolution := (add_sub_cancel_left witnessSolution (r • e₀)).symm
        _ = 0 := sub_eq_zero.mpr heq
    rcases smul_eq_zero.mp hzero with hr0 | he0
    · exact hr.ne' hr0
    · exact he₀_ne he0
  have hu₂_ne : u₂ ≠ witnessSolution := by
    intro heq
    have hzero : r • e₀ = 0 := by
      calc
        r • e₀ = witnessSolution - u₂ := by simp [u₂]
        _ = 0 := sub_eq_zero.mpr heq.symm
    rcases smul_eq_zero.mp hzero with hr0 | he0
    · exact hr.ne' hr0
    · exact he₀_ne he0
  have hdist : ‖u₁ - u₂‖ = 2 * r := by
    have hdiff : u₁ - u₂ = (2 * r) • e₀ := by
      calc
        u₁ - u₂ = (witnessSolution + r • e₀) - (witnessSolution - r • e₀) := rfl
        _ = (2 : ℝ) • (r • e₀) := by rw [two_smul]; abel
        _ = (2 * r) • e₀ := by rw [smul_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
  have hjump :
      ‖testMaximizer ContinuousLinearMap.indefiniteInfSupWitness witnessTarget u₁ -
          testMaximizer ContinuousLinearMap.indefiniteInfSupWitness witnessTarget u₂‖ =
        2 := by
    rw [testMaximizer_witnessTarget_add_smul_e0 hr, testMaximizer_witnessTarget_sub_smul_e0 hr,
      sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  exact ⟨hu₁_ne, hu₂_ne, hdist, hjump⟩

/-- Joint domain-authentic non-vacuity verification on `EuclideanSpace ℝ (Fin 2)` with the
indefinite non-coercive form `b := ContinuousLinearMap.indefiniteInfSupWitness`, forcing
`l := witnessTarget`, and exact solution `u* := witnessSolution`, instantiating unique unit-sphere
attainment away from `u*`, limit non-uniqueness at `u*`, the antipodal jump along `u* ± r • e₀`,
and global/local non-Lipschitzness. -/
theorem minMaxInstability_witness_joint :
    let b := ContinuousLinearMap.indefiniteInfSupWitness
    let hγ := ContinuousLinearMap.indefiniteInfSupWitness_satisfiesInfSupWith
    let hnd := ContinuousLinearMap.indefiniteInfSupWitness_isAdjointNondegenerate
    let l := witnessTarget
    let uStar := witnessSolution
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    pgSolution b hγ hnd l = uStar ∧
      (∀ u : EuclideanSpace ℝ (Fin 2),
        testMaximizer b l u =
          ‖u - uStar‖⁻¹ •
            (EuclideanSpace.single (0 : Fin 2) (u 0 - 1) -
              EuclideanSpace.single (1 : Fin 2) (u 1 + 2))) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), u ≠ uStar →
        testMaximizer b l u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
          ∀ w : EuclideanSpace ℝ (Fin 2),
            (w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
                saddleJ b l u w = sSup ((saddleJ b l u) '' Metric.sphere 0 1)) ↔
              w = testMaximizer b l u) ∧
      testMaximizer b l uStar ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (∃ v₁ v₂ : EuclideanSpace ℝ (Fin 2), v₁ ≠ v₂ ∧
        v₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        v₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        IsMaxOn (saddleJ b l uStar) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) v₁ ∧
        IsMaxOn (saddleJ b l uStar) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) v₂) ∧
      (∀ r : ℝ, 0 < r →
        ‖testMaximizer b l (uStar + r • e₀) - testMaximizer b l (uStar - r • e₀)‖ = 2 ∧
          ‖(uStar + r • e₀) - (uStar - r • e₀)‖ = 2 * r) ∧
      (¬ ∃ C : ℝ, 0 < C ∧ ∀ u₁ u₂ : EuclideanSpace ℝ (Fin 2),
        u₁ ≠ uStar → u₂ ≠ uStar →
          ‖testMaximizer b l u₁ - testMaximizer b l u₂‖ ≤ C * ‖u₁ - u₂‖) ∧
      (∀ C : NNReal, ¬ LipschitzOnWith C (testMaximizer b l) {u | u ≠ uStar}) ∧
      (∀ δ : ℝ, 0 < δ → ∀ C : NNReal,
        ¬ LipschitzOnWith C (testMaximizer b l) (Metric.ball uStar δ \ {uStar})) := by
  intro b hγ hnd l uStar e₀
  have hpg : pgSolution b hγ hnd l = uStar := by
    have huStar : b uStar = l := by
      ext y
      simp [b, uStar, l, witnessSolution_def]
    exact (eq_pgSolution hγ hnd huStar).symm
  refine ⟨hpg, testMaximizer_witnessTarget_eq, fun u hu ↦ ?_, ?_, ?_, fun r hr ↦ ?_, ?_, ?_,
    fun δ hδ C ↦ ?_⟩
  · have hu' : u ≠ pgSolution b hγ hnd l := by rwa [hpg]
    exact ⟨testMaximizer_mem_sphere_of_ne_pgSolution hγ hnd hu',
      mem_sphere_and_saddleJ_eq_sSup_iff_of_ne_pgSolution hγ hnd hu'⟩
  · rw [← hpg]
    exact testMaximizer_pgSolution_not_mem_sphere b hγ hnd l
  · obtain ⟨v₁, v₂, hne, hv₁, hv₂, _, _, hmax₁, hmax₂⟩ :=
      exists_ne_sphere_maximizers_pgSolution b hγ hnd l
    rw [hpg] at hmax₁ hmax₂
    exact ⟨v₁, v₂, hne, hv₁, hv₂, hmax₁, hmax₂⟩
  · have hjump := norm_testMaximizer_witnessTarget_jump hr
    exact ⟨hjump.2.2.2, hjump.2.2.1⟩
  · simpa only [hpg] using not_exists_pos_lipschitz_testMaximizer b hγ hnd l
  · intro C
    simpa only [hpg] using not_lipschitzOnWith_testMaximizer b hγ hnd l C
  · simpa only [hpg] using not_lipschitzOnWith_ball_punctured_testMaximizer b hγ hnd l hδ C

end NonVacuityWitness

end Papers.arxiv_2211_03627

end
