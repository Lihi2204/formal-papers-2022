module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando H. C. Dias, David Rey, "Aircraft
   Conflict Resolution with Trajectory Recovery Using Mixed-Integer Programming",
   arXiv:2203.11990v1, https://arxiv.org/abs/2203.11990. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_11990.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conflict Avoidance Formulation (`arXiv:2203.11990v1`, Section 2.2)

Formalizes the planar two-aircraft and multi-aircraft conflict avoidance model of
Fernando H. C. Dias and David Rey, *Aircraft Conflict Resolution with Trajectory Recovery Using
Mixed-Integer Programming* (`arXiv:2203.11990v1`), Section 2.2:
* trigonometric angle-addition expansion of relative avoidance velocity
  (`relAvoidanceVelocity_eq_trig`) and exact tight-box characterization of `pairVelocityBox`;
* convergence line `P` (`pairConvergenceLine`), normal bisector line `N` (`pairNormalLine`) and
  their orthogonality, conflict region `pairConflictRegion`, pre-processed tangent-line
  coefficients `γ^l, φ^l, γ^u, φ^u`, and exact disjunctive half-plane separation characterization;
* binary manoeuvre-control variable `f_i ∈ {0, 1}`, linking constraints `ManoeuvreLinking` on
  `(q_i, θ_i)`, and validity of the initial-conflict cuts `f_i + f_j ≥ 1` on `P₀`;
* the mixed-integer nonlinear programming formulation (Model 1, `AvoidanceModel1Feasible`),
  objective nonnegativity, global pairwise separation soundness, intended-domain non-vacuity
  witness, and compiling counterexamples for all Section 2.2 compiled statement discrepancies.

## Main declarations

* `Papers.arxiv_2203_11990.relAvoidanceVelocity_eq_trig`,
  `Papers.arxiv_2203_11990.relAvoidanceVelocity_mem_pairVelocityBox`,
  `Papers.arxiv_2203_11990.pairVelocityBox_subset_of_admissible_mem`: trigonometric expansion
  and tight bounding-box properties of `pairVelocityBox`.
* `Papers.arxiv_2203_11990.pairConvergenceLine`,
  `Papers.arxiv_2203_11990.pairNormalLine`,
  `Papers.arxiv_2203_11990.pairConvergence_orthogonal_normal`,
  `Papers.arxiv_2203_11990.pairConflictRegion`,
  `Papers.arxiv_2203_11990.pairOpenConflictRegion`,
  `Papers.arxiv_2203_11990.pairDisjunctiveSeparated`,
  `Papers.arxiv_2203_11990.pairDisjunctiveSeparated_iff_model1_lines`,
  `Papers.arxiv_2203_11990.pairUniformlySeparated_iff_sepQuadForm_or_tMin`,
  `Papers.arxiv_2203_11990.pairUniformlySeparated_iff_disjunctive`: lines `P` and `N`, conflict
  regions, and disjunctive separation equivalences.
* `Papers.arxiv_2203_11990.ManoeuvreLinking`,
  `Papers.arxiv_2203_11990.initiallyInConflict`,
  `Papers.arxiv_2203_11990.manoeuvre_cut_valid`,
  `Papers.arxiv_2203_11990.avoidanceAircraftCost`,
  `Papers.arxiv_2203_11990.avoidanceObjective`,
  `Papers.arxiv_2203_11990.AvoidanceModel1Feasible`,
  `Papers.arxiv_2203_11990.avoidanceModel1_all_pairs_separated`: manoeuvre-control linking,
  valid initial-conflict cuts, avoidance objective, and Model 1 soundness.
* `Papers.arxiv_2203_11990.witnessTwoAircraftAvoidance`,
  `Papers.arxiv_2203_11990.counterexample_sin_cos_swap`,
  `Papers.arxiv_2203_11990.counterexample_sepcond_yj_typo`,
  `Papers.arxiv_2203_11990.counterexample_grobust_scale_factor`,
  `Papers.arxiv_2203_11990.counterexample_def1_vx_vy_swap`,
  `Papers.arxiv_2203_11990.counterexample_eq_zd_vy_typo`,
  `Papers.arxiv_2203_11990.counterexample_P0_negation_typo`,
  `Papers.arxiv_2203_11990.counterexample_model1_missing_linking`: intended-domain non-vacuity
  witness and compiled-source discrepancy counterexamples.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2203.11990v1`, Section 2.2):
* Eqs. `\eqref{eq:sepcond}`, `\eqref{trobust}`, `\eqref{grobust}`, `\eqref{eq:sepconditions}`,
  `\eqref{discriminant}`, `\eqref{robustmotion}`:
  `pairUniformlySeparated_iff_sepQuadForm_or_tMin`, plus
  `EuclideanGeometry.deriv_sepExcessPoly_eq_zero_iff`,
  `EuclideanGeometry.norm_sq_mul_sepExcessPoly_tMin`,
  `EuclideanGeometry.sepQuadForm_discriminant_x`, `EuclideanGeometry.sepQuadForm_discriminant_y`,
  `EuclideanGeometry.sepQuadForm_eq_zero_iff_coordRootLineX`, and
  `EuclideanGeometry.sepQuadForm_eq_zero_iff_coordRootLineY`.
* Eqs. `\eqref{plane}`, `\eqref{normalplane}`, Definition , Eq. `\eqref{eq:zd}`:
  `pairConvergenceLine`, `pairNormalLine`, `pairConvergence_orthogonal_normal`,
  `pairConflictRegion`, `pairOpenConflictRegion`, `pairDisjunctiveSeparated`,
  `pairDisjunctiveSeparated_iff_model1_lines`, `pairUniformlySeparated_iff_disjunctive`.
* Eqs. `\eqref{eq:fqtheta}`, `\eqref{fcons}`, `\eqref{obj}`, `\eqref{eq:v2}`, Definition
  , Model : `ManoeuvreLinking`, `initiallyInConflict`,
  `manoeuvre_cut_valid`, `relAvoidanceVelocity_eq_trig`,
  `relAvoidanceVelocity_mem_pairVelocityBox`, `pairVelocityBox_subset_of_admissible_mem`,
  `avoidanceObjective`, `AvoidanceModel1Feasible`, `avoidanceModel1_all_pairs_separated`.

## Formalization Notes

Documents and resolves six compiled statement discrepancies in Section 2.2 of
`arXiv:2203.11990v1` (see `README.md#formalization-notes`):
1. Eqs. (2)–(3) transpose `sin` and `cos` relative to line 318, `\eqref{eq:v}`, and
   `\eqref{eq:v2}` (`counterexample_sin_cos_swap`).
2. `\eqref{eq:sepcond}` writes `x_i(t) - y_j(t)` in place of `x_i(t) - x_j(t)`
   (`counterexample_sepcond_yj_typo`).
3. `\eqref{grobust}` omits the positive factor `‖v_{ij}‖²` between `f_{ij}(t_{min})` and the
   homogeneous quadratic form `g_{ij}` (`counterexample_grobust_scale_factor`).
4. Definition  writes `v_x γ - v_y φ` instead of `v_y γ - v_x φ`
   (`counterexample_def1_vx_vy_swap`), and `\eqref{eq:zd}` repeats `v_{ij}^y` in the `z_{ij} = 0`
   normal-line inequality (`counterexample_eq_zd_vy_typo`).
5. The set-builder for `P₀` before `\eqref{fcons}` writes the conflict-free disjunction
   `g ≥ 0 ∨ t_{min} ≤ 0` rather than its negation `g < 0 ∧ t_{min} > 0`
   (`counterexample_P0_negation_typo`).
6. The displayed constraint block of Model  omits `\eqref{eq:fqtheta}`
   coupling `f_i` to `(q_i, θ_i)` (`counterexample_model1_missing_linking`).
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2203_11990

open EuclideanGeometry

/-! ### Trigonometric relative-velocity expansion and canonical velocity box -/

/-- Angle-addition trigonometric expansion of the relative avoidance velocity components. -/
theorem relAvoidanceVelocity_eq_trig (ai aj : Aircraft) (ui uj : AvoidanceControl) :
    relAvoidanceVelocity ai aj ui uj 0 =
      ui.speedRate * ai.initSpeed * Real.cos ai.initHeading * Real.cos ui.headingDev -
        ui.speedRate * ai.initSpeed * Real.sin ai.initHeading * Real.sin ui.headingDev -
        uj.speedRate * aj.initSpeed * Real.cos aj.initHeading * Real.cos uj.headingDev +
        uj.speedRate * aj.initSpeed * Real.sin aj.initHeading * Real.sin uj.headingDev ∧
    relAvoidanceVelocity ai aj ui uj 1 =
      ui.speedRate * ai.initSpeed * Real.sin ai.initHeading * Real.cos ui.headingDev +
        ui.speedRate * ai.initSpeed * Real.cos ai.initHeading * Real.sin ui.headingDev -
        uj.speedRate * aj.initSpeed * Real.sin aj.initHeading * Real.cos uj.headingDev -
        uj.speedRate * aj.initSpeed * Real.cos aj.initHeading * Real.sin uj.headingDev := by
  constructor <;>
    simp only [relAvoidanceVelocity_apply, Fin.isValue, Aircraft.avoidanceVelocity_x,
      Aircraft.avoidanceVelocity_y, Real.cos_add, Real.sin_add] <;>
    ring

private lemma abs_avoidanceVelocity_coord_le (a : Aircraft) {b : AvoidanceBounds}
    {u : AvoidanceControl} (hu : u ∈ b.admissibleSet) (k : Fin 2) :
    |a.avoidanceVelocity u k| ≤ max |b.minSpeedRate| |b.maxSpeedRate| * |a.initSpeed| := by
  rw [AvoidanceBounds.mem_admissibleSet_iff] at hu
  rcases hu with ⟨hq1, hq2, _, _⟩
  have hq : |u.speedRate| ≤ max |b.minSpeedRate| |b.maxSpeedRate| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_le_abs b.minSpeedRate, le_max_left |b.minSpeedRate| |b.maxSpeedRate|]
    · linarith [le_abs_self b.maxSpeedRate, le_max_right |b.minSpeedRate| |b.maxSpeedRate|]
  fin_cases k
  · rw [Fin.zero_eta, Aircraft.avoidanceVelocity_x, abs_mul, abs_mul]
    calc |u.speedRate| * |a.initSpeed| * |Real.cos (a.initHeading + u.headingDev)|
        ≤ |u.speedRate| * |a.initSpeed| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = |u.speedRate| * |a.initSpeed| := mul_one _
      _ ≤ max |b.minSpeedRate| |b.maxSpeedRate| * |a.initSpeed| :=
          mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  · rw [Fin.mk_one, Aircraft.avoidanceVelocity_y, abs_mul, abs_mul]
    calc |u.speedRate| * |a.initSpeed| * |Real.sin (a.initHeading + u.headingDev)|
        ≤ |u.speedRate| * |a.initSpeed| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ = |u.speedRate| * |a.initSpeed| := mul_one _
      _ ≤ max |b.minSpeedRate| |b.maxSpeedRate| * |a.initSpeed| :=
          mul_le_mul_of_nonneg_right hq (abs_nonneg _)

private lemma bddBelow_relAvoidanceVelocity_image (ai aj : Aircraft) (bi bj : AvoidanceBounds)
    (k : Fin 2) :
    BddBelow ((fun p : AvoidanceControl × AvoidanceControl ↦
      relAvoidanceVelocity ai aj p.1 p.2 k) '' (bi.admissibleSet ×ˢ bj.admissibleSet)) := by
  refine ⟨-(max |bi.minSpeedRate| |bi.maxSpeedRate| * |ai.initSpeed| +
    max |bj.minSpeedRate| |bj.maxSpeedRate| * |aj.initSpeed|), ?_⟩
  rintro _ ⟨⟨ui, uj⟩, ⟨hui, huj⟩, rfl⟩
  have hi := abs_avoidanceVelocity_coord_le ai hui k
  have hj := abs_avoidanceVelocity_coord_le aj huj k
  have habs : |relAvoidanceVelocity ai aj ui uj k| ≤
      |ai.avoidanceVelocity ui k| + |aj.avoidanceVelocity uj k| := by
    rw [relAvoidanceVelocity_apply]; exact abs_sub _ _
  linarith [(abs_le.mp (le_trans habs (add_le_add hi hj))).1]

private lemma bddAbove_relAvoidanceVelocity_image (ai aj : Aircraft) (bi bj : AvoidanceBounds)
    (k : Fin 2) :
    BddAbove ((fun p : AvoidanceControl × AvoidanceControl ↦
      relAvoidanceVelocity ai aj p.1 p.2 k) '' (bi.admissibleSet ×ˢ bj.admissibleSet)) := by
  refine ⟨max |bi.minSpeedRate| |bi.maxSpeedRate| * |ai.initSpeed| +
    max |bj.minSpeedRate| |bj.maxSpeedRate| * |aj.initSpeed|, ?_⟩
  rintro _ ⟨⟨ui, uj⟩, ⟨hui, huj⟩, rfl⟩
  have hi := abs_avoidanceVelocity_coord_le ai hui k
  have hj := abs_avoidanceVelocity_coord_le aj huj k
  have habs : |relAvoidanceVelocity ai aj ui uj k| ≤
      |ai.avoidanceVelocity ui k| + |aj.avoidanceVelocity uj k| := by
    rw [relAvoidanceVelocity_apply]; exact abs_sub _ _
  linarith [(abs_le.mp (le_trans habs (add_le_add hi hj))).2]

/-- Every admissible pair of controls `(ui, uj)` produces a relative velocity inside
`pairVelocityBox ai aj bi bj`. -/
theorem relAvoidanceVelocity_mem_pairVelocityBox (ai aj : Aircraft)
    {bi bj : AvoidanceBounds} {ui uj : AvoidanceControl}
    (hui : ui ∈ bi.admissibleSet) (huj : uj ∈ bj.admissibleSet) :
    relAvoidanceVelocity ai aj ui uj ∈ (pairVelocityBox ai aj bi bj).toSet := by
  have hmem : (ui, uj) ∈ bi.admissibleSet ×ˢ bj.admissibleSet := ⟨hui, huj⟩
  rw [VelocityBox.mem_toSet_iff, pairVelocityBox_def]
  exact ⟨csInf_le (bddBelow_relAvoidanceVelocity_image ai aj bi bj 0) ⟨(ui, uj), hmem, rfl⟩,
    le_csSup (bddAbove_relAvoidanceVelocity_image ai aj bi bj 0) ⟨(ui, uj), hmem, rfl⟩,
    csInf_le (bddBelow_relAvoidanceVelocity_image ai aj bi bj 1) ⟨(ui, uj), hmem, rfl⟩,
    le_csSup (bddAbove_relAvoidanceVelocity_image ai aj bi bj 1) ⟨(ui, uj), hmem, rfl⟩⟩

/-- Minimality of `pairVelocityBox`: for well-formed bounds `bi, bj`, `pairVelocityBox ai aj bi bj`
is contained in every velocity box `B` that contains all admissible relative velocities. -/
theorem pairVelocityBox_subset_of_admissible_mem (ai aj : Aircraft)
    {bi bj : AvoidanceBounds} (hbi : bi.WellFormed) (hbj : bj.WellFormed) {B : VelocityBox}
    (hB : ∀ ui ∈ bi.admissibleSet, ∀ uj ∈ bj.admissibleSet,
      relAvoidanceVelocity ai aj ui uj ∈ B.toSet) :
    (pairVelocityBox ai aj bi bj).toSet ⊆ B.toSet := by
  rw [AvoidanceBounds.wellFormed_iff] at hbi hbj
  let u0i : AvoidanceControl := ⟨bi.minSpeedRate, bi.minHeadingDev⟩
  let u0j : AvoidanceControl := ⟨bj.minSpeedRate, bj.minHeadingDev⟩
  have hu0i : u0i ∈ bi.admissibleSet := by
    rw [AvoidanceBounds.mem_admissibleSet_iff]; exact ⟨le_rfl, hbi.1, le_rfl, hbi.2⟩
  have hu0j : u0j ∈ bj.admissibleSet := by
    rw [AvoidanceBounds.mem_admissibleSet_iff]; exact ⟨le_rfl, hbj.1, le_rfl, hbj.2⟩
  have hne0 : ((fun p : AvoidanceControl × AvoidanceControl ↦
      relAvoidanceVelocity ai aj p.1 p.2 0) '' (bi.admissibleSet ×ˢ bj.admissibleSet)).Nonempty :=
    ⟨_, ⟨(u0i, u0j), ⟨hu0i, hu0j⟩, rfl⟩⟩
  have hne1 : ((fun p : AvoidanceControl × AvoidanceControl ↦
      relAvoidanceVelocity ai aj p.1 p.2 1) '' (bi.admissibleSet ×ˢ bj.admissibleSet)).Nonempty :=
    ⟨_, ⟨(u0i, u0j), ⟨hu0i, hu0j⟩, rfl⟩⟩
  have hmin0 : B.minVx ≤ (pairVelocityBox ai aj bi bj).minVx := by
    rw [pairVelocityBox_def]; refine le_csInf hne0 ?_
    rintro _ ⟨⟨ui, uj⟩, ⟨hui, huj⟩, rfl⟩
    exact ((VelocityBox.mem_toSet_iff B _).mp (hB ui hui uj huj)).1
  have hmax0 : (pairVelocityBox ai aj bi bj).maxVx ≤ B.maxVx := by
    rw [pairVelocityBox_def]; refine csSup_le hne0 ?_
    rintro _ ⟨⟨ui, uj⟩, ⟨hui, huj⟩, rfl⟩
    exact ((VelocityBox.mem_toSet_iff B _).mp (hB ui hui uj huj)).2.1
  have hmin1 : B.minVy ≤ (pairVelocityBox ai aj bi bj).minVy := by
    rw [pairVelocityBox_def]; refine le_csInf hne1 ?_
    rintro _ ⟨⟨ui, uj⟩, ⟨hui, huj⟩, rfl⟩
    exact ((VelocityBox.mem_toSet_iff B _).mp (hB ui hui uj huj)).2.2.1
  have hmax1 : (pairVelocityBox ai aj bi bj).maxVy ≤ B.maxVy := by
    rw [pairVelocityBox_def]; refine csSup_le hne1 ?_
    rintro _ ⟨⟨ui, uj⟩, ⟨hui, huj⟩, rfl⟩
    exact ((VelocityBox.mem_toSet_iff B _).mp (hB ui hui uj huj)).2.2.2
  intro v hv
  rw [VelocityBox.mem_toSet_iff] at hv ⊢
  exact ⟨le_trans hmin0 hv.1, le_trans hv.2.1 hmax0,
    le_trans hmin1 hv.2.2.1, le_trans hv.2.2.2 hmax1⟩

/-! ### Lines `P` and `N`, pairwise conflict region, and disjunctive separation -/

/-- Convergence/divergence boundary line `P = {v | v_x x̂_{ij} + v_y ŷ_{ij} = 0}` separating
converging (`tMin > 0`) and diverging (`tMin ≤ 0`) relative velocities. -/
def pairConvergenceLine (ai aj : Aircraft) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | inner ℝ (relInitialPos ai aj) v = 0}

/-- Normal bisector line `N = {v | v_y x̂_{ij} - v_x ŷ_{ij} = 0}` perpendicular to line `P`. -/
def pairNormalLine (ai aj : Aircraft) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | planarCross (relInitialPos ai aj) v = 0}

/-- Definitional unfolding of `pairConvergenceLine`. -/
theorem pairConvergenceLine_def (ai aj : Aircraft) :
    pairConvergenceLine ai aj = {v | inner ℝ (relInitialPos ai aj) v = 0} := by rfl

/-- Definitional unfolding of `pairNormalLine`. -/
theorem pairNormalLine_def (ai aj : Aircraft) :
    pairNormalLine ai aj = {v | planarCross (relInitialPos ai aj) v = 0} := by rfl

/-- Exact orthogonality of the normal vectors `p̂_{ij}` and `rot90 p̂_{ij}` defining lines `P`
and `N`. -/
theorem pairConvergence_orthogonal_normal (ai aj : Aircraft) :
    inner ℝ (relInitialPos ai aj) (rot90 (relInitialPos ai aj)) = 0 := by
  rw [real_inner_comm]
  exact inner_rot90_self (relInitialPos ai aj)

/-- Closed velocity-obstacle conflict region `C_{ij}` of an aircraft pair `(ai, aj)` for
horizontal separation norm `d`. -/
def pairConflictRegion (ai aj : Aircraft) (d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedConflictCone (relInitialPos ai aj) d

/-- Open velocity-obstacle conflict region `C_{ij}^\circ` of relative velocities strictly violating
all-time separation. -/
def pairOpenConflictRegion (ai aj : Aircraft) (d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  openConflictCone (relInitialPos ai aj) d

/-- Disjunctive linear separation condition for aircraft pair `(ai, aj)` and binary branch
`z : Bool`. -/
def pairDisjunctiveSeparated (ai aj : Aircraft) (d : ℝ) (ui uj : AvoidanceControl) (z : Bool) :
    Prop :=
  IsDisjunctivelySeparated (relInitialPos ai aj) d (relAvoidanceVelocity ai aj ui uj) z

/-- Definitional unfolding of `pairConflictRegion`. -/
theorem pairConflictRegion_def (ai aj : Aircraft) (d : ℝ) :
    pairConflictRegion ai aj d = closedConflictCone (relInitialPos ai aj) d := by rfl

/-- Definitional unfolding of `pairOpenConflictRegion`. -/
theorem pairOpenConflictRegion_def (ai aj : Aircraft) (d : ℝ) :
    pairOpenConflictRegion ai aj d = openConflictCone (relInitialPos ai aj) d := by rfl

/-- Definitional unfolding of `pairDisjunctiveSeparated`. -/
theorem pairDisjunctiveSeparated_def (ai aj : Aircraft) (d : ℝ) (ui uj : AvoidanceControl)
    (z : Bool) :
    pairDisjunctiveSeparated ai aj d ui uj z =
      IsDisjunctivelySeparated (relInitialPos ai aj) d (relAvoidanceVelocity ai aj ui uj) z := by
  rfl

/-- Exact equivalence of `pairDisjunctiveSeparated` with the explicit `(γ^l, φ^l, γ^u, φ^u)`
half-plane inequalities for `z = true` (`1`) and `z = false` (`0`). -/
theorem pairDisjunctiveSeparated_iff_model1_lines (ai aj : Aircraft) (d : ℝ)
    (ui uj : AvoidanceControl) (z : Bool) :
    let p₀ := relInitialPos ai aj
    let v := relAvoidanceVelocity ai aj ui uj
    pairDisjunctiveSeparated ai aj d ui uj z ↔
      if z then
        v 1 * p₀ 0 - v 0 * p₀ 1 ≤ 0 ∧ v 1 * gammaLower p₀ d - v 0 * phiLower p₀ d ≤ 0
      else
        0 ≤ v 1 * p₀ 0 - v 0 * p₀ 1 ∧ 0 ≤ v 1 * gammaUpper p₀ d - v 0 * phiUpper p₀ d := by
  intro p₀ v
  rw [pairDisjunctiveSeparated_def]
  exact isDisjunctivelySeparated_iff_lineCoeffs p₀ d v z

/-- Pairwise horizontal separation `‖p_i(t) - p_j(t)‖ ≥ d` for all `t ≥ 0` is equivalent to the
quadratic-or-diverging disjunction `0 ≤ sepQuadForm ∨ tMin ≤ 0`. -/
theorem pairUniformlySeparated_iff_sepQuadForm_or_tMin {ai aj : Aircraft}
    {ui uj : AvoidanceControl} {d : ℝ} (hd : 0 ≤ d) (hinit : d ≤ ‖relInitialPos ai aj‖) :
    (∀ t : ℝ, 0 ≤ t → d ≤ ‖relAvoidancePosition ai aj ui uj t‖) ↔
      0 ≤ sepQuadForm (relInitialPos ai aj) d (relAvoidanceVelocity ai aj ui uj) ∨
        tMin (relInitialPos ai aj) (relAvoidanceVelocity ai aj ui uj) ≤ 0 := by
  have hrew : (∀ t : ℝ, 0 ≤ t → d ≤ ‖relAvoidancePosition ai aj ui uj t‖) ↔
      IsUniformlySeparated (relInitialPos ai aj) (relAvoidanceVelocity ai aj ui uj) d := by
    simp only [isUniformlySeparated_iff, relAvoidancePosition_eq]
  rw [hrew, isUniformlySeparated_iff_sepQuadForm_or_tMin hd hinit]

/-- Pairwise horizontal separation is equivalent to the existence of a binary disjunctive branch
`z : Bool` satisfying the linear half-plane separation inequalities. -/
theorem pairUniformlySeparated_iff_disjunctive {ai aj : Aircraft}
    {ui uj : AvoidanceControl} {d : ℝ} (hd : 0 < d) (hinit : d < ‖relInitialPos ai aj‖) :
    (∀ t : ℝ, 0 ≤ t → d ≤ ‖relAvoidancePosition ai aj ui uj t‖) ↔
      ∃ z : Bool, pairDisjunctiveSeparated ai aj d ui uj z := by
  have hrew : (∀ t : ℝ, 0 ≤ t → d ≤ ‖relAvoidancePosition ai aj ui uj t‖) ↔
      IsUniformlySeparated (relInitialPos ai aj) (relAvoidanceVelocity ai aj ui uj) d := by
    simp only [isUniformlySeparated_iff, relAvoidancePosition_eq]
  rw [hrew, isUniformlySeparated_iff_exists_disjunctive hd hinit]
  simp only [pairDisjunctiveSeparated_def]

/-- Pairwise horizontal separation holds if and only if the relative velocity lies outside the
open conflict region. -/
theorem pairUniformlySeparated_iff_not_mem_openConflictRegion {ai aj : Aircraft}
    {ui uj : AvoidanceControl} {d : ℝ} (hd : 0 < d) (hinit : d < ‖relInitialPos ai aj‖) :
    (∀ t : ℝ, 0 ≤ t → d ≤ ‖relAvoidancePosition ai aj ui uj t‖) ↔
      relAvoidanceVelocity ai aj ui uj ∉ pairOpenConflictRegion ai aj d := by
  have hrew : (∀ t : ℝ, 0 ≤ t → d ≤ ‖relAvoidancePosition ai aj ui uj t‖) ↔
      IsUniformlySeparated (relInitialPos ai aj) (relAvoidanceVelocity ai aj ui uj) d := by
    simp only [isUniformlySeparated_iff, relAvoidancePosition_eq]
  rw [hrew, isUniformlySeparated_iff_not_mem_openConflictCone hd hinit, pairOpenConflictRegion_def]

/-! ### Manoeuvre-control variable, valid conflict cuts, and avoidance formulation -/

/-- Linear linking inequalities coupling the binary manoeuvre-control indicator `f : Bool` to
continuous speed rate `q_i` and heading deviation `θ_i`. -/
def ManoeuvreLinking (b : AvoidanceBounds) (u : AvoidanceControl) (f : Bool) : Prop :=
  let fv : ℝ := if f then 1 else 0
  b.minSpeedRate * fv + (1 - fv) ≤ u.speedRate ∧
    u.speedRate ≤ b.maxSpeedRate * fv + (1 - fv) ∧
    b.minHeadingDev * fv ≤ u.headingDev ∧
    u.headingDev ≤ b.maxHeadingDev * fv

/-- Definitional unfolding of `ManoeuvreLinking`. -/
theorem manoeuvreLinking_def (b : AvoidanceBounds) (u : AvoidanceControl) (f : Bool) :
    ManoeuvreLinking b u f =
      let fv : ℝ := if f then 1 else 0
      (b.minSpeedRate * fv + (1 - fv) ≤ u.speedRate ∧
        u.speedRate ≤ b.maxSpeedRate * fv + (1 - fv) ∧
        b.minHeadingDev * fv ≤ u.headingDev ∧
        u.headingDev ≤ b.maxHeadingDev * fv) := by rfl

@[simp, grind =]
theorem manoeuvreLinking_false_iff (b : AvoidanceBounds) (u : AvoidanceControl) :
    ManoeuvreLinking b u false ↔ u = AvoidanceControl.nominal := by
  rw [manoeuvreLinking_def]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero, zero_add]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    ext
    · rw [AvoidanceControl.nominal_speedRate]; exact le_antisymm h2 h1
    · rw [AvoidanceControl.nominal_headingDev]; exact le_antisymm h4 h3
  · rintro rfl
    simp

@[simp, grind =]
theorem manoeuvreLinking_true_iff (b : AvoidanceBounds) (u : AvoidanceControl) :
    ManoeuvreLinking b u true ↔ u ∈ b.admissibleSet := by
  rw [manoeuvreLinking_def, AvoidanceBounds.mem_admissibleSet_iff]
  simp

/-- When nominal controls lie within `b` (`q̲ ≤ 1 ≤ q̄` and `θ̲ ≤ 0 ≤ θ̄`), `ManoeuvreLinking`
implies membership in `b.admissibleSet`. -/
theorem manoeuvreLinking_implies_admissible {b : AvoidanceBounds} {u : AvoidanceControl} {f : Bool}
    (hqmin : b.minSpeedRate ≤ 1) (hqmax : 1 ≤ b.maxSpeedRate)
    (htmin : b.minHeadingDev ≤ 0) (htmax : 0 ≤ b.maxHeadingDev)
    (hlink : ManoeuvreLinking b u f) :
    u ∈ b.admissibleSet := by
  cases f
  · rw [manoeuvreLinking_false_iff] at hlink
    subst hlink
    rw [AvoidanceBounds.mem_admissibleSet_iff]
    simp [hqmin, hqmax, htmin, htmax]
  · exact (manoeuvreLinking_true_iff b u).mp hlink

/-- An aircraft pair `(ai, aj)` is initially in conflict if its nominal trajectories have
`sepQuadForm < 0` and `0 < tMin`. -/
def initiallyInConflict (ai aj : Aircraft) (d : ℝ) : Prop :=
  sepQuadForm (relInitialPos ai aj) d
      (relAvoidanceVelocity ai aj AvoidanceControl.nominal AvoidanceControl.nominal) < 0 ∧
    0 < tMin (relInitialPos ai aj)
      (relAvoidanceVelocity ai aj AvoidanceControl.nominal AvoidanceControl.nominal)

/-- Definitional unfolding of `initiallyInConflict`. -/
theorem initiallyInConflict_def (ai aj : Aircraft) (d : ℝ) :
    initiallyInConflict ai aj d =
      (sepQuadForm (relInitialPos ai aj) d
          (relAvoidanceVelocity ai aj AvoidanceControl.nominal AvoidanceControl.nominal) < 0 ∧
        0 < tMin (relInitialPos ai aj)
          (relAvoidanceVelocity ai aj AvoidanceControl.nominal AvoidanceControl.nominal)) := by
  rfl

/-- Under initial separation `0 ≤ d ≤ ‖p̂_{ij}‖`, `initiallyInConflict` holds if and only if the
nominal trajectories fail all-time horizontal separation. -/
theorem initiallyInConflict_iff_not_separated {ai aj : Aircraft} {d : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖relInitialPos ai aj‖) :
    initiallyInConflict ai aj d ↔
      ¬ ∀ t : ℝ, 0 ≤ t →
        d ≤ ‖relAvoidancePosition ai aj AvoidanceControl.nominal AvoidanceControl.nominal t‖ := by
  rw [pairUniformlySeparated_iff_sepQuadForm_or_tMin hd hinit, initiallyInConflict_def]
  push Not
  rfl

/-- Validity of the initial-conflict manoeuvre cut `f_i + f_j ≥ 1`: if pair `(ai, aj)` is
initially in conflict and `(ui, fi), (uj, fj)` satisfy `ManoeuvreLinking` and all-time separation,
then at least one of `fi, fj` must equal `true`. -/
theorem manoeuvre_cut_valid {ai aj : Aircraft} {bi bj : AvoidanceBounds}
    {ui uj : AvoidanceControl} {fi fj : Bool} {d : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖relInitialPos ai aj‖)
    (hconf : initiallyInConflict ai aj d)
    (hlinki : ManoeuvreLinking bi ui fi) (hlinkj : ManoeuvreLinking bj uj fj)
    (hsep : ∀ t : ℝ, 0 ≤ t → d ≤ ‖relAvoidancePosition ai aj ui uj t‖) :
    (if fi then (1 : ℝ) else 0) + (if fj then 1 else 0) ≥ 1 := by
  cases fi <;> cases fj
  · rw [manoeuvreLinking_false_iff] at hlinki hlinkj
    subst hlinki
    subst hlinkj
    exact False.elim (((initiallyInConflict_iff_not_separated hd hinit).mp hconf) hsep)
  · norm_num
  · norm_num
  · norm_num

/-- Individual aircraft avoidance cost `w θ_i² + (1 - w)(1 - q_i)² + λ_f f_i`. -/
def avoidanceAircraftCost (w lamF : ℝ) (u : AvoidanceControl) (f : Bool) : ℝ :=
  w * u.headingDev ^ 2 + (1 - w) * (1 - u.speedRate) ^ 2 + lamF * (if f then 1 else 0)

/-- Definitional unfolding of `avoidanceAircraftCost`. -/
theorem avoidanceAircraftCost_def (w lamF : ℝ) (u : AvoidanceControl) (f : Bool) :
    avoidanceAircraftCost w lamF u f =
      w * u.headingDev ^ 2 + (1 - w) * (1 - u.speedRate) ^ 2 +
        lamF * (if f then 1 else 0) := by rfl

/-- Nonnegativity of `avoidanceAircraftCost` for `0 ≤ w ≤ 1` and `0 ≤ lamF`. -/
theorem avoidanceAircraftCost_nonneg {w lamF : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hlam : 0 ≤ lamF) (u : AvoidanceControl) (f : Bool) :
    0 ≤ avoidanceAircraftCost w lamF u f := by
  rw [avoidanceAircraftCost_def]
  have h1 : 0 ≤ w * u.headingDev ^ 2 := mul_nonneg hw0 (sq_nonneg _)
  have h2 : 0 ≤ (1 - w) * (1 - u.speedRate) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ lamF * (if f then (1 : ℝ) else 0) := by
    cases f <;> simp [hlam]
  linarith

/-- Fleet avoidance objective `∑_i (w θ_i² + (1 - w)(1 - q_i)² + (λ_f + r_i) f_i)` parameterized
by per-aircraft recovery penalty `r_i`. -/
def avoidanceObjective {ι : Type*} [Fintype ι] (w lamF : ℝ) (r : ι → ℝ)
    (u : ι → AvoidanceControl) (f : ι → Bool) : ℝ :=
  ∑ i : ι, avoidanceAircraftCost w (lamF + r i) (u i) (f i)

/-- Definitional unfolding of `avoidanceObjective`. -/
theorem avoidanceObjective_def {ι : Type*} [Fintype ι] (w lamF : ℝ) (r : ι → ℝ)
    (u : ι → AvoidanceControl) (f : ι → Bool) :
    avoidanceObjective w lamF r u f =
      ∑ i : ι, avoidanceAircraftCost w (lamF + r i) (u i) (f i) := by rfl

/-- Nonnegativity of `avoidanceObjective` for `0 ≤ w ≤ 1`, `0 ≤ lamF`, and `∀ i, 0 ≤ r i`. -/
theorem avoidanceObjective_nonneg {ι : Type*} [Fintype ι] {w lamF : ℝ} {r : ι → ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hlam : 0 ≤ lamF) (hr : ∀ i, 0 ≤ r i)
    (u : ι → AvoidanceControl) (f : ι → Bool) :
    0 ≤ avoidanceObjective w lamF r u f := by
  rw [avoidanceObjective_def]
  exact Finset.sum_nonneg fun i _ ↦
    avoidanceAircraftCost_nonneg hw0 hw1 (add_nonneg hlam (hr i)) (u i) (f i)

/-- Complete feasibility predicate for the conflict-avoidance formulation over `n` aircraft,
combining disjunctive half-plane separation, initial-conflict cuts, admissible control bounds,
canonical relative-velocity box membership, and manoeuvre-control linking constraints. -/
structure AvoidanceModel1Feasible {n : ℕ} (aircraft : Fin n → Aircraft)
    (bounds : Fin n → AvoidanceBounds) (d : ℝ)
    (u : Fin n → AvoidanceControl) (f : Fin n → Bool) (z : Fin n → Fin n → Bool) : Prop where
  /-- Disjunctive linear separation constraints for every ordered aircraft pair `i < j`. -/
  disjunctive : ∀ i j : Fin n, i < j →
    pairDisjunctiveSeparated (aircraft i) (aircraft j) d (u i) (u j) (z i j)
  /-- Initial-conflict manoeuvre cuts `f_i + f_j ≥ 1` on initially conflicting pairs `i < j`. -/
  conflictCut : ∀ i j : Fin n, i < j →
    initiallyInConflict (aircraft i) (aircraft j) d →
    (if f i then (1 : ℝ) else 0) + (if f j then 1 else 0) ≥ 1
  /-- Speed-rate and heading-deviation box bounds for every aircraft `i`. -/
  boundsSat : ∀ i : Fin n, u i ∈ (bounds i).admissibleSet
  /-- Membership of every pairwise relative velocity in the canonical `pairVelocityBox`. -/
  inBox : ∀ i j : Fin n, i < j →
    relAvoidanceVelocity (aircraft i) (aircraft j) (u i) (u j) ∈
      (pairVelocityBox (aircraft i) (aircraft j) (bounds i) (bounds j)).toSet
  /-- Manoeuvre-control linking constraints coupling `f_i` to `u_i` for every aircraft `i`. -/
  linking : ∀ i : Fin n, ManoeuvreLinking (bounds i) (u i) (f i)

/-- Global pairwise separation theorem for the conflict-avoidance formulation: every feasible
solution `(u, f, z)` guarantees `‖p_i(t) - p_j(t)‖ ≥ d` for all `i < j` and all `t ≥ 0`. -/
theorem avoidanceModel1_all_pairs_separated {n : ℕ} {aircraft : Fin n → Aircraft}
    {bounds : Fin n → AvoidanceBounds} {d : ℝ}
    {u : Fin n → AvoidanceControl} {f : Fin n → Bool} {z : Fin n → Fin n → Bool}
    (hd : 0 < d) (hinit : ∀ i j : Fin n, i < j → d < ‖relInitialPos (aircraft i) (aircraft j)‖)
    (hfeas : AvoidanceModel1Feasible aircraft bounds d u f z) :
    ∀ i j : Fin n, i < j → ∀ t : ℝ, 0 ≤ t →
      d ≤ ‖relAvoidancePosition (aircraft i) (aircraft j) (u i) (u j) t‖ := by
  intro i j hij
  exact (pairUniformlySeparated_iff_disjunctive hd (hinit i j hij)).mpr
    ⟨z i j, hfeas.disjunctive i j hij⟩

/-! ### Intended-domain non-vacuity witness and discrepancy counterexamples -/

private lemma headOn_rel_eval (yTarget0 yTarget1 : ℝ) :
    let a0 : Aircraft := ⟨mkVec2 10 0, mkVec2 yTarget0 0, 1, Real.pi⟩
    let a1 : Aircraft := ⟨mkVec2 0 0, mkVec2 yTarget1 0, 1, 0⟩
    relInitialPos a0 a1 = mkVec2 10 0 ∧
      relAvoidanceVelocity a0 a1 AvoidanceControl.nominal AvoidanceControl.nominal =
        mkVec2 (-2) 0 := by
  intro a0 a1
  refine ⟨?_, ?_⟩
  · ext k; fin_cases k <;> simp [a0, a1]
  · ext k
    fin_cases k
    · simp [a0, a1]; norm_num
    · simp [a0, a1]

/-- Intended-domain non-vacuity witness: two aircraft initially at `(10, 0)` and `(0, 0)` flying
head-on at speed `1` with separation norm `d = 5` are initially in conflict; turning aircraft `0`
by `-π / 2` while keeping aircraft `1` nominal satisfies `AvoidanceModel1Feasible` (with branch
`z = false`) and achieves all-time horizontal separation. -/
theorem witnessTwoAircraftAvoidance :
    let a0 : Aircraft := ⟨mkVec2 10 0, mkVec2 (-6) 0, 1, Real.pi⟩
    let a1 : Aircraft := ⟨mkVec2 0 0, mkVec2 20 0, 1, 0⟩
    let aircraft : Fin 2 → Aircraft := ![a0, a1]
    let b : AvoidanceBounds := ⟨1 / 2, 3 / 2, -Real.pi, Real.pi⟩
    let bounds : Fin 2 → AvoidanceBounds := fun _ ↦ b
    let u0 : AvoidanceControl := ⟨1, -Real.pi / 2⟩
    let u : Fin 2 → AvoidanceControl := ![u0, AvoidanceControl.nominal]
    let f : Fin 2 → Bool := ![true, false]
    let z : Fin 2 → Fin 2 → Bool := fun _ _ ↦ false
    initiallyInConflict a0 a1 5 ∧
      AvoidanceModel1Feasible aircraft bounds 5 u f z ∧
      (∀ t : ℝ, 0 ≤ t → 5 ≤ ‖relAvoidancePosition a0 a1 u0 AvoidanceControl.nominal t‖) := by
  intro a0 a1 aircraft b bounds u0 u f z
  rcases headOn_rel_eval (-6) 20 with ⟨hp0, hv_nom⟩
  have hv_avoid : relAvoidanceVelocity a0 a1 u0 AvoidanceControl.nominal = mkVec2 (-1) 1 := by
    have h0 : relAvoidanceVelocity a0 a1 u0 AvoidanceControl.nominal 0 = -1 := by
      rw [relAvoidanceVelocity_apply, Aircraft.avoidanceVelocity_x, Aircraft.avoidanceVelocity_x]
      have hcos : Real.cos (Real.pi + -Real.pi / 2) = 0 := by
        rw [show Real.pi + -Real.pi / 2 = Real.pi / 2 by ring, Real.cos_pi_div_two]
      simp only [a0, a1, u0, AvoidanceControl.nominal_speedRate,
        AvoidanceControl.nominal_headingDev, add_zero, hcos, Real.cos_zero]; norm_num
    have h1 : relAvoidanceVelocity a0 a1 u0 AvoidanceControl.nominal 1 = 1 := by
      rw [relAvoidanceVelocity_apply, Aircraft.avoidanceVelocity_y, Aircraft.avoidanceVelocity_y]
      have hsin : Real.sin (Real.pi + -Real.pi / 2) = 1 := by
        rw [show Real.pi + -Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
      simp only [a0, a1, u0, AvoidanceControl.nominal_speedRate,
        AvoidanceControl.nominal_headingDev, add_zero, hsin, Real.sin_zero]; norm_num
    ext k; fin_cases k <;> [simpa using h0; simpa using h1]
  have hconf : initiallyInConflict a0 a1 5 := by
    rw [initiallyInConflict_def, hp0, hv_nom, sepQuadForm_def, tMin_def, planarCross_mkVec2,
      inner_mkVec2, norm_sq_mkVec2]; constructor <;> norm_num
  have hdisj01 : pairDisjunctiveSeparated a0 a1 5 u0 AvoidanceControl.nominal false := by
    rw [pairDisjunctiveSeparated_def, hp0, hv_avoid]; exact witnessLateralBypass.2.1
  have hsep01 :
      ∀ t : ℝ, 0 ≤ t → 5 ≤ ‖relAvoidancePosition a0 a1 u0 AvoidanceControl.nominal t‖ := by
    intro t ht; rw [relAvoidancePosition_eq, hp0, hv_avoid]
    exact (isUniformlySeparated_iff _ _ _).mp witnessLateralBypass.2.2 t ht
  have hpi : 0 < Real.pi := Real.pi_pos
  have hadm0 : u0 ∈ b.admissibleSet := by
    rw [AvoidanceBounds.mem_admissibleSet_iff]
    exact ⟨by norm_num [b, u0], by norm_num [b, u0], by simp [b, u0]; linarith,
      by simp [b, u0]; linarith⟩
  have hadm1 : AvoidanceControl.nominal ∈ b.admissibleSet := by
    rw [AvoidanceBounds.mem_admissibleSet_iff]
    exact ⟨by norm_num [b], by norm_num [b], by simp [b]; linarith, by simp [b]; linarith⟩
  refine ⟨hconf, ⟨?_, ?_, ?_, ?_, ?_⟩, hsep01⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij; exact hdisj01
  · intro i j hij _; fin_cases i <;> fin_cases j <;> simp at hij; simp [f]
  · intro i; fin_cases i <;> [exact hadm0; exact hadm1]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
    exact relAvoidanceVelocity_mem_pairVelocityBox a0 a1 hadm0 hadm1
  · intro i; fin_cases i
    · exact (manoeuvreLinking_true_iff b u0).mpr hadm0
    · change ManoeuvreLinking b AvoidanceControl.nominal false; simp

/-- Counterexample for the sine/cosine transposition in velocity components: for an eastbound
aircraft (`θ̂_i = 0`, `v̂_i = 1 > 0`) under nominal control, `(cos, sin)` gives `(1, 0)` whereas
transposing `sin` and `cos` gives `(0, 1) ≠ (1, 0)`. -/
theorem counterexample_sin_cos_swap :
    let a : Aircraft := ⟨mkVec2 0 0, mkVec2 20 0, 1, 0⟩
    let u : AvoidanceControl := AvoidanceControl.nominal
    0 < a.initSpeed ∧
      a.avoidanceVelocity u ≠
        mkVec2 (u.speedRate * a.initSpeed * Real.sin (a.initHeading + u.headingDev))
          (u.speedRate * a.initSpeed * Real.cos (a.initHeading + u.headingDev)) := by
  intro a u
  refine ⟨by norm_num [a], fun h ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp [a, u] at h0

/-- Counterexample for the `x_i(t) - y_j(t)` coordinate typo in the Euclidean distance formula:
two eastbound aircraft flying in tandem at `(10, 10)` and `(0, 10)` (`v̂ = 1 > 0`) maintain
constant separation `10 ≥ 5` for all `t ≥ 0`, yet `√((x_i(0) - y_j(0))² + (y_i(0) - y_j(0))²)`
evaluates to `0 < 5`. -/
theorem counterexample_sepcond_yj_typo :
    let ai : Aircraft := ⟨mkVec2 10 10, mkVec2 30 10, 1, 0⟩
    let aj : Aircraft := ⟨mkVec2 0 10, mkVec2 20 10, 1, 0⟩
    let ui : AvoidanceControl := AvoidanceControl.nominal
    let uj : AvoidanceControl := AvoidanceControl.nominal
    5 < ‖relInitialPos ai aj‖ ∧
      (∀ t : ℝ, 0 ≤ t → 5 ≤ ‖relAvoidancePosition ai aj ui uj t‖) ∧
      Real.sqrt ((ai.avoidancePosition ui 0 0 - aj.avoidancePosition uj 0 1) ^ 2 +
        (ai.avoidancePosition ui 0 1 - aj.avoidancePosition uj 0 1) ^ 2) < 5 := by
  intro ai aj ui uj
  have hvel_eq : ai.avoidanceVelocity ui = aj.avoidanceVelocity uj := by
    ext k; fin_cases k <;> simp [ai, aj, ui, uj]
  have hp0 : relInitialPos ai aj = mkVec2 10 0 := by
    ext k; fin_cases k <;> simp [ai, aj]
  have hp0_norm : ‖relInitialPos ai aj‖ = 10 := by
    have hsq : ‖relInitialPos ai aj‖ ^ 2 = 100 := by rw [hp0, norm_sq_mkVec2]; norm_num
    nlinarith [norm_nonneg (relInitialPos ai aj)]
  refine ⟨by linarith, fun t _ ↦ ?_, by simp [ai, aj]⟩
  rw [relAvoidancePosition_eq, relAvoidanceVelocity_def, hvel_eq, sub_self, smul_zero,
    add_zero, hp0_norm]
  norm_num

/-- Counterexample for omitting the `‖v_{ij}‖²` scale factor between `f_{ij}(t_{min})` and
`g_{ij}(v_{ij})`: on the head-on aircraft pair with `p̂_{ij} = (10, 0)`, `v_{ij} = (-2, 0)`, and
`d = 5`, `sepExcessPoly` at `tMin` equals `-25` whereas `sepQuadForm` equals `-100 ≠ -25`. -/
theorem counterexample_grobust_scale_factor :
    let a0 : Aircraft := ⟨mkVec2 10 0, mkVec2 (-10) 0, 1, Real.pi⟩
    let a1 : Aircraft := ⟨mkVec2 0 0, mkVec2 20 0, 1, 0⟩
    let p₀ := relInitialPos a0 a1
    let v := relAvoidanceVelocity a0 a1 AvoidanceControl.nominal AvoidanceControl.nominal
    5 < ‖p₀‖ ∧ sepExcessPoly p₀ v 5 (tMin p₀ v) = -25 ∧
      sepQuadForm p₀ 5 v = -100 ∧ sepQuadForm p₀ 5 v ≠ sepExcessPoly p₀ v 5 (tMin p₀ v) := by
  intro a0 a1 p₀ v
  have hp0 : p₀ = mkVec2 10 0 := (headOn_rel_eval (-10) 20).1
  have hv : v = mkVec2 (-2) 0 := (headOn_rel_eval (-10) 20).2
  have hp0_norm : ‖p₀‖ = 10 := by
    have hsq : ‖p₀‖ ^ 2 = 100 := by rw [hp0, norm_sq_mkVec2]; norm_num
    nlinarith [norm_nonneg p₀]
  have htmin : tMin p₀ v = 5 := by rw [hp0, hv, tMin_def, inner_mkVec2, norm_sq_mkVec2]; norm_num
  have hf : sepExcessPoly p₀ v 5 (tMin p₀ v) = -25 := by
    rw [htmin, hp0, hv, sepExcessPoly_eq_quadratic, inner_mkVec2, norm_sq_mkVec2, norm_sq_mkVec2]
    norm_num
  have hg : sepQuadForm p₀ 5 v = -100 := by
    rw [hp0, hv, sepQuadForm_def, planarCross_mkVec2, norm_sq_mkVec2]; norm_num
  exact ⟨by linarith, hf, hg, by linarith⟩

/-- Counterexample for the `v_x` / `v_y` transposition in the printed conflict-region formula:
for the head-on colliding pair `p̂_{ij} = (10, 0)`, `v_{ij} = (-2, 0)`, `d = 5`, `v_{ij}` lies in
`pairOpenConflictRegion`, yet `v_x γ^l - v_y φ^l < 0` fails the transposed inequality
`v_x γ^l - v_y φ^l ≥ 0`. -/
theorem counterexample_def1_vx_vy_swap :
    let a0 : Aircraft := ⟨mkVec2 10 0, mkVec2 (-10) 0, 1, Real.pi⟩
    let a1 : Aircraft := ⟨mkVec2 0 0, mkVec2 20 0, 1, 0⟩
    let p₀ := relInitialPos a0 a1
    let v := relAvoidanceVelocity a0 a1 AvoidanceControl.nominal AvoidanceControl.nominal
    5 < ‖p₀‖ ∧ v ∈ pairOpenConflictRegion a0 a1 5 ∧
      ¬ (0 ≤ v 0 * gammaLower p₀ 5 - v 1 * phiLower p₀ 5) := by
  intro a0 a1 p₀ v
  have hp0 : p₀ = mkVec2 10 0 := (headOn_rel_eval (-10) 20).1
  have hv : v = mkVec2 (-2) 0 := (headOn_rel_eval (-10) 20).2
  have hp0_norm : ‖p₀‖ = 10 := by
    have hsq : ‖p₀‖ ^ 2 = 100 := by rw [hp0, norm_sq_mkVec2]; norm_num
    nlinarith [norm_nonneg p₀]
  have hmem : v ∈ pairOpenConflictRegion a0 a1 5 := by
    rw [pairOpenConflictRegion_def]
    change v ∈ openConflictCone p₀ 5
    rw [hp0, hv]; exact (witnessHeadOnConflict 0).2.1
  refine ⟨by linarith, hmem, ?_⟩
  rw [hp0, hv, gammaLower_def, phiLower_def, mkVec2_apply_zero, mkVec2_apply_one,
    mkVec2_apply_zero, mkVec2_apply_one]
  have hh : 0 < sepHalfWidth (mkVec2 10 0) 5 := by
    apply sepHalfWidth_pos (by norm_num)
    have hsq : ‖mkVec2 10 0‖ ^ 2 = 100 := by rw [norm_sq_mkVec2]; norm_num
    nlinarith [norm_nonneg (mkVec2 10 0)]
  nlinarith

/-- Counterexample for the repeated `v_{ij}^y` typo `v_{ij}^y x̂_{ij} - v_{ij}^y ŷ_{ij} ≥ 0`:
aircraft `a0` at `(6, 8)` heading north at speed `1` and `a1` at `(0, 0)` heading east at speed
`2` have initial separation `10 > 5` and are conflict-free for all `t ≥ 0` (certified by repaired
branch `z = false`), yet neither `z = true` (`v_y x̂ - v_x ŷ = 22 ≤ 0`) nor the typo-corrupted
`z = false` inequality (`v_y x̂ - v_y ŷ = -2 ≥ 0`) holds. -/
theorem counterexample_eq_zd_vy_typo :
    let a0 : Aircraft := ⟨mkVec2 6 8, mkVec2 6 28, 1, Real.pi / 2⟩
    let a1 : Aircraft := ⟨mkVec2 0 0, mkVec2 20 0, 2, 0⟩
    let ui : AvoidanceControl := AvoidanceControl.nominal
    let uj : AvoidanceControl := AvoidanceControl.nominal
    let p₀ := relInitialPos a0 a1
    let v := relAvoidanceVelocity a0 a1 ui uj
    5 < ‖p₀‖ ∧ (∀ t : ℝ, 0 ≤ t → 5 ≤ ‖relAvoidancePosition a0 a1 ui uj t‖) ∧
      pairDisjunctiveSeparated a0 a1 5 ui uj false ∧
      ¬ (v 1 * p₀ 0 - v 0 * p₀ 1 ≤ 0) ∧ ¬ (0 ≤ v 1 * p₀ 0 - v 1 * p₀ 1) := by
  intro a0 a1 ui uj p₀ v
  have hp0 : p₀ = mkVec2 6 8 := by ext k; fin_cases k <;> simp [p₀, a0, a1]
  have hv : v = mkVec2 (-2) 1 := by ext k; fin_cases k <;> simp [v, a0, a1, ui, uj]
  have hp0_norm : ‖p₀‖ = 10 := by
    have hsq : ‖p₀‖ ^ 2 = 100 := by rw [hp0, norm_sq_mkVec2]; norm_num
    nlinarith [norm_nonneg p₀]
  have hquad : sepQuadForm p₀ 5 v = 359 := by
    rw [hp0, hv, sepQuadForm_def, planarCross_mkVec2, norm_sq_mkVec2]; norm_num
  have hsep : ∀ t : ℝ, 0 ≤ t → 5 ≤ ‖relAvoidancePosition a0 a1 ui uj t‖ :=
    (pairUniformlySeparated_iff_sepQuadForm_or_tMin (by norm_num) (by linarith)).mpr
      (Or.inl (by linarith))
  have hdisj : pairDisjunctiveSeparated a0 a1 5 ui uj false := by
    rcases (pairUniformlySeparated_iff_disjunctive (by norm_num) (by linarith)).mp hsep with ⟨z, hz⟩
    cases z
    · exact hz
    · exfalso; rw [pairDisjunctiveSeparated_def] at hz
      change IsDisjunctivelySeparated p₀ 5 v true at hz
      rw [hp0, hv, isDisjunctivelySeparated_true_iff, planarCross_mkVec2] at hz; linarith [hz.1]
  refine ⟨by linarith, hsep, hdisj, ?_, ?_⟩
  · rw [hp0, hv, mkVec2_apply_zero, mkVec2_apply_one, mkVec2_apply_zero, mkVec2_apply_one]; norm_num
  · rw [hp0, hv, mkVec2_apply_zero, mkVec2_apply_one]; norm_num

/-- Counterexample for the inverted negation in the printed set-builder for `P₀`: on genuine
initially separated aircraft pairs (`‖p̂_{ij}‖ = 10 > 5`), the printed predicate `g ≥ 0 ∨ tMin ≤ 0`
accepts a diverging conflict-free pair while rejecting a head-on colliding pair. -/
theorem counterexample_P0_negation_typo :
    let aDiv0 : Aircraft := ⟨mkVec2 10 0, mkVec2 30 0, 2, 0⟩
    let aDiv1 : Aircraft := ⟨mkVec2 0 0, mkVec2 20 0, 1, 0⟩
    let aConf0 : Aircraft := ⟨mkVec2 10 0, mkVec2 (-6) 0, 1, Real.pi⟩
    let aConf1 : Aircraft := ⟨mkVec2 0 0, mkVec2 20 0, 1, 0⟩
    let u := AvoidanceControl.nominal
    (0 ≤ sepQuadForm (relInitialPos aDiv0 aDiv1) 5 (relAvoidanceVelocity aDiv0 aDiv1 u u) ∨
        tMin (relInitialPos aDiv0 aDiv1) (relAvoidanceVelocity aDiv0 aDiv1 u u) ≤ 0) ∧
      (∀ t : ℝ, 0 ≤ t → 5 ≤ ‖relAvoidancePosition aDiv0 aDiv1 u u t‖) ∧
      ¬ (0 ≤ sepQuadForm (relInitialPos aConf0 aConf1) 5
            (relAvoidanceVelocity aConf0 aConf1 u u) ∨
          tMin (relInitialPos aConf0 aConf1) (relAvoidanceVelocity aConf0 aConf1 u u) ≤ 0) ∧
      initiallyInConflict aConf0 aConf1 5 := by
  intro aDiv0 aDiv1 aConf0 aConf1 u
  have hpDiv : relInitialPos aDiv0 aDiv1 = mkVec2 10 0 := by
    ext k; fin_cases k <;> simp [aDiv0, aDiv1]
  have hvDiv : relAvoidanceVelocity aDiv0 aDiv1 u u = mkVec2 1 0 := by
    ext k; fin_cases k <;> [ (simp [aDiv0, aDiv1, u]; norm_num); simp [aDiv0, aDiv1, u] ]
  have hdiv := witnessDivergingSeparated
  have hconf : initiallyInConflict aConf0 aConf1 5 := witnessTwoAircraftAvoidance.1
  refine ⟨by rw [hpDiv, hvDiv]; exact Or.inr (by linarith [hdiv.2.1]), fun t ht ↦ ?_, ?_, hconf⟩
  · rw [relAvoidancePosition_eq, hpDiv, hvDiv]
    exact (isUniformlySeparated_iff _ _ _).mp hdiv.2.2 t ht
  · rintro (hg | ht) <;> [linarith [hconf.1]; linarith [hconf.2]]

/-- Counterexample for omitting `ManoeuvreLinking` from the displayed Model 1 constraint block:
for the initially conflicting head-on pair `(a0, a1)`, setting `f = ![false, true]` while
aircraft `0` executes the non-nominal heading turn `θ_0 = -π / 2` and aircraft `1` remains
nominal satisfies all unlinked disjunctive, cut, bound, and velocity-box constraints of Model 1
while violating `ManoeuvreLinking` (`f_0 = false` despite `u_0 ≠ nominal`). -/
theorem counterexample_model1_missing_linking :
    let a0 : Aircraft := ⟨mkVec2 10 0, mkVec2 (-6) 0, 1, Real.pi⟩
    let a1 : Aircraft := ⟨mkVec2 0 0, mkVec2 20 0, 1, 0⟩
    let b : AvoidanceBounds := ⟨1 / 2, 3 / 2, -Real.pi, Real.pi⟩
    let u0 : AvoidanceControl := ⟨1, -Real.pi / 2⟩
    let u1 : AvoidanceControl := AvoidanceControl.nominal
    let f : Fin 2 → Bool := ![false, true]
    initiallyInConflict a0 a1 5 ∧ pairDisjunctiveSeparated a0 a1 5 u0 u1 false ∧
      (if f 0 then (1 : ℝ) else 0) + (if f 1 then 1 else 0) ≥ 1 ∧
      u0 ∈ b.admissibleSet ∧ u1 ∈ b.admissibleSet ∧
      relAvoidanceVelocity a0 a1 u0 u1 ∈ (pairVelocityBox a0 a1 b b).toSet ∧
      u0 ≠ AvoidanceControl.nominal ∧ ¬ ManoeuvreLinking b u0 (f 0) := by
  intro a0 a1 b u0 u1 f
  have hw := witnessTwoAircraftAvoidance
  have hfeas := hw.2.1
  have hne : u0 ≠ AvoidanceControl.nominal := fun h ↦ by
    have hdeg := congrArg AvoidanceControl.headingDev h; simp [u0] at hdeg
  refine ⟨hw.1, hfeas.disjunctive 0 1 (by decide), by simp [f], hfeas.boundsSat 0,
    hfeas.boundsSat 1, hfeas.inBox 0 1 (by decide), hne, ?_⟩
  change ¬ ManoeuvreLinking b u0 false
  exact (manoeuvreLinking_false_iff b u0).not.mpr hne

end Papers.arxiv_2203_11990
