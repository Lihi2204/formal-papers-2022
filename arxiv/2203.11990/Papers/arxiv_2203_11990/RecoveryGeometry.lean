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

public import Papers.arxiv_2203_11990.ConflictAvoidance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovery Triangle Geometry and Pairwise Stage Separation (`arXiv:2203.11990v1`, Section 2.3)

Formalizes the continuous trajectory-recovery geometry and pairwise stage conflict-free
characterizations of Dias and Rey, *Aircraft Conflict Resolution with Trajectory Recovery Using
Mixed-Integer Programming* (`arXiv:2203.11990v1`), Section 2.3:
* orthogonal decomposition of the recovery triangle (`recoveryTriangle_pythagoras`), law-of-sines
  identity (`law_of_sines_recovery`) for the recovery angle `θ_i^r(t_i)`, nominal recovery speed
  `q_i^r = 1` (`norm_recoveryVelocity`), and exact trigonometric recovery velocity equivalence
  (`recoveryVelocity_eq_trig`);
* continuity of the switched piecewise linear trajectory (`continuous_fullTrajectory`), exact
  waypoint arrival (`fullTrajectory_reaches_target`), and counterexample to the inline nominal-ray
  recovery expression (`counterexample_recovery_velocity_formula`);
* pairwise conflict-free sets `Ω_{R_i R_j}` (`SafePairRR`), `Ω_{A_i R_j}` (`SafePairAR`), and
  `Ω_{R_i A_j}` (`SafePairRA`), with exact equivalences to continuous-time separation on
  `[max(t_i, t_j), ∞)`, `[t_j, t_i]`, and `[t_i, t_j]`.

## Main declarations

* `Papers.arxiv_2203_11990.recoveryTriangle_pythagoras`,
  `Papers.arxiv_2203_11990.law_of_sines_recovery`,
  `Papers.arxiv_2203_11990.norm_recoveryVelocity`,
  `Papers.arxiv_2203_11990.recoveryVelocity_eq_trig`,
  `Papers.arxiv_2203_11990.continuous_fullTrajectory`,
  `Papers.arxiv_2203_11990.fullTrajectory_reaches_target`,
  `Papers.arxiv_2203_11990.counterexample_recovery_velocity_formula`: recovery triangle
  geometry, trigonometric equivalence, and target arrival.
* `Papers.arxiv_2203_11990.relPosRR`, `Papers.arxiv_2203_11990.relVelRR`,
  `Papers.arxiv_2203_11990.relPosAR`, `Papers.arxiv_2203_11990.relVelAR`,
  `Papers.arxiv_2203_11990.relPosRA`, `Papers.arxiv_2203_11990.relVelRA`,
  `Papers.arxiv_2203_11990.SafePairRR`, `Papers.arxiv_2203_11990.SafePairAR`,
  `Papers.arxiv_2203_11990.SafePairRA`,
  `Papers.arxiv_2203_11990.safePairRR_iff_separated`,
  `Papers.arxiv_2203_11990.safePairAR_iff_separated`,
  `Papers.arxiv_2203_11990.safePairRA_iff_separated`: pairwise stage relative kinematics and
  exact continuous-time separation equivalences.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2203.11990v1`, Section 2.3):
* Inline recovery trajectory, recovery angle formula, Eqs. `\eqref{da}`–`\eqref{dr}`, Figure 3:
  `recoveryTriangle_pythagoras`, `law_of_sines_recovery`, `norm_recoveryVelocity`,
  `recoveryVelocity_eq_trig`, `continuous_fullTrajectory`, `fullTrajectory_reaches_target`,
  `counterexample_recovery_velocity_formula`.
* Pairwise trajectory stages `R_i R_j`, `A_i R_j`, `R_i A_j` and conflict-free sets
  `Ω_{R_i R_j}`, `Ω_{A_i R_j}`, `Ω_{R_i A_j}` (Figure 4):
  `SafePairRR`, `SafePairAR`, `SafePairRA`, `safePairRR_iff_separated`,
  `safePairAR_iff_separated`, `safePairRA_iff_separated`.

## Formalization Notes

Resolves the inline recovery position typo in Section 2.3 (`article.tex` line 531, which wrote
nominal heading `θ̂_i` and unshifted `t` in place of recovery heading `θ̂_i - θ_i^r(t_i)` and
elapsed time `t - t_i`, `counterexample_recovery_velocity_formula`) and defines `τ_{A_i R_j}` as
the smallest root of `f_{A_i R_j} = 0` rather than `g_{A_i R_j} = 0` (`article.tex` line 590); see
`README.md#formalization-notes`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2203_11990

open EuclideanGeometry

/-! ### Recovery triangle identities and exact trigonometric recovery velocity -/

/-- Orthogonal decomposition of the recovery triangle `(p̂_i, p_i^A(t_i), p̌_i)` when the target
waypoint lies along the nominal track `p̌_i = p̂_i + L (cos θ̂_i, sin θ̂_i)`:
`(d_i^a sin θ_i)² + (L - d_i^a cos θ_i)² = (d_i^r)²`. -/
theorem recoveryTriangle_pythagoras (a : Aircraft) (u : AvoidanceControl) (tRec L : ℝ)
    (ht : 0 ≤ tRec) (hq : 0 ≤ u.speedRate) (hv : 0 ≤ a.initSpeed)
    (htarget : a.targetPos =
      a.initPos + L • mkVec2 (Real.cos a.initHeading) (Real.sin a.initHeading)) :
    (avoidanceDistance a u tRec * Real.sin u.headingDev) ^ 2 +
      (L - avoidanceDistance a u tRec * Real.cos u.headingDev) ^ 2 =
      recoveryDistance a u tRec ^ 2 := by
  set eNom : EuclideanSpace ℝ (Fin 2) := mkVec2 (Real.cos a.initHeading) (Real.sin a.initHeading)
  have heNom_sq : ‖eNom‖ ^ 2 = 1 := by
    rw [norm_sq_mkVec2]; exact Real.cos_sq_add_sin_sq a.initHeading
  have hda := avoidanceDistance_eq a u tRec ht hq hv
  have hdiff : a.targetPos - a.avoidancePosition u tRec =
      L • eNom - tRec • a.avoidanceVelocity u := by
    rw [htarget, Aircraft.avoidancePosition_def]; abel
  have hcross : planarCross eNom (a.targetPos - a.avoidancePosition u tRec) =
      -(avoidanceDistance a u tRec * Real.sin u.headingDev) := by
    rw [hdiff, sub_eq_add_neg, planarCross_add_right, planarCross_smul_right, planarCross_self,
      mul_zero, zero_add, ← neg_one_smul ℝ (tRec • a.avoidanceVelocity u), planarCross_smul_right,
      planarCross_smul_right, a.avoidanceVelocity_def, planarCross_mkVec2, Real.sin_add,
      Real.cos_add, hda]
    have hcs := Real.cos_sq_add_sin_sq a.initHeading
    linear_combination -(tRec * u.speedRate * a.initSpeed * Real.sin u.headingDev * hcs)
  have hinner : inner ℝ eNom (a.targetPos - a.avoidancePosition u tRec) =
      L - avoidanceDistance a u tRec * Real.cos u.headingDev := by
    rw [hdiff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, heNom_sq, mul_one,
      inner_smul_right, a.avoidanceVelocity_def, inner_mkVec2, Real.cos_add, Real.sin_add, hda]
    have hcs := Real.cos_sq_add_sin_sq a.initHeading
    linear_combination -(tRec * u.speedRate * a.initSpeed * Real.cos u.headingDev * hcs)
  have hlag := planarCross_sq_add_inner_sq eNom (a.targetPos - a.avoidancePosition u tRec)
  have hnorm : ‖a.targetPos - a.avoidancePosition u tRec‖ = recoveryDistance a u tRec := by
    rw [recoveryDistance_def, norm_sub_rev]
  rw [heNom_sq, one_mul, hnorm, hcross, hinner] at hlag
  linarith

/-- Law-of-sines identity for the recovery triangle `(p̂_i, p_i^A(t_i), p̌_i)`: when the target
waypoint lies on the nominal track `p̌_i = p̂_i + L (cos θ̂_i, sin θ̂_i)` and `d_i^r(t_i) > 0`, the
ratio `|d_i^a(t_i) sin θ_i| / d_i^r(t_i) ≤ 1` holds automatically and the signed lateral offset
equals `d_i^a(t_i) sin θ_i = d_i^r(t_i) sin(θ_i^r(t_i))`. -/
theorem law_of_sines_recovery (a : Aircraft) (u : AvoidanceControl) (tRec L : ℝ)
    (ht : 0 ≤ tRec) (hq : 0 ≤ u.speedRate) (hv : 0 ≤ a.initSpeed)
    (htarget : a.targetPos =
      a.initPos + L • mkVec2 (Real.cos a.initHeading) (Real.sin a.initHeading))
    (hdr : 0 < recoveryDistance a u tRec) :
    let eNom : EuclideanSpace ℝ (Fin 2) :=
      mkVec2 (Real.cos a.initHeading) (Real.sin a.initHeading)
    |avoidanceDistance a u tRec * Real.sin u.headingDev| ≤ recoveryDistance a u tRec ∧
      planarCross eNom (a.avoidancePosition u tRec - a.initPos) =
        avoidanceDistance a u tRec * Real.sin u.headingDev ∧
      planarCross eNom (a.targetPos - a.avoidancePosition u tRec) =
        -(recoveryDistance a u tRec * Real.sin (recoveryAngleFormula a u tRec)) := by
  intro eNom
  have hpyth := recoveryTriangle_pythagoras a u tRec L ht hq hv htarget
  have hratio_sq : (avoidanceDistance a u tRec * Real.sin u.headingDev) ^ 2 ≤
      recoveryDistance a u tRec ^ 2 := by
    nlinarith [sq_nonneg (L - avoidanceDistance a u tRec * Real.cos u.headingDev)]
  have hratio : |avoidanceDistance a u tRec * Real.sin u.headingDev| ≤
      recoveryDistance a u tRec := by
    have habs_sq : |avoidanceDistance a u tRec * Real.sin u.headingDev| ^ 2 ≤
        recoveryDistance a u tRec ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (avoidanceDistance a u tRec * Real.sin u.headingDev)]
  have hda := avoidanceDistance_eq a u tRec ht hq hv
  have hlat : planarCross eNom (a.avoidancePosition u tRec - a.initPos) =
      avoidanceDistance a u tRec * Real.sin u.headingDev := by
    have hdiff : a.avoidancePosition u tRec - a.initPos = tRec • a.avoidanceVelocity u := by
      rw [Aircraft.avoidancePosition_def]; abel
    rw [hdiff, planarCross_smul_right, a.avoidanceVelocity_def, planarCross_mkVec2, Real.sin_add,
      Real.cos_add, hda]
    have hcs := Real.cos_sq_add_sin_sq a.initHeading
    linear_combination tRec * u.speedRate * a.initSpeed * Real.sin u.headingDev * hcs
  have hbound : -1 ≤ avoidanceDistance a u tRec * Real.sin u.headingDev /
        recoveryDistance a u tRec ∧
      avoidanceDistance a u tRec * Real.sin u.headingDev / recoveryDistance a u tRec ≤ 1 := by
    rw [abs_le] at hratio
    exact ⟨(le_div_iff₀ hdr).mpr (by linarith), (div_le_iff₀ hdr).mpr (by linarith)⟩
  have hsin_rec : Real.sin (recoveryAngleFormula a u tRec) =
      avoidanceDistance a u tRec * Real.sin u.headingDev / recoveryDistance a u tRec := by
    rw [recoveryAngleFormula_def]
    exact Real.sin_arcsin hbound.1 hbound.2
  have htarget_diff : a.targetPos - a.avoidancePosition u tRec =
      L • eNom - (a.avoidancePosition u tRec - a.initPos) := by
    rw [htarget]; abel
  refine ⟨hratio, hlat, ?_⟩
  rw [hsin_rec, mul_div_cancel₀ _ (ne_of_gt hdr), htarget_diff, sub_eq_add_neg,
    planarCross_add_right, planarCross_smul_right, planarCross_self, mul_zero, zero_add,
    ← neg_one_smul ℝ (a.avoidancePosition u tRec - a.initPos), planarCross_smul_right, hlat]
  ring

/-- The recovery ground speed equals the nominal speed `v̂_i` (`q_i^r = 1`) whenever `v̂_i ≥ 0` and
`d_i^r(t_i) > 0`. -/
theorem norm_recoveryVelocity (a : Aircraft) (u : AvoidanceControl) (tRec : ℝ)
    (hv : 0 ≤ a.initSpeed) (hdr : 0 < recoveryDistance a u tRec) :
    ‖recoveryVelocity a u tRec‖ = a.initSpeed := by
  rw [recoveryVelocity_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hv (le_of_lt hdr)), ← norm_sub_rev, ← recoveryDistance_def,
    div_mul_cancel₀ _ (ne_of_gt hdr)]

/-- Exact trigonometric representation of `recoveryVelocity`: when the target lies on the nominal
ray `p̌_i = p̂_i + L (cos θ̂_i, sin θ̂_i)` ahead of the turn point (`d_i^a cos θ_i ≤ L`) with
`d_i^r(t_i) > 0`, `recoveryVelocity` equals
`v̂_i (cos(θ̂_i - θ_i^r(t_i)), sin(θ̂_i - θ_i^r(t_i)))`. -/
theorem recoveryVelocity_eq_trig (a : Aircraft) (u : AvoidanceControl) (tRec L : ℝ)
    (ht : 0 ≤ tRec) (hq : 0 ≤ u.speedRate) (hv : 0 ≤ a.initSpeed)
    (htarget : a.targetPos =
      a.initPos + L • mkVec2 (Real.cos a.initHeading) (Real.sin a.initHeading))
    (hdr : 0 < recoveryDistance a u tRec)
    (hfwd : avoidanceDistance a u tRec * Real.cos u.headingDev ≤ L) :
    recoveryVelocity a u tRec =
      mkVec2 (a.initSpeed * Real.cos (a.initHeading - recoveryAngleFormula a u tRec))
        (a.initSpeed * Real.sin (a.initHeading - recoveryAngleFormula a u tRec)) := by
  have hpyth := recoveryTriangle_pythagoras a u tRec L ht hq hv htarget
  have hlos := law_of_sines_recovery a u tRec L ht hq hv htarget hdr
  have hratio := hlos.1
  rw [abs_le] at hratio
  have hbound : -1 ≤ avoidanceDistance a u tRec * Real.sin u.headingDev /
        recoveryDistance a u tRec ∧
      avoidanceDistance a u tRec * Real.sin u.headingDev / recoveryDistance a u tRec ≤ 1 :=
    ⟨(le_div_iff₀ hdr).mpr (by linarith), (div_le_iff₀ hdr).mpr (by linarith)⟩
  have hsin : Real.sin (recoveryAngleFormula a u tRec) =
      avoidanceDistance a u tRec * Real.sin u.headingDev / recoveryDistance a u tRec := by
    rw [recoveryAngleFormula_def]; exact Real.sin_arcsin hbound.1 hbound.2
  have hcos_nn : 0 ≤ Real.cos (recoveryAngleFormula a u tRec) := by
    rw [recoveryAngleFormula_def]; exact Real.cos_arcsin_nonneg _
  have hcos_rhs_nn : 0 ≤ (L - avoidanceDistance a u tRec * Real.cos u.headingDev) /
      recoveryDistance a u tRec := div_nonneg (by linarith) (le_of_lt hdr)
  have hcos_sq : Real.cos (recoveryAngleFormula a u tRec) ^ 2 =
      ((L - avoidanceDistance a u tRec * Real.cos u.headingDev) /
        recoveryDistance a u tRec) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (recoveryAngleFormula a u tRec)
    rw [hsin] at hsc
    have hdiv_pyth : (avoidanceDistance a u tRec * Real.sin u.headingDev /
          recoveryDistance a u tRec) ^ 2 +
        ((L - avoidanceDistance a u tRec * Real.cos u.headingDev) /
          recoveryDistance a u tRec) ^ 2 = 1 := by
      field_simp [ne_of_gt hdr]
      linarith
    linarith
  have hcos : Real.cos (recoveryAngleFormula a u tRec) =
      (L - avoidanceDistance a u tRec * Real.cos u.headingDev) / recoveryDistance a u tRec := by
    nlinarith
  have hda := avoidanceDistance_eq a u tRec ht hq hv
  have hdiff : a.targetPos - a.avoidancePosition u tRec =
      L • mkVec2 (Real.cos a.initHeading) (Real.sin a.initHeading) -
        tRec • a.avoidanceVelocity u := by
    rw [htarget, Aircraft.avoidancePosition_def]; abel
  rw [recoveryVelocity_def, hdiff, Real.cos_sub, Real.sin_sub, hcos, hsin]
  ext k; fin_cases k
  · rw [Fin.zero_eta, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mkVec2_apply_zero, mkVec2_apply_zero,
      Aircraft.avoidanceVelocity_x, Real.cos_add, hda]
    field_simp [ne_of_gt hdr]
    ring
  · rw [Fin.mk_one, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mkVec2_apply_one, mkVec2_apply_one,
      Aircraft.avoidanceVelocity_y, Real.sin_add, hda]
    field_simp [ne_of_gt hdr]
    ring

/-- Continuity of the piecewise linear trajectory `t ↦ fullTrajectory a u tRec t` on `ℝ`. -/
theorem continuous_fullTrajectory (a : Aircraft) (u : AvoidanceControl) (tRec : ℝ) :
    Continuous (fullTrajectory a u tRec) := by
  have hfun : fullTrajectory a u tRec = fun t : ℝ ↦
      if t ≤ tRec then a.avoidancePosition u t
      else a.avoidancePosition u tRec + (t - tRec) • recoveryVelocity a u tRec := by
    ext t k; rw [fullTrajectory_def]
  rw [hfun]
  have hA : Continuous (fun t : ℝ ↦ a.avoidancePosition u t) := by
    have heq : (fun t : ℝ ↦ a.avoidancePosition u t) =
        fun t : ℝ ↦ a.initPos + t • a.avoidanceVelocity u := by
      ext t k; rw [Aircraft.avoidancePosition_def]
    rw [heq]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hR : Continuous (fun t : ℝ ↦
      a.avoidancePosition u tRec + (t - tRec) • recoveryVelocity a u tRec) :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  exact Continuous.if_le hA hR continuous_id continuous_const (fun t ht ↦ by subst ht; simp)

/-- Under `v̂_i > 0` and `d_i^r(t_i) > 0`, `fullTrajectory` reaches the target waypoint `p̌_i`
exactly at arrival time `t_i + d_i^r(t_i) / v̂_i`. -/
theorem fullTrajectory_reaches_target (a : Aircraft) (u : AvoidanceControl) (tRec : ℝ)
    (hv : 0 < a.initSpeed) (hdr : 0 < recoveryDistance a u tRec) :
    fullTrajectory a u tRec (tRec + recoveryDistance a u tRec / a.initSpeed) = a.targetPos := by
  have hge : tRec ≤ tRec + recoveryDistance a u tRec / a.initSpeed :=
    le_add_of_nonneg_right (le_of_lt (div_pos hdr hv))
  rw [fullTrajectory_of_ge a u hge, add_sub_cancel_left, recoveryVelocity_def, smul_smul]
  have hprod :
      recoveryDistance a u tRec / a.initSpeed * (a.initSpeed / recoveryDistance a u tRec) = 1 := by
    field_simp [ne_of_gt hv, ne_of_gt hdr]
  rw [hprod, one_smul]
  abel

/-- Counterexample for the inline recovery trajectory formula using nominal heading `θ̂_i`:
when aircraft `a` starts at `(0, 0)` with `θ̂ = 0`, `v̂ = 1 > 0`, target `(10, 0)`, and deviates
with `q = 1, θ = π/2` until `t_i = 1` (reaching `(0, 1)`), continuing along nominal heading
`θ̂ = 0` stays on the line `y = 1` and never reaches `(10, 0)` for any `t : ℝ`. -/
theorem counterexample_recovery_velocity_formula :
    let a : Aircraft := ⟨mkVec2 0 0, mkVec2 10 0, 1, 0⟩
    let u : AvoidanceControl := ⟨1, Real.pi / 2⟩
    0 < a.initSpeed ∧
      ∀ t : ℝ, a.avoidancePosition u 1 + t • a.nominalVelocity ≠ a.targetPos := by
  intro a u
  refine ⟨by norm_num [a], fun t h ↦ ?_⟩
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
  simp [a, u] at h1

/-! ### Pairwise stage kinematics and conflict-free sets `Ω_{RR}`, `Ω_{AR}`, `Ω_{RA}` -/

/-- Relative position at `max(t_i, t_j)` when both aircraft have entered recovery (`R_i R_j`). -/
noncomputable def relPosRR (ai aj : Aircraft) (ui uj : AvoidanceControl) (ti tj : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  fullTrajectory ai ui ti (max ti tj) - fullTrajectory aj uj tj (max ti tj)

/-- Relative velocity during the `R_i R_j` phase (`v_i^R(t_i) - v_j^R(t_j)`). -/
noncomputable def relVelRR (ai aj : Aircraft) (ui uj : AvoidanceControl) (ti tj : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  recoveryVelocity ai ui ti - recoveryVelocity aj uj tj

/-- Relative position at `t_j` when aircraft `j` enters recovery while `i` remains in avoidance. -/
noncomputable def relPosAR (ai aj : Aircraft) (ui uj : AvoidanceControl) (tj : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ai.avoidancePosition ui tj - aj.avoidancePosition uj tj

/-- Relative velocity during the `A_i R_j` phase (`v_i^A - v_j^R(t_j)`). -/
noncomputable def relVelAR (ai aj : Aircraft) (ui uj : AvoidanceControl) (tj : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ai.avoidanceVelocity ui - recoveryVelocity aj uj tj

/-- Relative position at `t_i` when aircraft `i` enters recovery while `j` remains in avoidance. -/
noncomputable def relPosRA (ai aj : Aircraft) (ui uj : AvoidanceControl) (ti : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ai.avoidancePosition ui ti - aj.avoidancePosition uj ti

/-- Relative velocity during the `R_i A_j` phase (`v_i^R(t_i) - v_j^A`). -/
noncomputable def relVelRA (ai aj : Aircraft) (ui uj : AvoidanceControl) (ti : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  recoveryVelocity ai ui ti - aj.avoidanceVelocity uj

/-- Definitional unfolding of `relPosRR`. -/
theorem relPosRR_def (ai aj : Aircraft) (ui uj : AvoidanceControl) (ti tj : ℝ) :
    relPosRR ai aj ui uj ti tj =
      fullTrajectory ai ui ti (max ti tj) - fullTrajectory aj uj tj (max ti tj) := by rfl

/-- Definitional unfolding of `relVelRR`. -/
theorem relVelRR_def (ai aj : Aircraft) (ui uj : AvoidanceControl) (ti tj : ℝ) :
    relVelRR ai aj ui uj ti tj = recoveryVelocity ai ui ti - recoveryVelocity aj uj tj := by rfl

/-- Definitional unfolding of `relPosAR`. -/
theorem relPosAR_def (ai aj : Aircraft) (ui uj : AvoidanceControl) (tj : ℝ) :
    relPosAR ai aj ui uj tj = ai.avoidancePosition ui tj - aj.avoidancePosition uj tj := by rfl

/-- Definitional unfolding of `relVelAR`. -/
theorem relVelAR_def (ai aj : Aircraft) (ui uj : AvoidanceControl) (tj : ℝ) :
    relVelAR ai aj ui uj tj = ai.avoidanceVelocity ui - recoveryVelocity aj uj tj := by rfl

/-- Definitional unfolding of `relPosRA`. -/
theorem relPosRA_def (ai aj : Aircraft) (ui uj : AvoidanceControl) (ti : ℝ) :
    relPosRA ai aj ui uj ti = ai.avoidancePosition ui ti - aj.avoidancePosition uj ti := by rfl

/-- Definitional unfolding of `relVelRA`. -/
theorem relVelRA_def (ai aj : Aircraft) (ui uj : AvoidanceControl) (ti : ℝ) :
    relVelRA ai aj ui uj ti = recoveryVelocity ai ui ti - aj.avoidanceVelocity uj := by rfl

/-- Pairwise conflict-free recovery-time condition `Ω_{R_i R_j}`:
`g_{R_i R_j}(t_i, t_j) ≥ 0 ∨ t_{min, R_i R_j}(t_i, t_j) ≤ 0`. -/
def SafePairRR (ai aj : Aircraft) (ui uj : AvoidanceControl) (d ti tj : ℝ) : Prop :=
  0 ≤ sepQuadForm (relPosRR ai aj ui uj ti tj) d (relVelRR ai aj ui uj ti tj) ∨
    tMin (relPosRR ai aj ui uj ti tj) (relVelRR ai aj ui uj ti tj) ≤ 0

/-- Pairwise conflict-free condition `Ω_{A_i R_j}` (for `t_j ≤ t_i`):
`g_{A_i R_j}(t_j) ≥ 0 ∨ t_{min, A_i R_j}(t_j) ≤ 0 ∨ t_i - t_j ≤ τ_{A_i R_j}(t_j)`. -/
def SafePairAR (ai aj : Aircraft) (ui uj : AvoidanceControl) (d ti tj : ℝ) : Prop :=
  0 ≤ sepQuadForm (relPosAR ai aj ui uj tj) d (relVelAR ai aj ui uj tj) ∨
    tMin (relPosAR ai aj ui uj tj) (relVelAR ai aj ui uj tj) ≤ 0 ∨
    ti - tj ≤ conflictEntryTime (relPosAR ai aj ui uj tj) (relVelAR ai aj ui uj tj) d

/-- Pairwise conflict-free condition `Ω_{R_i A_j}` (for `t_i ≤ t_j`):
`g_{R_i A_j}(t_i) ≥ 0 ∨ t_{min, R_i A_j}(t_i) ≤ 0 ∨ t_j - t_i ≤ τ_{R_i A_j}(t_i)`. -/
def SafePairRA (ai aj : Aircraft) (ui uj : AvoidanceControl) (d ti tj : ℝ) : Prop :=
  0 ≤ sepQuadForm (relPosRA ai aj ui uj ti) d (relVelRA ai aj ui uj ti) ∨
    tMin (relPosRA ai aj ui uj ti) (relVelRA ai aj ui uj ti) ≤ 0 ∨
    tj - ti ≤ conflictEntryTime (relPosRA ai aj ui uj ti) (relVelRA ai aj ui uj ti) d

/-- Definitional unfolding of `SafePairRR`. -/
theorem safePairRR_def (ai aj : Aircraft) (ui uj : AvoidanceControl) (d ti tj : ℝ) :
    SafePairRR ai aj ui uj d ti tj =
      (0 ≤ sepQuadForm (relPosRR ai aj ui uj ti tj) d (relVelRR ai aj ui uj ti tj) ∨
        tMin (relPosRR ai aj ui uj ti tj) (relVelRR ai aj ui uj ti tj) ≤ 0) := by rfl

/-- Definitional unfolding of `SafePairAR`. -/
theorem safePairAR_def (ai aj : Aircraft) (ui uj : AvoidanceControl) (d ti tj : ℝ) :
    SafePairAR ai aj ui uj d ti tj =
      (0 ≤ sepQuadForm (relPosAR ai aj ui uj tj) d (relVelAR ai aj ui uj tj) ∨
        tMin (relPosAR ai aj ui uj tj) (relVelAR ai aj ui uj tj) ≤ 0 ∨
        ti - tj ≤ conflictEntryTime (relPosAR ai aj ui uj tj) (relVelAR ai aj ui uj tj) d) := by rfl

/-- Definitional unfolding of `SafePairRA`. -/
theorem safePairRA_def (ai aj : Aircraft) (ui uj : AvoidanceControl) (d ti tj : ℝ) :
    SafePairRA ai aj ui uj d ti tj =
      (0 ≤ sepQuadForm (relPosRA ai aj ui uj ti) d (relVelRA ai aj ui uj ti) ∨
        tMin (relPosRA ai aj ui uj ti) (relVelRA ai aj ui uj ti) ≤ 0 ∨
        tj - ti ≤ conflictEntryTime (relPosRA ai aj ui uj ti) (relVelRA ai aj ui uj ti) d) := by rfl

/-- Exact equivalence for the `R_i R_j` phase: assuming separation at `max(t_i, t_j)`, `SafePairRR`
holds if and only if the piecewise trajectories remain separated on `[max(t_i, t_j), ∞)`. -/
theorem safePairRR_iff_separated {ai aj : Aircraft} {ui uj : AvoidanceControl} {d ti tj : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖relPosRR ai aj ui uj ti tj‖) :
    SafePairRR ai aj ui uj d ti tj ↔
      ∀ t : ℝ, max ti tj ≤ t →
        d ≤ ‖fullTrajectory ai ui ti t - fullTrajectory aj uj tj t‖ := by
  have hshift :
      (∀ t : ℝ, max ti tj ≤ t →
        d ≤ ‖fullTrajectory ai ui ti t - fullTrajectory aj uj tj t‖) ↔
      IsUniformlySeparated (relPosRR ai aj ui uj ti tj) (relVelRR ai aj ui uj ti tj) d := by
    rw [isUniformlySeparated_iff]
    constructor
    · intro h s hs
      have ht : max ti tj ≤ max ti tj + s := by linarith
      have hgei : ti ≤ max ti tj + s := le_trans (le_max_left _ _) ht
      have hgej : tj ≤ max ti tj + s := le_trans (le_max_right _ _) ht
      have hspec := h (max ti tj + s) ht
      have heq : fullTrajectory ai ui ti (max ti tj + s) -
          fullTrajectory aj uj tj (max ti tj + s) =
          relPosRR ai aj ui uj ti tj + s • relVelRR ai aj ui uj ti tj := by
        rw [fullTrajectory_of_ge ai ui hgei, fullTrajectory_of_ge aj uj hgej, relPosRR_def,
          fullTrajectory_of_ge ai ui (le_max_left _ _),
          fullTrajectory_of_ge aj uj (le_max_right _ _), relVelRR_def]
        have hi : max ti tj + s - ti = (max ti tj - ti) + s := by ring
        have hj : max ti tj + s - tj = (max ti tj - tj) + s := by ring
        rw [hi, hj, add_smul, add_smul, smul_sub]
        abel
      rwa [heq] at hspec
    · intro h t ht
      have hspec := h (t - max ti tj) (sub_nonneg.mpr ht)
      have hgei : ti ≤ t := le_trans (le_max_left _ _) ht
      have hgej : tj ≤ t := le_trans (le_max_right _ _) ht
      have heq : fullTrajectory ai ui ti t - fullTrajectory aj uj tj t =
          relPosRR ai aj ui uj ti tj + (t - max ti tj) • relVelRR ai aj ui uj ti tj := by
        rw [fullTrajectory_of_ge ai ui hgei, fullTrajectory_of_ge aj uj hgej, relPosRR_def,
          fullTrajectory_of_ge ai ui (le_max_left _ _),
          fullTrajectory_of_ge aj uj (le_max_right _ _), relVelRR_def]
        have hi : t - ti = (max ti tj - ti) + (t - max ti tj) := by ring
        have hj : t - tj = (max ti tj - tj) + (t - max ti tj) := by ring
        rw [hi, hj, add_smul, add_smul, smul_sub]
        abel
      rwa [heq]
  rw [hshift, isUniformlySeparated_iff_sepQuadForm_or_tMin hd hinit, safePairRR_def]

/-- Exact equivalence for the `A_i R_j` phase (`t_j ≤ t_i`): assuming separation at `t_j`,
`SafePairAR` holds if and only if the piecewise trajectories remain separated on `[t_j, t_i]`. -/
theorem safePairAR_iff_separated {ai aj : Aircraft} {ui uj : AvoidanceControl} {d ti tj : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖relPosAR ai aj ui uj tj‖) :
    SafePairAR ai aj ui uj d ti tj ↔
      ∀ t : ℝ, t ∈ Set.Icc tj ti →
        d ≤ ‖fullTrajectory ai ui ti t - fullTrajectory aj uj tj t‖ := by
  have hshift :
      (∀ t : ℝ, t ∈ Set.Icc tj ti →
        d ≤ ‖fullTrajectory ai ui ti t - fullTrajectory aj uj tj t‖) ↔
      IsSeparatedOn (relPosAR ai aj ui uj tj) (relVelAR ai aj ui uj tj)
        d (Set.Icc 0 (ti - tj)) := by
    rw [isSeparatedOn_iff]
    constructor
    · intro h s ⟨hs0, hsd⟩
      have hmem : tj + s ∈ Set.Icc tj ti := ⟨by linarith, by linarith⟩
      have hspec := h (tj + s) hmem
      have heq : fullTrajectory ai ui ti (tj + s) - fullTrajectory aj uj tj (tj + s) =
          relPosAR ai aj ui uj tj + s • relVelAR ai aj ui uj tj := by
        rw [fullTrajectory_of_le ai ui hmem.2, fullTrajectory_of_ge aj uj hmem.1,
          add_sub_cancel_left, relPosAR_def, relVelAR_def, Aircraft.avoidancePosition_def,
          Aircraft.avoidancePosition_def, Aircraft.avoidancePosition_def, add_smul, smul_sub]
        abel
      rwa [heq] at hspec
    · intro h t ⟨htj, hti⟩
      have hspec := h (t - tj) ⟨by linarith, by linarith⟩
      have heq : fullTrajectory ai ui ti t - fullTrajectory aj uj tj t =
          relPosAR ai aj ui uj tj + (t - tj) • relVelAR ai aj ui uj tj := by
        rw [fullTrajectory_of_le ai ui hti, fullTrajectory_of_ge aj uj htj,
          relPosAR_def, relVelAR_def, Aircraft.avoidancePosition_def,
          Aircraft.avoidancePosition_def, Aircraft.avoidancePosition_def]
        have ht_eq : t • ai.avoidanceVelocity ui =
            tj • ai.avoidanceVelocity ui + (t - tj) • ai.avoidanceVelocity ui := by
          rw [← add_smul]; congr 1; ring
        rw [ht_eq, smul_sub]
        abel
      rwa [heq]
  rw [hshift, isSeparatedOn_Icc_iff hd hinit, safePairAR_def]

/-- Exact equivalence for the `R_i A_j` phase (`t_i ≤ t_j`): assuming separation at `t_i`,
`SafePairRA` holds if and only if the piecewise trajectories remain separated on `[t_i, t_j]`. -/
theorem safePairRA_iff_separated {ai aj : Aircraft} {ui uj : AvoidanceControl} {d ti tj : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖relPosRA ai aj ui uj ti‖) :
    SafePairRA ai aj ui uj d ti tj ↔
      ∀ t : ℝ, t ∈ Set.Icc ti tj →
        d ≤ ‖fullTrajectory ai ui ti t - fullTrajectory aj uj tj t‖ := by
  have hshift :
      (∀ t : ℝ, t ∈ Set.Icc ti tj →
        d ≤ ‖fullTrajectory ai ui ti t - fullTrajectory aj uj tj t‖) ↔
      IsSeparatedOn (relPosRA ai aj ui uj ti) (relVelRA ai aj ui uj ti)
        d (Set.Icc 0 (tj - ti)) := by
    rw [isSeparatedOn_iff]
    constructor
    · intro h s ⟨hs0, hsd⟩
      have hmem : ti + s ∈ Set.Icc ti tj := ⟨by linarith, by linarith⟩
      have hspec := h (ti + s) hmem
      have heq : fullTrajectory ai ui ti (ti + s) - fullTrajectory aj uj tj (ti + s) =
          relPosRA ai aj ui uj ti + s • relVelRA ai aj ui uj ti := by
        rw [fullTrajectory_of_ge ai ui hmem.1, fullTrajectory_of_le aj uj hmem.2,
          add_sub_cancel_left, relPosRA_def, relVelRA_def, Aircraft.avoidancePosition_def,
          Aircraft.avoidancePosition_def, Aircraft.avoidancePosition_def, add_smul, smul_sub]
        abel
      rwa [heq] at hspec
    · intro h t ⟨hti, htj⟩
      have hspec := h (t - ti) ⟨by linarith, by linarith⟩
      have heq : fullTrajectory ai ui ti t - fullTrajectory aj uj tj t =
          relPosRA ai aj ui uj ti + (t - ti) • relVelRA ai aj ui uj ti := by
        rw [fullTrajectory_of_ge ai ui hti, fullTrajectory_of_le aj uj htj,
          relPosRA_def, relVelRA_def, Aircraft.avoidancePosition_def,
          Aircraft.avoidancePosition_def, Aircraft.avoidancePosition_def]
        have ht_eq : t • aj.avoidanceVelocity uj =
            ti • aj.avoidanceVelocity uj + (t - ti) • aj.avoidanceVelocity uj := by
          rw [← add_smul]; congr 1; ring
        rw [ht_eq, smul_sub]
        abel
      rwa [heq]
  rw [hshift, isSeparatedOn_Icc_iff hd hinit, safePairRA_def]

end Papers.arxiv_2203_11990
