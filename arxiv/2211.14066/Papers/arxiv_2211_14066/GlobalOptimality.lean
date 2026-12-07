module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Tyburec, Michal Kočvara, Martin
   Kružík, "Global weight optimization of frame structures with polynomial programming",
   arXiv:2211.14066, https://arxiv.org/abs/2211.14066, DOI:
   https://doi.org/10.1007/s00158-023-03715-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14066.Scalarization
public import Papers.arxiv_2211_14066.ScaledHierarchy

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Feasible Upper-Bound Recovery and Global Optimality Certificates

This module formalizes the ray-scaled upper-bound structural weight from Section 3.4.1 and the
feasible upper-bound recovery, zero-constant stiffness specialization, global `ε`-optimality
certificate, and asymptotic zero optimality gap under convexity of the global minimizer set from
Section 3.4.2 of Tyburec, Kočvara, and Kružík (`arXiv:2211.14066v2`) under standard Lean axioms,
together with two-element convex non-singleton and non-convex cubic sharpness witnesses.

## Main declarations

* `Papers.arxiv_2211_14066.StructuralFrame.rayUpperBoundWeight`,
  `Papers.arxiv_2211_14066.StructuralFrame.sInf_complianceSet_lt_of_exists_strict`,
  `Papers.arxiv_2211_14066.StructuralFrame.sInf_complianceSet_lt_of_stiffnessConst_eq_zero`:
  strictly positive ray upper-bound weight and primal feasibility.
* `Papers.arxiv_2211_14066.StructuralFrame.recoveredDesign`,
  `Papers.arxiv_2211_14066.StructuralFrame.isEquilibriumFeasible_recoveredDesign`,
  `Papers.arxiv_2211_14066.StructuralFrame.isSDPFeasible_recoveredDesign`,
  `Papers.arxiv_2211_14066.StructuralFrame.optWeight_le_weight_recoveredDesign`,
  `Papers.arxiv_2211_14066.StructuralFrame.weight_recoveredDesign_eq`:
  feasible primal design recovery from unscaled first-order moments.
* `Papers.arxiv_2211_14066.StructuralFrame.optimalityGapCert`,
  `Papers.arxiv_2211_14066.StructuralFrame.optimalityGapCert_eq_mul_scaledWeightPoly`,
  `Papers.arxiv_2211_14066.StructuralFrame.optimalityGapCert_nonneg`,
  `Papers.arxiv_2211_14066.StructuralFrame.eps_global_optimality_of_optimalityGapCert_le`:
  global `ε`-optimality sufficiency certificate.
* `Papers.arxiv_2211_14066.StructuralFrame.tendsto_optimalityGapCert_zero_of_convex_globalMinSet`,
  `Papers.arxiv_2211_14066.StructuralFrame.tendsto_weight_recoveredDesign_of_convex_globalMinSet`:
  asymptotic zero optimality gap when `globalMinSet` is convex.
* `Papers.arxiv_2211_14066.linearTwoBarFrame`,
  `Papers.arxiv_2211_14066.cubicTwoBarFrame`:
  non-singleton convex global-minimizer witness and non-convex cubic frame witnessing persistent
  strictly positive optimality gap `≥ 1 / 2`.

## Source correspondence

* Section `sec:msos`, equation `eq:ubweight` (`document.tex` lines 377–382):
  `StructuralFrame.rayUpperBoundWeight`, `StructuralFrame.weight_optRayScale_smul`,
  `StructuralFrame.sInf_complianceSet_lt_of_exists_strict`,
  `StructuralFrame.sInf_complianceSet_lt_of_stiffnessConst_eq_zero`, and
  `StructuralFrame.isSDPFeasible_and_optWeight_le_rayUpperBoundWeight_of_pos`.
* Theorem `th:ubound` (`document.tex` lines 425–430):
  `StructuralFrame.recoveredDesign`, `StructuralFrame.isEquilibriumFeasible_recoveredDesign`,
  `StructuralFrame.isSDPFeasible_recoveredDesign`,
  `StructuralFrame.optWeight_le_weight_recoveredDesign`, and
  `StructuralFrame.weight_recoveredDesign_eq`.
* Remark `rem:upp0` (`document.tex` lines 432–434):
  `StructuralFrame.sInf_rayComplianceSet_unscaledFirstMoment_lt_of_stiffnessConst_eq_zero`,
  `StructuralFrame.isEquilibriumFeasible_recoveredDesign_of_stiffnessConst_eq_zero`, and
  `StructuralFrame.exists_stiffnessConst_ne_zero_and_unscaledFirstMoment_eq_zero_of_not_sInf_lt`.
* Proposition `prop:sufficient` (`document.tex` lines 438–446):
  `StructuralFrame.optimalityGapCert`,
  `StructuralFrame.optimalityGapCert_eq_mul_scaledWeightPoly`,
  `StructuralFrame.weight_recoveredDesign_sub_optWeight_le_optimalityGapCert`,
  `StructuralFrame.optimalityGapCert_nonneg`, and
  `StructuralFrame.eps_global_optimality_of_optimalityGapCert_le`.
* Asymptotic zero-gap theorem (`document.tex` lines 450–465):
  `StructuralFrame.eventually_rayFeasible_and_optRayScale_le_of_convex_globalMinSet`,
  `StructuralFrame.eventually_isEquilibriumFeasible_recoveredDesign_of_convex_globalMinSet`,
  `StructuralFrame.tendsto_optimalityGapCert_zero_of_convex_globalMinSet`, and
  `StructuralFrame.tendsto_weight_recoveredDesign_of_convex_globalMinSet`.

## Formalization Notes

None.
-/

public section

open MvPolynomial Filter
open scoped Matrix MatrixOrder Topology

namespace Papers.arxiv_2211_14066

namespace StructuralFrame

/-! ### 1. Ray-Scaled Upper-Bound Weight on Strictly Positive Reference Designs -/

/-- Any nonnegative equilibrium-solvable design with strict compliance slack `c_j(a) < c̄_j`
certifies `sInf (complianceSet j) < c̄_j`. -/
theorem sInf_complianceSet_lt_of_exists_strict (P : StructuralFrame) (j : Fin P.nlc)
    (h : ∃ a, (∀ e, 0 ≤ a e) ∧ P.InStiffnessRange j a ∧ P.compliance j a < P.compBound j) :
    sInf (P.complianceSet j) < P.compBound j := by
  obtain ⟨a, ha, hfa, hlt⟩ := h
  have hmem : P.compliance j a ∈ P.complianceSet j := ⟨a, ha, hfa, rfl⟩
  refine (csInf_le ⟨0, ?_⟩ hmem).trans_lt hlt
  rintro _ ⟨b, _, _, rfl⟩
  exact P.compliance_nonneg j b

/-- When the design-independent stiffness `K_{j,0}` vanishes in an admissible positive-definite
frame, the global compliance infimum `sInf (complianceSet j)` equals `0` and is strictly below
`compBound j`. -/
theorem sInf_complianceSet_lt_of_stiffnessConst_eq_zero {P : StructuralFrame}
    (hP : P.IsAdmissible) (hpos : P.IsPosDefOnPos) {j : Fin P.nlc}
    (hK0 : P.stiffnessConst j = 0) :
    sInf (P.complianceSet j) < P.compBound j := by
  have hpos1 : ∀ e : Fin P.ne, 0 < (fun _ ↦ (1 : ℝ)) e := fun _ ↦ zero_lt_one
  have heq := P.sInf_rayComplianceSet_eq_of_pos hP hpos j hpos1
  have hzero := P.sInf_rayComplianceSet_eq_zero_of_stiffnessConst_eq_zero hP hpos j hK0
    (fun e ↦ (hpos1 e).le) (P.inStiffnessRange_of_posDef hpos hpos1 j)
  rw [← heq, hzero]
  exact hP.compBound_pos j

/-- Upper-bound structural weight `optRayScale a_tilde * weight a_tilde` obtained by optimal
univariate scaling along the ray generated by `a_tilde`. -/
noncomputable def rayUpperBoundWeight (P : StructuralFrame) (a_tilde : Fin P.ne → ℝ) : ℝ :=
  P.optRayScale a_tilde * P.weight a_tilde

theorem rayUpperBoundWeight_def (P : StructuralFrame) (a_tilde : Fin P.ne → ℝ) :
    P.rayUpperBoundWeight a_tilde = P.optRayScale a_tilde * P.weight a_tilde := by rfl

/-- The weight of the optimally scaled ray design `(optRayScale a_tilde) • a_tilde` equals
`rayUpperBoundWeight a_tilde`. -/
theorem weight_optRayScale_smul (P : StructuralFrame) (a_tilde : Fin P.ne → ℝ) :
    P.weight ((P.optRayScale a_tilde) • a_tilde) = P.rayUpperBoundWeight a_tilde := by
  rw [P.weight_smul, P.rayUpperBoundWeight_def]

/-- For any strictly positive reference design `a_tilde > 0` in an admissible positive-definite
frame with `sInf (complianceSet j) < compBound j` for all `j`, `(optRayScale a_tilde) • a_tilde`
is both equilibrium-feasible and semidefinite-feasible, and `rayUpperBoundWeight a_tilde` is a
nonnegative upper bound on `optWeight`. -/
theorem isSDPFeasible_and_optWeight_le_rayUpperBoundWeight_of_pos {P : StructuralFrame}
    (hP : P.IsAdmissible) (hpos : P.IsPosDefOnPos) {a_tilde : Fin P.ne → ℝ}
    (ha_tilde : ∀ e, 0 < a_tilde e) (hinf : ∀ j, sInf (P.complianceSet j) < P.compBound j) :
    P.IsEquilibriumFeasible ((P.optRayScale a_tilde) • a_tilde) ∧
      P.IsSDPFeasible ((P.optRayScale a_tilde) • a_tilde) ∧
      0 ≤ P.rayUpperBoundWeight a_tilde ∧
      P.optWeight ≤ P.rayUpperBoundWeight a_tilde := by
  have ha_nn : ∀ e, 0 ≤ a_tilde e := fun e ↦ (ha_tilde e).le
  have hf_tilde : ∀ j, P.InStiffnessRange j a_tilde :=
    fun j ↦ P.inStiffnessRange_of_posDef hpos ha_tilde j
  have hray_lt : ∀ j, sInf (P.rayComplianceSet j a_tilde) < P.compBound j := fun j ↦ by
    rw [P.sInf_rayComplianceSet_eq_of_pos hP hpos j ha_tilde]
    exact hinf j
  obtain ⟨δ, hδ, hcomp, _⟩ := P.nonempty_rayFeasible_of_sInf_lt hP ha_nn hf_tilde hray_lt
  have hne : {δ : ℝ | 0 < δ ∧ ∀ j, P.rayCompliance j a_tilde δ ≤ P.compBound j}.Nonempty :=
    ⟨δ, hδ, hcomp⟩
  have hfeas := (P.isSDPFeasible_optRayScale_smul hP ha_nn hf_tilde hne).2.1
  have hopt_le : P.optWeight ≤ P.rayUpperBoundWeight a_tilde := by
    rw [← P.weight_optRayScale_smul]
    exact P.optWeight_le_weight_optRayScale_smul hP ha_nn hf_tilde hne
  exact ⟨(P.isEquilibriumFeasible_iff_isSDPFeasible hP _).mpr hfeas, hfeas,
    (P.optWeight_nonneg hP).trans hopt_le, hopt_le⟩

/-! ### 2. Feasible Primal Upper Bounds from First-Order Moments -/

/-- Primal design vector `(optRayScale (unscaledFirstMoment w_bar L)) • unscaledFirstMoment w_bar L`
recovered by optimal positive-ray scaling of the unscaled first-order moments of `L`. -/
noncomputable def recoveredDesign (P : StructuralFrame) (w_bar : ℝ)
    (L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ) : Fin P.ne → ℝ :=
  (P.optRayScale (P.unscaledFirstMoment w_bar L)) • P.unscaledFirstMoment w_bar L

theorem recoveredDesign_def (P : StructuralFrame) (w_bar : ℝ)
    (L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ) :
    P.recoveredDesign w_bar L =
      (P.optRayScale (P.unscaledFirstMoment w_bar L)) • P.unscaledFirstMoment w_bar L := by rfl

@[simp, grind =] theorem recoveredDesign_apply (P : StructuralFrame) (w_bar : ℝ)
    (L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ) (e : Fin P.ne) :
    P.recoveredDesign w_bar L e =
      P.optRayScale (P.unscaledFirstMoment w_bar L) * P.unscaledFirstMoment w_bar L e := by rfl

private theorem nonempty_isSDPFeasible_of_isEquilibriumFeasible {P : StructuralFrame}
    (hP : P.IsAdmissible) (hne : {a | P.IsEquilibriumFeasible a}.Nonempty) :
    {a | P.IsSDPFeasible a}.Nonempty := by
  obtain ⟨a, ha⟩ := hne
  exact ⟨a, (P.isEquilibriumFeasible_iff_isSDPFeasible hP a).mp ha⟩

private theorem isSDPFeasible_recoveredDesign_of_nonempty_ray {P : StructuralFrame}
    (hP : P.IsAdmissible) (hne : {a | P.IsEquilibriumFeasible a}.Nonempty) {w_bar : ℝ}
    (hw : P.optWeight ≤ w_bar) {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : P.IsScaledMomentFeasible w_bar r L)
    (hray : {δ : ℝ | 0 < δ ∧
      ∀ j, P.rayCompliance j (P.unscaledFirstMoment w_bar L) δ ≤ P.compBound j}.Nonempty) :
    P.IsSDPFeasible (P.recoveredDesign w_bar L) := by
  have hw0 : 0 ≤ w_bar := (P.optWeight_nonneg hP).trans hw
  have hne_sdp := nonempty_isSDPFeasible_of_isEquilibriumFeasible hP hne
  rw [P.recoveredDesign_def]
  exact (P.isSDPFeasible_optRayScale_smul hP (P.unscaledFirstMoment_nonneg hP hw0 hL)
    (P.inStiffnessRange_unscaledFirstMoment hP hne_sdp hw hL) hray).2.1

private theorem nonempty_ray_of_sInf_lt_unscaledFirstMoment {P : StructuralFrame}
    (hP : P.IsAdmissible) (hne : {a | P.IsEquilibriumFeasible a}.Nonempty) {w_bar : ℝ}
    (hw : P.optWeight ≤ w_bar) {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : P.IsScaledMomentFeasible w_bar r L)
    (hinf : ∀ j, sInf (P.rayComplianceSet j (P.unscaledFirstMoment w_bar L)) < P.compBound j) :
    {δ : ℝ | 0 < δ ∧
      ∀ j, P.rayCompliance j (P.unscaledFirstMoment w_bar L) δ ≤ P.compBound j}.Nonempty := by
  have hw0 : 0 ≤ w_bar := (P.optWeight_nonneg hP).trans hw
  have hne_sdp := nonempty_isSDPFeasible_of_isEquilibriumFeasible hP hne
  obtain ⟨δ, hδ, hcomp, _⟩ := P.nonempty_rayFeasible_of_sInf_lt hP
    (P.unscaledFirstMoment_nonneg hP hw0 hL)
    (P.inStiffnessRange_unscaledFirstMoment hP hne_sdp hw hL) hinf
  exact ⟨δ, hδ, hcomp⟩

/-- In a solvable admissible frame with `optWeight ≤ w_bar`, for any scaled-moment-feasible
functional `L` whose unscaled first-order moment ray satisfies `sInf c_j(δ) < c̄_j` for all `j`,
`recoveredDesign w_bar L` is semidefinite-feasible. -/
theorem isSDPFeasible_recoveredDesign {P : StructuralFrame} (hP : P.IsAdmissible)
    (hne : {a | P.IsEquilibriumFeasible a}.Nonempty) {w_bar : ℝ} (hw : P.optWeight ≤ w_bar)
    {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (hL : P.IsScaledMomentFeasible w_bar r L)
    (hinf : ∀ j, sInf (P.rayComplianceSet j (P.unscaledFirstMoment w_bar L)) < P.compBound j) :
    P.IsSDPFeasible (P.recoveredDesign w_bar L) :=
  isSDPFeasible_recoveredDesign_of_nonempty_ray hP hne hw hL
    (nonempty_ray_of_sInf_lt_unscaledFirstMoment hP hne hw hL hinf)

/-- In a solvable admissible frame with `optWeight ≤ w_bar`, for any scaled-moment-feasible
functional `L` whose unscaled first-order moment ray satisfies `sInf c_j(δ) < c̄_j` for all `j`,
`recoveredDesign w_bar L` is equilibrium-feasible for the original frame problem. -/
theorem isEquilibriumFeasible_recoveredDesign {P : StructuralFrame} (hP : P.IsAdmissible)
    (hne : {a | P.IsEquilibriumFeasible a}.Nonempty) {w_bar : ℝ} (hw : P.optWeight ≤ w_bar)
    {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (hL : P.IsScaledMomentFeasible w_bar r L)
    (hinf : ∀ j, sInf (P.rayComplianceSet j (P.unscaledFirstMoment w_bar L)) < P.compBound j) :
    P.IsEquilibriumFeasible (P.recoveredDesign w_bar L) :=
  (P.isEquilibriumFeasible_iff_isSDPFeasible hP _).mpr
    (P.isSDPFeasible_recoveredDesign hP hne hw hL hinf)

/-- Under the ray-infimum condition on `unscaledFirstMoment w_bar L`, the weight of
`recoveredDesign w_bar L` bounds `optWeight` from above. -/
theorem optWeight_le_weight_recoveredDesign {P : StructuralFrame} (hP : P.IsAdmissible)
    (hne : {a | P.IsEquilibriumFeasible a}.Nonempty) {w_bar : ℝ} (hw : P.optWeight ≤ w_bar)
    {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (hL : P.IsScaledMomentFeasible w_bar r L)
    (hinf : ∀ j, sInf (P.rayComplianceSet j (P.unscaledFirstMoment w_bar L)) < P.compBound j) :
    P.optWeight ≤ P.weight (P.recoveredDesign w_bar L) :=
  P.optWeight_le_of_isSDPFeasible hP (P.isSDPFeasible_recoveredDesign hP hne hw hL hinf)

/-- For any normalized linear functional (`L 1 = 1`) in an admissible frame, the weight of
`recoveredDesign w_bar L` equals
`optRayScale (unscaledFirstMoment w_bar L) * L (scaledWeightPoly w_bar)`. -/
theorem weight_recoveredDesign_eq {P : StructuralFrame} (hP : P.IsAdmissible) (w_bar : ℝ)
    {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (h1 : L 1 = 1) :
    P.weight (P.recoveredDesign w_bar L) =
      P.optRayScale (P.unscaledFirstMoment w_bar L) * L (P.scaledWeightPoly w_bar) := by
  rw [P.recoveredDesign_def, P.weight_smul, P.weight_unscaledFirstMoment hP w_bar h1]

/-! ### 3. Zero-Constant Stiffness Specialization and Boundary Ray-Infimum Conditions -/

/-- When `stiffnessConst j = 0` in a solvable admissible positive-definite frame with
`optWeight ≤ w_bar`, the compliance infimum along `unscaledFirstMoment w_bar L` vanishes and is
strictly below `compBound j` for every scaled-moment-feasible functional `L`. -/
theorem sInf_rayComplianceSet_unscaledFirstMoment_lt_of_stiffnessConst_eq_zero
    {P : StructuralFrame} (hP : P.IsAdmissible) (hpos : P.IsPosDefOnPos)
    (hne : {a | P.IsEquilibriumFeasible a}.Nonempty) {w_bar : ℝ} (hw : P.optWeight ≤ w_bar)
    {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (hL : P.IsScaledMomentFeasible w_bar r L)
    {j : Fin P.nlc} (hK0 : P.stiffnessConst j = 0) :
    sInf (P.rayComplianceSet j (P.unscaledFirstMoment w_bar L)) = 0 ∧
      sInf (P.rayComplianceSet j (P.unscaledFirstMoment w_bar L)) < P.compBound j := by
  have hw0 : 0 ≤ w_bar := (P.optWeight_nonneg hP).trans hw
  have hne_sdp := nonempty_isSDPFeasible_of_isEquilibriumFeasible hP hne
  have h0 := P.sInf_rayComplianceSet_eq_zero_of_stiffnessConst_eq_zero hP hpos j hK0
    (P.unscaledFirstMoment_nonneg hP hw0 hL)
    (P.inStiffnessRange_unscaledFirstMoment hP hne_sdp hw hL j)
  exact ⟨h0, h0 ▸ hP.compBound_pos j⟩

/-- When `stiffnessConst j = 0` for every load case `j` in a solvable admissible positive-definite
frame with `optWeight ≤ w_bar`, `recoveredDesign w_bar L` is unconditionally equilibrium-feasible
and bounds `optWeight` from above without any ray-infimum hypothesis. -/
theorem isEquilibriumFeasible_recoveredDesign_of_stiffnessConst_eq_zero
    {P : StructuralFrame} (hP : P.IsAdmissible) (hpos : P.IsPosDefOnPos)
    (hne : {a | P.IsEquilibriumFeasible a}.Nonempty) {w_bar : ℝ} (hw : P.optWeight ≤ w_bar)
    {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (hL : P.IsScaledMomentFeasible w_bar r L)
    (hK0 : ∀ j, P.stiffnessConst j = 0) :
    P.IsEquilibriumFeasible (P.recoveredDesign w_bar L) ∧
      P.optWeight ≤ P.weight (P.recoveredDesign w_bar L) := by
  have hinf : ∀ j, sInf (P.rayComplianceSet j (P.unscaledFirstMoment w_bar L)) < P.compBound j :=
    fun j ↦ (P.sInf_rayComplianceSet_unscaledFirstMoment_lt_of_stiffnessConst_eq_zero hP hpos hne
      hw hL (hK0 j)).2
  exact ⟨P.isEquilibriumFeasible_recoveredDesign hP hne hw hL hinf,
    P.optWeight_le_weight_recoveredDesign hP hne hw hL hinf⟩

/-- If every global compliance infimum satisfies `sInf (complianceSet j) < compBound j`, then the
ray-infimum condition on `unscaledFirstMoment w_bar L` can fail only if some load case has
`stiffnessConst j ≠ 0` and some element has `unscaledFirstMoment w_bar L e = 0`. -/
theorem exists_stiffnessConst_ne_zero_and_unscaledFirstMoment_eq_zero_of_not_sInf_lt
    {P : StructuralFrame} (hP : P.IsAdmissible) (hpos : P.IsPosDefOnPos)
    (hne : {a | P.IsEquilibriumFeasible a}.Nonempty) {w_bar : ℝ} (hw : P.optWeight ≤ w_bar)
    {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (hL : P.IsScaledMomentFeasible w_bar r L)
    (hglob : ∀ j, sInf (P.complianceSet j) < P.compBound j)
    (hnot : ¬ ∀ j, sInf (P.rayComplianceSet j (P.unscaledFirstMoment w_bar L)) < P.compBound j) :
    ∃ j, P.stiffnessConst j ≠ 0 ∧ ∃ e, P.unscaledFirstMoment w_bar L e = 0 := by
  push Not at hnot
  obtain ⟨j, hj_ge⟩ := hnot
  have hw0 : 0 ≤ w_bar := (P.optWeight_nonneg hP).trans hw
  have hne_sdp := nonempty_isSDPFeasible_of_isEquilibriumFeasible hP hne
  have hne_inf : sInf (P.rayComplianceSet j (P.unscaledFirstMoment w_bar L)) ≠
      sInf (P.complianceSet j) := fun heq ↦ not_lt_of_ge hj_ge (heq ▸ hglob j)
  exact ⟨j, P.stiffnessConst_ne_zero_and_exists_eq_zero_of_sInf_rayComplianceSet_ne hP hpos j
    (P.unscaledFirstMoment_nonneg hP hw0 hL)
    (P.inStiffnessRange_unscaledFirstMoment hP hne_sdp hw hL j) hne_inf⟩

/-! ### 4. Sufficient Certificate for Global `ε`-Optimality -/

/-- Moment-based optimality gap certificate
`(optRayScale (unscaledFirstMoment w_bar L) - 1) * (0.5 * w_bar * (ne + ∑ e, L (X e)))`. -/
noncomputable def optimalityGapCert (P : StructuralFrame) (w_bar : ℝ)
    (L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ) : ℝ :=
  (P.optRayScale (P.unscaledFirstMoment w_bar L) - 1) *
    ((1 / 2) * w_bar * ((P.ne : ℝ) + ∑ e, L (X e)))

theorem optimalityGapCert_def (P : StructuralFrame) (w_bar : ℝ)
    (L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ) :
    P.optimalityGapCert w_bar L =
      (P.optRayScale (P.unscaledFirstMoment w_bar L) - 1) *
        ((1 / 2) * w_bar * ((P.ne : ℝ) + ∑ e, L (X e))) := by rfl

/-- When `L 1 = 1`, `optimalityGapCert w_bar L` equals
`(optRayScale (unscaledFirstMoment w_bar L) - 1) * L (scaledWeightPoly w_bar)`. -/
theorem optimalityGapCert_eq_mul_scaledWeightPoly (P : StructuralFrame) (w_bar : ℝ)
    {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (h1 : L 1 = 1) :
    P.optimalityGapCert w_bar L =
      (P.optRayScale (P.unscaledFirstMoment w_bar L) - 1) * L (P.scaledWeightPoly w_bar) := by
  rw [P.optimalityGapCert_def, ← P.map_scaledWeightPoly w_bar h1]

/-- For an optimal order-`r` moment functional `L` whose unscaled first-order moment ray admits a
positive feasible scale, `weight (recoveredDesign w_bar L) - optWeight` is nonnegative and bounded
above by `optimalityGapCert w_bar L`. -/
theorem weight_recoveredDesign_sub_optWeight_le_optimalityGapCert {P : StructuralFrame}
    (hP : P.IsAdmissible) (hne : {a | P.IsEquilibriumFeasible a}.Nonempty) {w_bar : ℝ}
    (hw : P.optWeight ≤ w_bar) {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : P.IsScaledMomentFeasible w_bar r L)
    (hopt : L (P.scaledWeightPoly w_bar) = P.scaledRelaxationVal w_bar r)
    (hray : {δ : ℝ | 0 < δ ∧
      ∀ j, P.rayCompliance j (P.unscaledFirstMoment w_bar L) δ ≤ P.compBound j}.Nonempty) :
    0 ≤ P.weight (P.recoveredDesign w_bar L) - P.optWeight ∧
      P.weight (P.recoveredDesign w_bar L) - P.optWeight ≤ P.optimalityGapCert w_bar L := by
  obtain ⟨hr, h1, -⟩ := (P.isScaledMomentFeasible_iff w_bar r L).mp hL
  have hne_sdp := nonempty_isSDPFeasible_of_isEquilibriumFeasible hP hne
  have hfeas := isSDPFeasible_recoveredDesign_of_nonempty_ray hP hne hw hL hray
  have hub : P.optWeight ≤ P.weight (P.recoveredDesign w_bar L) :=
    P.optWeight_le_of_isSDPFeasible hP hfeas
  have hlb : L (P.scaledWeightPoly w_bar) ≤ P.optWeight :=
    hopt.trans_le (P.scaledRelaxationVal_le_optWeight hP hne_sdp hw hr)
  rw [P.optimalityGapCert_eq_mul_scaledWeightPoly w_bar h1]
  refine ⟨sub_nonneg.mpr hub, ?_⟩
  rw [P.weight_recoveredDesign_eq hP w_bar h1]
  linarith

/-- Specialization of `weight_recoveredDesign_sub_optWeight_le_optimalityGapCert` under the strict
ray-infimum condition
`∀ j, sInf (rayComplianceSet j (unscaledFirstMoment w_bar L)) < compBound j`. -/
theorem weight_recoveredDesign_sub_optWeight_le_optimalityGapCert_of_sInf_lt
    {P : StructuralFrame} (hP : P.IsAdmissible) (hne : {a | P.IsEquilibriumFeasible a}.Nonempty)
    {w_bar : ℝ} (hw : P.optWeight ≤ w_bar) {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : P.IsScaledMomentFeasible w_bar r L)
    (hopt : L (P.scaledWeightPoly w_bar) = P.scaledRelaxationVal w_bar r)
    (hinf : ∀ j, sInf (P.rayComplianceSet j (P.unscaledFirstMoment w_bar L)) < P.compBound j) :
    0 ≤ P.weight (P.recoveredDesign w_bar L) - P.optWeight ∧
      P.weight (P.recoveredDesign w_bar L) - P.optWeight ≤ P.optimalityGapCert w_bar L :=
  P.weight_recoveredDesign_sub_optWeight_le_optimalityGapCert hP hne hw hL hopt
    (nonempty_ray_of_sInf_lt_unscaledFirstMoment hP hne hw hL hinf)

/-- Nonnegativity of `optimalityGapCert w_bar L` for an optimal order-`r` moment functional whose
unscaled first-order moment ray admits a positive feasible scale. -/
theorem optimalityGapCert_nonneg {P : StructuralFrame} (hP : P.IsAdmissible)
    (hne : {a | P.IsEquilibriumFeasible a}.Nonempty) {w_bar : ℝ} (hw : P.optWeight ≤ w_bar)
    {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (hL : P.IsScaledMomentFeasible w_bar r L)
    (hopt : L (P.scaledWeightPoly w_bar) = P.scaledRelaxationVal w_bar r)
    (hray : {δ : ℝ | 0 < δ ∧
      ∀ j, P.rayCompliance j (P.unscaledFirstMoment w_bar L) δ ≤ P.compBound j}.Nonempty) :
    0 ≤ P.optimalityGapCert w_bar L := by
  obtain ⟨h0, hle⟩ :=
    P.weight_recoveredDesign_sub_optWeight_le_optimalityGapCert hP hne hw hL hopt hray
  exact h0.trans hle

/-- Sufficient condition for global `ε`-optimality: if `optimalityGapCert w_bar L ≤ ε` for an
optimal order-`r` moment functional with nonempty positive-ray feasible set, then
`recoveredDesign w_bar L` is equilibrium-feasible and achieves weight within `ε` of `optWeight`
(and hence within `ε` of every equilibrium-feasible design). -/
theorem eps_global_optimality_of_optimalityGapCert_le {P : StructuralFrame} (hP : P.IsAdmissible)
    (hne : {a | P.IsEquilibriumFeasible a}.Nonempty) {w_bar : ℝ} (hw : P.optWeight ≤ w_bar)
    {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (hL : P.IsScaledMomentFeasible w_bar r L)
    (hopt : L (P.scaledWeightPoly w_bar) = P.scaledRelaxationVal w_bar r)
    (hray : {δ : ℝ | 0 < δ ∧
      ∀ j, P.rayCompliance j (P.unscaledFirstMoment w_bar L) δ ≤ P.compBound j}.Nonempty)
    {ε : ℝ} (hcert : P.optimalityGapCert w_bar L ≤ ε) :
    P.IsEquilibriumFeasible (P.recoveredDesign w_bar L) ∧
      P.weight (P.recoveredDesign w_bar L) - P.optWeight ≤ ε ∧
      ∀ a, P.IsEquilibriumFeasible a → P.weight (P.recoveredDesign w_bar L) ≤ P.weight a + ε := by
  have hfeas := (P.isEquilibriumFeasible_iff_isSDPFeasible hP _).mpr
    (isSDPFeasible_recoveredDesign_of_nonempty_ray hP hne hw hL hray)
  have hgap :=
    (P.weight_recoveredDesign_sub_optWeight_le_optimalityGapCert hP hne hw hL hopt hray).2.trans
      hcert
  refine ⟨hfeas, hgap, fun a ha ↦ ?_⟩
  have hwa := P.optWeight_le_of_isSDPFeasible hP
    ((P.isEquilibriumFeasible_iff_isSDPFeasible hP a).mp ha)
  linarith

/-- Specialization of `eps_global_optimality_of_optimalityGapCert_le` under the strict ray-infimum
condition `∀ j, sInf (rayComplianceSet j (unscaledFirstMoment w_bar L)) < compBound j`. -/
theorem eps_global_optimality_of_optimalityGapCert_le_of_sInf_lt {P : StructuralFrame}
    (hP : P.IsAdmissible) (hne : {a | P.IsEquilibriumFeasible a}.Nonempty) {w_bar : ℝ}
    (hw : P.optWeight ≤ w_bar) {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : P.IsScaledMomentFeasible w_bar r L)
    (hopt : L (P.scaledWeightPoly w_bar) = P.scaledRelaxationVal w_bar r)
    (hinf : ∀ j, sInf (P.rayComplianceSet j (P.unscaledFirstMoment w_bar L)) < P.compBound j)
    {ε : ℝ} (hcert : P.optimalityGapCert w_bar L ≤ ε) :
    P.IsEquilibriumFeasible (P.recoveredDesign w_bar L) ∧
      P.weight (P.recoveredDesign w_bar L) - P.optWeight ≤ ε ∧
      ∀ a, P.IsEquilibriumFeasible a → P.weight (P.recoveredDesign w_bar L) ≤ P.weight a + ε :=
  P.eps_global_optimality_of_optimalityGapCert_le hP hne hw hL hopt
    (nonempty_ray_of_sInf_lt_unscaledFirstMoment hP hne hw hL hinf) hcert

/-! ### 5. Asymptotic Zero Optimality Gap under Convex Minimizer Set -/

private theorem exists_strictMono_subseq_ge {p : ℕ → Prop} (hp : ∃ᶠ r in atTop, p r) :
    ∃ r_n : ℕ → ℕ, StrictMono r_n ∧ (∀ n, 2 ≤ r_n n) ∧ ∀ n, p (r_n n) := by
  have hp2 : ∃ᶠ r in atTop, 2 ≤ r ∧ p r := (eventually_ge_atTop 2).and_frequently hp
  have hstep : ∀ k : ℕ, ∃ r, k ≤ r ∧ 2 ≤ r ∧ p r := fun k ↦
    (frequently_atTop.mp hp2) k
  choose f hf_ge hf2 hfp using hstep
  let r_n : ℕ → ℕ := Nat.rec (f 2) fun _ prev ↦ f (prev + 1)
  have hr_mono : StrictMono r_n := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (r_n n)) (hf_ge (r_n n + 1))
  refine ⟨r_n, hr_mono, fun n ↦ ?_, fun n ↦ ?_⟩
  · cases n with
    | zero => exact hf2 2
    | succ m => exact hf2 (r_n m + 1)
  · cases n with
    | zero => exact hfp 2
    | succ m => exact hfp (r_n m + 1)

/-- Under convexity of `globalMinSet`, for every `ε > 0` and any sequence `L r` of optimal
order-`r` moment functionals (`r ≥ 2`), `unscaledFirstMoment w_bar (L r)` is eventually
`(1 + ε)`-ray feasible and satisfies `optRayScale (unscaledFirstMoment w_bar (L r)) ≤ 1 + ε`. -/
theorem eventually_rayFeasible_and_optRayScale_le_of_convex_globalMinSet {P : StructuralFrame}
    (hP : P.IsAdmissible) (hne : {a | P.IsEquilibriumFeasible a}.Nonempty) {w_bar : ℝ}
    (hw : P.optWeight ≤ w_bar) (hconv : Convex ℝ P.globalMinSet)
    {L : ℕ → MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : ∀ r ≥ 2, P.IsScaledMomentFeasible w_bar r (L r) ∧
      L r (P.scaledWeightPoly w_bar) = P.scaledRelaxationVal w_bar r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop,
      (∀ j, P.rayCompliance j (P.unscaledFirstMoment w_bar (L r)) (1 + ε) ≤ P.compBound j) ∧
        {δ : ℝ | 0 < δ ∧
          ∀ j, P.rayCompliance j (P.unscaledFirstMoment w_bar (L r)) δ ≤ P.compBound j}.Nonempty ∧
        P.optRayScale (P.unscaledFirstMoment w_bar (L r)) ≤ 1 + ε := by
  have hfeas : ∀ᶠ r in atTop,
      ∀ j, P.rayCompliance j (P.unscaledFirstMoment w_bar (L r)) (1 + ε) ≤ P.compBound j := by
    by_contra hnot
    rw [not_eventually] at hnot
    obtain ⟨r_n, hr_mono, hr2, hr_fail⟩ := exists_strictMono_subseq_ge hnot
    have hw0 : 0 ≤ w_bar := (P.optWeight_nonneg hP).trans hw
    have hne_sdp := nonempty_isSDPFeasible_of_isEquilibriumFeasible hP hne
    let K : Set (Fin P.ne → ℝ) :=
      Set.univ.pi fun e : Fin P.ne ↦ Set.Icc (0 : ℝ) (w_bar / (P.density e * P.volMult e))
    have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hx_mem : ∀ n : ℕ, P.unscaledFirstMoment w_bar (L (r_n n)) ∈ K := fun n e _ ↦
      ⟨P.unscaledFirstMoment_nonneg hP hw0 (hL (r_n n) (hr2 n)).1 e,
        P.unscaledFirstMoment_le hP hw0 (hL (r_n n) (hr2 n)).1 e⟩
    obtain ⟨a_star, -, φ, hφ_mono, ha_tend⟩ := hK_comp.tendsto_subseq hx_mem
    let r_sub : ℕ → ℕ := r_n ∘ φ
    have hr_sub_tend : Tendsto r_sub atTop atTop :=
      (hr_mono.comp hφ_mono).tendsto_atTop
    have hL_sub : ∀ k, P.IsScaledMomentFeasible w_bar (r_sub k) (L (r_sub k)) :=
      fun k ↦ (hL (r_sub k) (hr2 (φ k))).1
    have hobj_sub : Tendsto (fun k ↦ L (r_sub k) (P.scaledWeightPoly w_bar)) atTop
        (nhds P.optWeight) := by
      have hval : (fun k ↦ L (r_sub k) (P.scaledWeightPoly w_bar)) =
          fun k ↦ P.scaledRelaxationVal w_bar (r_sub k) :=
        funext fun k ↦ (hL (r_sub k) (hr2 (φ k))).2
      rw [hval]
      exact (P.tendsto_scaledRelaxationVal hP hne_sdp hw).comp hr_sub_tend
    have ha_star_mem : a_star ∈ P.globalMinSet :=
      P.mem_globalMinSet_of_tendsto_unscaledFirstMoment hP hne_sdp hw hconv hr_sub_tend hL_sub
        hobj_sub ha_tend
    obtain ⟨ha_star_sdp, -⟩ := (P.globalMinSet_iff a_star).mp ha_star_mem
    obtain ⟨ha_star_nn, ha_star_comp⟩ := (P.isSDPFeasible_iff_compliance hP a_star).mp ha_star_sdp
    have hcoord : ∀ e : Fin P.ne,
        ∀ᶠ k in atTop, a_star e ≤ (1 + ε) * P.unscaledFirstMoment w_bar (L (r_sub k)) e := by
      intro e
      rcases eq_or_lt_of_le (ha_star_nn e) with he0 | he_pos
      · refine Eventually.of_forall fun k ↦ ?_
        rw [← he0]
        exact mul_nonneg (by linarith)
          (P.unscaledFirstMoment_nonneg hP hw0 (hL_sub k) e)
      · have hlim_e : Tendsto (fun k ↦ P.unscaledFirstMoment w_bar (L (r_sub k)) e) atTop
            (nhds (a_star e)) := (continuous_apply e).continuousAt.tendsto.comp ha_tend
        have hlt_e : (1 + ε)⁻¹ * a_star e < a_star e := by
          have h1ε : 1 < 1 + ε := by linarith
          have hinv : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1ε
          nlinarith
        refine (hlim_e.eventually (isOpen_Ioi.mem_nhds hlt_e)).mono fun k hk ↦ ?_
        have h1ε_pos : 0 < 1 + ε := by linarith
        have hk' := mul_le_mul_of_nonneg_left hk.le h1ε_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ h1ε_pos.ne', one_mul] at hk'
    have hle_all : ∀ᶠ k in atTop,
        ∀ e : Fin P.ne, a_star e ≤ ((1 + ε) • P.unscaledFirstMoment w_bar (L (r_sub k))) e :=
      eventually_all.mpr hcoord
    obtain ⟨k, hk_le⟩ := hle_all.exists
    have hcomp_k : ∀ j, P.rayCompliance j (P.unscaledFirstMoment w_bar (L (r_sub k))) (1 + ε) ≤
        P.compBound j := fun j ↦ by
      rw [P.rayCompliance_def]
      exact (P.compliance_anti hP j ha_star_nn hk_le (ha_star_comp j).1).trans
        (ha_star_comp j).2
    exact hr_fail (φ k) hcomp_k
  refine hfeas.mono fun r hr_comp ↦ ?_
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hne_ray : {δ : ℝ | 0 < δ ∧
      ∀ j, P.rayCompliance j (P.unscaledFirstMoment w_bar (L r)) δ ≤ P.compBound j}.Nonempty :=
    ⟨1 + ε, h1ε_pos, hr_comp⟩
  exact ⟨hr_comp, hne_ray, P.optRayScale_le h1ε_pos hr_comp⟩

/-- Under convexity of `globalMinSet`, the moment-recovered design `recoveredDesign w_bar (L r)`
is eventually equilibrium-feasible for any optimal order-`r` moment sequence `L r`. -/
theorem eventually_isEquilibriumFeasible_recoveredDesign_of_convex_globalMinSet
    {P : StructuralFrame} (hP : P.IsAdmissible) (hne : {a | P.IsEquilibriumFeasible a}.Nonempty)
    {w_bar : ℝ} (hw : P.optWeight ≤ w_bar) (hconv : Convex ℝ P.globalMinSet)
    {L : ℕ → MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : ∀ r ≥ 2, P.IsScaledMomentFeasible w_bar r (L r) ∧
      L r (P.scaledWeightPoly w_bar) = P.scaledRelaxationVal w_bar r) :
    ∀ᶠ r in atTop, P.IsEquilibriumFeasible (P.recoveredDesign w_bar (L r)) := by
  have hray := P.eventually_rayFeasible_and_optRayScale_le_of_convex_globalMinSet hP hne hw hconv hL
    zero_lt_one
  refine ((eventually_ge_atTop 2).and hray).mono fun r ⟨hr2, _, hne_ray, _⟩ ↦ ?_
  exact (P.isEquilibriumFeasible_iff_isSDPFeasible hP _).mpr
    (isSDPFeasible_recoveredDesign_of_nonempty_ray hP hne hw (hL r hr2).1 hne_ray)

/-- Asymptotic zero optimality gap under convexity of `globalMinSet`: for any sequence `L r` of
optimal order-`r` moment functionals (`r ≥ 2`), `optimalityGapCert w_bar (L r)` converges to `0` as
`r → ∞`. -/
theorem tendsto_optimalityGapCert_zero_of_convex_globalMinSet {P : StructuralFrame}
    (hP : P.IsAdmissible) (hne : {a | P.IsEquilibriumFeasible a}.Nonempty) {w_bar : ℝ}
    (hw : P.optWeight ≤ w_bar) (hconv : Convex ℝ P.globalMinSet)
    {L : ℕ → MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : ∀ r ≥ 2, P.IsScaledMomentFeasible w_bar r (L r) ∧
      L r (P.scaledWeightPoly w_bar) = P.scaledRelaxationVal w_bar r) :
    Tendsto (fun r ↦ P.optimalityGapCert w_bar (L r)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hne_sdp := nonempty_isSDPFeasible_of_isEquilibriumFeasible hP hne
  let δ : ℝ := ε / (2 * (P.optWeight + 1))
  have hδ : 0 < δ := div_pos hε (by linarith [P.optWeight_nonneg hP])
  have hray := P.eventually_rayFeasible_and_optRayScale_le_of_convex_globalMinSet hP hne hw hconv hL
    hδ
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and hray)
  refine ⟨R, fun r hr ↦ ?_⟩
  obtain ⟨hr2, _, hne_ray, hscale_le⟩ := hR r hr
  obtain ⟨hrL, h1, -⟩ := (P.isScaledMomentFeasible_iff w_bar r (L r)).mp (hL r hr2).1
  have hnn : 0 ≤ P.optimalityGapCert w_bar (L r) :=
    P.optimalityGapCert_nonneg hP hne hw (hL r hr2).1 (hL r hr2).2 hne_ray
  have hobj_nn : 0 ≤ L r (P.scaledWeightPoly w_bar) := by
    rw [← P.weight_unscaledFirstMoment hP w_bar h1]
    exact P.weight_nonneg hP (P.unscaledFirstMoment_nonneg hP ((P.optWeight_nonneg hP).trans hw)
      (hL r hr2).1)
  have hobj_le : L r (P.scaledWeightPoly w_bar) ≤ P.optWeight + 1 := by
    have hle_opt := (hL r hr2).2.trans_le (P.scaledRelaxationVal_le_optWeight hP hne_sdp hw hrL)
    linarith
  have hcert_le : P.optimalityGapCert w_bar (L r) ≤ δ * (P.optWeight + 1) := by
    rw [P.optimalityGapCert_eq_mul_scaledWeightPoly w_bar h1]
    exact mul_le_mul (by linarith) hobj_le hobj_nn hδ.le
  have hprod : δ * (P.optWeight + 1) = ε / 2 := by
    have hpos : 0 < P.optWeight + 1 := by linarith [P.optWeight_nonneg hP]
    dsimp [δ]; field_simp [hpos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- Convergence of the primal recovered structural weight `weight (recoveredDesign w_bar (L r))` to
`optWeight` as `r → ∞` when `globalMinSet` is convex. -/
theorem tendsto_weight_recoveredDesign_of_convex_globalMinSet {P : StructuralFrame}
    (hP : P.IsAdmissible) (hne : {a | P.IsEquilibriumFeasible a}.Nonempty) {w_bar : ℝ}
    (hw : P.optWeight ≤ w_bar) (hconv : Convex ℝ P.globalMinSet)
    {L : ℕ → MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : ∀ r ≥ 2, P.IsScaledMomentFeasible w_bar r (L r) ∧
      L r (P.scaledWeightPoly w_bar) = P.scaledRelaxationVal w_bar r) :
    Tendsto (fun r ↦ P.weight (P.recoveredDesign w_bar (L r))) atTop (nhds P.optWeight) := by
  have hray := P.eventually_rayFeasible_and_optRayScale_le_of_convex_globalMinSet hP hne hw hconv hL
    zero_lt_one
  have hupper : Tendsto (fun r ↦ P.optWeight + P.optimalityGapCert w_bar (L r)) atTop
      (nhds P.optWeight) := by
    simpa using tendsto_const_nhds.add
      (P.tendsto_optimalityGapCert_zero_of_convex_globalMinSet hP hne hw hconv hL)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine ((eventually_ge_atTop 2).and hray).mono fun r ⟨hr2, _, hne_ray, _⟩ ↦ ?_
    obtain ⟨h0, _⟩ := P.weight_recoveredDesign_sub_optWeight_le_optimalityGapCert hP hne hw
      (hL r hr2).1 (hL r hr2).2 hne_ray
    linarith
  · refine ((eventually_ge_atTop 2).and hray).mono fun r ⟨hr2, _, hne_ray, _⟩ ↦ ?_
    obtain ⟨_, hle⟩ := P.weight_recoveredDesign_sub_optWeight_le_optimalityGapCert hP hne hw
      (hL r hr2).1 (hL r hr2).2 hne_ray
    linarith

end StructuralFrame

/-! ### 6. Joint Non-Vacuity and Non-Convex Sharpness Witnesses -/

/-- Two-element single-DOF frame with linear stiffness `K(a) = [a_0 + a_1]`, `f = [1]`,
and `c̄ = 1`. -/
@[expose] def linearTwoBarFrame : StructuralFrame where
  ne := 2; nlc := 1; ndof := fun _ ↦ 1; density := fun _ ↦ 1; volMult := fun _ ↦ 1
  compBound := fun _ ↦ 1; force := fun _ ↦ ![1]; stiffnessConst := fun _ ↦ 0
  stiffnessCoeff := fun _ _ k ↦ if k = 0 then 1 else 0

private theorem fin_two_sum_eq {n : ℕ} (hn : n = 2) {α : Type*} [AddCommMonoid α]
    (f : Fin n → α) :
    (∑ e, f e) = f ⟨0, hn ▸ Nat.zero_lt_two⟩ + f ⟨1, hn ▸ Nat.one_lt_two⟩ := by
  rw [← Equiv.sum_comp (finCongr hn).symm, Fin.sum_univ_two]
  rfl

private theorem linearTwoBarFrame_stiffnessMat (j : Fin linearTwoBarFrame.nlc)
    (a : Fin linearTwoBarFrame.ne → ℝ) :
    linearTwoBarFrame.stiffnessMat j a =
      (a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩) • 1 := by
  ext r s
  have hr : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt)
  have hs : s = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp s.isLt)
  rw [StructuralFrame.stiffnessMat_def, StructuralFrame.stiffnessPolyPart_def,
    Matrix.add_apply, show linearTwoBarFrame.stiffnessConst j r s = 0 from rfl, zero_add,
    Matrix.sum_apply, fin_two_sum_eq (rfl : linearTwoBarFrame.ne = 2)]
  simp only [Matrix.sum_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
  have hc0 : ∀ e, linearTwoBarFrame.stiffnessCoeff j e 0 = 1 := fun _ ↦ rfl
  have hc1 : ∀ e, linearTwoBarFrame.stiffnessCoeff j e 1 = 0 := fun _ ↦ rfl
  have hc2 : ∀ e, linearTwoBarFrame.stiffnessCoeff j e 2 = 0 := fun _ ↦ rfl
  rw [hc0, hc0, hc1, hc1, hc2, hc2, hr, hs]
  simp only [Matrix.one_apply_eq, Matrix.zero_apply, mul_one, mul_zero, add_zero]
  change a ⟨0, Nat.zero_lt_two⟩ ^ ((0 : Fin 3).1 + 1) +
    a ⟨1, Nat.one_lt_two⟩ ^ ((0 : Fin 3).1 + 1) =
    a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩
  simp only [Fin.val_zero, zero_add, pow_one]

private theorem linearTwoBarFrame_weight (a : Fin linearTwoBarFrame.ne → ℝ) :
    linearTwoBarFrame.weight a = a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩ := by
  rw [StructuralFrame.weight_def, fin_two_sum_eq (rfl : linearTwoBarFrame.ne = 2)]
  change 1 * 1 * a ⟨0, Nat.zero_lt_two⟩ + 1 * 1 * a ⟨1, Nat.one_lt_two⟩ = _
  ring

/-- `linearTwoBarFrame` satisfies all standing admissibility conditions. -/
theorem linearTwoBarFrame_isAdmissible : linearTwoBarFrame.IsAdmissible := by
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ h ↦ one_ne_zero (congrFun h ⟨0, Nat.zero_lt_one⟩),
    fun _ ↦ Matrix.PosSemidef.zero, fun _ _ k ↦ ?_⟩
  fin_cases k <;> simp [linearTwoBarFrame, Matrix.PosSemidef.one, Matrix.PosSemidef.zero]

/-- `linearTwoBarFrame` has positive-definite stiffness matrices on strictly positive designs. -/
theorem linearTwoBarFrame_isPosDefOnPos : linearTwoBarFrame.IsPosDefOnPos := by
  intro a ha j
  rw [linearTwoBarFrame_stiffnessMat j a]
  exact Matrix.PosDef.one.smul (add_pos (ha ⟨0, Nat.zero_lt_two⟩) (ha ⟨1, Nat.one_lt_two⟩))

private theorem linearTwoBarFrame_isSDPFeasible_iff (a : Fin linearTwoBarFrame.ne → ℝ) :
    linearTwoBarFrame.IsSDPFeasible a ↔
      0 ≤ a ⟨0, Nat.zero_lt_two⟩ ∧ 0 ≤ a ⟨1, Nat.one_lt_two⟩ ∧
        1 ≤ a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩ := by
  rw [← linearTwoBarFrame.isEquilibriumFeasible_iff_isSDPFeasible linearTwoBarFrame_isAdmissible,
    linearTwoBarFrame.isEquilibriumFeasible_iff]
  let j₀ : Fin linearTwoBarFrame.nlc := ⟨0, Nat.zero_lt_one⟩
  let i₀ : Fin (linearTwoBarFrame.ndof j₀) := ⟨0, Nat.zero_lt_one⟩
  have hf : linearTwoBarFrame.force j₀ i₀ = 1 := rfl
  have hc : linearTwoBarFrame.compBound j₀ = 1 := rfl
  have hsum1 : ∀ f : Fin (linearTwoBarFrame.ndof j₀) → ℝ, (∑ i, f i) = f i₀ := fun f ↦
    Finset.sum_eq_single i₀
      (fun i _ hne ↦ False.elim (hne (Fin.ext (by
        have hi : i.1 < 1 := i.2
        exact Nat.lt_one_iff.mp hi))))
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
  refine ⟨fun ⟨ha_nn, hlc⟩ ↦ ?_, fun ⟨h0, h1, hsum⟩ ↦ ?_⟩
  · obtain ⟨u, hu, hle⟩ := hlc j₀
    rw [linearTwoBarFrame_stiffnessMat j₀ a, Matrix.smul_mulVec, Matrix.one_mulVec] at hu
    have hu0 : (a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩) * u i₀ = 1 := by
      simpa [Pi.smul_apply, smul_eq_mul, hf] using congrFun hu i₀
    have hdot : dotProduct (linearTwoBarFrame.force j₀) u = u i₀ := by
      rw [dotProduct, hsum1]; change 1 * u i₀ = u i₀; ring
    rw [hdot, hc] at hle
    have hpos : 0 < a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩ := by
      refine lt_of_le_of_ne (add_nonneg (ha_nn _) (ha_nn _)) fun heq ↦ ?_
      rw [← heq, zero_mul] at hu0; exact zero_ne_one hu0
    exact ⟨ha_nn _, ha_nn _, by nlinarith⟩
  · refine ⟨fun e ↦ by fin_cases e <;> assumption, fun j ↦ ?_⟩
    have hj : j = j₀ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj
    have hpos : 0 < a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩ := by linarith
    refine ⟨fun _ ↦ (a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩)⁻¹, ?_, ?_⟩
    · ext i
      have hi : i = i₀ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [hi, linearTwoBarFrame_stiffnessMat j₀ a, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul, mul_inv_cancel₀ hpos.ne', hf]
    · rw [dotProduct, hc, hsum1, hf, one_mul]
      exact inv_le_one_of_one_le₀ hsum

/-- Optimal weight of `linearTwoBarFrame` equals `1`. -/
theorem linearTwoBarFrame_optWeight_eq_one : linearTwoBarFrame.optWeight = 1 := by
  let a₁ : Fin linearTwoBarFrame.ne → ℝ := ![1, 0]
  have h10 : linearTwoBarFrame.IsSDPFeasible a₁ :=
    (linearTwoBarFrame_isSDPFeasible_iff a₁).mpr ⟨zero_le_one, le_rfl,
      by change 1 ≤ (1 : ℝ) + 0; norm_num⟩
  have hwt1 : linearTwoBarFrame.weight a₁ = 1 := by
    rw [linearTwoBarFrame_weight]; change (1 : ℝ) + 0 = 1; norm_num
  have hle : linearTwoBarFrame.optWeight ≤ 1 := by
    calc linearTwoBarFrame.optWeight ≤ linearTwoBarFrame.weight a₁ :=
          linearTwoBarFrame.optWeight_le_of_isSDPFeasible linearTwoBarFrame_isAdmissible h10
      _ = 1 := hwt1
  have hge : 1 ≤ linearTwoBarFrame.optWeight := by
    refine le_csInf ⟨1, a₁, h10, hwt1⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [linearTwoBarFrame_weight]
    exact ((linearTwoBarFrame_isSDPFeasible_iff a).mp ha).2.2
  exact le_antisymm hle hge

/-- Exact characterization of the global minimizer set of `linearTwoBarFrame` as the standard
unit simplex `{a | 0 ≤ a 0 ∧ 0 ≤ a 1 ∧ a 0 + a 1 = 1}`, which is convex and non-singleton. -/
theorem linearTwoBarFrame_globalMinSet_eq :
    linearTwoBarFrame.globalMinSet =
      {a | 0 ≤ a ⟨0, Nat.zero_lt_two⟩ ∧ 0 ≤ a ⟨1, Nat.one_lt_two⟩ ∧
        a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩ = 1} := by
  ext a
  rw [linearTwoBarFrame.globalMinSet_iff, linearTwoBarFrame_isSDPFeasible_iff,
    linearTwoBarFrame_optWeight_eq_one, linearTwoBarFrame_weight]
  exact ⟨fun ⟨⟨h0, h1, _⟩, heq⟩ ↦ ⟨h0, h1, heq⟩,
    fun ⟨h0, h1, heq⟩ ↦ ⟨⟨h0, h1, heq.ge⟩, heq⟩⟩

/-- The global minimizer set of `linearTwoBarFrame` is convex and contains distinct minimizers
`![1, 0]` and `![0, 1]`, yielding eventual feasibility, vanishing optimality gap certificate, and
primal weight convergence to `1`. -/
theorem linearTwoBarFrame_globalOptimality_witness :
    Convex ℝ linearTwoBarFrame.globalMinSet ∧
      (![1, 0] : Fin 2 → ℝ) ∈ linearTwoBarFrame.globalMinSet ∧
      (![0, 1] : Fin 2 → ℝ) ∈ linearTwoBarFrame.globalMinSet ∧
      ((![1, 0] : Fin 2 → ℝ) ≠ ![0, 1]) ∧
      ∃ L : ℕ → MvPolynomial (Fin linearTwoBarFrame.ne) ℝ →ₗ[ℝ] ℝ,
        (∀ r ≥ 2, linearTwoBarFrame.IsScaledMomentFeasible 1 r (L r) ∧
          L r (linearTwoBarFrame.scaledWeightPoly 1) =
            linearTwoBarFrame.scaledRelaxationVal 1 r) ∧
        (∀ᶠ r in atTop,
          linearTwoBarFrame.IsEquilibriumFeasible (linearTwoBarFrame.recoveredDesign 1 (L r))) ∧
        Tendsto (fun r ↦ linearTwoBarFrame.optimalityGapCert 1 (L r)) atTop (nhds 0) ∧
        Tendsto (fun r ↦ linearTwoBarFrame.weight (linearTwoBarFrame.recoveredDesign 1 (L r)))
          atTop (nhds 1) := by
  have hconv : Convex ℝ linearTwoBarFrame.globalMinSet := by
    rw [linearTwoBarFrame_globalMinSet_eq]
    intro x hx y hy a b ha hb hab
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),
      by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2.2, hy.2.2]⟩
  have h10 : (![1, 0] : Fin linearTwoBarFrame.ne → ℝ) ∈ linearTwoBarFrame.globalMinSet := by
    rw [linearTwoBarFrame_globalMinSet_eq]
    change 0 ≤ (![1, 0] : Fin 2 → ℝ) 0 ∧ 0 ≤ (![1, 0] : Fin 2 → ℝ) 1 ∧
      (![1, 0] : Fin 2 → ℝ) 0 + (![1, 0] : Fin 2 → ℝ) 1 = 1
    norm_num
  have h01 : (![0, 1] : Fin linearTwoBarFrame.ne → ℝ) ∈ linearTwoBarFrame.globalMinSet := by
    rw [linearTwoBarFrame_globalMinSet_eq]
    change 0 ≤ (![0, 1] : Fin 2 → ℝ) 0 ∧ 0 ≤ (![0, 1] : Fin 2 → ℝ) 1 ∧
      (![0, 1] : Fin 2 → ℝ) 0 + (![0, 1] : Fin 2 → ℝ) 1 = 1
    norm_num
  have hne_pts : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h ↦
    one_ne_zero (congrFun h 0)
  have hne_eq : {a | linearTwoBarFrame.IsEquilibriumFeasible a}.Nonempty :=
    ⟨(![1, 0] : Fin linearTwoBarFrame.ne → ℝ),
      (linearTwoBarFrame.isEquilibriumFeasible_iff_isSDPFeasible
        linearTwoBarFrame_isAdmissible _).mpr
        ((linearTwoBarFrame.globalMinSet_iff _).mp h10).1⟩
  have hne_sdp : {a | linearTwoBarFrame.IsSDPFeasible a}.Nonempty :=
    ⟨(![1, 0] : Fin linearTwoBarFrame.ne → ℝ), (linearTwoBarFrame.globalMinSet_iff _).mp h10 |>.1⟩
  have hw : linearTwoBarFrame.optWeight ≤ 1 := linearTwoBarFrame_optWeight_eq_one.le
  have hex : ∀ r : ℕ, ∃ L, 2 ≤ r →
      linearTwoBarFrame.IsScaledMomentFeasible 1 r L ∧
        L (linearTwoBarFrame.scaledWeightPoly 1) =
          linearTwoBarFrame.scaledRelaxationVal 1 r := fun r ↦ by
    by_cases hr : 2 ≤ r
    · obtain ⟨L, hL, hopt⟩ := linearTwoBarFrame.exists_optScaledMomentFunctional
        linearTwoBarFrame_isAdmissible hne_sdp hw hr
      exact ⟨L, fun _ ↦ ⟨hL, hopt⟩⟩
    · exact ⟨0, fun h ↦ (hr h).elim⟩
  choose L hL using hex
  have hL2 : ∀ r ≥ 2, linearTwoBarFrame.IsScaledMomentFeasible 1 r (L r) ∧
      L r (linearTwoBarFrame.scaledWeightPoly 1) =
        linearTwoBarFrame.scaledRelaxationVal 1 r := fun r hr ↦ hL r hr
  refine ⟨hconv, h10, h01, hne_pts, L, hL2,
    linearTwoBarFrame.eventually_isEquilibriumFeasible_recoveredDesign_of_convex_globalMinSet
      linearTwoBarFrame_isAdmissible hne_eq hw hconv hL2,
    linearTwoBarFrame.tendsto_optimalityGapCert_zero_of_convex_globalMinSet
      linearTwoBarFrame_isAdmissible hne_eq hw hconv hL2, ?_⟩
  simpa only [linearTwoBarFrame_optWeight_eq_one] using
    linearTwoBarFrame.tendsto_weight_recoveredDesign_of_convex_globalMinSet
      linearTwoBarFrame_isAdmissible hne_eq hw hconv hL2

/-- Two-element single-DOF frame with cubic stiffness `K(a) = [a_0^3 + a_1^3]`, `f = [1]`,
and `c̄ = 1`. -/
@[expose] def cubicTwoBarFrame : StructuralFrame where
  ne := 2; nlc := 1; ndof := fun _ ↦ 1; density := fun _ ↦ 1; volMult := fun _ ↦ 1
  compBound := fun _ ↦ 1; force := fun _ ↦ ![1]; stiffnessConst := fun _ ↦ 0
  stiffnessCoeff := fun _ _ k ↦ if k = 2 then 1 else 0

private theorem cubicTwoBarFrame_stiffnessMat (j : Fin cubicTwoBarFrame.nlc)
    (a : Fin cubicTwoBarFrame.ne → ℝ) :
    cubicTwoBarFrame.stiffnessMat j a =
      (a ⟨0, Nat.zero_lt_two⟩ ^ 3 + a ⟨1, Nat.one_lt_two⟩ ^ 3) • 1 := by
  ext r s
  have hr : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt)
  have hs : s = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp s.isLt)
  rw [StructuralFrame.stiffnessMat_def, StructuralFrame.stiffnessPolyPart_def,
    Matrix.add_apply, show cubicTwoBarFrame.stiffnessConst j r s = 0 from rfl, zero_add,
    Matrix.sum_apply, fin_two_sum_eq (rfl : cubicTwoBarFrame.ne = 2)]
  simp only [Matrix.sum_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
  have hc0 : ∀ e, cubicTwoBarFrame.stiffnessCoeff j e 0 = 0 := fun _ ↦ rfl
  have hc1 : ∀ e, cubicTwoBarFrame.stiffnessCoeff j e 1 = 0 := fun _ ↦ rfl
  have hc2 : ∀ e, cubicTwoBarFrame.stiffnessCoeff j e 2 = 1 := fun _ ↦ rfl
  rw [hc0, hc0, hc1, hc1, hc2, hc2, hr, hs]
  simp only [Matrix.one_apply_eq, Matrix.zero_apply, mul_one, mul_zero, zero_add]
  change a ⟨0, Nat.zero_lt_two⟩ ^ ((2 : Fin 3).1 + 1) +
    a ⟨1, Nat.one_lt_two⟩ ^ ((2 : Fin 3).1 + 1) =
    a ⟨0, Nat.zero_lt_two⟩ ^ 3 + a ⟨1, Nat.one_lt_two⟩ ^ 3
  rfl

private theorem cubicTwoBarFrame_weight (a : Fin cubicTwoBarFrame.ne → ℝ) :
    cubicTwoBarFrame.weight a = a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩ := by
  rw [StructuralFrame.weight_def, fin_two_sum_eq (rfl : cubicTwoBarFrame.ne = 2)]
  change 1 * 1 * a ⟨0, Nat.zero_lt_two⟩ + 1 * 1 * a ⟨1, Nat.one_lt_two⟩ = _
  ring

/-- `cubicTwoBarFrame` satisfies all standing admissibility conditions. -/
theorem cubicTwoBarFrame_isAdmissible : cubicTwoBarFrame.IsAdmissible := by
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ h ↦ one_ne_zero (congrFun h ⟨0, Nat.zero_lt_one⟩),
    fun _ ↦ Matrix.PosSemidef.zero, fun _ _ k ↦ ?_⟩
  fin_cases k <;> simp [cubicTwoBarFrame, Matrix.PosSemidef.one, Matrix.PosSemidef.zero]

/-- `cubicTwoBarFrame` has positive-definite stiffness matrices on strictly positive designs. -/
theorem cubicTwoBarFrame_isPosDefOnPos : cubicTwoBarFrame.IsPosDefOnPos := by
  intro a ha j
  rw [cubicTwoBarFrame_stiffnessMat j a]
  exact Matrix.PosDef.one.smul
    (add_pos (pow_pos (ha ⟨0, Nat.zero_lt_two⟩) 3) (pow_pos (ha ⟨1, Nat.one_lt_two⟩) 3))

private theorem cubicTwoBarFrame_isSDPFeasible_iff (a : Fin cubicTwoBarFrame.ne → ℝ) :
    cubicTwoBarFrame.IsSDPFeasible a ↔
      0 ≤ a ⟨0, Nat.zero_lt_two⟩ ∧ 0 ≤ a ⟨1, Nat.one_lt_two⟩ ∧
        1 ≤ a ⟨0, Nat.zero_lt_two⟩ ^ 3 + a ⟨1, Nat.one_lt_two⟩ ^ 3 := by
  rw [← cubicTwoBarFrame.isEquilibriumFeasible_iff_isSDPFeasible cubicTwoBarFrame_isAdmissible,
    cubicTwoBarFrame.isEquilibriumFeasible_iff]
  let j₀ : Fin cubicTwoBarFrame.nlc := ⟨0, Nat.zero_lt_one⟩
  let i₀ : Fin (cubicTwoBarFrame.ndof j₀) := ⟨0, Nat.zero_lt_one⟩
  have hf : cubicTwoBarFrame.force j₀ i₀ = 1 := rfl
  have hc : cubicTwoBarFrame.compBound j₀ = 1 := rfl
  have hsum1 : ∀ f : Fin (cubicTwoBarFrame.ndof j₀) → ℝ, (∑ i, f i) = f i₀ := fun f ↦
    Finset.sum_eq_single i₀
      (fun i _ hne ↦ False.elim (hne (Fin.ext (by
        have hi : i.1 < 1 := i.2
        exact Nat.lt_one_iff.mp hi))))
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
  refine ⟨fun ⟨ha_nn, hlc⟩ ↦ ?_, fun ⟨h0, h1, hsum⟩ ↦ ?_⟩
  · obtain ⟨u, hu, hle⟩ := hlc j₀
    rw [cubicTwoBarFrame_stiffnessMat j₀ a, Matrix.smul_mulVec, Matrix.one_mulVec] at hu
    have hu0 : (a ⟨0, Nat.zero_lt_two⟩ ^ 3 + a ⟨1, Nat.one_lt_two⟩ ^ 3) * u i₀ = 1 := by
      simpa [Pi.smul_apply, smul_eq_mul, hf] using congrFun hu i₀
    have hdot : dotProduct (cubicTwoBarFrame.force j₀) u = u i₀ := by
      rw [dotProduct, hsum1]; change 1 * u i₀ = u i₀; ring
    rw [hdot, hc] at hle
    have hpos : 0 < a ⟨0, Nat.zero_lt_two⟩ ^ 3 + a ⟨1, Nat.one_lt_two⟩ ^ 3 := by
      refine lt_of_le_of_ne
        (add_nonneg (pow_nonneg (ha_nn _) 3) (pow_nonneg (ha_nn _) 3)) fun heq ↦ ?_
      rw [← heq, zero_mul] at hu0; exact zero_ne_one hu0
    exact ⟨ha_nn _, ha_nn _, by nlinarith⟩
  · refine ⟨fun e ↦ by fin_cases e <;> assumption, fun j ↦ ?_⟩
    have hj : j = j₀ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj
    have hpos : 0 < a ⟨0, Nat.zero_lt_two⟩ ^ 3 + a ⟨1, Nat.one_lt_two⟩ ^ 3 := by linarith
    refine ⟨fun _ ↦ (a ⟨0, Nat.zero_lt_two⟩ ^ 3 + a ⟨1, Nat.one_lt_two⟩ ^ 3)⁻¹, ?_, ?_⟩
    · ext i
      have hi : i = i₀ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [hi, cubicTwoBarFrame_stiffnessMat j₀ a, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul, mul_inv_cancel₀ hpos.ne', hf]
    · rw [dotProduct, hc, hsum1, hf, one_mul]
      exact inv_le_one_of_one_le₀ hsum

/-- Optimal weight of `cubicTwoBarFrame` equals `1`. -/
theorem cubicTwoBarFrame_optWeight_eq_one : cubicTwoBarFrame.optWeight = 1 := by
  let a₁ : Fin cubicTwoBarFrame.ne → ℝ := ![1, 0]
  have h10 : cubicTwoBarFrame.IsSDPFeasible a₁ :=
    (cubicTwoBarFrame_isSDPFeasible_iff a₁).mpr ⟨zero_le_one, le_rfl,
      by change 1 ≤ (1 : ℝ) ^ 3 + 0 ^ 3; norm_num⟩
  have hwt1 : cubicTwoBarFrame.weight a₁ = 1 := by
    rw [cubicTwoBarFrame_weight]; change (1 : ℝ) + 0 = 1; norm_num
  have hle : cubicTwoBarFrame.optWeight ≤ 1 := by
    calc cubicTwoBarFrame.optWeight ≤ cubicTwoBarFrame.weight a₁ :=
          cubicTwoBarFrame.optWeight_le_of_isSDPFeasible cubicTwoBarFrame_isAdmissible h10
      _ = 1 := hwt1
  have hge : 1 ≤ cubicTwoBarFrame.optWeight := by
    refine le_csInf ⟨1, a₁, h10, hwt1⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨h0, h1, hcube⟩ := (cubicTwoBarFrame_isSDPFeasible_iff a).mp ha
    rw [cubicTwoBarFrame_weight]
    have hpow : (a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩) ^ 3 =
        a ⟨0, Nat.zero_lt_two⟩ ^ 3 + a ⟨1, Nat.one_lt_two⟩ ^ 3 +
          3 * a ⟨0, Nat.zero_lt_two⟩ * a ⟨1, Nat.one_lt_two⟩ *
            (a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩) := by ring
    have hnonneg : 0 ≤ 3 * a ⟨0, Nat.zero_lt_two⟩ * a ⟨1, Nat.one_lt_two⟩ *
        (a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩) := by positivity
    have hcube_ge : 1 ^ 3 ≤ (a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩) ^ 3 := by linarith
    by_contra! hlt
    have hlt3 : (a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩) ^ 3 < 1 ^ 3 :=
      pow_lt_pow_left₀ hlt (add_nonneg h0 h1) (by decide)
    linarith
  exact le_antisymm hle hge

/-- Non-convexity of `cubicTwoBarFrame.globalMinSet`: `![1, 0]` and `![0, 1]` are global
minimizers, whereas their midpoint `![1/2, 1/2]` is infeasible. -/
theorem cubicTwoBarFrame_not_convex_globalMinSet :
    (![1, 0] : Fin 2 → ℝ) ∈ cubicTwoBarFrame.globalMinSet ∧
      (![0, 1] : Fin 2 → ℝ) ∈ cubicTwoBarFrame.globalMinSet ∧
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∉ cubicTwoBarFrame.globalMinSet ∧
      ¬ Convex ℝ cubicTwoBarFrame.globalMinSet := by
  let v10 : Fin cubicTwoBarFrame.ne → ℝ := ![1, 0]
  let v01 : Fin cubicTwoBarFrame.ne → ℝ := ![0, 1]
  have h10' : v10 ∈ cubicTwoBarFrame.globalMinSet := by
    rw [cubicTwoBarFrame.globalMinSet_iff v10, cubicTwoBarFrame_isSDPFeasible_iff,
      cubicTwoBarFrame_optWeight_eq_one, cubicTwoBarFrame_weight]
    change (0 ≤ (1 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ 1 ≤ (1 : ℝ) ^ 3 + 0 ^ 3) ∧ (1 : ℝ) + 0 = 1
    norm_num
  have h01' : v01 ∈ cubicTwoBarFrame.globalMinSet := by
    rw [cubicTwoBarFrame.globalMinSet_iff v01, cubicTwoBarFrame_isSDPFeasible_iff,
      cubicTwoBarFrame_optWeight_eq_one, cubicTwoBarFrame_weight]
    change (0 ≤ (0 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ 1 ≤ (0 : ℝ) ^ 3 + 1 ^ 3) ∧ (0 : ℝ) + 1 = 1
    norm_num
  have h10 : (![1, 0] : Fin 2 → ℝ) ∈ cubicTwoBarFrame.globalMinSet := h10'
  have h01 : (![0, 1] : Fin 2 → ℝ) ∈ cubicTwoBarFrame.globalMinSet := h01'
  have hhalf : (![1 / 2, 1 / 2] : Fin cubicTwoBarFrame.ne → ℝ) ∉
      cubicTwoBarFrame.globalMinSet := by
    intro hmem
    have hfeas := ((cubicTwoBarFrame_isSDPFeasible_iff _).mp
      ((cubicTwoBarFrame.globalMinSet_iff _).mp hmem).1).2.2
    change 1 ≤ (1 / 2 : ℝ) ^ 3 + (1 / 2 : ℝ) ^ 3 at hfeas
    norm_num at hfeas
  refine ⟨h10, h01, hhalf, fun hconv ↦ hhalf ?_⟩
  have hmem := hconv h10 h01 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have heq : (1 / 2 : ℝ) • (![1, 0] : Fin cubicTwoBarFrame.ne → ℝ) +
      (1 / 2 : ℝ) • (![0, 1] : Fin cubicTwoBarFrame.ne → ℝ) =
      (![1 / 2, 1 / 2] : Fin cubicTwoBarFrame.ne → ℝ) := by
    ext e; fin_cases e <;> norm_num
  change (![1 / 2, 1 / 2] : Fin cubicTwoBarFrame.ne → ℝ) ∈ cubicTwoBarFrame.globalMinSet
  rwa [← heq]

private noncomputable def cubicSymFunctional :
    MvPolynomial (Fin cubicTwoBarFrame.ne) ℝ →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • (aeval (![1, -1] : Fin cubicTwoBarFrame.ne → ℝ)).toLinearMap +
    (1 / 2 : ℝ) • (aeval (![-1, 1] : Fin cubicTwoBarFrame.ne → ℝ)).toLinearMap

private theorem isScaledMomentFeasible_half_add {P : StructuralFrame} (hP : P.IsAdmissible)
    {w_bar : ℝ} {r : ℕ} (hr : 2 ≤ r) {a_s₁ a_s₂ : Fin P.ne → ℝ}
    (ha₁ : P.IsScaledSDPFeasible w_bar a_s₁) (ha₂ : P.IsScaledSDPFeasible w_bar a_s₂) :
    P.IsScaledMomentFeasible w_bar r
      ((1 / 2 : ℝ) • (aeval a_s₁).toLinearMap + (1 / 2 : ℝ) • (aeval a_s₂).toLinearMap) := by
  let L₁ : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ := (aeval a_s₁).toLinearMap
  let L₂ : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ := (aeval a_s₂).toLinearMap
  let L := (1 / 2 : ℝ) • L₁ + (1 / 2 : ℝ) • L₂
  have hL₁ := (P.isScaledMomentFeasible_iff w_bar r L₁).mp (P.isScaledMomentFeasible_eval hP hr ha₁)
  have hL₂ := (P.isScaledMomentFeasible_iff w_bar r L₂).mp (P.isScaledMomentFeasible_eval hP hr ha₂)
  obtain ⟨-, h1₁, hM₁, hblk₁, hbox₁⟩ := hL₁
  obtain ⟨-, h1₂, hM₂, hblk₂, hbox₂⟩ := hL₂
  have hM : (Optimization.SumOfSquares.momentMatrix r L).PosSemidef := by
    have hsplit : Optimization.SumOfSquares.momentMatrix r L =
        (1 / 2 : ℝ) • Optimization.SumOfSquares.momentMatrix r L₁ +
          (1 / 2 : ℝ) • Optimization.SumOfSquares.momentMatrix r L₂ := by
      ext α β; simp [Optimization.SumOfSquares.momentMatrix_apply, L]
    rw [hsplit]
    exact (hM₁.smul (by norm_num)).add (hM₂.smul (by norm_num))
  have hblk : ∀ j, (blockLocalizingMatrix (r - polyMatrixHalfDegree (P.scaledPMIBlock w_bar j))
      (P.scaledPMIBlock w_bar j) L).PosSemidef := fun j ↦ by
    have hsplit : blockLocalizingMatrix (r - polyMatrixHalfDegree (P.scaledPMIBlock w_bar j))
        (P.scaledPMIBlock w_bar j) L =
        (1 / 2 : ℝ) • blockLocalizingMatrix (r - polyMatrixHalfDegree (P.scaledPMIBlock w_bar j))
          (P.scaledPMIBlock w_bar j) L₁ +
        (1 / 2 : ℝ) • blockLocalizingMatrix (r - polyMatrixHalfDegree (P.scaledPMIBlock w_bar j))
          (P.scaledPMIBlock w_bar j) L₂ := by
      ext p q; simp [blockLocalizingMatrix_apply, L]
    rw [hsplit]
    exact ((hblk₁ j).smul (by norm_num)).add ((hblk₂ j).smul (by norm_num))
  have hbox :
      ∀ e, (Optimization.SumOfSquares.localizingMatrix (r - 1) (1 - X e ^ 2) L).PosSemidef :=
    fun e ↦ by
      have hsplit : Optimization.SumOfSquares.localizingMatrix (r - 1) (1 - X e ^ 2) L =
          (1 / 2 : ℝ) • Optimization.SumOfSquares.localizingMatrix (r - 1) (1 - X e ^ 2) L₁ +
            (1 / 2 : ℝ) • Optimization.SumOfSquares.localizingMatrix (r - 1) (1 - X e ^ 2) L₂ := by
        ext α β; simp [Optimization.SumOfSquares.localizingMatrix_apply, L]
      rw [hsplit]
      exact ((hbox₁ e).smul (by norm_num)).add ((hbox₂ e).smul (by norm_num))
  refine (P.isScaledMomentFeasible_iff w_bar r L).mpr ⟨hr, ?_, hM, hblk, hbox⟩
  simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1₁, h1₂]
  norm_num

private theorem cubicTwoBarFrame_scaledRelaxation_ge_one {r : ℕ}
    {L : MvPolynomial (Fin cubicTwoBarFrame.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : cubicTwoBarFrame.IsScaledMomentFeasible 1 r L) :
    1 ≤ L (cubicTwoBarFrame.scaledWeightPoly 1) := by
  obtain ⟨hr, h1, hM, hblk, hbox⟩ := (cubicTwoBarFrame.isScaledMomentFeasible_iff 1 r L).mp hL
  let e₀ : Fin cubicTwoBarFrame.ne := ⟨0, Nat.zero_lt_two⟩
  let e₁ : Fin cubicTwoBarFrame.ne := ⟨1, Nat.one_lt_two⟩
  let j₀ : Fin cubicTwoBarFrame.nlc := ⟨0, Nat.zero_lt_one⟩
  have hy_sub_cube : ∀ e : Fin cubicTwoBarFrame.ne,
      0 ≤ L (C (1 / 2 : ℝ) * (1 + X e) - (C (1 / 2 : ℝ) * (1 + X e)) ^ 3) := fun e ↦ by
    have hdegX : (X e + C (1 / 2 : ℝ) : MvPolynomial (Fin cubicTwoBarFrame.ne) ℝ).totalDegree ≤
        r - 1 := by
      refine (totalDegree_add _ _).trans
        (max_le ((totalDegree_X (R := ℝ) e).le.trans (by omega)) ?_)
      rw [totalDegree_C]; exact Nat.zero_le _
    have hdeg2 : (1 - X e ^ 2 : MvPolynomial (Fin cubicTwoBarFrame.ne) ℝ).totalDegree ≤ r := by
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [show (1 : MvPolynomial (Fin cubicTwoBarFrame.ne) ℝ) = C 1 from rfl, totalDegree_C]
        exact Nat.zero_le _
      · exact (totalDegree_X_pow (R := ℝ) e 2).le.trans hr
    have ht1 : 0 ≤ L ((1 - X e ^ 2) * (X e + C (1 / 2 : ℝ)) ^ 2) :=
      moment_localizing_nonneg (hbox e) (Optimization.SumOfSquares.isBoundedDegreeSOS_sq hdegX)
    have ht2 : 0 ≤ L ((1 - X e ^ 2) ^ 2) :=
      moment_nonneg_of_isBoundedDegreeSOS hM (Optimization.SumOfSquares.isBoundedDegreeSOS_sq hdeg2)
    have ht3 : 0 ≤ L (1 - X e ^ 2) := moment_localizing_self_nonneg (hbox e)
    have hid : C (1 / 2 : ℝ) * (1 + X e) - (C (1 / 2 : ℝ) * (1 + X e)) ^ 3 =
        C (1 / 8 : ℝ) * ((1 - X e ^ 2) ^ 2 + (1 - X e ^ 2) * (X e + C (1 / 2 : ℝ)) ^ 2 +
          C (7 / 4 : ℝ) * (1 - X e ^ 2)) := by
      rw [show (C (1 / 2 : ℝ) : MvPolynomial (Fin cubicTwoBarFrame.ne) ℝ) = C (2⁻¹) by norm_num,
        show (C (1 / 8 : ℝ) : MvPolynomial (Fin cubicTwoBarFrame.ne) ℝ) = C (8⁻¹) by norm_num,
        show (C (7 / 4 : ℝ) : MvPolynomial (Fin cubicTwoBarFrame.ne) ℝ) = C (7 / 4) from rfl]
      apply MvPolynomial.funext; intro x
      simp only [map_sub, map_add, map_mul, map_pow, map_one, eval_C, eval_X]
      ring
    rw [hid, ← smul_eq_C_mul, map_smul, smul_eq_mul, map_add, map_add,
      ← smul_eq_C_mul, map_smul, smul_eq_mul]
    nlinarith
  have hblk_ineq : 1 ≤ L ((C (1 / 2 : ℝ) * (1 + X e₀)) ^ 3 +
      (C (1 / 2 : ℝ) * (1 + X e₁)) ^ 3) := by
    let w : Fin (cubicTwoBarFrame.ndof j₀) → ℝ := fun _ ↦ 1
    let i₀ : Fin (cubicTwoBarFrame.ndof j₀) := ⟨0, Nat.zero_lt_one⟩
    have hsum1 : ∀ g : Fin (cubicTwoBarFrame.ndof j₀) → ℝ, (∑ i, g i) = g i₀ := fun g ↦
      Finset.sum_eq_single i₀
        (fun i _ hne ↦ False.elim (hne (Fin.ext (Nat.lt_one_iff.mp i.isLt))))
        (fun h ↦ False.elim (h (Finset.mem_univ _)))
    have hqf := hL.pmiQuadForm_nonneg cubicTwoBarFrame_isAdmissible j₀ 1 w
    have hcomp : cubicTwoBarFrame.compBound j₀ = 1 := rfl
    have hf : dotProduct (cubicTwoBarFrame.force j₀) w = 1 := by
      rw [dotProduct, hsum1]; change (1 : ℝ) * 1 = 1; norm_num
    have hK0 : dotProduct w ((cubicTwoBarFrame.stiffnessConst j₀).mulVec w) = 0 := by
      rw [show cubicTwoBarFrame.stiffnessConst j₀ = 0 from rfl, Matrix.zero_mulVec, dotProduct_zero]
    have hcoeff : ∀ (e : Fin cubicTwoBarFrame.ne) (k : Fin 3),
        dotProduct w ((cubicTwoBarFrame.stiffnessCoeff j₀ e k).mulVec w) *
          (1 / (2 * (cubicTwoBarFrame.density e * cubicTwoBarFrame.volMult e))) ^ (k.1 + 1) *
          L ((1 + X e) ^ (k.1 + 1)) =
        if k = 2 then L ((C (1 / 2 : ℝ) * (1 + X e)) ^ 3) else 0 := fun e k ↦ by
      rcases k with ⟨_ | _ | _ | _, hk⟩
      · change w ⬝ᵥ ((0 : Matrix (Fin (cubicTwoBarFrame.ndof j₀))
            (Fin (cubicTwoBarFrame.ndof j₀)) ℝ) *ᵥ w) * _ * _ =
          if (0 : Fin 3) = 2 then _ else 0
        rw [Matrix.zero_mulVec, dotProduct_zero, zero_mul, zero_mul]
        simp
      · change w ⬝ᵥ ((0 : Matrix (Fin (cubicTwoBarFrame.ndof j₀))
            (Fin (cubicTwoBarFrame.ndof j₀)) ℝ) *ᵥ w) * _ * _ =
          if (1 : Fin 3) = 2 then _ else 0
        rw [Matrix.zero_mulVec, dotProduct_zero, zero_mul, zero_mul]
        simp
      · have hw_coeff : dotProduct w ((cubicTwoBarFrame.stiffnessCoeff j₀ e 2).mulVec w) = 1 := by
          rw [show cubicTwoBarFrame.stiffnessCoeff j₀ e 2 = 1 from rfl, Matrix.one_mulVec,
            dotProduct, hsum1]
          change (1 : ℝ) * 1 = 1; norm_num
        have hden : cubicTwoBarFrame.density e * cubicTwoBarFrame.volMult e = 1 := by
          change (1 : ℝ) * 1 = 1; norm_num
        have hpow_eq : (C (1 / 2 : ℝ) * (1 + X e) : MvPolynomial (Fin cubicTwoBarFrame.ne) ℝ) ^ 3 =
            ((1 / 2 : ℝ) ^ 3) • (1 + X e) ^ 3 := by
          rw [mul_pow, ← map_pow, smul_eq_C_mul]
        change dotProduct w ((cubicTwoBarFrame.stiffnessCoeff j₀ e 2).mulVec w) *
            (1 / (2 * (cubicTwoBarFrame.density e * cubicTwoBarFrame.volMult e))) ^ 3 *
            L ((1 + X e) ^ 3) =
          if (2 : Fin 3) = 2 then L ((C (1 / 2 : ℝ) * (1 + X e)) ^ 3) else 0
        rw [hw_coeff, hden, mul_one, one_mul, hpow_eq, map_smul, smul_eq_mul]
        simp
      · omega
    simp_rw [hcomp, hf, hK0, hcoeff, Fin.sum_univ_three] at hqf
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add,
      fin_two_sum_eq (rfl : cubicTwoBarFrame.ne = 2)] at hqf
    rw [map_add]
    linarith
  have hsum_y : L (C (1 / 2 : ℝ) * (1 + X e₀) + C (1 / 2 : ℝ) * (1 + X e₁)) =
      L (cubicTwoBarFrame.scaledWeightPoly 1) := by
    rw [cubicTwoBarFrame.map_scaledWeightPoly 1 h1]
    have hl0 : L (C (1 / 2 : ℝ) * (1 + X e₀)) = (L (X e₀) + 1) / 2 := by
      rw [← smul_eq_C_mul, map_smul, smul_eq_mul, map_add, h1]; ring
    have hl1 : L (C (1 / 2 : ℝ) * (1 + X e₁)) = (L (X e₁) + 1) / 2 := by
      rw [← smul_eq_C_mul, map_smul, smul_eq_mul, map_add, h1]; ring
    rw [map_add, hl0, hl1, fin_two_sum_eq (rfl : cubicTwoBarFrame.ne = 2)]
    change (L (X e₀) + 1) / 2 + (L (X e₁) + 1) / 2 =
      1 / 2 * 1 * ((2 : ℝ) + (L (X e₀) + L (X e₁)))
    ring
  have h0 := hy_sub_cube e₀
  have h1' := hy_sub_cube e₁
  rw [map_sub] at h0 h1'
  rw [map_add] at hblk_ineq hsum_y
  linarith

/-- Sharpness of the convexity hypothesis: on `cubicTwoBarFrame`, the symmetric two-point moment
functional is optimal at every relaxation order `r ≥ 2` (`L (scaledWeightPoly 1) =
scaledRelaxationVal 1 r`), yet its recovered ray midpoint `![1/2, 1/2]` satisfies
`3 / 2 ≤ optRayScale ![1/2, 1/2]` and `1 / 2 ≤ optimalityGapCert 1 L`. -/
theorem cubicTwoBarFrame_optimalityGapCert_ge_half :
    ∃ L : MvPolynomial (Fin cubicTwoBarFrame.ne) ℝ →ₗ[ℝ] ℝ,
      (∀ r ≥ 2, cubicTwoBarFrame.IsScaledMomentFeasible 1 r L ∧
        L (cubicTwoBarFrame.scaledWeightPoly 1) = cubicTwoBarFrame.scaledRelaxationVal 1 r) ∧
      cubicTwoBarFrame.unscaledFirstMoment 1 L = ![1 / 2, 1 / 2] ∧
      1 / 2 ≤ cubicTwoBarFrame.optimalityGapCert 1 L := by
  let a₁ : Fin cubicTwoBarFrame.ne → ℝ := ![1, 0]
  let a₂ : Fin cubicTwoBarFrame.ne → ℝ := ![0, 1]
  have ha₁_feas : cubicTwoBarFrame.IsSDPFeasible a₁ :=
    (cubicTwoBarFrame_isSDPFeasible_iff a₁).mpr ⟨zero_le_one, le_rfl,
      by change 1 ≤ (1 : ℝ) ^ 3 + 0 ^ 3; norm_num⟩
  have ha₂_feas : cubicTwoBarFrame.IsSDPFeasible a₂ :=
    (cubicTwoBarFrame_isSDPFeasible_iff a₂).mpr ⟨le_rfl, zero_le_one,
      by change 1 ≤ (0 : ℝ) ^ 3 + 1 ^ 3; norm_num⟩
  let a_s₁ : Fin cubicTwoBarFrame.ne → ℝ := ![1, -1]
  let a_s₂ : Fin cubicTwoBarFrame.ne → ℝ := ![-1, 1]
  have hun₁ : cubicTwoBarFrame.unscaleDesign 1 a_s₁ = a₁ := by
    ext e
    rw [cubicTwoBarFrame.unscaleDesign_apply]
    have hden : cubicTwoBarFrame.density e * cubicTwoBarFrame.volMult e = 1 := by
      change (1 : ℝ) * 1 = 1; norm_num
    rw [hden, div_one]
    fin_cases e
    · change ((1 + 1 : ℝ) / 2) * 1 = 1; norm_num
    · change ((-1 + 1 : ℝ) / 2) * 1 = 0; norm_num
  have hun₂ : cubicTwoBarFrame.unscaleDesign 1 a_s₂ = a₂ := by
    ext e
    rw [cubicTwoBarFrame.unscaleDesign_apply]
    have hden : cubicTwoBarFrame.density e * cubicTwoBarFrame.volMult e = 1 := by
      change (1 : ℝ) * 1 = 1; norm_num
    rw [hden, div_one]
    fin_cases e
    · change ((-1 + 1 : ℝ) / 2) * 1 = 0; norm_num
    · change ((1 + 1 : ℝ) / 2) * 1 = 1; norm_num
  have hs₁_feas : cubicTwoBarFrame.IsScaledSDPFeasible 1 a_s₁ := by
    rw [cubicTwoBarFrame.isScaledSDPFeasible_iff, hun₁]
    refine ⟨((cubicTwoBarFrame.isSDPFeasible_iff a₁).mp ha₁_feas).2, fun e ↦ ?_⟩
    fin_cases e
    · change (1 : ℝ) ^ 2 ≤ 1; norm_num
    · change (-1 : ℝ) ^ 2 ≤ 1; norm_num
  have hs₂_feas : cubicTwoBarFrame.IsScaledSDPFeasible 1 a_s₂ := by
    rw [cubicTwoBarFrame.isScaledSDPFeasible_iff, hun₂]
    refine ⟨((cubicTwoBarFrame.isSDPFeasible_iff a₂).mp ha₂_feas).2, fun e ↦ ?_⟩
    fin_cases e
    · change (-1 : ℝ) ^ 2 ≤ 1; norm_num
    · change (1 : ℝ) ^ 2 ≤ 1; norm_num
  have hL1 : cubicSymFunctional 1 = 1 := by
    let L₁ : MvPolynomial (Fin cubicTwoBarFrame.ne) ℝ →ₗ[ℝ] ℝ := (aeval a_s₁).toLinearMap
    let L₂ : MvPolynomial (Fin cubicTwoBarFrame.ne) ℝ →ₗ[ℝ] ℝ := (aeval a_s₂).toLinearMap
    change ((1 / 2 : ℝ) • L₁ + (1 / 2 : ℝ) • L₂) 1 = 1
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul]
    simp only [L₁, L₂, AlgHom.toLinearMap_apply, map_one]
    norm_num
  have hLX : ∀ e, cubicSymFunctional (X e) = 0 := fun e ↦ by
    let L₁ : MvPolynomial (Fin cubicTwoBarFrame.ne) ℝ →ₗ[ℝ] ℝ := (aeval a_s₁).toLinearMap
    let L₂ : MvPolynomial (Fin cubicTwoBarFrame.ne) ℝ →ₗ[ℝ] ℝ := (aeval a_s₂).toLinearMap
    change ((1 / 2 : ℝ) • L₁ + (1 / 2 : ℝ) • L₂) (X e) = 0
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul]
    simp only [L₁, L₂, AlgHom.toLinearMap_apply, aeval_X]
    fin_cases e
    · change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (-1) = 0; norm_num
    · change (1 / 2 : ℝ) * (-1) + (1 / 2 : ℝ) * 1 = 0; norm_num
  have hun : cubicTwoBarFrame.unscaledFirstMoment 1 cubicSymFunctional = ![1 / 2, 1 / 2] := by
    ext e
    rw [cubicTwoBarFrame.unscaledFirstMoment_apply, hLX e]
    have hden : cubicTwoBarFrame.density e * cubicTwoBarFrame.volMult e = 1 := by
      change (1 : ℝ) * 1 = 1; norm_num
    rw [hden, div_one]
    fin_cases e
    · change (0 + 1 : ℝ) / 2 * 1 = 1 / 2; norm_num
    · change (0 + 1 : ℝ) / 2 * 1 = 1 / 2; norm_num
  have hobj : cubicSymFunctional (cubicTwoBarFrame.scaledWeightPoly 1) = 1 := by
    rw [← cubicTwoBarFrame.weight_unscaledFirstMoment cubicTwoBarFrame_isAdmissible 1 hL1, hun]
    let halfVec : Fin cubicTwoBarFrame.ne → ℝ := ![1 / 2, 1 / 2]
    change cubicTwoBarFrame.weight halfVec = 1
    rw [cubicTwoBarFrame_weight]
    change (1 / 2 : ℝ) + 1 / 2 = 1; norm_num
  have hfeas_all : ∀ r ≥ 2, cubicTwoBarFrame.IsScaledMomentFeasible 1 r cubicSymFunctional :=
    fun r hr ↦ isScaledMomentFeasible_half_add cubicTwoBarFrame_isAdmissible hr hs₁_feas hs₂_feas
  have hval_all : ∀ r ≥ 2, cubicSymFunctional (cubicTwoBarFrame.scaledWeightPoly 1) =
      cubicTwoBarFrame.scaledRelaxationVal 1 r := fun r hr ↦ by
    have hle_opt : cubicTwoBarFrame.scaledRelaxationVal 1 r ≤
        cubicSymFunctional (cubicTwoBarFrame.scaledWeightPoly 1) := by
      rw [cubicTwoBarFrame.scaledRelaxationVal_def]
      refine csInf_le ⟨0, ?_⟩ ⟨cubicSymFunctional, hfeas_all r hr, rfl⟩
      rintro _ ⟨L, hL_feas, rfl⟩
      obtain ⟨-, h1_L, -⟩ := (cubicTwoBarFrame.isScaledMomentFeasible_iff 1 r L).mp hL_feas
      change 0 ≤ L (cubicTwoBarFrame.scaledWeightPoly 1)
      rw [← cubicTwoBarFrame.weight_unscaledFirstMoment cubicTwoBarFrame_isAdmissible 1 h1_L]
      exact cubicTwoBarFrame.weight_nonneg cubicTwoBarFrame_isAdmissible
        (cubicTwoBarFrame.unscaledFirstMoment_nonneg cubicTwoBarFrame_isAdmissible zero_le_one
          hL_feas)
    have hge_opt : cubicSymFunctional (cubicTwoBarFrame.scaledWeightPoly 1) ≤
        cubicTwoBarFrame.scaledRelaxationVal 1 r := by
      rw [hobj, cubicTwoBarFrame.scaledRelaxationVal_def]
      refine le_csInf ⟨_, cubicSymFunctional, hfeas_all r hr, rfl⟩ ?_
      rintro _ ⟨L, hL_feas, rfl⟩
      exact cubicTwoBarFrame_scaledRelaxation_ge_one hL_feas
    exact le_antisymm hge_opt hle_opt
  let half : Fin cubicTwoBarFrame.ne → ℝ := ![1 / 2, 1 / 2]
  have hscale_ge : (3 / 2 : ℝ) ≤ cubicTwoBarFrame.optRayScale half := by
    let j₀ : Fin cubicTwoBarFrame.nlc := ⟨0, Nat.zero_lt_one⟩
    have hpos_half : ∀ e : Fin cubicTwoBarFrame.ne, 0 < half e := fun e ↦ by
      fin_cases e
      · change (0 : ℝ) < 1 / 2; norm_num
      · change (0 : ℝ) < 1 / 2; norm_num
    have hray_feas : {δ : ℝ | 0 < δ ∧
        ∀ j, cubicTwoBarFrame.rayCompliance j half δ ≤ cubicTwoBarFrame.compBound j}.Nonempty := by
      refine ⟨2, by norm_num, fun j ↦ ?_⟩
      have hj : j = j₀ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      subst hj
      have hfeas2 : cubicTwoBarFrame.IsSDPFeasible ((2 : ℝ) • half) := by
        rw [cubicTwoBarFrame_isSDPFeasible_iff]
        change 0 ≤ 2 * (1 / 2 : ℝ) ∧ 0 ≤ 2 * (1 / 2 : ℝ) ∧
          1 ≤ (2 * (1 / 2 : ℝ)) ^ 3 + (2 * (1 / 2 : ℝ)) ^ 3
        norm_num
      rw [StructuralFrame.rayCompliance_def]
      exact (((cubicTwoBarFrame.isSDPFeasible_iff_compliance cubicTwoBarFrame_isAdmissible
        ((2 : ℝ) • half)).mp hfeas2).2 j₀).2
    rw [StructuralFrame.optRayScale_def]
    refine le_csInf hray_feas fun δ ⟨hδ_pos, hδ_comp⟩ ↦ ?_
    have hcomp0 := hδ_comp j₀
    rw [StructuralFrame.rayCompliance_def] at hcomp0
    have ha_pos : ∀ e, 0 < (δ • half) e := fun e ↦ mul_pos hδ_pos (hpos_half e)
    have hfeas_δ : cubicTwoBarFrame.IsSDPFeasible (δ • half) :=
      (cubicTwoBarFrame.isSDPFeasible_iff_compliance cubicTwoBarFrame_isAdmissible _).mpr
        ⟨fun e ↦ (ha_pos e).le, fun j ↦ by
          have hj : j = j₀ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
          subst hj
          exact ⟨cubicTwoBarFrame.inStiffnessRange_of_posDef cubicTwoBarFrame_isPosDefOnPos
            ha_pos j₀, hcomp0⟩⟩
    have hcube := ((cubicTwoBarFrame_isSDPFeasible_iff _).mp hfeas_δ).2.2
    have hcube_simp : 1 ≤ δ ^ 3 / 4 := by
      change 1 ≤ (δ * (1 / 2 : ℝ)) ^ 3 + (δ * (1 / 2 : ℝ)) ^ 3 at hcube
      linarith
    by_contra! hlt
    have hlt3 : δ ^ 3 < (3 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hδ_pos.le (by decide)
    norm_num at hlt3
    linarith
  have hcert : (1 / 2 : ℝ) ≤ cubicTwoBarFrame.optimalityGapCert 1 cubicSymFunctional := by
    rw [cubicTwoBarFrame.optimalityGapCert_eq_mul_scaledWeightPoly 1 hL1, hobj, mul_one, hun]
    change (1 / 2 : ℝ) ≤ (cubicTwoBarFrame.optRayScale half - 1)
    linarith
  exact ⟨cubicSymFunctional, fun r hr ↦ ⟨hfeas_all r hr, hval_all r hr⟩, hun, hcert⟩

end Papers.arxiv_2211_14066
