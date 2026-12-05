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

public import Papers.arxiv_2211_14066.Compliance
public import Papers.arxiv_2211_14066.MomentHierarchy

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Affine-Scaled Polynomial Matrix Inequality Formulation and Moment Recovery

This module formalizes Section 3.4.1 and the moment-recovery and convex-hull cluster-point
properties from Section 3.4.2 of Tyburec, Kočvara, and Kružík (`arXiv:2211.14066v1`) under
standard Lean axioms: quadratic variable bounds, affine scaling to `[-1, 1]^ne`, block-diagonal
polynomial matrix inequality assembly, Archimedean compactness, truncated moment–SOS relaxation
attainment and convergence, stiffness-range membership of unscaled first-order moments, and
convex-hull cluster-point optimality.

## Main declarations

* `Papers.arxiv_2211_14066.mem_Icc_iff_mul_sub_nonneg`,
  `Papers.arxiv_2211_14066.StructuralFrame.mul_sub_weight_bound_nonneg`,
  `Papers.arxiv_2211_14066.StructuralFrame.unscaleDesign`,
  `Papers.arxiv_2211_14066.StructuralFrame.scaleDesign`,
  `Papers.arxiv_2211_14066.StructuralFrame.IsScaledSDPFeasible`,
  `Papers.arxiv_2211_14066.StructuralFrame.sInf_scaledWeight_eq_optWeight`.
* `Papers.arxiv_2211_14066.StructuralFrame.scaledWeightPoly`,
  `Papers.arxiv_2211_14066.StructuralFrame.scaledPMIBlock`,
  `Papers.arxiv_2211_14066.StructuralFrame.scaledPMIMatrix`,
  `Papers.arxiv_2211_14066.StructuralFrame.pmiFeasibleSet_scaledPMIMatrix`,
  `Papers.arxiv_2211_14066.StructuralFrame.pmiOptVal_scaledPMIMatrix`,
  `Papers.arxiv_2211_14066.StructuralFrame.isArchimedeanPMI_scaledPMIMatrix`.
* `Papers.arxiv_2211_14066.StructuralFrame.IsScaledMomentFeasible`,
  `Papers.arxiv_2211_14066.StructuralFrame.scaledRelaxationVal`,
  `Papers.arxiv_2211_14066.StructuralFrame.IsScaledMomentFeasible.abs_moment_monomial_le_one`,
  `Papers.arxiv_2211_14066.StructuralFrame.exists_optScaledMomentFunctional`,
  `Papers.arxiv_2211_14066.StructuralFrame.tendsto_scaledRelaxationVal`.
* `Papers.arxiv_2211_14066.StructuralFrame.unscaledFirstMoment`,
  `Papers.arxiv_2211_14066.StructuralFrame.inStiffnessRange_unscaledFirstMoment`,
  `Papers.arxiv_2211_14066.StructuralFrame.mem_convexHull_of_tendsto_unscaledFirstMoment`,
  `Papers.arxiv_2211_14066.StructuralFrame.mem_globalMinSet_of_tendsto_unscaledFirstMoment`.

## Source correspondence

* Section `sec:msos`, `eq:compactbound`, `eq:finalformulation`: `mem_Icc_iff_mul_sub_nonneg`,
  `StructuralFrame.mul_sub_weight_bound_nonneg`, `StructuralFrame.unscaleDesign`,
  `StructuralFrame.IsScaledSDPFeasible`, `StructuralFrame.sInf_scaledWeight_eq_optWeight`,
  `StructuralFrame.scaledPMIMatrix`, and `StructuralFrame.isArchimedeanPMI_scaledPMIMatrix`.
* Truncated hierarchy on `eq:finalformulation` and `th:convergence`:
  `StructuralFrame.IsScaledMomentFeasible`, `StructuralFrame.scaledRelaxationVal`,
  `StructuralFrame.exists_optScaledMomentFunctional`, and
  `StructuralFrame.tendsto_scaledRelaxationVal`.
* Equation `eq:atilde`, stiffness range, and convex-hull cluster points:
  `StructuralFrame.unscaledFirstMoment`, `StructuralFrame.inStiffnessRange_unscaledFirstMoment`,
  `StructuralFrame.mem_convexHull_of_tendsto_unscaledFirstMoment`, and
  `StructuralFrame.mem_globalMinSet_of_tendsto_unscaledFirstMoment`.

## Formalization Notes

None.
-/

public section

open MvPolynomial Optimization.SumOfSquares Filter
open scoped Matrix MatrixOrder Topology

namespace Papers.arxiv_2211_14066

/-! ### Quadratic variable bounds and affine scaling -/

/-- For `0 ≤ B`, membership `0 ≤ x ∧ x ≤ B` is equivalent to `0 ≤ x * (B - x)`. -/
theorem mem_Icc_iff_mul_sub_nonneg {B x : ℝ} (hB : 0 ≤ B) :
    (0 ≤ x ∧ x ≤ B) ↔ 0 ≤ x * (B - x) :=
  ⟨fun ⟨hx0, hxB⟩ ↦ mul_nonneg hx0 (sub_nonneg.mpr hxB),
    fun _ ↦ ⟨by by_contra hx; nlinarith, by by_contra hx; nlinarith⟩⟩

namespace StructuralFrame

/-- In an admissible frame, every semidefinite-feasible design of weight at most `w_bar` satisfies
the elementwise quadratic bound `0 ≤ a_e * (w_bar / (ρ_e * ℓ_e) - a_e)`. -/
theorem mul_sub_weight_bound_nonneg {P : StructuralFrame} (hP : P.IsAdmissible)
    {a : Fin P.ne → ℝ} (ha : P.IsSDPFeasible a) {w_bar : ℝ} (hw : P.weight a ≤ w_bar)
    (e : Fin P.ne) : 0 ≤ a e * (w_bar / (P.density e * P.volMult e) - a e) := by
  have hden := mul_pos (hP.density_pos e) (hP.volMult_pos e)
  have ha0 := ((P.isSDPFeasible_iff a).mp ha).1
  exact (mem_Icc_iff_mul_sub_nonneg (div_nonneg ((P.weight_nonneg hP ha0).trans hw) hden.le)).mp
    ⟨ha0 e, (P.le_weight_div hP ha0 e).trans (div_le_div_of_nonneg_right hw hden.le)⟩

/-- In an admissible frame, every global minimizer satisfies the elementwise quadratic bound when
`optWeight ≤ w_bar`. -/
theorem mul_sub_weight_bound_nonneg_of_mem_globalMinSet {P : StructuralFrame}
    (hP : P.IsAdmissible) {a : Fin P.ne → ℝ} (ha : a ∈ P.globalMinSet) {w_bar : ℝ}
    (hw : P.optWeight ≤ w_bar) (e : Fin P.ne) :
    0 ≤ a e * (w_bar / (P.density e * P.volMult e) - a e) := by
  obtain ⟨ha_feas, ha_wt⟩ := (P.globalMinSet_iff a).mp ha
  exact P.mul_sub_weight_bound_nonneg hP ha_feas (ha_wt.le.trans hw) e

/-- Affine unscaling map sending scaled variables in `[-1, 1]^ne` to physical areas. -/
noncomputable def unscaleDesign (P : StructuralFrame) (w_bar : ℝ) (a_s : Fin P.ne → ℝ) :
    Fin P.ne → ℝ := fun e ↦ ((a_s e + 1) / 2) * (w_bar / (P.density e * P.volMult e))

theorem unscaleDesign_def (P : StructuralFrame) (w_bar : ℝ) (a_s : Fin P.ne → ℝ) :
    P.unscaleDesign w_bar a_s =
      fun e ↦ ((a_s e + 1) / 2) * (w_bar / (P.density e * P.volMult e)) := by rfl

@[simp, grind =] theorem unscaleDesign_apply (P : StructuralFrame) (w_bar : ℝ)
    (a_s : Fin P.ne → ℝ) (e : Fin P.ne) : P.unscaleDesign w_bar a_s e =
      ((a_s e + 1) / 2) * (w_bar / (P.density e * P.volMult e)) := by rfl

/-- Affine scaling map sending physical cross-section areas to scaled design variables. -/
noncomputable def scaleDesign (P : StructuralFrame) (w_bar : ℝ) (a : Fin P.ne → ℝ) :
    Fin P.ne → ℝ := fun e ↦ 2 * (P.density e * P.volMult e) * a e / w_bar - 1

theorem scaleDesign_def (P : StructuralFrame) (w_bar : ℝ) (a : Fin P.ne → ℝ) :
    P.scaleDesign w_bar a = fun e ↦ 2 * (P.density e * P.volMult e) * a e / w_bar - 1 := by rfl

@[simp, grind =] theorem scaleDesign_apply (P : StructuralFrame) (w_bar : ℝ) (a : Fin P.ne → ℝ)
    (e : Fin P.ne) : P.scaleDesign w_bar a e =
      2 * (P.density e * P.volMult e) * a e / w_bar - 1 := by rfl

/-- In an admissible frame, the weight of an unscaled design equals
`(1 / 2) * w_bar * (ne + ∑ e, a_s e)`. -/
theorem weight_unscaleDesign {P : StructuralFrame} (hP : P.IsAdmissible) (w_bar : ℝ)
    (a_s : Fin P.ne → ℝ) : P.weight (P.unscaleDesign w_bar a_s) =
      (1 / 2) * w_bar * ((P.ne : ℝ) + ∑ e, a_s e) := by
  rw [P.weight_def]
  have hterm : ∀ e : Fin P.ne, P.density e * P.volMult e * P.unscaleDesign w_bar a_s e =
      (1 / 2) * w_bar * (1 + a_s e) := fun e ↦ by
    have hd := (hP.density_pos e).ne'; have hv := (hP.volMult_pos e).ne'
    rw [unscaleDesign_apply]; field_simp [hd, hv]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- In an admissible frame with `0 < w_bar`, `unscaleDesign w_bar` is a left inverse to
`scaleDesign w_bar`. -/
theorem unscaleDesign_scaleDesign {P : StructuralFrame} (hP : P.IsAdmissible) {w_bar : ℝ}
    (hw : 0 < w_bar) (a : Fin P.ne → ℝ) :
    P.unscaleDesign w_bar (P.scaleDesign w_bar a) = a := by
  ext e; have hd := (hP.density_pos e).ne'; have hv := (hP.volMult_pos e).ne'; have hw' := hw.ne'
  rw [unscaleDesign_apply, scaleDesign_apply]; field_simp [hd, hv, hw']; ring

/-- In an admissible frame with `0 < w_bar`, `scaleDesign w_bar` is a right inverse to
`unscaleDesign w_bar`. -/
theorem scaleDesign_unscaleDesign {P : StructuralFrame} (hP : P.IsAdmissible) {w_bar : ℝ}
    (hw : 0 < w_bar) (a_s : Fin P.ne → ℝ) :
    P.scaleDesign w_bar (P.unscaleDesign w_bar a_s) = a_s := by
  ext e; have hd := (hP.density_pos e).ne'; have hv := (hP.volMult_pos e).ne'; have hw' := hw.ne'
  rw [scaleDesign_apply, unscaleDesign_apply]; field_simp [hd, hv, hw']; ring

private theorem unscaleDesign_bounds_of_sq_le_one {P : StructuralFrame} (hP : P.IsAdmissible)
    {w_bar : ℝ} (hw : 0 ≤ w_bar) {a_s : Fin P.ne → ℝ} {e : Fin P.ne} (he : a_s e ^ 2 ≤ 1) :
    0 ≤ P.unscaleDesign w_bar a_s e ∧
      P.unscaleDesign w_bar a_s e ≤ w_bar / (P.density e * P.volMult e) := by
  have hfac := div_nonneg hw (mul_pos (hP.density_pos e) (hP.volMult_pos e)).le
  have habs : -1 ≤ a_s e ∧ a_s e ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  rw [unscaleDesign_apply]
  exact ⟨mul_nonneg (by linarith) hfac,
    (mul_le_mul_of_nonneg_right (by linarith) hfac).trans_eq (one_mul _)⟩

/-- In an admissible frame with `0 < w_bar`, `a_s e ^ 2 ≤ 1` is equivalent to
`0 ≤ unscaleDesign w_bar a_s e ≤ w_bar / (ρ_e * ℓ_e)`. -/
theorem sq_le_one_iff_unscaleDesign_bounds {P : StructuralFrame} (hP : P.IsAdmissible)
    {w_bar : ℝ} (hw : 0 < w_bar) (a_s : Fin P.ne → ℝ) (e : Fin P.ne) :
    a_s e ^ 2 ≤ 1 ↔ 0 ≤ P.unscaleDesign w_bar a_s e ∧
      P.unscaleDesign w_bar a_s e ≤ w_bar / (P.density e * P.volMult e) := by
  refine ⟨unscaleDesign_bounds_of_sq_le_one hP hw.le, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  have hfac := div_pos hw (mul_pos (hP.density_pos e) (hP.volMult_pos e))
  rw [unscaleDesign_apply] at hlo hhi
  have h0 := nonneg_of_mul_nonneg_left hlo hfac
  have h1 := (mul_le_iff_le_one_left hfac).mp hhi; nlinarith

/-- Feasibility predicate for the affine-scaled polynomial SDP on `[-1, 1]^ne`. -/
def IsScaledSDPFeasible (P : StructuralFrame) (w_bar : ℝ) (a_s : Fin P.ne → ℝ) : Prop :=
  (∀ j, (P.pmiMatrix j (P.compBound j) (P.unscaleDesign w_bar a_s)).PosSemidef) ∧
    ∀ e, a_s e ^ 2 ≤ 1

theorem isScaledSDPFeasible_def (P : StructuralFrame) (w_bar : ℝ) (a_s : Fin P.ne → ℝ) :
    P.IsScaledSDPFeasible w_bar a_s =
      ((∀ j, (P.pmiMatrix j (P.compBound j) (P.unscaleDesign w_bar a_s)).PosSemidef) ∧
        ∀ e, a_s e ^ 2 ≤ 1) := by rfl

@[simp, grind =] theorem isScaledSDPFeasible_iff (P : StructuralFrame) (w_bar : ℝ)
    (a_s : Fin P.ne → ℝ) : P.IsScaledSDPFeasible w_bar a_s ↔
      (∀ j, (P.pmiMatrix j (P.compBound j) (P.unscaleDesign w_bar a_s)).PosSemidef) ∧
        ∀ e, a_s e ^ 2 ≤ 1 := by rfl

/-- In an admissible frame with `0 ≤ w_bar`, unscaling a scaled-feasible design yields an
SDP-feasible physical design. -/
theorem IsScaledSDPFeasible.isSDPFeasible_unscaleDesign {P : StructuralFrame}
    (hP : P.IsAdmissible) {w_bar : ℝ} (hw : 0 ≤ w_bar) {a_s : Fin P.ne → ℝ}
    (ha_s : P.IsScaledSDPFeasible w_bar a_s) :
    P.IsSDPFeasible (P.unscaleDesign w_bar a_s) := by
  obtain ⟨hpmi, hbox⟩ := (P.isScaledSDPFeasible_iff w_bar a_s).mp ha_s
  exact (P.isSDPFeasible_iff _).mpr
    ⟨fun e ↦ (unscaleDesign_bounds_of_sq_le_one hP hw (hbox e)).1, hpmi⟩

private theorem isSDPFeasible_zero_of_optWeight_le_zero {P : StructuralFrame}
    (hP : P.IsAdmissible) (hne : {a | P.IsSDPFeasible a}.Nonempty) (hw : P.optWeight ≤ 0) :
    P.IsSDPFeasible 0 := by
  by_contra h0; linarith [P.optWeight_pos_of_not_isSDPFeasible_zero hP hne h0]

private theorem isScaledSDPFeasible_scaleDesign {P : StructuralFrame} (hP : P.IsAdmissible)
    {w_bar : ℝ} (hw : 0 < w_bar) {a : Fin P.ne → ℝ} (ha : P.IsSDPFeasible a)
    (hwa : P.weight a ≤ w_bar) : P.IsScaledSDPFeasible w_bar (P.scaleDesign w_bar a) := by
  rw [P.isScaledSDPFeasible_iff, P.unscaleDesign_scaleDesign hP hw a]
  obtain ⟨ha0, hpmi⟩ := (P.isSDPFeasible_iff a).mp ha
  refine ⟨hpmi, fun e ↦ ?_⟩
  rw [P.sq_le_one_iff_unscaleDesign_bounds hP hw, P.unscaleDesign_scaleDesign hP hw a]
  exact ⟨ha0 e, (P.le_weight_div hP ha0 e).trans
    (div_le_div_of_nonneg_right hwa (mul_pos (hP.density_pos e) (hP.volMult_pos e)).le)⟩

/-- In an admissible feasible frame with `optWeight ≤ w_bar`, the scaled feasible set is
nonempty. -/
theorem nonempty_isScaledSDPFeasible {P : StructuralFrame} (hP : P.IsAdmissible)
    (hne : {a | P.IsSDPFeasible a}.Nonempty) {w_bar : ℝ} (hw : P.optWeight ≤ w_bar) :
    {a_s | P.IsScaledSDPFeasible w_bar a_s}.Nonempty := by
  rcases eq_or_lt_of_le ((P.optWeight_nonneg hP).trans hw) with rfl | hw_pos
  · have h0 := isSDPFeasible_zero_of_optWeight_le_zero hP hne hw
    have hun0 : P.unscaleDesign 0 0 = 0 := by ext e; simp [unscaleDesign_apply]
    exact ⟨0, (P.isScaledSDPFeasible_iff 0 0).mpr
      ⟨fun j ↦ by rw [hun0]; exact ((P.isSDPFeasible_iff 0).mp h0).2 j, fun _ ↦ by norm_num⟩⟩
  · obtain ⟨a, ha⟩ := P.exists_globalMinimizer_of_nonempty hP hne
    obtain ⟨ha_feas, ha_wt⟩ := (P.globalMinSet_iff a).mp ha
    exact ⟨P.scaleDesign w_bar a,
      isScaledSDPFeasible_scaleDesign hP hw_pos ha_feas (ha_wt.le.trans hw)⟩

/-- In an admissible feasible frame with `optWeight ≤ w_bar`, the infimal scaled objective over
`IsScaledSDPFeasible w_bar` equals `optWeight`. -/
theorem sInf_scaledWeight_eq_optWeight {P : StructuralFrame} (hP : P.IsAdmissible)
    (hne : {a | P.IsSDPFeasible a}.Nonempty) {w_bar : ℝ} (hw : P.optWeight ≤ w_bar) :
    sInf ((fun a_s ↦ (1 / 2) * w_bar * ((P.ne : ℝ) + ∑ e, a_s e)) ''
      {a_s | P.IsScaledSDPFeasible w_bar a_s}) = P.optWeight := by
  have hw0 : 0 ≤ w_bar := (P.optWeight_nonneg hP).trans hw
  have hne_s := P.nonempty_isScaledSDPFeasible hP hne hw
  have hlb : ∀ a_s, P.IsScaledSDPFeasible w_bar a_s →
      P.optWeight ≤ (1 / 2) * w_bar * ((P.ne : ℝ) + ∑ e, a_s e) := fun a_s ha_s ↦ by
    rw [← P.weight_unscaleDesign hP w_bar a_s]
    exact P.optWeight_le_of_isSDPFeasible hP (ha_s.isSDPFeasible_unscaleDesign hP hw0)
  have hbdd : BddBelow ((fun a_s ↦ (1 / 2) * w_bar * ((P.ne : ℝ) + ∑ e, a_s e)) ''
      {a_s | P.IsScaledSDPFeasible w_bar a_s}) :=
    ⟨P.optWeight, by rintro _ ⟨a_s, ha_s, rfl⟩; exact hlb a_s ha_s⟩
  refine le_antisymm ?_ (le_csInf (hne_s.image _)
    (by rintro _ ⟨a_s, ha_s, rfl⟩; exact hlb a_s ha_s))
  rcases eq_or_lt_of_le hw0 with rfl | hw_pos
  · obtain ⟨a_s, ha_s⟩ := hne_s; rw [le_antisymm hw (P.optWeight_nonneg hP)]
    exact (csInf_le hbdd ⟨a_s, ha_s, rfl⟩).trans (by simp)
  · obtain ⟨a, ha⟩ := P.exists_globalMinimizer_of_nonempty hP hne
    obtain ⟨ha_feas, ha_wt⟩ := (P.globalMinSet_iff a).mp ha
    refine (csInf_le hbdd ⟨P.scaleDesign w_bar a,
      isScaledSDPFeasible_scaleDesign hP hw_pos ha_feas (ha_wt.le.trans hw), rfl⟩).trans_eq ?_
    dsimp only; rw [← P.weight_unscaleDesign hP, P.unscaleDesign_scaleDesign hP hw_pos, ha_wt]

end StructuralFrame

/-! ### Polynomial matrix inequality assembly and Archimedean certificate -/

section PMIAssembly

private def finOneAddEquiv (n : ℕ) : Fin (1 + n) ≃ Unit ⊕ Fin n :=
  finSumFinEquiv.symm.trans ((Equiv.equivPUnit (Fin 1)).sumCongr (Equiv.refl (Fin n)))

namespace StructuralFrame

/-- Linear objective polynomial `(1 / 2) * w_bar * (ne + ∑ e, X e)` of the scaled formulation. -/
noncomputable def scaledWeightPoly (P : StructuralFrame) (w_bar : ℝ) :
    MvPolynomial (Fin P.ne) ℝ := C ((1 / 2) * w_bar) * (C (P.ne : ℝ) + ∑ e : Fin P.ne, X e)

theorem scaledWeightPoly_def (P : StructuralFrame) (w_bar : ℝ) :
    P.scaledWeightPoly w_bar = C ((1 / 2) * w_bar) * (C (P.ne : ℝ) + ∑ e : Fin P.ne, X e) := by rfl

@[simp] theorem eval_scaledWeightPoly (P : StructuralFrame) (w_bar : ℝ) (a_s : Fin P.ne → ℝ) :
    eval a_s (P.scaledWeightPoly w_bar) = (1 / 2) * w_bar * ((P.ne : ℝ) + ∑ e, a_s e) := by
  simp [scaledWeightPoly_def, map_sum]

/-- Action of a normalized linear functional (`L 1 = 1`) on `scaledWeightPoly`. -/
theorem map_scaledWeightPoly (P : StructuralFrame) (w_bar : ℝ)
    {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (h1 : L 1 = 1) :
    L (P.scaledWeightPoly w_bar) = (1 / 2) * w_bar * ((P.ne : ℝ) + ∑ e, L (X e)) := by
  rw [scaledWeightPoly_def, ← smul_eq_C_mul, map_smul, smul_eq_mul, map_add, map_sum,
    show (C (P.ne : ℝ) : MvPolynomial (Fin P.ne) ℝ) = (P.ne : ℝ) • 1 by simp [smul_eq_C_mul],
    map_smul, h1, smul_eq_mul, mul_one]

/-- The scaled objective polynomial has total degree at most `1`. -/
theorem totalDegree_scaledWeightPoly_le (P : StructuralFrame) (w_bar : ℝ) :
    (P.scaledWeightPoly w_bar).totalDegree ≤ 1 := by
  rw [scaledWeightPoly_def]; refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add]
  exact (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; exact Nat.zero_le 1)
    ((totalDegree_finsetSum Finset.univ _).trans
      (Finset.sup_le fun e _ ↦ (totalDegree_X (R := ℝ) e).le)))

private noncomputable def unscalePoly (P : StructuralFrame) (w_bar : ℝ) (e : Fin P.ne) :
    MvPolynomial (Fin P.ne) ℝ := C (w_bar / (2 * (P.density e * P.volMult e))) * (1 + X e)

private theorem eval_unscalePoly (P : StructuralFrame) (w_bar : ℝ) (e : Fin P.ne)
    (a_s : Fin P.ne → ℝ) : eval a_s (P.unscalePoly w_bar e) = P.unscaleDesign w_bar a_s e := by
  simp only [unscalePoly, unscaleDesign_apply, map_mul, eval_C, map_add, map_one, eval_X]; ring

private theorem totalDegree_unscalePoly_le (P : StructuralFrame) (w_bar : ℝ) (e : Fin P.ne) :
    (P.unscalePoly w_bar e).totalDegree ≤ 1 := by
  refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add]
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_X (R := ℝ) e).le)
  rw [show (1 : MvPolynomial (Fin P.ne) ℝ) = C 1 from rfl, totalDegree_C]; exact Nat.zero_le 1

private noncomputable def scaledStiffnessPolyMat (P : StructuralFrame) (w_bar : ℝ)
    (j : Fin P.nlc) : PolyMatrix (Fin P.ne) (P.ndof j) :=
  (P.stiffnessConst j).map C + ∑ e : Fin P.ne, ∑ k : Fin 3,
    (P.unscalePoly w_bar e ^ (k.1 + 1)) • (P.stiffnessCoeff j e k).map C

/-- Load-case polynomial matrix inequality block of size `(1 + ndof j) × (1 + ndof j)`. -/
noncomputable def scaledPMIBlock (P : StructuralFrame) (w_bar : ℝ) (j : Fin P.nlc) :
    PolyMatrix (Fin P.ne) (1 + P.ndof j) :=
  (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ C (P.compBound j))
    ((-Matrix.replicateRow Unit (P.force j)).map C)
    ((-Matrix.replicateCol Unit (P.force j)).map C)
    (P.scaledStiffnessPolyMat w_bar j)).submatrix
      (finOneAddEquiv (P.ndof j)) (finOneAddEquiv (P.ndof j))

private theorem scaledPMIBlock_apply (P : StructuralFrame) (w_bar : ℝ) (j : Fin P.nlc)
    (p q : Fin (1 + P.ndof j)) : P.scaledPMIBlock w_bar j p q =
      (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ C (P.compBound j))
        ((-Matrix.replicateRow Unit (P.force j)).map C)
        ((-Matrix.replicateCol Unit (P.force j)).map C) (P.scaledStiffnessPolyMat w_bar j))
          (finOneAddEquiv (P.ndof j) p) (finOneAddEquiv (P.ndof j) q) := rfl

private theorem evalPolyMatrix_scaledPMIBlock_eq_submatrix (P : StructuralFrame) (w_bar : ℝ)
    (j : Fin P.nlc) (a_s : Fin P.ne → ℝ) :
    evalPolyMatrix a_s (P.scaledPMIBlock w_bar j) =
      (P.pmiMatrix j (P.compBound j) (P.unscaleDesign w_bar a_s)).submatrix
        (finOneAddEquiv (P.ndof j)) (finOneAddEquiv (P.ndof j)) := by
  ext p q
  rw [evalPolyMatrix_apply, P.scaledPMIBlock_apply, Matrix.submatrix_apply, P.pmiMatrix_def]
  rcases finOneAddEquiv (P.ndof j) p with ⟨⟩ | r <;>
    rcases finOneAddEquiv (P.ndof j) q with ⟨⟩ | s <;>
    simp [scaledStiffnessPolyMat, P.stiffnessMat_def, P.stiffnessPolyPart_def, Matrix.sum_apply,
      map_sum, map_pow, P.eval_unscalePoly]

/-- Evaluating `scaledPMIBlock` at `a_s` is positive semidefinite iff the physical compliance PMI
block at `unscaleDesign w_bar a_s` is positive semidefinite. -/
theorem posSemidef_evalPolyMatrix_scaledPMIBlock_iff (P : StructuralFrame) (w_bar : ℝ)
    (j : Fin P.nlc) (a_s : Fin P.ne → ℝ) :
    (evalPolyMatrix a_s (P.scaledPMIBlock w_bar j)).PosSemidef ↔
      (P.pmiMatrix j (P.compBound j) (P.unscaleDesign w_bar a_s)).PosSemidef := by
  rw [evalPolyMatrix_scaledPMIBlock_eq_submatrix, Matrix.posSemidef_submatrix_equiv]

/-- In an admissible frame, every load-case polynomial block `scaledPMIBlock` is symmetric. -/
theorem scaledPMIBlock_isSymm {P : StructuralFrame} (hP : P.IsAdmissible) (w_bar : ℝ)
    (j : Fin P.nlc) : (P.scaledPMIBlock w_bar j).IsSymm := by
  refine Matrix.ext fun p q ↦ MvPolynomial.funext fun a_s ↦ ?_
  have hsymm : (P.pmiMatrix j (P.compBound j) (P.unscaleDesign w_bar a_s)).IsSymm := by
    rw [P.pmiMatrix_def, ← Matrix.isHermitian_iff_isSymm]
    have hK := P.stiffnessMat_isHermitian hP j (P.unscaleDesign w_bar a_s)
    ext (_ | r) (_ | s) <;> simp [Matrix.conjTranspose_apply, star_trivial]
    simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hK r) s
  have hev := P.evalPolyMatrix_scaledPMIBlock_eq_submatrix w_bar j a_s
  rw [Matrix.transpose_apply, ← evalPolyMatrix_apply, ← evalPolyMatrix_apply,
    congrFun (congrFun hev q) p, congrFun (congrFun hev p) q,
    Matrix.submatrix_apply, Matrix.submatrix_apply]
  exact congrFun (congrFun hsymm _) _

/-- Every load-case polynomial block `scaledPMIBlock` has half-degree ceiling at most `2`. -/
theorem polyMatrixHalfDegree_scaledPMIBlock_le (P : StructuralFrame) (w_bar : ℝ)
    (j : Fin P.nlc) : polyMatrixHalfDegree (P.scaledPMIBlock w_bar j) ≤ 2 := by
  rw [polyMatrixHalfDegree_def]; refine Finset.sup_le fun ⟨p, q⟩ _ ↦ ?_
  rw [polyHalfDegree_le_iff, P.scaledPMIBlock_apply]
  rcases finOneAddEquiv (P.ndof j) p with ⟨⟩ | r <;> rcases finOneAddEquiv (P.ndof j) q with ⟨⟩ | s
  · simp [totalDegree_C]
  · simp [totalDegree_C]
  · simp [totalDegree_C]
  · simp only [Matrix.fromBlocks_apply₂₂, scaledStiffnessPolyMat, Matrix.add_apply,
      Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; omega) ?_)
    refine (totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun e _ ↦ ?_)
    refine (totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun k _ ↦ ?_)
    refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, add_zero]
    have hpow := (totalDegree_pow (P.unscalePoly w_bar e) (k.1 + 1)).trans
      (Nat.mul_le_mul_left (k.1 + 1) (P.totalDegree_unscalePoly_le w_bar e))
    have hk := k.2; omega

/-- Total matrix dimension `(∑ j, (1 + ndof j)) + ne` of the combined scaled PMI matrix. -/
abbrev scaledPMIDim (P : StructuralFrame) : ℕ := (∑ j : Fin P.nlc, (1 + P.ndof j)) + P.ne

theorem scaledPMIDim_def (P : StructuralFrame) :
    P.scaledPMIDim = (∑ j : Fin P.nlc, (1 + P.ndof j)) + P.ne := rfl

private abbrev ScaledPMIIndex (P : StructuralFrame) : Type :=
  ((j : Fin P.nlc) × Fin (1 + P.ndof j)) ⊕ Fin P.ne

private def scaledPMIIndexEquiv (P : StructuralFrame) : ScaledPMIIndex P ≃ Fin P.scaledPMIDim :=
  (finSigmaFinEquiv.sumCongr (Equiv.refl (Fin P.ne))).trans finSumFinEquiv

private noncomputable def rawScaledPMIMatrix (P : StructuralFrame) (w_bar : ℝ) :
    Matrix (ScaledPMIIndex P) (ScaledPMIIndex P) (MvPolynomial (Fin P.ne) ℝ) :=
  Matrix.fromBlocks (Matrix.blockDiagonal' fun j ↦ P.scaledPMIBlock w_bar j) 0 0
    (Matrix.diagonal fun e : Fin P.ne ↦ 1 - X e ^ 2)

/-- Combined block-diagonal polynomial matrix combining all load-case blocks and box bounds. -/
noncomputable def scaledPMIMatrix (P : StructuralFrame) (w_bar : ℝ) :
    PolyMatrix (Fin P.ne) P.scaledPMIDim :=
  (rawScaledPMIMatrix P w_bar).submatrix
    (scaledPMIIndexEquiv P).symm (scaledPMIIndexEquiv P).symm

theorem scaledPMIMatrix_def (P : StructuralFrame) (w_bar : ℝ) :
    P.scaledPMIMatrix w_bar =
      (Matrix.fromBlocks (Matrix.blockDiagonal' fun j ↦ P.scaledPMIBlock w_bar j) 0 0
        (Matrix.diagonal fun e : Fin P.ne ↦ 1 - X e ^ 2)).submatrix
          ((finSigmaFinEquiv.sumCongr (Equiv.refl (Fin P.ne))).trans finSumFinEquiv).symm
          ((finSigmaFinEquiv.sumCongr (Equiv.refl (Fin P.ne))).trans finSumFinEquiv).symm := by
  rfl

private theorem scaledPMIMatrix_apply (P : StructuralFrame) (w_bar : ℝ)
    (p q : Fin P.scaledPMIDim) : P.scaledPMIMatrix w_bar p q =
      rawScaledPMIMatrix P w_bar ((scaledPMIIndexEquiv P).symm p)
        ((scaledPMIIndexEquiv P).symm q) := rfl

private theorem scaledPMIMatrix_reindex (P : StructuralFrame) (w_bar : ℝ)
    (u v : ScaledPMIIndex P) :
    P.scaledPMIMatrix w_bar (scaledPMIIndexEquiv P u) (scaledPMIIndexEquiv P v) =
      rawScaledPMIMatrix P w_bar u v := by
  rw [P.scaledPMIMatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem block_sum_scaledPMIMatrix (P : StructuralFrame) (w_bar : ℝ)
    (c : Fin P.scaledPMIDim → MvPolynomial (Fin P.ne) ℝ) :
    (∑ p, ∑ q, c p * c q * P.scaledPMIMatrix w_bar p q) =
    (∑ j, ∑ r₁, ∑ r₂, c (scaledPMIIndexEquiv P (Sum.inl ⟨j, r₁⟩)) *
      c (scaledPMIIndexEquiv P (Sum.inl ⟨j, r₂⟩)) * P.scaledPMIBlock w_bar j r₁ r₂) +
    ∑ e, c (scaledPMIIndexEquiv P (Sum.inr e)) ^ 2 * (1 - X e ^ 2) := by
  rw [← Equiv.sum_comp (scaledPMIIndexEquiv P)]
  simp_rw [← Equiv.sum_comp (scaledPMIIndexEquiv P), P.scaledPMIMatrix_reindex,
    Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  · refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
    have h0 : (∑ e₂, c (scaledPMIIndexEquiv P (Sum.inl ⟨j₁, r₁⟩)) *
        c (scaledPMIIndexEquiv P (Sum.inr e₂)) *
        rawScaledPMIMatrix P w_bar (Sum.inl ⟨j₁, r₁⟩) (Sum.inr e₂)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [rawScaledPMIMatrix]
    rw [h0, add_zero, Finset.sum_eq_single j₁]
    · exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [rawScaledPMIMatrix, Matrix.blockDiagonal'_apply_eq]
    · intro j₂ _ hj; refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
      have hij : rawScaledPMIMatrix P w_bar (Sum.inl ⟨j₁, r₁⟩) (Sum.inl ⟨j₂, r₂⟩) = 0 :=
        Matrix.blockDiagonal'_apply_ne (fun j ↦ P.scaledPMIBlock w_bar j) r₁ r₂ (Ne.symm hj)
      rw [hij, mul_zero]
    · intro hj; exact (hj (Finset.mem_univ j₁)).elim
  · refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    have h0 : (∑ j₂, ∑ r₂, c (scaledPMIIndexEquiv P (Sum.inr e₁)) *
        c (scaledPMIIndexEquiv P (Sum.inl ⟨j₂, r₂⟩)) *
        rawScaledPMIMatrix P w_bar (Sum.inr e₁) (Sum.inl ⟨j₂, r₂⟩)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [rawScaledPMIMatrix]
    rw [h0, zero_add, Finset.sum_eq_single e₁]; · simp [rawScaledPMIMatrix, sq]
    · intro e₂ _ he
      have hee : rawScaledPMIMatrix P w_bar (Sum.inr e₁) (Sum.inr e₂) = 0 := by
        change Matrix.diagonal (fun e : Fin P.ne ↦ 1 - X e ^ 2) e₁ e₂ = 0
        exact Matrix.diagonal_apply_ne _ (Ne.symm he)
      rw [hee, mul_zero]
    · intro he; exact (he (Finset.mem_univ e₁)).elim

/-- In an admissible frame, the combined polynomial matrix `scaledPMIMatrix` is symmetric. -/
theorem scaledPMIMatrix_isSymm {P : StructuralFrame} (hP : P.IsAdmissible) (w_bar : ℝ) :
    (P.scaledPMIMatrix w_bar).IsSymm := by
  refine Matrix.ext fun p q ↦ ?_
  rw [Matrix.transpose_apply, P.scaledPMIMatrix_apply, P.scaledPMIMatrix_apply]
  rcases (scaledPMIIndexEquiv P).symm p with ⟨j₁, r₁⟩ | e₁ <;>
    rcases (scaledPMIIndexEquiv P).symm q with ⟨j₂, r₂⟩ | e₂
  · simp only [rawScaledPMIMatrix, Matrix.fromBlocks_apply₁₁]
    by_cases hj : j₁ = j₂
    · subst hj; simpa [Matrix.blockDiagonal'_apply_eq] using
        congrFun (congrFun (P.scaledPMIBlock_isSymm hP w_bar j₁) r₁) r₂
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hj,
        Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hj)]
  · rfl
  · rfl
  · simp only [rawScaledPMIMatrix, Matrix.fromBlocks_apply₂₂]
    by_cases he : e₁ = e₂
    · subst he; simp
    · simp [he, Ne.symm he]

/-- In an admissible frame, `pmiFeasibleSet (scaledPMIMatrix w_bar)` equals
`{a_s | IsScaledSDPFeasible w_bar a_s}`. -/
theorem pmiFeasibleSet_scaledPMIMatrix {P : StructuralFrame} (hP : P.IsAdmissible) (w_bar : ℝ) :
    pmiFeasibleSet (P.scaledPMIMatrix w_bar) = {a_s | P.IsScaledSDPFeasible w_bar a_s} := by
  ext a_s
  rw [mem_pmiFeasibleSet_iff_forall_eval_pmiQuadForm_nonneg (P.scaledPMIMatrix_isSymm hP w_bar),
    Set.mem_ofPred_eq, P.isScaledSDPFeasible_iff]
  have hqf : ∀ v : Fin P.scaledPMIDim → ℝ, eval a_s (pmiQuadForm (P.scaledPMIMatrix w_bar) v) =
      (∑ j, eval a_s (pmiQuadForm (P.scaledPMIBlock w_bar j)
        (fun r ↦ v (scaledPMIIndexEquiv P (Sum.inl ⟨j, r⟩))))) +
      ∑ e, v (scaledPMIIndexEquiv P (Sum.inr e)) ^ 2 * (1 - a_s e ^ 2) := fun v ↦ by
    have hpoly : pmiQuadForm (P.scaledPMIMatrix w_bar) v =
        (∑ j, pmiQuadForm (P.scaledPMIBlock w_bar j)
          (fun r ↦ v (scaledPMIIndexEquiv P (Sum.inl ⟨j, r⟩)))) +
        ∑ e, C (v (scaledPMIIndexEquiv P (Sum.inr e))) ^ 2 * (1 - X e ^ 2) := by
      have hlhs : pmiQuadForm (P.scaledPMIMatrix w_bar) v =
          ∑ p, ∑ q, C (v p) * C (v q) * P.scaledPMIMatrix w_bar p q := by
        rw [pmiQuadForm_def]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul]
      rw [hlhs, P.block_sum_scaledPMIMatrix w_bar (fun p ↦ C (v p))]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pmiQuadForm_def]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [← map_mul]
    rw [hpoly, map_add, map_sum, map_sum]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  refine ⟨fun hall ↦ ⟨fun j ↦ ?_, fun e ↦ ?_⟩, fun ⟨hpmi, hbox⟩ v ↦ ?_⟩
  · rw [← P.posSemidef_evalPolyMatrix_scaledPMIBlock_iff, ← mem_pmiFeasibleSet_iff,
      mem_pmiFeasibleSet_iff_forall_eval_pmiQuadForm_nonneg (P.scaledPMIBlock_isSymm hP w_bar j)]
    intro w; classical
    let u : ScaledPMIIndex P → ℝ := Sum.elim (fun p ↦ if h : p.1 = j then w (h ▸ p.2) else 0) 0
    have hv := hall (u ∘ (scaledPMIIndexEquiv P).symm); rw [hqf] at hv
    simp only [Function.comp_apply, Equiv.symm_apply_apply, u, Sum.elim_inr, Pi.zero_apply] at hv
    have he0 : (∑ e : Fin P.ne, (0 : ℝ) ^ 2 * (1 - a_s e ^ 2)) = 0 := by simp
    have hj_eq : (∑ i, eval a_s (pmiQuadForm (P.scaledPMIBlock w_bar i)
        (fun r ↦ Sum.elim (fun p : (j : Fin P.nlc) × Fin (1 + P.ndof j) ↦
          if h : p.1 = j then w (h ▸ p.2) else 0) (0 : Fin P.ne → ℝ) (Sum.inl ⟨i, r⟩)))) =
        eval a_s (pmiQuadForm (P.scaledPMIBlock w_bar j) w) := by
      rw [Finset.sum_eq_single j]; · simp
      · intro i _ hij
        have hw0 : (fun r : Fin (1 + P.ndof i) ↦
            if h : (⟨i, r⟩ : (k : Fin P.nlc) × Fin (1 + P.ndof k)).1 = j then
              w (h ▸ r) else 0) = 0 := by ext r; simp [hij]
        simp [Sum.elim_inl, hw0, pmiQuadForm_def]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    linarith
  · classical
    let u : ScaledPMIIndex P → ℝ := Sum.elim 0 (Pi.single e (1 : ℝ) : Fin P.ne → ℝ)
    have hv := hall (u ∘ (scaledPMIIndexEquiv P).symm); rw [hqf] at hv
    simp only [Function.comp_apply, Equiv.symm_apply_apply, u, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply] at hv
    have hj0 : (∑ x, eval a_s (pmiQuadForm (P.scaledPMIBlock w_bar x) (fun _ ↦ 0))) = 0 := by
      simp [pmiQuadForm_def]
    have he_eq : (∑ i, ((Pi.single e (1 : ℝ) : Fin P.ne → ℝ) i) ^ 2 * (1 - a_s i ^ 2)) =
        1 - a_s e ^ 2 := by
      rw [Finset.sum_eq_single e]; · simp
      · intro i _ hie; simp [Pi.single_eq_of_ne hie]
      · intro he; exact (he (Finset.mem_univ e)).elim
    linarith
  · rw [hqf]
    refine add_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (Finset.sum_nonneg fun e _ ↦
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hbox e)))
    have hj : a_s ∈ pmiFeasibleSet (P.scaledPMIBlock w_bar j) := by
      rw [mem_pmiFeasibleSet_iff, P.posSemidef_evalPolyMatrix_scaledPMIBlock_iff]; exact hpmi j
    exact (mem_pmiFeasibleSet_iff_forall_eval_pmiQuadForm_nonneg
      (P.scaledPMIBlock_isSymm hP w_bar j)).mp hj _

/-- In an admissible feasible frame with `optWeight ≤ w_bar`, `pmiOptVal` of `scaledWeightPoly`
over `scaledPMIMatrix` equals `optWeight`. -/
theorem pmiOptVal_scaledPMIMatrix {P : StructuralFrame} (hP : P.IsAdmissible)
    (hne : {a | P.IsSDPFeasible a}.Nonempty) {w_bar : ℝ} (hw : P.optWeight ≤ w_bar) :
    pmiOptVal (P.scaledWeightPoly w_bar) (P.scaledPMIMatrix w_bar) = P.optWeight := by
  rw [pmiOptVal_def, P.pmiFeasibleSet_scaledPMIMatrix hP w_bar]
  simp_rw [P.eval_scaledWeightPoly]; exact P.sInf_scaledWeight_eq_optWeight hP hne hw

private theorem polyHalfDegree_one_sub_X_sq (n : ℕ) (e : Fin n) :
    polyHalfDegree (1 - X e ^ 2 : MvPolynomial (Fin n) ℝ) = 1 := by
  have hdeg : (1 - X e ^ 2 : MvPolynomial (Fin n) ℝ).totalDegree = 2 := by
    rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt]
    · rw [totalDegree_neg, totalDegree_X_pow]
    · rw [show (1 : MvPolynomial (Fin n) ℝ) = C 1 from rfl, totalDegree_C,
        totalDegree_neg, totalDegree_X_pow]; omega
  rw [polyHalfDegree_def, hdeg]

/-- The combined scaled PMI matrix has half-degree ceiling at most `2`. -/
theorem polyMatrixHalfDegree_scaledPMIMatrix_le (P : StructuralFrame) (w_bar : ℝ) :
    polyMatrixHalfDegree (P.scaledPMIMatrix w_bar) ≤ 2 := by
  rw [polyMatrixHalfDegree_def]; refine Finset.sup_le fun ⟨p, q⟩ _ ↦ ?_
  rw [P.scaledPMIMatrix_apply]
  rcases (scaledPMIIndexEquiv P).symm p with ⟨j₁, r₁⟩ | e₁ <;>
    rcases (scaledPMIIndexEquiv P).symm q with ⟨j₂, r₂⟩ | e₂
  · simp only [rawScaledPMIMatrix, Matrix.fromBlocks_apply₁₁]
    by_cases hj : j₁ = j₂
    · subst hj; rw [Matrix.blockDiagonal'_apply_eq]
      exact (polyHalfDegree_entry_le_polyMatrixHalfDegree _ r₁ r₂).trans
        (P.polyMatrixHalfDegree_scaledPMIBlock_le w_bar j₁)
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hj, polyHalfDegree_zero]
  · simp [rawScaledPMIMatrix, polyHalfDegree_zero]
  · simp [rawScaledPMIMatrix, polyHalfDegree_zero]
  · simp only [rawScaledPMIMatrix, Matrix.fromBlocks_apply₂₂]
    by_cases he : e₁ = e₂
    · subst he; rw [Matrix.diagonal_apply_eq, polyHalfDegree_one_sub_X_sq]; omega
    · simp [he, polyHalfDegree_zero]

/-- The combined scaled PMI matrix satisfies the Archimedean compactness certificate. -/
theorem isArchimedeanPMI_scaledPMIMatrix (P : StructuralFrame) (w_bar : ℝ) :
    IsArchimedeanPMI (P.scaledPMIMatrix w_bar) := by
  classical
  let H : Matrix (Fin P.scaledPMIDim) (Fin P.ne) (MvPolynomial (Fin P.ne) ℝ) :=
    Matrix.of fun p e ↦ if p = scaledPMIIndexEquiv P (Sum.inr e) then 1 else 0
  refine isArchimedeanPMI_iff.mpr ⟨0, H * Hᵀ, ⟨0, isBoundedDegreeSOS_zero 0⟩, ⟨P.ne, H, rfl⟩, ?_⟩
  have htr : ((H * Hᵀ) * P.scaledPMIMatrix w_bar).trace = ∑ e : Fin P.ne, (1 - X e ^ 2) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, H,
      Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_eq_single (scaledPMIIndexEquiv P (Sum.inr e))]
    · rw [Finset.sum_eq_single (scaledPMIIndexEquiv P (Sum.inr e))]
      · simp [P.scaledPMIMatrix_reindex, rawScaledPMIMatrix]
      · intro q _ hq; simp [hq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro p _ hp; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [zero_add, htr]; let B : ℝ := (P.ne : ℝ) + 1
  refine (isCompact_univ_pi fun _ : Fin P.ne ↦ isCompact_Icc (a := -B) (b := B)).of_isClosed_subset
    (isClosed_le continuous_const (MvPolynomial.continuous_eval _)) fun a_s ha_s e _ ↦ ?_
  have hev : eval a_s (∑ i : Fin P.ne, (1 - X i ^ 2)) = (P.ne : ℝ) - ∑ i, a_s i ^ 2 := by
    simp [map_sum]
  rw [Set.mem_ofPred_eq, hev] at ha_s
  have hsq : a_s e ^ 2 ≤ (P.ne : ℝ) := by
    linarith [Finset.single_le_sum (fun i _ ↦ sq_nonneg (a_s i)) (Finset.mem_univ e)]
  have hnn : (0 : ℝ) ≤ P.ne := Nat.cast_nonneg P.ne
  exact ⟨by dsimp [B]; nlinarith [sq_nonneg (a_s e + 1)],
    by dsimp [B]; nlinarith [sq_nonneg (a_s e - 1)]⟩

end StructuralFrame

end PMIAssembly

/-! ### Truncated moment–SOS relaxation, attainment, and convergence -/

section ScaledRelaxation

private lemma exists_add_single_of_degree_eq_succ {σ : Type*} {α : σ →₀ ℕ} {k : ℕ}
    (hdeg : α.degree = k + 1) :
    ∃ (e : σ) (β : σ →₀ ℕ), α = β + Finsupp.single e 1 ∧ β.degree = k := by
  classical
  have hne : α ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; omega
  obtain ⟨e, he⟩ : ∃ e, α e ≠ 0 := by by_contra! hall; exact hne (Finsupp.ext hall)
  let β : σ →₀ ℕ := α - Finsupp.single e 1
  have hαβ : α = β + Finsupp.single e 1 := by
    ext i; simp only [β, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases hi : i = e
    · subst hi; rw [Finsupp.single_eq_same]; omega
    · simp [Ne.symm hi]
  have hd := congrArg Finsupp.degree hαβ
  rw [map_add, Finsupp.degree_single] at hd; exact ⟨e, β, hαβ, by omega⟩

private lemma exists_split_degree {σ : Type*} :
    ∀ {m r : ℕ} {γ : σ →₀ ℕ}, γ.degree = m → m ≤ 2 * r →
      ∃ α β : σ →₀ ℕ, γ = α + β ∧ α.degree ≤ r ∧ β.degree ≤ r
  | 0, r, γ, h0, _ => by
      rw [(Finsupp.degree_eq_zero_iff γ).mp h0]
      exact ⟨0, 0, by simp, Nat.zero_le r, Nat.zero_le r⟩
  | m + 1, r, γ, hm, hle => by
      obtain ⟨e, γ', rfl, hγ'⟩ := exists_add_single_of_degree_eq_succ hm
      obtain ⟨α', β', hsum, hα', hβ'⟩ := exists_split_degree hγ' (Nat.le_of_succ_le hle)
      have hsum_deg : α'.degree + β'.degree = m := by rw [← map_add, ← hsum, hγ']
      by_cases hlt : α'.degree < r
      · exact ⟨α' + Finsupp.single e 1, β', by rw [hsum]; abel,
          by rw [map_add, Finsupp.degree_single]; omega, hβ'⟩
      · exact ⟨α', β' + Finsupp.single e 1, by rw [hsum]; abel, hα',
          by rw [map_add, Finsupp.degree_single]; omega⟩

private lemma totalDegree_monomial_le_degree {σ : Type*} (s : σ →₀ ℕ) :
    (monomial s (1 : ℝ)).totalDegree ≤ s.degree := totalDegree_monomial_le s 1

private lemma truncatedRieszMap_eq_of_totalDegree_le {σ : Type*} [Fintype σ] {r : ℕ}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 2 * r) :
    truncatedRieszMap r (fun α : BoundedDegreeIndex σ (2 * r) ↦ L (monomial α.1 1)) p = L p := by
  classical
  let emb : BoundedDegreeIndex σ (2 * r) ↪ σ →₀ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : p.support ⊆ Finset.univ.map emb := fun s hs ↦
    Finset.mem_map.mpr ⟨⟨s, (le_totalDegree hs).trans hp⟩, Finset.mem_univ _, rfl⟩
  have hp_eq : p = ∑ α : BoundedDegreeIndex σ (2 * r), p.coeff α.1 • monomial α.1 (1 : ℝ) := by
    calc p = ∑ s ∈ p.support, monomial s (p.coeff s) := p.as_sum
      _ = ∑ s ∈ Finset.univ.map emb, monomial s (p.coeff s) :=
            Finset.sum_subset hsub fun s _ hs ↦ by rw [notMem_support_iff.mp hs, monomial_zero]
      _ = _ := by
            rw [Finset.sum_map]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_monomial, smul_eq_mul, mul_one]; rfl
  rw [truncatedRieszMap_def]; conv_rhs => rw [hp_eq, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]

namespace StructuralFrame

/-- Feasibility predicate for the order-`r` truncated moment–SOS relaxation of the scaled SDP. -/
def IsScaledMomentFeasible (P : StructuralFrame) (w_bar : ℝ) (r : ℕ)
    (L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ) : Prop :=
  2 ≤ r ∧ L 1 = 1 ∧ (momentMatrix r L).PosSemidef ∧
    (∀ j, (blockLocalizingMatrix (r - polyMatrixHalfDegree (P.scaledPMIBlock w_bar j))
      (P.scaledPMIBlock w_bar j) L).PosSemidef) ∧
    ∀ e, (localizingMatrix (r - 1) (1 - X e ^ 2) L).PosSemidef

theorem isScaledMomentFeasible_def (P : StructuralFrame) (w_bar : ℝ) (r : ℕ)
    (L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ) :
    P.IsScaledMomentFeasible w_bar r L =
      (2 ≤ r ∧ L 1 = 1 ∧ (momentMatrix r L).PosSemidef ∧
        (∀ j, (blockLocalizingMatrix (r - polyMatrixHalfDegree (P.scaledPMIBlock w_bar j))
          (P.scaledPMIBlock w_bar j) L).PosSemidef) ∧
        ∀ e, (localizingMatrix (r - 1) (1 - X e ^ 2) L).PosSemidef) := by rfl

@[simp, grind =] theorem isScaledMomentFeasible_iff (P : StructuralFrame) (w_bar : ℝ) (r : ℕ)
    (L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ) :
    P.IsScaledMomentFeasible w_bar r L ↔
      2 ≤ r ∧ L 1 = 1 ∧ (momentMatrix r L).PosSemidef ∧
        (∀ j, (blockLocalizingMatrix (r - polyMatrixHalfDegree (P.scaledPMIBlock w_bar j))
          (P.scaledPMIBlock w_bar j) L).PosSemidef) ∧
        ∀ e, (localizingMatrix (r - 1) (1 - X e ^ 2) L).PosSemidef := by rfl

/-- Optimal objective value of the order-`r` truncated moment–SOS relaxation. -/
noncomputable def scaledRelaxationVal (P : StructuralFrame) (w_bar : ℝ) (r : ℕ) : ℝ :=
  sInf ((fun L ↦ L (P.scaledWeightPoly w_bar)) '' {L | P.IsScaledMomentFeasible w_bar r L})

theorem scaledRelaxationVal_def (P : StructuralFrame) (w_bar : ℝ) (r : ℕ) :
    P.scaledRelaxationVal w_bar r =
      sInf ((fun L ↦ L (P.scaledWeightPoly w_bar)) ''
        {L | P.IsScaledMomentFeasible w_bar r L}) := by rfl

/-- In an admissible frame, point evaluation at any scaled-feasible design is feasible for every
relaxation order `r ≥ 2`. -/
theorem isScaledMomentFeasible_eval {P : StructuralFrame} (hP : P.IsAdmissible) {w_bar : ℝ}
    {r : ℕ} (hr : 2 ≤ r) {a_s : Fin P.ne → ℝ} (ha_s : P.IsScaledSDPFeasible w_bar a_s) :
    P.IsScaledMomentFeasible w_bar r (aeval a_s).toLinearMap := by
  obtain ⟨hpmi, hbox⟩ := (P.isScaledSDPFeasible_iff w_bar a_s).mp ha_s
  exact (P.isScaledMomentFeasible_iff w_bar r _).mpr
    ⟨hr, by simp, posSemidef_momentMatrix_eval r a_s,
      fun j ↦ posSemidef_blockLocalizingMatrix_eval _ (P.scaledPMIBlock_isSymm hP w_bar j)
        (mem_pmiFeasibleSet_iff.mpr
          ((P.posSemidef_evalPolyMatrix_scaledPMIBlock_iff w_bar j a_s).mpr (hpmi j))),
      fun e ↦ posSemidef_localizingMatrix_eval_of_nonneg (r - 1)
        (by simpa [sub_nonneg] using hbox e)⟩

/-- In an admissible frame, every `IsScaledMomentFeasible` functional is feasible for the combined
block-diagonal relaxation `IsMomentRelaxationFeasible (scaledPMIMatrix w_bar) r`. -/
theorem IsScaledMomentFeasible.isMomentRelaxationFeasible {P : StructuralFrame}
    (hP : P.IsAdmissible) {w_bar : ℝ} {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : P.IsScaledMomentFeasible w_bar r L) :
    IsMomentRelaxationFeasible (P.scaledPMIMatrix w_bar) r L := by
  obtain ⟨hr, h1, hM, hblk, hbox⟩ := (P.isScaledMomentFeasible_iff w_bar r L).mp hL
  have hG_symm := P.scaledPMIMatrix_isSymm hP w_bar
  refine isMomentRelaxationFeasible_iff.mpr
    ⟨(P.polyMatrixHalfDegree_scaledPMIMatrix_le w_bar).trans hr, h1, hM, ?_⟩
  rw [posSemidef_blockLocalizingMatrix_iff hG_symm]; intro o H hH
  let Hblk : ∀ j, Matrix (Fin (1 + P.ndof j)) (Fin o) (MvPolynomial (Fin P.ne) ℝ) :=
    fun j ↦ Matrix.of fun p k ↦ H (scaledPMIIndexEquiv P (Sum.inl ⟨j, p⟩)) k
  have htr_split : (H * Hᵀ * P.scaledPMIMatrix w_bar).trace =
      (∑ j, (Hblk j * (Hblk j)ᵀ * P.scaledPMIBlock w_bar j).trace) +
        ∑ e, (1 - X e ^ 2) * ∑ k, H (scaledPMIIndexEquiv P (Sum.inr e)) k ^ 2 := by
    rw [trace_mul_transpose_mul_eq_sum H hG_symm]
    simp_rw [fun j ↦ trace_mul_transpose_mul_eq_sum (Hblk j) (P.scaledPMIBlock_isSymm hP w_bar j),
      fun k ↦ P.block_sum_scaledPMIMatrix w_bar (fun p ↦ H p k), Finset.sum_add_distrib]
    congr 1; · rw [Finset.sum_comm]; rfl
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [htr_split, map_add, map_sum, map_sum]
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (Finset.sum_nonneg fun e _ ↦ ?_)
  · have hbj_le : polyMatrixHalfDegree (P.scaledPMIBlock w_bar j) ≤
        polyMatrixHalfDegree (P.scaledPMIMatrix w_bar) := by
      rw [polyMatrixHalfDegree_def]; refine Finset.sup_le fun ⟨r₁, r₂⟩ _ ↦ ?_
      have heq : P.scaledPMIBlock w_bar j r₁ r₂ =
          P.scaledPMIMatrix w_bar (scaledPMIIndexEquiv P (Sum.inl ⟨j, r₁⟩))
            (scaledPMIIndexEquiv P (Sum.inl ⟨j, r₂⟩)) := by
        rw [P.scaledPMIMatrix_reindex]; simp [rawScaledPMIMatrix, Matrix.blockDiagonal'_apply_eq]
      exact heq ▸ polyHalfDegree_entry_le_polyMatrixHalfDegree _ _ _
    exact (posSemidef_blockLocalizingMatrix_iff (P.scaledPMIBlock_isSymm hP w_bar j)).mp
      (hblk j) o (Hblk j) fun p k ↦ (hH _ k).trans (by omega)
  · have h1_le : 1 ≤ polyMatrixHalfDegree (P.scaledPMIMatrix w_bar) := by
      have heq : (1 - X e ^ 2 : MvPolynomial (Fin P.ne) ℝ) =
          P.scaledPMIMatrix w_bar (scaledPMIIndexEquiv P (Sum.inr e))
            (scaledPMIIndexEquiv P (Sum.inr e)) := by
        rw [P.scaledPMIMatrix_reindex]; simp [rawScaledPMIMatrix]
      have hhd := polyHalfDegree_entry_le_polyMatrixHalfDegree (P.scaledPMIMatrix w_bar)
        (scaledPMIIndexEquiv P (Sum.inr e)) (scaledPMIIndexEquiv P (Sum.inr e))
      rwa [← heq, polyHalfDegree_one_sub_X_sq] at hhd
    exact moment_localizing_nonneg (hbox e)
      ⟨o, fun k ↦ H (scaledPMIIndexEquiv P (Sum.inr e)) k, fun k ↦ (hH _ k).trans (by omega), rfl⟩

/-- In an admissible frame, `IsScaledMomentFeasible` is antitone across `2 ≤ r₁ ≤ r₂`. -/
theorem IsScaledMomentFeasible.mono {P : StructuralFrame} (hP : P.IsAdmissible) {w_bar : ℝ}
    {r₁ r₂ : ℕ} (hr₁ : 2 ≤ r₁) (h12 : r₁ ≤ r₂) {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : P.IsScaledMomentFeasible w_bar r₂ L) : P.IsScaledMomentFeasible w_bar r₁ L := by
  obtain ⟨-, h1, hM, hblk, hbox⟩ := (P.isScaledMomentFeasible_iff w_bar r₂ L).mp hL
  refine (P.isScaledMomentFeasible_iff w_bar r₁ L).mpr ⟨hr₁, h1, ?_, fun j ↦ ?_, fun e ↦ ?_⟩
  · rw [posSemidef_momentMatrix_iff] at hM ⊢; exact fun p hp ↦ hM p (hp.mono h12)
  · have hblkj := hblk j
    rw [posSemidef_blockLocalizingMatrix_iff (P.scaledPMIBlock_isSymm hP w_bar j)] at hblkj ⊢
    exact fun o H hH ↦ hblkj o H fun i k ↦ (hH i k).trans (by omega)
  · have hboxe := hbox e
    rw [posSemidef_localizingMatrix_iff] at hboxe ⊢
    exact fun p hp ↦ hboxe p (hp.mono (by omega))

/-- For any scaled-moment-feasible linear functional `L`, load case `j`, scalar `t`, and
displacement vector `w`, the moment evaluation of the compliance PMI quadratic form is
nonnegative. -/
theorem IsScaledMomentFeasible.pmiQuadForm_nonneg {P : StructuralFrame} (hP : P.IsAdmissible)
    {w_bar : ℝ} {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : P.IsScaledMomentFeasible w_bar r L) (j : Fin P.nlc) (t : ℝ)
    (w : Fin (P.ndof j) → ℝ) :
    0 ≤ P.compBound j * t ^ 2 - 2 * t * dotProduct (P.force j) w +
      dotProduct w ((P.stiffnessConst j).mulVec w) +
      ∑ e : Fin P.ne, ∑ k : Fin 3,
        dotProduct w ((P.stiffnessCoeff j e k).mulVec w) *
          (w_bar / (2 * (P.density e * P.volMult e))) ^ (k.1 + 1) *
          L ((1 + X e) ^ (k.1 + 1)) := by
  obtain ⟨-, h1, -, hblk, -⟩ := (P.isScaledMomentFeasible_iff w_bar r L).mp hL
  have hLC (c : ℝ) : L (C c) = c := by
    rw [show (C c : MvPolynomial (Fin P.ne) ℝ) = c • 1 by simp [smul_eq_C_mul], map_smul, h1,
      smul_eq_mul, mul_one]
  let v : Fin (1 + P.ndof j) → ℝ := Sum.elim (fun _ : Unit ↦ t) w ∘ finOneAddEquiv (P.ndof j)
  have hq_nn := moment_localizing_self_nonneg
    (posSemidef_localizingMatrix_pmiQuadForm_of_blockLocalizingMatrix
      (P.scaledPMIBlock_isSymm hP w_bar j) (hblk j) v)
  rw [pmiQuadForm_def, map_sum] at hq_nn
  simp_rw [map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul] at hq_nn
  rw [← Equiv.sum_comp (finOneAddEquiv (P.ndof j)).symm] at hq_nn
  simp_rw [← Equiv.sum_comp (finOneAddEquiv (P.ndof j)).symm] at hq_nn
  have hblk_e : ∀ u₁ u₂ : Unit ⊕ Fin (P.ndof j),
      P.scaledPMIBlock w_bar j ((finOneAddEquiv (P.ndof j)).symm u₁)
        ((finOneAddEquiv (P.ndof j)).symm u₂) =
      (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ C (P.compBound j))
        ((-Matrix.replicateRow Unit (P.force j)).map C)
        ((-Matrix.replicateCol Unit (P.force j)).map C)
        (P.scaledStiffnessPolyMat w_bar j)) u₁ u₂ := fun _ _ ↦ by
    rw [P.scaledPMIBlock_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hv_e : ∀ u, v ((finOneAddEquiv (P.ndof j)).symm u) = Sum.elim (fun _ : Unit ↦ t) w u :=
    fun _ ↦ by dsimp [v]; rw [Equiv.apply_symm_apply]
  simp_rw [hblk_e, hv_e, Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton,
    Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.map_apply,
    Matrix.neg_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply, hLC,
    Finset.sum_add_distrib] at hq_nn
  have hs1 : (∑ x, t * w x * -P.force j x) = -(t * dotProduct (P.force j) w) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : (∑ x, w x * t * -P.force j x) = -(t * dotProduct (P.force j) w) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hquad (M : Matrix (Fin (P.ndof j)) (Fin (P.ndof j)) ℝ) :
      (∑ r₁, ∑ r₂, w r₁ * w r₂ * M r₁ r₂) = dotProduct w (M *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hKL (r₁ r₂ : Fin (P.ndof j)) : L (P.scaledStiffnessPolyMat w_bar j r₁ r₂) =
      (P.stiffnessConst j + ∑ e, ∑ k : Fin 3,
        L (P.unscalePoly w_bar e ^ (k.1 + 1)) • P.stiffnessCoeff j e k) r₁ r₂ := by
    simp only [scaledStiffnessPolyMat, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_sum, hLC]
    congr 1; refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, ← smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]
  have hKL_eq : (∑ r₁, ∑ r₂, w r₁ * w r₂ * L (P.scaledStiffnessPolyMat w_bar j r₁ r₂)) =
      dotProduct w ((P.stiffnessConst j).mulVec w) + ∑ e : Fin P.ne, ∑ k : Fin 3,
        dotProduct w ((P.stiffnessCoeff j e k).mulVec w) *
          (w_bar / (2 * (P.density e * P.volMult e))) ^ (k.1 + 1) *
          L ((1 + X e) ^ (k.1 + 1)) := by
    simp_rw [hKL]; rw [hquad]
    simp only [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show P.unscalePoly w_bar e ^ (k.1 + 1) =
        (w_bar / (2 * (P.density e * P.volMult e))) ^ (k.1 + 1) • (1 + X e) ^ (k.1 + 1) by
        rw [unscalePoly, mul_pow, ← map_pow, smul_eq_C_mul],
      map_smul, smul_eq_mul]; ring
  rw [hKL_eq, hs1, hs2] at hq_nn; linarith

private theorem moment_monomial_add_self_le_one_aux {P : StructuralFrame} {w_bar : ℝ} {r : ℕ}
    {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (hL : P.IsScaledMomentFeasible w_bar r L) :
    ∀ {k : ℕ} {α : Fin P.ne →₀ ℕ}, α.degree = k → k ≤ r → L (monomial (α + α) 1) ≤ 1
  | 0, α, h0, _ => by
      obtain ⟨-, h1, -⟩ := (P.isScaledMomentFeasible_iff w_bar r L).mp hL
      rw [(Finsupp.degree_eq_zero_iff α).mp h0, add_zero, monomial_zero', C_1, h1]
  | k + 1, α, hk, hkr => by
      obtain ⟨-, -, -, -, hbox⟩ := (P.isScaledMomentFeasible_iff w_bar r L).mp hL
      obtain ⟨e, β, rfl, hβ⟩ := exists_add_single_of_degree_eq_succ hk
      have hloc : 0 ≤ L ((1 - X e ^ 2) * monomial β 1 ^ 2) := moment_localizing_nonneg (hbox e)
        (isBoundedDegreeSOS_sq ((totalDegree_monomial_le_degree β).trans (by omega)))
      have hpoly : (1 - X e ^ 2) * monomial β (1 : ℝ) ^ 2 = monomial (β + β) 1 -
          monomial ((β + Finsupp.single e 1) + (β + Finsupp.single e 1)) 1 := by
        have hX : (X e : MvPolynomial (Fin P.ne) ℝ) = monomial (Finsupp.single e 1) 1 := rfl
        rw [sub_mul, one_mul, sq, sq, hX, monomial_mul_monomial, monomial_mul_monomial,
          monomial_mul_monomial, one_mul, one_mul]; congr 2; abel
      rw [hpoly, map_sub] at hloc; linarith [moment_monomial_add_self_le_one_aux hL hβ (by omega)]

/-- Every diagonal even-exponent moment `L(X^{2α})` with `|α| ≤ r` of a scaled-moment-feasible
functional is bounded above by `1`. -/
theorem IsScaledMomentFeasible.moment_monomial_add_self_le_one {P : StructuralFrame} {w_bar : ℝ}
    {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (hL : P.IsScaledMomentFeasible w_bar r L)
    (α : BoundedDegreeIndex (Fin P.ne) r) : L (monomial (α.1 + α.1) 1) ≤ 1 :=
  moment_monomial_add_self_le_one_aux hL rfl α.2

/-- Uniform moment bound: every monomial moment `L(X^γ)` of degree `|γ| ≤ 2r` lies in `[-1, 1]`. -/
theorem IsScaledMomentFeasible.abs_moment_monomial_le_one {P : StructuralFrame} {w_bar : ℝ}
    {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (hL : P.IsScaledMomentFeasible w_bar r L)
    (γ : BoundedDegreeIndex (Fin P.ne) (2 * r)) : |L (monomial γ.1 1)| ≤ 1 := by
  obtain ⟨-, -, hM, -⟩ := (P.isScaledMomentFeasible_iff w_bar r L).mp hL
  obtain ⟨α, β, hγ, hα, hβ⟩ := exists_split_degree rfl γ.2
  have hα_le := hL.moment_monomial_add_self_le_one ⟨α, hα⟩
  have hβ_le := hL.moment_monomial_add_self_le_one ⟨β, hβ⟩
  have hdα := (totalDegree_monomial_le_degree α).trans hα
  have hdβ := (totalDegree_monomial_le_degree β).trans hβ
  have hsub := moment_nonneg_of_isBoundedDegreeSOS hM
    (isBoundedDegreeSOS_sq ((totalDegree_sub _ _).trans (max_le hdα hdβ)))
  have hadd := moment_nonneg_of_isBoundedDegreeSOS hM
    (isBoundedDegreeSOS_sq ((totalDegree_add _ _).trans (max_le hdα hdβ)))
  have hmul : monomial α (1 : ℝ) * monomial β 1 = monomial γ.1 1 := by
    rw [monomial_mul_monomial, one_mul, hγ]
  have hsq (δ : Fin P.ne →₀ ℕ) : monomial δ (1 : ℝ) ^ 2 = monomial (δ + δ) 1 := by
    rw [sq, monomial_mul_monomial, one_mul]
  have hexp_s : (monomial α (1 : ℝ) - monomial β 1) ^ 2 =
      monomial (α + α) 1 - 2 • monomial γ.1 1 + monomial (β + β) 1 := by
    rw [sub_sq, hsq α, hsq β, mul_assoc, hmul, two_smul]; ring
  have hexp_a : (monomial α (1 : ℝ) + monomial β 1) ^ 2 =
      monomial (α + α) 1 + 2 • monomial γ.1 1 + monomial (β + β) 1 := by
    rw [add_sq, hsq α, hsq β, mul_assoc, hmul, two_smul]; ring
  rw [hexp_s, map_add, map_sub, map_nsmul, nsmul_eq_mul] at hsub
  rw [hexp_a, map_add, map_add, map_nsmul, nsmul_eq_mul] at hadd
  exact abs_le.mpr ⟨by push_cast at hadd; linarith, by push_cast at hsub; linarith⟩

private theorem isScaledMomentFeasible_truncatedRieszMap_of_feasible (P : StructuralFrame)
    (w_bar : ℝ) {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : P.IsScaledMomentFeasible w_bar r L) :
    ∃ y : BoundedDegreeIndex (Fin P.ne) (2 * r) → ℝ,
      P.IsScaledMomentFeasible w_bar r (truncatedRieszMap r y) ∧
        truncatedRieszMap r y (P.scaledWeightPoly w_bar) = L (P.scaledWeightPoly w_bar) := by
  obtain ⟨hr, h1, hM, hblk, hbox⟩ := (P.isScaledMomentFeasible_iff w_bar r L).mp hL
  let y : BoundedDegreeIndex (Fin P.ne) (2 * r) → ℝ := fun α ↦ L (monomial α.1 1)
  have heq : ∀ p : MvPolynomial (Fin P.ne) ℝ, p.totalDegree ≤ 2 * r →
      truncatedRieszMap r y p = L p := fun _ hp ↦ truncatedRieszMap_eq_of_totalDegree_le L hp
  have h1' : truncatedRieszMap r y 1 = 1 := by
    rw [heq 1 (by rw [show (1 : MvPolynomial (Fin P.ne) ℝ) = C 1 from rfl, totalDegree_C]; omega),
      h1]
  have hM_eq : momentMatrix r (truncatedRieszMap r y) = momentMatrix r L := by
    ext α β; simp only [momentMatrix_apply]
    exact heq _ ((totalDegree_monomial_le_degree _).trans
      (by rw [map_add]; have := α.2; have := β.2; omega))
  have hblk_eq : ∀ j, blockLocalizingMatrix (r - polyMatrixHalfDegree (P.scaledPMIBlock w_bar j))
      (P.scaledPMIBlock w_bar j) (truncatedRieszMap r y) =
      blockLocalizingMatrix (r - polyMatrixHalfDegree (P.scaledPMIBlock w_bar j))
        (P.scaledPMIBlock w_bar j) L := fun j ↦ by
    ext p q; simp only [blockLocalizingMatrix_apply]; refine heq _ ((totalDegree_mul _ _).trans ?_)
    have hG := totalDegree_entry_le_two_mul_polyMatrixHalfDegree (P.scaledPMIBlock w_bar j) p.1 q.1
    have hdj := P.polyMatrixHalfDegree_scaledPMIBlock_le w_bar j
    have hm := totalDegree_monomial_le_degree (p.2.1 + q.2.1)
    rw [map_add] at hm; have := p.2.2; have := q.2.2; omega
  have hbox_eq : ∀ e, localizingMatrix (r - 1) (1 - X e ^ 2) (truncatedRieszMap r y) =
      localizingMatrix (r - 1) (1 - X e ^ 2) L := fun e ↦ by
    ext α β; simp only [localizingMatrix_apply]; refine heq _ ((totalDegree_mul _ _).trans ?_)
    have hg := (polyHalfDegree_le_iff (k := 1)).mp (polyHalfDegree_one_sub_X_sq P.ne e).le
    have hm := totalDegree_monomial_le_degree (α.1 + β.1)
    rw [map_add] at hm; have := α.2; have := β.2; omega
  exact ⟨y, (P.isScaledMomentFeasible_iff w_bar r _).mpr ⟨hr, h1', hM_eq ▸ hM,
    fun j ↦ hblk_eq j ▸ hblk j, fun e ↦ hbox_eq e ▸ hbox e⟩,
    heq _ ((P.totalDegree_scaledWeightPoly_le w_bar).trans (by omega))⟩

/-- In an admissible feasible frame with `optWeight ≤ w_bar` and `2 ≤ r`, the order-`r` scaled
moment relaxation attains its infimum. -/
theorem exists_optScaledMomentFunctional {P : StructuralFrame} (hP : P.IsAdmissible)
    (hne : {a | P.IsSDPFeasible a}.Nonempty) {w_bar : ℝ} (hw : P.optWeight ≤ w_bar)
    {r : ℕ} (hr : 2 ≤ r) :
    ∃ L, P.IsScaledMomentFeasible w_bar r L ∧
      L (P.scaledWeightPoly w_bar) = P.scaledRelaxationVal w_bar r := by
  let Idx := BoundedDegreeIndex (Fin P.ne) (2 * r)
  let Φ : (Idx → ℝ) → (MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ) := truncatedRieszMap r
  have hcont : ∀ p, Continuous (fun y : Idx → ℝ ↦ Φ y p) :=
    fun p ↦ by simp only [Φ, truncatedRieszMap_def]; fun_prop
  let Y : Set (Idx → ℝ) := {y | P.IsScaledMomentFeasible w_bar r (Φ y)}
  have hY_closed : IsClosed Y := by
    have heq : Y = {y : Idx → ℝ | Φ y 1 = 1} ∩ {y | (momentMatrix r (Φ y)).PosSemidef} ∩
        (⋂ j, {y | (blockLocalizingMatrix (r - polyMatrixHalfDegree (P.scaledPMIBlock w_bar j))
          (P.scaledPMIBlock w_bar j) (Φ y)).PosSemidef}) ∩
        (⋂ e, {y | (localizingMatrix (r - 1) (1 - X e ^ 2) (Φ y)).PosSemidef}) := by
      ext y; simp only [Y, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        P.isScaledMomentFeasible_iff]; tauto
    rw [heq]; refine (((isClosed_eq (hcont 1) continuous_const).inter ?_).inter ?_).inter ?_
    · exact isClosed_setOfPred_posSemidef.preimage (continuous_matrix fun _ _ ↦ by
        simpa only [momentMatrix_apply] using hcont _)
    · exact isClosed_iInter fun _ ↦ isClosed_setOfPred_posSemidef.preimage
        (continuous_matrix fun _ _ ↦ by simpa only [blockLocalizingMatrix_apply] using hcont _)
    · exact isClosed_iInter fun _ ↦ isClosed_setOfPred_posSemidef.preimage
        (continuous_matrix fun _ _ ↦ by simpa only [localizingMatrix_apply] using hcont _)
  have hY_comp : IsCompact Y :=
    (isCompact_univ_pi fun _ : Idx ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
      hY_closed fun _ hy γ _ ↦ by
        have habs := hy.abs_moment_monomial_le_one γ
        rwa [truncatedRieszMap_monomial, abs_le] at habs
  obtain ⟨a_s₀, ha_s₀⟩ := P.nonempty_isScaledSDPFeasible hP hne hw
  obtain ⟨y₀, hy₀, -⟩ := P.isScaledMomentFeasible_truncatedRieszMap_of_feasible w_bar
    (P.isScaledMomentFeasible_eval hP hr ha_s₀)
  obtain ⟨y_min, hy_min, hmin⟩ := hY_comp.exists_isMinOn ⟨y₀, hy₀⟩
    (hcont (P.scaledWeightPoly w_bar)).continuousOn
  have hle_all : ∀ L, P.IsScaledMomentFeasible w_bar r L →
      Φ y_min (P.scaledWeightPoly w_bar) ≤ L (P.scaledWeightPoly w_bar) := fun _ hL ↦ by
    obtain ⟨yL, hyL, hvalL⟩ := P.isScaledMomentFeasible_truncatedRieszMap_of_feasible w_bar hL
    exact (hmin hyL).trans_eq hvalL
  rw [P.scaledRelaxationVal_def]
  exact ⟨Φ y_min, hy_min, le_antisymm
    (le_csInf ⟨_, Φ y_min, hy_min, rfl⟩ (by rintro _ ⟨L, hL, rfl⟩; exact hle_all L hL))
    (csInf_le ⟨_, by rintro _ ⟨L, hL, rfl⟩; exact hle_all L hL⟩ ⟨Φ y_min, hy_min, rfl⟩)⟩

private theorem bddBelow_scaledRelaxation {P : StructuralFrame} (hP : P.IsAdmissible)
    {w_bar : ℝ} (hw : P.optWeight ≤ w_bar) (r : ℕ) :
    BddBelow ((fun L ↦ L (P.scaledWeightPoly w_bar)) ''
      {L | P.IsScaledMomentFeasible w_bar r L}) := by
  have hw0 : 0 ≤ w_bar := (P.optWeight_nonneg hP).trans hw
  refine ⟨0, ?_⟩; rintro _ ⟨L, hL, rfl⟩; dsimp only
  obtain ⟨hr, h1, -⟩ := (P.isScaledMomentFeasible_iff w_bar r L).mp hL
  rw [P.map_scaledWeightPoly w_bar h1]
  have hsum : -(P.ne : ℝ) ≤ ∑ e : Fin P.ne, L (X e) := by
    calc -(P.ne : ℝ) = ∑ _ : Fin P.ne, (-1 : ℝ) := by simp
      _ ≤ ∑ e, L (X e) := Finset.sum_le_sum fun e _ ↦
            (abs_le.mp (hL.abs_moment_monomial_le_one ⟨Finsupp.single e 1, by simp; omega⟩)).1
  exact mul_nonneg (mul_nonneg (by norm_num) hw0) (by linarith)

/-- In an admissible feasible frame with `optWeight ≤ w_bar`, `scaledRelaxationVal` is monotone
across `2 ≤ r₁ ≤ r₂`. -/
theorem scaledRelaxationVal_mono {P : StructuralFrame} (hP : P.IsAdmissible)
    (hne : {a | P.IsSDPFeasible a}.Nonempty) {w_bar : ℝ} (hw : P.optWeight ≤ w_bar)
    {r₁ r₂ : ℕ} (hr₁ : 2 ≤ r₁) (h12 : r₁ ≤ r₂) :
    P.scaledRelaxationVal w_bar r₁ ≤ P.scaledRelaxationVal w_bar r₂ := by
  obtain ⟨a_s₀, ha_s₀⟩ := P.nonempty_isScaledSDPFeasible hP hne hw
  have hne₂ : {L | P.IsScaledMomentFeasible w_bar r₂ L}.Nonempty :=
    ⟨_, P.isScaledMomentFeasible_eval hP (hr₁.trans h12) ha_s₀⟩
  rw [P.scaledRelaxationVal_def, P.scaledRelaxationVal_def]
  exact csInf_le_csInf (bddBelow_scaledRelaxation hP hw r₁) (hne₂.image _)
    (Set.image_mono fun _ hL ↦ hL.mono hP hr₁ h12)

/-- Weak duality: in an admissible feasible frame with `optWeight ≤ w_bar` and `2 ≤ r`,
`scaledRelaxationVal w_bar r ≤ optWeight`. -/
theorem scaledRelaxationVal_le_optWeight {P : StructuralFrame} (hP : P.IsAdmissible)
    (hne : {a | P.IsSDPFeasible a}.Nonempty) {w_bar : ℝ} (hw : P.optWeight ≤ w_bar)
    {r : ℕ} (hr : 2 ≤ r) : P.scaledRelaxationVal w_bar r ≤ P.optWeight := by
  rw [P.scaledRelaxationVal_def, ← P.sInf_scaledWeight_eq_optWeight hP hne hw]
  refine csInf_le_csInf (bddBelow_scaledRelaxation hP hw r)
    ((P.nonempty_isScaledSDPFeasible hP hne hw).image _) ?_
  rintro _ ⟨a_s, ha_s, rfl⟩
  exact ⟨(aeval a_s).toLinearMap, P.isScaledMomentFeasible_eval hP hr ha_s, by simp⟩

/-- In an admissible feasible frame with `optWeight ≤ w_bar`, `scaledRelaxationVal w_bar r`
converges to `optWeight` as `r → ∞`. -/
theorem tendsto_scaledRelaxationVal {P : StructuralFrame} (hP : P.IsAdmissible)
    (hne : {a | P.IsSDPFeasible a}.Nonempty) {w_bar : ℝ} (hw : P.optWeight ≤ w_bar) :
    Tendsto (P.scaledRelaxationVal w_bar) atTop (nhds P.optWeight) := by
  have hG := P.scaledPMIMatrix_isSymm hP w_bar
  have hneG : (pmiFeasibleSet (P.scaledPMIMatrix w_bar)).Nonempty := by
    rw [P.pmiFeasibleSet_scaledPMIMatrix hP w_bar]; exact P.nonempty_isScaledSDPFeasible hP hne hw
  obtain ⟨R₀, hbddM, -, -, htendM⟩ := eventually_mono_and_tendsto_momentRelaxationVal
    (P.scaledWeightPoly w_bar) hG (P.isArchimedeanPMI_scaledPMIMatrix w_bar) hneG
  rw [P.pmiOptVal_scaledPMIMatrix hP hne hw] at htendM
  obtain ⟨a_s₀, ha_s₀⟩ := P.nonempty_isScaledSDPFeasible hP hne hw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htendM tendsto_const_nhds ?_
    (eventually_atTop.mpr ⟨2, fun _ hr ↦ P.scaledRelaxationVal_le_optWeight hP hne hw hr⟩)
  refine eventually_atTop.mpr ⟨max R₀ 2, fun r hr ↦ ?_⟩
  have hne_r : {L | P.IsScaledMomentFeasible w_bar r L}.Nonempty :=
    ⟨_, P.isScaledMomentFeasible_eval hP ((le_max_right R₀ 2).trans hr) ha_s₀⟩
  rw [momentRelaxationVal_def, P.scaledRelaxationVal_def]
  exact csInf_le_csInf (hbddM r ((le_max_left R₀ 2).trans hr)) (hne_r.image _)
    (Set.image_mono fun _ hL ↦ hL.isMomentRelaxationFeasible hP)

end StructuralFrame

end ScaledRelaxation

/-! ### First-order moment recovery, stiffness-range membership, and cluster points -/

section FirstMomentRecovery

private lemma linear_eq_zero_of_quad_nonneg {A B : ℝ}
    (h : ∀ t : ℝ, 0 ≤ 2 * A * t + B * t ^ 2) : A = 0 := by
  by_contra hA
  have hA2 : 0 < A ^ 2 := sq_pos_of_ne_zero hA
  have hden : 0 < |B| + 1 := by positivity
  let t : ℝ := -A / (|B| + 1)
  have hB_le : B * t ^ 2 ≤ (|B| + 1) * t ^ 2 :=
    mul_le_mul_of_nonneg_right ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
      (sq_nonneg t)
  have hsimp : 2 * A * t + (|B| + 1) * t ^ 2 = -(A ^ 2 / (|B| + 1)) := by
    dsimp [t]; field_simp [hden.ne']; ring
  linarith [h t, neg_lt_zero.mpr (div_pos hA2 hden)]

private lemma mem_range_mulVecLin_of_dotProduct_zero {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) {f : Fin n → ℝ}
    (horth : ∀ w : Fin n → ℝ, dotProduct w (K *ᵥ w) = 0 → dotProduct f w = 0) :
    f ∈ LinearMap.range K.mulVecLin := by
  let u := K.covariancePseudoInverse *ᵥ f; let w := f - K *ᵥ u
  have hKu : K *ᵥ (K *ᵥ u) = K *ᵥ f := by
    calc K *ᵥ (K *ᵥ u) = K *ᵥ ((K * K.covariancePseudoInverse) *ᵥ f) := by
            rw [Matrix.mulVec_mulVec f K K.covariancePseudoInverse]
      _ = K *ᵥ ((K.covariancePseudoInverse * K) *ᵥ f) := by
            rw [(Matrix.commute_covariancePseudoInverse K).eq]
      _ = (K * K.covariancePseudoInverse * K) *ᵥ f := by
            rw [Matrix.mulVec_mulVec f K (K.covariancePseudoInverse * K), Matrix.mul_assoc]
      _ = K *ᵥ f := by rw [Matrix.mul_covariancePseudoInverse_mul hK]
  have hKw : K *ᵥ w = 0 := by dsimp [w]; rw [Matrix.mulVec_sub, hKu, sub_self]
  have hfw := horth w (by rw [hKw, dotProduct_zero])
  have hKt : Kᵀ = K := by simpa using hK.isHermitian.eq
  have hKuw : dotProduct (K *ᵥ u) w = 0 := by
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, hKt, hKw, dotProduct_zero]
  have hww : dotProduct w w = 0 := by dsimp [w]; rw [sub_dotProduct, hfw, hKuw, sub_zero]
  have hw0 : w = 0 := funext fun i ↦ mul_self_eq_zero.mp
    (((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (w j)).mp hww) i
      (Finset.mem_univ i))
  exact ⟨u, (sub_eq_zero.mp hw0).symm⟩

namespace StructuralFrame

/-- Unscaled physical design estimate recovered from the first-order moments `e ↦ L(X e)`. -/
noncomputable def unscaledFirstMoment (P : StructuralFrame) (w_bar : ℝ)
    (L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ) : Fin P.ne → ℝ :=
  P.unscaleDesign w_bar (fun e ↦ L (X e))

theorem unscaledFirstMoment_def (P : StructuralFrame) (w_bar : ℝ)
    (L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ) :
    P.unscaledFirstMoment w_bar L = P.unscaleDesign w_bar (fun e ↦ L (X e)) := by rfl

@[simp, grind =] theorem unscaledFirstMoment_apply (P : StructuralFrame) (w_bar : ℝ)
    (L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ) (e : Fin P.ne) :
    P.unscaledFirstMoment w_bar L e =
      ((L (X e) + 1) / 2) * (w_bar / (P.density e * P.volMult e)) := by rfl

/-- In an admissible frame, for any normalized linear functional (`L 1 = 1`), the weight of
`unscaledFirstMoment` equals `L (scaledWeightPoly w_bar)`. -/
theorem weight_unscaledFirstMoment {P : StructuralFrame} (hP : P.IsAdmissible) (w_bar : ℝ)
    {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (h1 : L 1 = 1) :
    P.weight (P.unscaledFirstMoment w_bar L) = L (P.scaledWeightPoly w_bar) := by
  rw [P.unscaledFirstMoment_def, P.weight_unscaleDesign hP, P.map_scaledWeightPoly w_bar h1]

private theorem map_unscalePoly (P : StructuralFrame) (w_bar : ℝ)
    {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (h1 : L 1 = 1) (e : Fin P.ne) :
    L (P.unscalePoly w_bar e) = P.unscaledFirstMoment w_bar L e := by
  rw [unscalePoly, ← smul_eq_C_mul, map_smul, smul_eq_mul, map_add, h1,
    P.unscaledFirstMoment_apply]; ring

/-- Every first-order coordinate moment `L(X e)` of a scaled-moment-feasible functional lies in
`[-1, 1]`. -/
theorem abs_moment_X_le_one {P : StructuralFrame} {w_bar : ℝ} {r : ℕ}
    {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (hL : P.IsScaledMomentFeasible w_bar r L)
    (e : Fin P.ne) : |L (X e)| ≤ 1 := by
  have hr := ((P.isScaledMomentFeasible_iff w_bar r L).mp hL).1
  exact hL.abs_moment_monomial_le_one ⟨Finsupp.single e 1, by simp; omega⟩

/-- In an admissible frame with `0 ≤ w_bar`, every coordinate of `unscaledFirstMoment` is
nonnegative for any scaled-moment-feasible functional `L`. -/
theorem unscaledFirstMoment_nonneg {P : StructuralFrame} (hP : P.IsAdmissible)
    {w_bar : ℝ} (hw : 0 ≤ w_bar) {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : P.IsScaledMomentFeasible w_bar r L) (e : Fin P.ne) :
    0 ≤ P.unscaledFirstMoment w_bar L e := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp (P.abs_moment_X_le_one hL e)
  rw [P.unscaledFirstMoment_def]; exact (unscaleDesign_bounds_of_sq_le_one hP hw (by nlinarith)).1

/-- In an admissible frame with `0 ≤ w_bar`, every coordinate of `unscaledFirstMoment` is bounded
above by `w_bar / (ρ_e * ℓ_e)` for any scaled-moment-feasible functional `L`. -/
theorem unscaledFirstMoment_le {P : StructuralFrame} (hP : P.IsAdmissible)
    {w_bar : ℝ} (hw : 0 ≤ w_bar) {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : P.IsScaledMomentFeasible w_bar r L) (e : Fin P.ne) :
    P.unscaledFirstMoment w_bar L e ≤ w_bar / (P.density e * P.volMult e) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp (P.abs_moment_X_le_one hL e)
  rw [P.unscaledFirstMoment_def]; exact (unscaleDesign_bounds_of_sq_le_one hP hw (by nlinarith)).2

private theorem moment_one_add_X_pow_eq_zero {P : StructuralFrame} {w_bar : ℝ} {r : ℕ}
    {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ} (hL : P.IsScaledMomentFeasible w_bar r L)
    {e : Fin P.ne} (h0 : L (1 + X e) = 0) (k : Fin 3) : L ((1 + X e) ^ (k.1 + 1)) = 0 := by
  obtain ⟨hr, -, hM, -, hbox⟩ := (P.isScaledMomentFeasible_iff w_bar r L).mp hL
  let u : MvPolynomial (Fin P.ne) ℝ := 1 + X e
  have hu_deg : u.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_X (R := ℝ) e).le)
    rw [show (1 : MvPolynomial (Fin P.ne) ℝ) = C 1 from rfl, totalDegree_C]; exact Nat.zero_le 1
  have hu2_nn := moment_nonneg_of_isBoundedDegreeSOS hM
    (isBoundedDegreeSOS_sq (hu_deg.trans (by omega)))
  have hbox_nn := moment_localizing_self_nonneg (hbox e)
  have hu2 : L (u ^ 2) = 0 := by
    have hid : u ^ 2 + (1 - X e ^ 2) = 2 • u := by dsimp [u]; rw [two_smul]; ring
    have hsumL : L (u ^ 2) + L (1 - X e ^ 2) = 0 := by rw [← map_add, hid, map_nsmul, h0, smul_zero]
    linarith
  have hu3 : L (u ^ 3) = 0 := by
    refine linear_eq_zero_of_quad_nonneg (B := L (u ^ 4)) fun t ↦ ?_
    let q : MvPolynomial (Fin P.ne) ℝ := u + C t * u ^ 2
    have hq_deg : q.totalDegree ≤ r := (totalDegree_add _ _).trans
      (max_le (hu_deg.trans (by omega)) ((totalDegree_mul _ _).trans
        (by rw [totalDegree_C, zero_add]; exact (totalDegree_pow u 2).trans (by omega))))
    have hq_nn := moment_nonneg_of_isBoundedDegreeSOS hM (isBoundedDegreeSOS_sq hq_deg)
    have hq_exp : q ^ 2 = u ^ 2 + (2 * t) • u ^ 3 + (t ^ 2) • u ^ 4 := by
      dsimp [q]; rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_ofNat, map_pow]; ring
    rw [hq_exp, map_add, map_add, hu2, zero_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul] at hq_nn
    linarith
  fin_cases k
  · simpa [u] using h0
  · simpa [u] using hu2
  · simpa [u] using hu3

/-- In an admissible feasible frame with `optWeight ≤ w_bar`, for every scaled-moment-feasible
functional `L` and load case `j`, `force j` lies in the column space of
`stiffnessMat j (unscaledFirstMoment w_bar L)`. -/
theorem inStiffnessRange_unscaledFirstMoment {P : StructuralFrame} (hP : P.IsAdmissible)
    (hne : {a | P.IsSDPFeasible a}.Nonempty) {w_bar : ℝ} (hw : P.optWeight ≤ w_bar)
    {r : ℕ} {L : MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : P.IsScaledMomentFeasible w_bar r L) (j : Fin P.nlc) :
    P.InStiffnessRange j (P.unscaledFirstMoment w_bar L) := by
  rcases eq_or_lt_of_le ((P.optWeight_nonneg hP).trans hw) with rfl | hw_pos
  · have h0 := isSDPFeasible_zero_of_optWeight_le_zero hP hne hw
    have hun0 : P.unscaledFirstMoment 0 L = 0 := by ext e; simp [unscaledFirstMoment_apply]
    rw [hun0]; exact (((P.isSDPFeasible_iff_compliance hP 0).mp h0).2 j).1
  · obtain ⟨hr, h1, hM, hblk, hbox⟩ := (P.isScaledMomentFeasible_iff w_bar r L).mp hL
    let a_tilde := P.unscaledFirstMoment w_bar L
    have ha_tilde := P.unscaledFirstMoment_nonneg hP hw_pos.le hL
    have hLC (c : ℝ) : L (C c) = c := by
      rw [show (C c : MvPolynomial (Fin P.ne) ℝ) = c • 1 by simp [smul_eq_C_mul], map_smul, h1,
        smul_eq_mul, mul_one]
    rw [P.inStiffnessRange_def]
    refine mem_range_mulVecLin_of_dotProduct_zero (P.stiffnessMat_posSemidef hP j ha_tilde)
      fun w hwK ↦ ?_
    simp only [P.stiffnessMat_def, P.stiffnessPolyPart_def, Matrix.add_mulVec, dotProduct_add,
      Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hwK
    have hconst_nn : 0 ≤ dotProduct w (P.stiffnessConst j *ᵥ w) := by
      simpa [star_trivial] using (hP.stiffnessConst_posSemidef j).dotProduct_mulVec_nonneg w
    have hcoeff_nn : ∀ e k, 0 ≤ a_tilde e ^ (k.1 + 1) *
        dotProduct w (P.stiffnessCoeff j e k *ᵥ w) := fun e k ↦
      mul_nonneg (pow_nonneg (ha_tilde e) _)
        (by simpa [star_trivial] using
          (hP.stiffnessCoeff_posSemidef j e k).dotProduct_mulVec_nonneg w)
    have hsum_nn := Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) ↦
      Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hcoeff_nn e k
    have hconst0 : dotProduct w (P.stiffnessConst j *ᵥ w) = 0 := by linarith
    have hsum0 : (∑ e, ∑ k : Fin 3, a_tilde e ^ (k.1 + 1) *
        dotProduct w (P.stiffnessCoeff j e k *ᵥ w)) = 0 := by linarith
    have hterm0 : ∀ e (k : Fin 3), L (P.unscalePoly w_bar e ^ (k.1 + 1)) *
        dotProduct w (P.stiffnessCoeff j e k *ᵥ w) = 0 := fun e k ↦ by
      have he0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun m _ ↦ hcoeff_nn i m).mp hsum0 e (Finset.mem_univ e)
      have hek0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hcoeff_nn e m).mp
        he0 k (Finset.mem_univ k)
      by_cases hat : a_tilde e = 0
      · have hfac := (div_pos hw_pos (mul_pos (hP.density_pos e) (hP.volMult_pos e))).ne'
        have hLX1 : L (1 + X e) = 0 := by
          dsimp [a_tilde] at hat; rw [P.unscaledFirstMoment_apply, mul_eq_zero] at hat
          have hhalf := hat.resolve_right hfac; rw [map_add, h1]; linarith
        rw [show P.unscalePoly w_bar e ^ (k.1 + 1) =
            (w_bar / (2 * (P.density e * P.volMult e))) ^ (k.1 + 1) • (1 + X e) ^ (k.1 + 1) by
            rw [unscalePoly, mul_pow, ← map_pow, smul_eq_C_mul],
          map_smul, moment_one_add_X_pow_eq_zero hL hLX1 k, smul_zero, zero_mul]
      · rw [(mul_eq_zero.mp hek0).resolve_left (pow_ne_zero _ hat), mul_zero]
    have hquad (M : Matrix (Fin (P.ndof j)) (Fin (P.ndof j)) ℝ) :
        (∑ r₁, ∑ r₂, w r₁ * w r₂ * M r₁ r₂) = dotProduct w (M *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hKL (r₁ r₂ : Fin (P.ndof j)) : L (P.scaledStiffnessPolyMat w_bar j r₁ r₂) =
        (P.stiffnessConst j + ∑ e, ∑ k : Fin 3,
          L (P.unscalePoly w_bar e ^ (k.1 + 1)) • P.stiffnessCoeff j e k) r₁ r₂ := by
      simp only [scaledStiffnessPolyMat, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, map_add, map_sum, hLC]
      congr 1; refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm, ← smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]
    have hKL0 : (∑ r₁, ∑ r₂, w r₁ * w r₂ * L (P.scaledStiffnessPolyMat w_bar j r₁ r₂)) = 0 := by
      simp_rw [hKL]; rw [hquad]
      simp only [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hconst0, hterm0, Finset.sum_const_zero,
        add_zero]
    refine neg_eq_zero.mp (linear_eq_zero_of_quad_nonneg (B := P.compBound j) fun t ↦ ?_)
    let v : Fin (1 + P.ndof j) → ℝ := Sum.elim (fun _ : Unit ↦ t) w ∘ finOneAddEquiv (P.ndof j)
    have hq_nn := moment_localizing_self_nonneg
      (posSemidef_localizingMatrix_pmiQuadForm_of_blockLocalizingMatrix
        (P.scaledPMIBlock_isSymm hP w_bar j) (hblk j) v)
    rw [pmiQuadForm_def, map_sum] at hq_nn
    simp_rw [map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul] at hq_nn
    rw [← Equiv.sum_comp (finOneAddEquiv (P.ndof j)).symm] at hq_nn
    simp_rw [← Equiv.sum_comp (finOneAddEquiv (P.ndof j)).symm] at hq_nn
    have hblk_e : ∀ u₁ u₂ : Unit ⊕ Fin (P.ndof j),
        P.scaledPMIBlock w_bar j ((finOneAddEquiv (P.ndof j)).symm u₁)
          ((finOneAddEquiv (P.ndof j)).symm u₂) =
        (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ C (P.compBound j))
          ((-Matrix.replicateRow Unit (P.force j)).map C)
          ((-Matrix.replicateCol Unit (P.force j)).map C)
          (P.scaledStiffnessPolyMat w_bar j)) u₁ u₂ := fun _ _ ↦ by
      rw [P.scaledPMIBlock_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hv_e : ∀ u, v ((finOneAddEquiv (P.ndof j)).symm u) = Sum.elim (fun _ : Unit ↦ t) w u :=
      fun _ ↦ by dsimp [v]; rw [Equiv.apply_symm_apply]
    simp_rw [hblk_e, hv_e, Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.map_apply,
      Matrix.neg_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply, hLC,
      Finset.sum_add_distrib] at hq_nn
    have hs1 : (∑ x, t * w x * -P.force j x) = -(t * dotProduct (P.force j) w) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs2 : (∑ x, w x * t * -P.force j x) = -(t * dotProduct (P.force j) w) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hKL0, hs1, hs2] at hq_nn; linarith

/-- In an admissible frame with `0 ≤ w_bar`, every cluster point `a_inf` of unscaled first-order
moments along `r_n → ∞` belongs to the convex hull of
`{a | IsSDPFeasible a ∧ ∀ e, a e ≤ w_bar / (ρ_e * ℓ_e)}`. -/
theorem mem_convexHull_of_tendsto_unscaledFirstMoment {P : StructuralFrame}
    (hP : P.IsAdmissible) {w_bar : ℝ} (hw0 : 0 ≤ w_bar)
    {r_n : ℕ → ℕ} (hr : Tendsto r_n atTop atTop)
    {L_n : ℕ → MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : ∀ n, P.IsScaledMomentFeasible w_bar (r_n n) (L_n n)) {a_inf : Fin P.ne → ℝ}
    (ha_inf : Tendsto (fun n ↦ P.unscaledFirstMoment w_bar (L_n n)) atTop (nhds a_inf)) :
    a_inf ∈ convexHull ℝ
      {a | P.IsSDPFeasible a ∧ ∀ e, a e ≤ w_bar / (P.density e * P.volMult e)} := by
  let S : Set (Fin P.ne → ℝ) :=
    {a | P.IsSDPFeasible a ∧ ∀ e, a e ≤ w_bar / (P.density e * P.volMult e)}
  have hS_closed : IsClosed S := by
    rw [show S = {a | P.IsSDPFeasible a} ∩
      ⋂ e, {a : Fin P.ne → ℝ | a e ≤ w_bar / (P.density e * P.volMult e)} by ext a; simp [S]]
    exact P.isClosed_isSDPFeasible.inter
      (isClosed_iInter fun e ↦ isClosed_le (continuous_apply e) continuous_const)
  have hS_comp : IsCompact S :=
    (isCompact_univ_pi fun e : Fin P.ne ↦
      isCompact_Icc (a := (0 : ℝ)) (b := w_bar / (P.density e * P.volMult e))).of_isClosed_subset
      hS_closed fun a ha e _ ↦ ⟨((P.isSDPFeasible_iff a).mp ha.1).1 e, ha.2 e⟩
  by_contra ha_not
  obtain ⟨ℓ, u, hℓ_lt, hℓ_gt⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ S) hS_comp.convexHull.isClosed ha_not
  have hℓ_sum : ∀ x : Fin P.ne → ℝ, ℓ x = ∑ e, x e * ℓ (Pi.single e 1) := fun x ↦ by
    have hx : x = ∑ e, x e • Pi.single e (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]; rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]
  have hG := P.scaledPMIMatrix_isSymm hP w_bar
  let q := (∑ e, C (ℓ (Pi.single e 1)) * P.unscalePoly w_bar e) - C u
  have hq_pos : ∀ a_s ∈ MvPolynomial.basicClosedSet
      (pmiMatrixQuadraticModule (P.scaledPMIMatrix w_bar) : Set (MvPolynomial (Fin P.ne) ℝ)),
      0 < eval a_s q := fun a_s ha_s ↦ by
    rw [basicClosedSet_pmiMatrixQuadraticModule hG,
      P.pmiFeasibleSet_scaledPMIMatrix hP w_bar, Set.mem_ofPred_eq] at ha_s
    have hun_mem : P.unscaleDesign w_bar a_s ∈ S :=
      ⟨ha_s.isSDPFeasible_unscaleDesign hP hw0, fun e ↦
        (unscaleDesign_bounds_of_sq_le_one hP hw0
          (((P.isScaledSDPFeasible_iff w_bar a_s).mp ha_s).2 e)).2⟩
    have hu_lt := hℓ_gt _ (subset_convexHull ℝ S hun_mem)
    have hev_q : eval a_s q = ℓ (P.unscaleDesign w_bar a_s) - u := by
      simp only [q, map_sub, map_sum, map_mul, eval_C, P.eval_unscalePoly]
      rw [hℓ_sum (P.unscaleDesign w_bar a_s)]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  obtain ⟨s₀, o, H, hs₀_sq, hrep⟩ := mem_pmiMatrixQuadraticModule_iff.mp
    (MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule
      (P.isArchimedeanPMI_scaledPMIMatrix w_bar).isArchimedeanMatrixQuadraticModule hq_pos)
  obtain ⟨d₀, hs₀⟩ := isSumSq_iff_exists_isBoundedDegreeSOS.mp hs₀_sq
  let dH : ℕ := Finset.univ.sup fun p : Fin P.scaledPMIDim × Fin o ↦ (H p.1 p.2).totalDegree
  have hev_n : ∀ᶠ n in atTop, u ≤ ℓ (P.unscaledFirstMoment w_bar (L_n n)) := by
    refine (hr.eventually_ge_atTop
      (max (polyMatrixHalfDegree (P.scaledPMIMatrix w_bar) + dH) d₀)).mono fun n hn ↦ ?_
    obtain ⟨-, h1n, hMn, hBn⟩ :=
      isMomentRelaxationFeasible_iff.mp ((hL n).isMomentRelaxationFeasible hP)
    have hs₀_nn := moment_nonneg_of_isBoundedDegreeSOS hMn (hs₀.mono ((le_max_right _ _).trans hn))
    have hH_nn : 0 ≤ L_n n ((H * Hᵀ * P.scaledPMIMatrix w_bar).trace) :=
      (posSemidef_blockLocalizingMatrix_iff hG).mp hBn o H fun i k ↦ by
        have hle_dH : (H i k).totalDegree ≤ dH :=
          Finset.le_sup (f := fun p : Fin P.scaledPMIDim × Fin o ↦ (H p.1 p.2).totalDegree)
            (Finset.mem_univ (i, k))
        omega
    have hLq : L_n n q = ℓ (P.unscaledFirstMoment w_bar (L_n n)) - u := by
      rw [show q = _ from rfl, map_sub,
        show (C u : MvPolynomial (Fin P.ne) ℝ) = u • 1 by simp [smul_eq_C_mul],
        map_smul, h1n, smul_eq_mul, mul_one, map_sum, hℓ_sum (P.unscaledFirstMoment w_bar (L_n n))]
      congr 1; exact Finset.sum_congr rfl fun e _ ↦ by
        rw [← smul_eq_C_mul, map_smul, smul_eq_mul, P.map_unscalePoly w_bar h1n e, mul_comm]
    have hq_nn : 0 ≤ L_n n q := by rw [hrep, map_add]; linarith
    linarith
  linarith [ge_of_tendsto ((ℓ.continuous.tendsto a_inf).comp ha_inf) hev_n]

private theorem weight_sum_smul {P : StructuralFrame} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → Fin P.ne → ℝ) :
    P.weight (∑ i, w i • z i) = ∑ i, w i * P.weight (z i) := by
  simp only [P.weight_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- In an admissible feasible frame with `optWeight ≤ w_bar`, if
`L_n n (scaledWeightPoly w_bar) → optWeight` along `r_n → ∞`, every cluster point of
`unscaledFirstMoment` belongs to `convexHull ℝ globalMinSet`. -/
theorem mem_convexHull_globalMinSet_of_tendsto_unscaledFirstMoment {P : StructuralFrame}
    (hP : P.IsAdmissible) (hne : {a | P.IsSDPFeasible a}.Nonempty) {w_bar : ℝ}
    (hw : P.optWeight ≤ w_bar) {r_n : ℕ → ℕ} (hr : Tendsto r_n atTop atTop)
    {L_n : ℕ → MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : ∀ n, P.IsScaledMomentFeasible w_bar (r_n n) (L_n n))
    (hobj : Tendsto (fun n ↦ L_n n (P.scaledWeightPoly w_bar)) atTop (nhds P.optWeight))
    {a_inf : Fin P.ne → ℝ}
    (ha_inf : Tendsto (fun n ↦ P.unscaledFirstMoment w_bar (L_n n)) atTop (nhds a_inf)) :
    a_inf ∈ convexHull ℝ P.globalMinSet := by
  classical
  have hmem := P.mem_convexHull_of_tendsto_unscaledFirstMoment hP
    ((P.optWeight_nonneg hP).trans hw) hr hL ha_inf
  have htend1 : Tendsto (fun n ↦ P.weight (P.unscaledFirstMoment w_bar (L_n n)))
      atTop (nhds (P.weight a_inf)) := (P.continuous_weight.tendsto a_inf).comp ha_inf
  have hwt_n : (fun n ↦ P.weight (P.unscaledFirstMoment w_bar (L_n n))) =
      fun n ↦ L_n n (P.scaledWeightPoly w_bar) :=
    funext fun n ↦ P.weight_unscaledFirstMoment hP w_bar
      (((P.isScaledMomentFeasible_iff w_bar (r_n n) (L_n n)).mp (hL n)).2.1)
  rw [hwt_n] at htend1
  have hwt_inf : P.weight a_inf = P.optWeight := tendsto_nhds_unique htend1 hobj
  obtain ⟨ι, hfin, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hmem
  let _ : Fintype ι := hfin
  obtain ⟨a₀, ha₀⟩ := P.exists_globalMinimizer_of_nonempty hP hne
  have hgap0 : (∑ i, w i * (P.weight (z i) - P.optWeight)) = 0 := by
    have hwz := weight_sum_smul (P := P) w z; rw [hsum, hwt_inf] at hwz
    calc (∑ i, w i * (P.weight (z i) - P.optWeight))
        = (∑ i, w i * P.weight (z i)) - (∑ i, w i) * P.optWeight := by
            simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = P.optWeight - 1 * P.optWeight := by rw [← hwz, hw1]
      _ = 0 := by ring
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hw0 i) (sub_nonneg.mpr (P.optWeight_le_of_isSDPFeasible hP (hz i).1))).mp hgap0
  let z' : ι → Fin P.ne → ℝ := fun i ↦ if w i = 0 then a₀ else z i
  refine mem_convexHull_of_exists_fintype w z' hw0 hw1 (fun i ↦ ?_) ?_
  · dsimp [z']; split_ifs with hwi
    · exact ha₀
    · refine (P.globalMinSet_iff (z i)).mpr ⟨(hz i).1, ?_⟩
      linarith [(mul_eq_zero.mp (hterm0 i (Finset.mem_univ i))).resolve_left hwi]
  · rw [← hsum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [z']; split_ifs with hwi <;> simp [hwi]

/-- In an admissible feasible frame with `optWeight ≤ w_bar` and convex `globalMinSet`, if
`L_n n (scaledWeightPoly w_bar) → optWeight` along `r_n → ∞`, every cluster point of
`unscaledFirstMoment` is a global minimizer. -/
theorem mem_globalMinSet_of_tendsto_unscaledFirstMoment {P : StructuralFrame}
    (hP : P.IsAdmissible) (hne : {a | P.IsSDPFeasible a}.Nonempty) {w_bar : ℝ}
    (hw : P.optWeight ≤ w_bar) (hconv : Convex ℝ P.globalMinSet)
    {r_n : ℕ → ℕ} (hr : Tendsto r_n atTop atTop)
    {L_n : ℕ → MvPolynomial (Fin P.ne) ℝ →ₗ[ℝ] ℝ}
    (hL : ∀ n, P.IsScaledMomentFeasible w_bar (r_n n) (L_n n))
    (hobj : Tendsto (fun n ↦ L_n n (P.scaledWeightPoly w_bar)) atTop (nhds P.optWeight))
    {a_inf : Fin P.ne → ℝ}
    (ha_inf : Tendsto (fun n ↦ P.unscaledFirstMoment w_bar (L_n n)) atTop (nhds a_inf)) :
    a_inf ∈ P.globalMinSet := by
  have hmem :=
    P.mem_convexHull_globalMinSet_of_tendsto_unscaledFirstMoment hP hne hw hr hL hobj ha_inf
  rwa [convexHull_eq_self.mpr hconv] at hmem

end StructuralFrame

end FirstMomentRecovery

/-- Concrete instantiation of the affine-scaled PMI hierarchy on `unitBarFrame` at `w_bar = 1`. -/
theorem unitBarFrame_scaledHierarchy_converges :
    {a_s | unitBarFrame.IsScaledSDPFeasible 1 a_s}.Nonempty ∧
      (∀ r ≥ 2, ∃ L, unitBarFrame.IsScaledMomentFeasible 1 r L ∧
        L (unitBarFrame.scaledWeightPoly 1) = unitBarFrame.scaledRelaxationVal 1 r) ∧
      Tendsto (unitBarFrame.scaledRelaxationVal 1) atTop (nhds 1) := by
  have hw : unitBarFrame.optWeight ≤ 1 := unitBarFrame_optWeight_eq_one.le
  refine ⟨unitBarFrame.nonempty_isScaledSDPFeasible unitBarFrame_isAdmissible
      unitBarFrame_nonempty_isSDPFeasible hw,
    fun r hr ↦ unitBarFrame.exists_optScaledMomentFunctional unitBarFrame_isAdmissible
      unitBarFrame_nonempty_isSDPFeasible hw hr, ?_⟩
  simpa only [unitBarFrame_optWeight_eq_one] using
    unitBarFrame.tendsto_scaledRelaxationVal unitBarFrame_isAdmissible
      unitBarFrame_nonempty_isSDPFeasible hw

end Papers.arxiv_2211_14066
