module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Papanikos, Benedikt Wirth, "A
   non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and
   material decomposition", arXiv:2206.02908 (v1), https://arxiv.org/abs/2206.02908. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.VariableMetricProx
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Weighted Simplex Projection and Pointwise Proximal Operators

This module formalizes in Lean with standard axioms the pointwise optimization routines, Newton
iterations, and closed-form proximal operators in Sections 3.2--3.5 and Appendices A--B of Georgios
Papanikos and Benedikt Wirth, *"A non-convex variational model for joint polyenergetic CT
reconstruction, sensor denoising and material decomposition"* (`arXiv:2206.02908v1`):
variable-metric Moreau decomposition with sharpness counterexamples, weighted probability-simplex
projection via sorted thresholds, Newton approximation for `W_0(a exp b) / a`, primal-dual weighted
Rudin--Osher--Fatemi pointwise updates, pure-material `L^2` reinitialization, exponential-sum
proximal and Newton operators, Hilbert vector soft-thresholding, and the exponential Lambert-`W`
identity.

## Main declarations

* `variableMetricProx_moreau_identity`, `variableMetricProx_moreau_identity_fin`,
  `not_moreau_identity_of_posSemidef_singular`, `empty_variableMetricProxSet_of_not_lsc`:
  variable-metric Moreau identity and hypothesis-sharpness counterexamples (in
  `namespace Papers.arxiv_2206_02908`).
* `probSimplex`, `fenchelConjugate_indicator_probSimplex`, `weightedSimplexObj`, `simplexThreshold`,
  `weightedSimplexProj_eq_max_sub_threshold`,
  `no_nonzero_threshold_index_for_interior_simplex_point`: probability simplex geometry, conjugate
  indicator formula, weighted simplex projection, and interior threshold counterexample.
* `lambertWRootFun`, `lambertWNewtonStep`, `lambertWNewtonInit`, `lambertWRootFun_eq_zero_iff`,
  `hasDerivAt_lambertWRootFun`, `sub_div_deriv_eq_lambertWNewtonStep`,
  `lambertWNewtonStep_fixedPoint`, `lambertWNewtonInit_pos`: Lambert-`W` root equation, Newton
  step, and initialization positivity.
* `projUnitBall`, `projUnitBall_eq_proximalMap`, `projUnitBall_unique_minimizer`,
  `isMinOn_pdRofPrimalObj_iff`: Euclidean unit-ball projection and primal-dual weighted ROF primal
  update reduction.
* `effectiveAttenuation`, `reinitPureMaterial`, `reinitPureMaterial_mem_probSimplex`,
  `reinitPureMaterial_eq_zero_or_one`, `reinitPureMaterial_le_single`,
  `reinitPureMaterial_single_eq_self`: pure-material `L^2` reinitialization and recovery.
* `expVecObj`, `expVecProxObj`, `convexOn_expVecObj`, `strongConvexOn_expVecProxObj`,
  `expVecProxObj_unique_minimizer_eq_proximalMap`, `hasGradientAt_expVecProxObj`,
  `posDef_expVecNewtonHessian`, `vecSoftThreshold`, `vecSoftThreshold_unique_minimizer`,
  `lambertW_exp_sub_eq_div`: exponential-vector proximal and Newton operators, vector
  soft-thresholding, and exponential Lambert-`W` identity.

## Source correspondence

Read against `paper_Georgios_Papanikos_Wirth_Benedikt.tex`
(`arXiv:2206.02908v1`):
* Section 3.2 (lines 1223--1244): `lambertWRootFun`, `lambertWNewtonStep`, `lambertWNewtonInit`,
  `lambertWRootFun_eq_zero_iff`, `hasDerivAt_lambertWRootFun`,
  `sub_div_deriv_eq_lambertWNewtonStep`, `lambertW_div_pos`, `lambertWNewtonStep_fixedPoint`,
  `lambertWNewtonInit_pos`.
* Section 3.3,  and  (lines 1549--1590):
  `projUnitBall`, `projUnitBall_mem_closedBall`, `projUnitBall_eq_self_of_mem_closedBall`,
  `projUnitBall_eq_proximalMap`, `projUnitBall_unique_minimizer`,
  `pdRofPrimalObj_eq_weightedSimplexObj_add_const`, `isMinOn_pdRofPrimalObj_iff`.
* Section 3.4, Lemma 3.1 (, lines 1619--1652) and Proposition 3.2
  (, lines 1610--1702): `variableMetricProx_moreau_identity`,
  `variableMetricProx_moreau_identity_fin`, `not_moreau_identity_of_posSemidef_singular`,
  `empty_variableMetricProxSet_of_not_lsc`, `probSimplex`, `fenchelConjugate_indicator_probSimplex`,
  `weightedSimplexObj`, `exists_monotone_perm_mul`, `simplexThreshold`,
  `weightedSimplexProj_eq_max_sub_threshold`,
  `no_nonzero_threshold_index_for_interior_simplex_point`.
* Section 3.5,  (lines 1704--1715): `effectiveAttenuation`,
  `reinitPureMaterial`, `reinitPureMaterial_mem_probSimplex`,
  `reinitPureMaterial_eq_zero_or_one`, `reinitPureMaterial_le_single`,
  `reinitPureMaterial_single_eq_self`.
* Appendix A,  (lines 2597--2655) and Appendix B,
  ,  (lines 2758--2771):
  `min_one_norm_smul_eq_projUnitBall`, `expVecObj`, `expVecProxObj`, `contDiff_expVecObj`,
  `convexOn_expVecObj`, `strongConvexOn_expVecProxObj`,
  `expVecProxObj_unique_minimizer_eq_proximalMap`, `hasGradientAt_expVecProxObj`,
  `expVecObj_eq_sum_exp_add_log`, `posDef_expVecNewtonHessian`, `vecSoftThreshold`,
  `vecSoftThreshold_unique_minimizer`, `admmXUpdate_unique_minimizer`, `lambertW_exp_sub_eq_div`.

## Formalization Notes

* **Lemma 3.1 (, line 1620)**: The statement assumes only positive
  semidefiniteness of `A` and proper convexity of `f`, whereas the displayed identity writes `A⁻¹`
  and evaluates `argmin`s. Strict positive-definiteness (`A.PosDef`) is needed for invertibility
  (`not_moreau_identity_of_posSemidef_singular`), and `LowerSemicontinuous f` is needed for
  minimizer existence (`empty_variableMetricProxSet_of_not_lsc`).
* **Proposition 3.2 (, lines 1658--1665)**: Restricting the
  1-indexed cutoff to `{1, ..., m - 1}` omits full-support projections such as interior simplex
  inputs (`no_nonzero_threshold_index_for_interior_simplex_point`); including the all-positive
  cutoff `k = 0` (`Fin m`) yields universal existence and uniqueness
  (`weightedSimplexProj_eq_max_sub_threshold`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2206_02908

/-! ### Variable-Metric Moreau Decomposition and Sharpness Counterexamples -/

section VariableMetricMoreau

private lemma inv_toEuclideanLin_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (u : EuclideanSpace ℝ ι) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin u) = u := by
  have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  rw [← Matrix.mul_toEuclideanLin_apply, Matrix.nonsing_inv_mul A hunit]
  simp [Matrix.toEuclideanLin]

/-- **Variable-metric Moreau identity.** For a positive-definite real matrix `A` and a proper,
convex, lower semicontinuous extended-real functional `f` on `EuclideanSpace ℝ ι`, every vector
`v` decomposes into the `A`-metric proximal point of `f` at `v` plus `A⁻¹` applied to the
`A⁻¹`-metric proximal point of the Legendre--Fenchel conjugate `f⋆` at `A v`. -/
theorem variableMetricProx_moreau_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (f : EuclideanSpace ℝ ι → EReal)
    (hf_prop : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (v : EuclideanSpace ℝ ι) :
    v = TauCeti.variableMetricProx A f v +
      A⁻¹.toEuclideanLin (TauCeti.variableMetricProx A⁻¹
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) f)
        (A.toEuclideanLin v)) := by
  let H := EuclideanSpace ℝ ι
  let fStar := TauCeti.fenchelConjugate (innerₗ H) f
  have hfStar_prop : TauCeti.IsProper fStar :=
    TauCeti.isProper_fenchelConjugate_innerₗ hf_prop hf_conv hf_lsc
  have hfStar_conv : Convex ℝ {p : H × ℝ | fStar p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) f
  have hfStar_lsc : LowerSemicontinuous fStar :=
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f
  let w₁ := TauCeti.variableMetricProx A f v
  let w₂ := A.toEuclideanLin (v - w₁)
  have hw₁_sub : w₂ ∈ TauCeti.subdifferential (innerₗ H) f w₁ :=
    TauCeti.toEuclideanLin_sub_variableMetricProx_mem_subdifferential hA hf_prop hf_conv hf_lsc v
  have hw₂_sub : w₁ ∈ TauCeti.subdifferential (innerₗ H) fStar w₂ :=
    (TauCeti.mem_subdifferential_iff_mem_subdifferential_fenchelConjugate
      hf_prop hf_conv hf_lsc).mp hw₁_sub
  have hw₁_eq : A⁻¹.toEuclideanLin (A.toEuclideanLin v - w₂) = w₁ := by
    have hdiff : A.toEuclideanLin v - w₂ = A.toEuclideanLin w₁ := by
      simp only [w₂, map_sub, sub_sub_cancel]
    rw [hdiff, inv_toEuclideanLin_toEuclideanLin hA w₁]
  have hw₂_prox : w₂ = TauCeti.variableMetricProx A⁻¹ fStar (A.toEuclideanLin v) := by
    rw [TauCeti.eq_variableMetricProx_iff_mem_subdifferential hA.inv hfStar_prop
      hfStar_conv hfStar_lsc, hw₁_eq]
    exact hw₂_sub
  rw [← hw₂_prox]
  change v = w₁ + A⁻¹.toEuclideanLin (A.toEuclideanLin (v - w₁))
  rw [inv_toEuclideanLin_toEuclideanLin hA (v - w₁), add_sub_cancel]

/-- Specialization of `variableMetricProx_moreau_identity` to `EuclideanSpace ℝ (Fin m)`. -/
theorem variableMetricProx_moreau_identity_fin {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) (f : EuclideanSpace ℝ (Fin m) → EReal)
    (hf_prop : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (v : EuclideanSpace ℝ (Fin m)) :
    v = TauCeti.variableMetricProx A f v +
      A⁻¹.toEuclideanLin (TauCeti.variableMetricProx A⁻¹
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f)
        (A.toEuclideanLin v)) :=
  variableMetricProx_moreau_identity A hA f hf_prop hf_conv hf_lsc v

/-- Sharpness counterexample showing that positive semidefiniteness without invertibility fails the
variable-metric Moreau identity: on `EuclideanSpace ℝ (Fin 1)`, `A = 0` is positive semidefinite
and `f(w) = (1 / 2) * ‖w‖ ^ 2` is proper, convex, and lower semicontinuous with unique variable
metric proximal minimizer `0`, yet for `v = e_0 ≠ 0` the right-hand side vanishes. -/
theorem not_moreau_identity_of_posSemidef_singular :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let f : EuclideanSpace ℝ (Fin 1) → EReal := fun w ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)
    let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    A.PosSemidef ∧ TauCeti.IsProper f ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | f p.1 ≤ p.2} ∧
      LowerSemicontinuous f ∧
      TauCeti.variableMetricProxSet A f v = {0} ∧
      v ≠ TauCeti.variableMetricProx A f v +
        A⁻¹.toEuclideanLin (TauCeti.variableMetricProx A⁻¹
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1))) f)
          (A.toEuclideanLin v)) := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let f : EuclideanSpace ℝ (Fin 1) → EReal := fun w ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hf_eq : f = fun w : EuclideanSpace ℝ (Fin 1) ↦ ((‖w‖ ^ 2 / 2 : ℝ) : EReal) := by
    ext w; dsimp only [f]; congr 1; ring
  have hobj0 (u : EuclideanSpace ℝ (Fin 1)) : TauCeti.variableMetricProxObj A f v u = f u := by
    have hwn0 : Matrix.weightedNorm A (u - v) = 0 := by rw [Matrix.weightedNorm_def]; simp [A]
    rw [TauCeti.variableMetricProxObj_def, hwn0]; simp
  have hset : TauCeti.variableMetricProxSet A f v = {0} := by
    ext w; rw [TauCeti.mem_variableMetricProxSet_iff, mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, ?_⟩
    · have hw0 := hw 0; rw [hobj0 w, hobj0 0] at hw0; dsimp only [f] at hw0
      rw [norm_zero, EReal.coe_le_coe_iff] at hw0
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
    · rintro rfl z; rw [hobj0 0, hobj0 z]; dsimp only [f]
      rw [norm_zero, EReal.coe_le_coe_iff]; nlinarith [sq_nonneg ‖z‖]
  have hprop : TauCeti.IsProper f := hf_eq.symm ▸ TauCeti.isProper_half_norm_sq
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | f p.1 ≤ p.2} :=
    hf_eq.symm ▸ TauCeti.convex_epigraph_half_norm_sq
  have hlsc : LowerSemicontinuous f := hf_eq.symm ▸ TauCeti.lowerSemicontinuous_half_norm_sq
  refine ⟨Matrix.PosSemidef.zero, hprop, hconv, hlsc, hset, ?_⟩
  have hprox0 : TauCeti.variableMetricProx A f v = 0 := by
    have hmem := TauCeti.variableMetricProx_mem_of_nonempty
      (M := A) (φ := f) (y := v) (hset ▸ singleton_nonempty 0)
    rwa [hset, mem_singleton_iff] at hmem
  have hAinv : A⁻¹ = 0 := by simp [A]
  rw [hprox0, hAinv, map_zero, LinearMap.zero_apply, add_zero]
  intro hv0; have h1 : v 0 = 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hv0
  simp [v] at h1

/-- Sharpness counterexample showing that omitting lower semicontinuity can leave the proximal
minimizer set empty even when `A = 1` is positive definite and `f` is proper and convex: on
`EuclideanSpace ℝ (Fin 1)`, `f(w) = 0` for `w_0 > 0`, `1` for `w_0 = 0`, and `⊤` for `w_0 < 0`
has `TauCeti.variableMetricProxSet 1 f (-e_0) = ∅`. -/
theorem empty_variableMetricProxSet_of_not_lsc :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f : EuclideanSpace ℝ (Fin 1) → EReal :=
      fun w ↦ if 0 < w 0 then 0 else if w 0 = 0 then 1 else ⊤
    let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
    A.PosDef ∧ TauCeti.IsProper f ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | f p.1 ≤ p.2} ∧
      TauCeti.variableMetricProxSet A f v = ∅ := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let f : EuclideanSpace ℝ (Fin 1) → EReal :=
    fun w ↦ if 0 < w 0 then 0 else if w 0 = 0 then 1 else ⊤
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
  have hnorm1 (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ ^ 2 = (u 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hv0 : v 0 = -1 := by simp [v]
  have hf_prop : TauCeti.IsProper f := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun w ↦ ?_, ⟨EuclideanSpace.single 0 1, by simp [f]⟩⟩
    dsimp only [f]
    split_ifs <;> [exact EReal.coe_ne_bot 0; exact EReal.coe_ne_bot 1; exact top_ne_bot]
  have hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | f p.1 ≤ p.2} := by
    rintro ⟨w₁, r₁⟩ hw₁ ⟨w₂, r₂⟩ hw₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hw₁ hw₂ ⊢
    have hinfo (w : EuclideanSpace ℝ (Fin 1)) (r : ℝ) (hw : f w ≤ r) :
        0 ≤ w 0 ∧ 0 ≤ r ∧ (w 0 = 0 → 1 ≤ r) := by
      dsimp only [f] at hw; split_ifs at hw with hp hz
      · exact ⟨hp.le, EReal.coe_nonneg.mp hw, fun h ↦ (hp.ne' h).elim⟩
      · have hr : 1 ≤ r := by exact_mod_cast hw
        exact ⟨hz.ge, by linarith, fun _ ↦ hr⟩
      · exact (not_top_lt (lt_of_le_of_lt hw (EReal.coe_lt_top r))).elim
    have hw₁_info := hinfo w₁ r₁ hw₁; have hw₂_info := hinfo w₂ r₂ hw₂
    have hcomb_coord : (a • (w₁, r₁) + b • (w₂, r₂)).1 0 = a * w₁ 0 + b * w₂ 0 := by simp
    have hcomb_nonneg : 0 ≤ (a • (w₁, r₁) + b • (w₂, r₂)).1 0 := by
      rw [hcomb_coord]; exact add_nonneg (mul_nonneg ha hw₁_info.1) (mul_nonneg hb hw₂_info.1)
    dsimp only [f]; split_ifs with hpos hzero
    · exact EReal.coe_nonneg.mpr (by nlinarith [hw₁_info.2.1, hw₂_info.2.1])
    · have hsum0 : a * w₁ 0 + b * w₂ 0 = 0 := hcomb_coord.symm.trans hzero
      have ha_ge : a ≤ a * r₁ := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp
        · nlinarith [hw₁_info.2.2 (by nlinarith [hw₁_info.1, hw₂_info.1, hsum0] : w₁ 0 = 0)]
      have hb_ge : b ≤ b * r₂ := by
        rcases eq_or_lt_of_le hb with rfl | hb_pos
        · simp
        · nlinarith [hw₂_info.2.2 (by nlinarith [hw₁_info.1, hw₂_info.1, hsum0] : w₂ 0 = 0)]
      exact_mod_cast (by linarith : (1 : ℝ) ≤ a * r₁ + b * r₂)
    · exact (hpos (lt_of_le_of_ne hcomb_nonneg (Ne.symm hzero))).elim
  have hA_pd : A.PosDef := (Matrix.isUnit_iff_posDef_of_transpose_mul_self
    (by simp [A] : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 = A)).mp isUnit_one
  refine ⟨hA_pd, hf_prop, hf_conv, eq_empty_of_forall_notMem fun w hw ↦ ?_⟩
  rw [TauCeti.mem_variableMetricProxSet_iff] at hw
  have hobj (u : EuclideanSpace ℝ (Fin 1)) :
      TauCeti.variableMetricProxObj A f v u =
        f u + (((1 / 2 : ℝ) * (u 0 + 1) ^ 2 : ℝ) : EReal) := by
    rw [TauCeti.variableMetricProxObj_one, hnorm1 (u - v)]; simp [hv0, sub_neg_eq_add]
  rcases lt_trichotomy 0 (w 0) with hw_pos | hw_zero | hw_neg
  · let u₃ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (w 0 / 2)
    have hu₃0 : u₃ 0 = w 0 / 2 := by simp [u₃]
    have hu₃_pos : 0 < u₃ 0 := by linarith
    have hw_u3 := hw u₃; rw [hobj w, hobj u₃] at hw_u3
    have hfw : f w = ((0 : ℝ) : EReal) := by simp [f, hw_pos]
    have hfu3 : f u₃ = ((0 : ℝ) : EReal) := by simp [f, hu₃_pos]
    rw [hfw, hfu3, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hu₃0] at hw_u3
    nlinarith
  · have hw0 : w 0 = 0 := hw_zero.symm
    let u₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 4)
    have hu₂0 : u₂ 0 = 1 / 4 := by simp [u₂]
    have hu₂_pos : 0 < u₂ 0 := by linarith
    have hw_u2 := hw u₂; rw [hobj w, hobj u₂] at hw_u2
    have hfw : f w = ((1 : ℝ) : EReal) := by simp [f, hw0]
    have hfu2 : f u₂ = ((0 : ℝ) : EReal) := by simp [f, hu₂_pos]
    rw [hfw, hfu2, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hw0, hu₂0] at hw_u2
    norm_num at hw_u2
  · let u₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hu₁_pos : 0 < u₁ 0 := by simp [u₁]
    have hw_u1 := hw u₁; rw [hobj w, hobj u₁] at hw_u1
    have hfw : f w = ⊤ := by simp [f, not_lt.mpr hw_neg.le, hw_neg.ne]
    have hfu1 : f u₁ = ((0 : ℝ) : EReal) := by simp [f, hu₁_pos]
    rw [hfw, hfu1, EReal.top_add_coe, ← EReal.coe_add] at hw_u1
    exact not_top_lt (lt_of_le_of_lt hw_u1 (EReal.coe_lt_top _))

end VariableMetricMoreau

/-! ### Probability Simplex and Weighted Projection -/

section SimplexProjection

/-- The probability simplex `{w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}` in `EuclideanSpace ℝ (Fin m)`. -/
def probSimplex (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

/-- Unfolded definition of `probSimplex`. -/
theorem probSimplex_def (m : ℕ) :
    probSimplex m = {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by rfl

@[simp, grind =]
theorem mem_probSimplex_iff {m : ℕ} {w : EuclideanSpace ℝ (Fin m)} :
    w ∈ probSimplex m ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := by rfl

/-- Membership in `probSimplex m` is equivalent to `WithLp.ofLp w` lying in the weight range of
`Convexity.StdSimplex ℝ (Fin m)`. -/
theorem mem_probSimplex_iff_ofLp_mem_range_stdSimplex {m : ℕ} {w : EuclideanSpace ℝ (Fin m)} :
    w ∈ probSimplex m ↔
      WithLp.ofLp w ∈
        Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ (t.weights : Fin m → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]; simp [mem_probSimplex_iff]

/-- Every standard basis vector `EuclideanSpace.single i 1` belongs to `probSimplex m`. -/
theorem single_mem_probSimplex {m : ℕ} (i : Fin m) :
    EuclideanSpace.single i (1 : ℝ) ∈ probSimplex m := by
  rw [mem_probSimplex_iff]
  exact ⟨fun j ↦ by by_cases hji : j = i <;> simp [hji], by simp⟩

/-- For `m ≠ 0`, `probSimplex m` is nonempty. -/
theorem probSimplex_nonempty (m : ℕ) [NeZero m] : (probSimplex m).Nonempty :=
  ⟨EuclideanSpace.single ⟨0, NeZero.pos m⟩ 1, single_mem_probSimplex _⟩

/-- Every coordinate of a point in `probSimplex m` lies in `[0, 1]`. -/
theorem apply_le_one_of_mem_probSimplex {m : ℕ} {w : EuclideanSpace ℝ (Fin m)}
    (hw : w ∈ probSimplex m) (i : Fin m) : w i ≤ 1 := by
  rw [← hw.2]; exact Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)

/-- The probability simplex `probSimplex m` is convex. -/
theorem convex_probSimplex (m : ℕ) : Convex ℝ (probSimplex m) := by
  intro u hu v hv a b ha hb hab
  rw [mem_probSimplex_iff] at hu hv ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hu.2, hv.2, mul_one, hab]

/-- The probability simplex `probSimplex m` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_probSimplex (m : ℕ) : IsClosed (probSimplex m) := by
  have heq : probSimplex m =
      (⋂ i : Fin m, {w : EuclideanSpace ℝ (Fin m) | 0 ≤ w i}) ∩
        {w : EuclideanSpace ℝ (Fin m) | ∑ i, w i = 1} := by
    ext w; simp [mem_probSimplex_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦
    isClosed_Ici.preimage (EuclideanSpace.proj i).continuous) ?_
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := ∑ i : Fin m, EuclideanSpace.proj (𝕜 := ℝ) i
  have hsum_cont : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, w i) := by
    convert L.continuous using 1; ext w; simp [L, sum_apply]
  exact isClosed_eq hsum_cont continuous_const

/-- The probability simplex `probSimplex m` is compact in `EuclideanSpace ℝ (Fin m)`. -/
theorem isCompact_probSimplex (m : ℕ) : IsCompact (probSimplex m) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) (isClosed_probSimplex m) fun w hw ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖w‖ ^ 2 ≤ 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin m, ‖w i‖ ^ 2
        = ∑ i : Fin m, w i * w i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
      _ ≤ ∑ i : Fin m, w i * 1 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (apply_le_one_of_mem_probSimplex hw i) (hw.1 i)
      _ = 1 := by simp [hw.2]
  nlinarith [norm_nonneg w]

private lemma isProper_indicator_closed {H : Type*} {K : Set H} (hne : K.Nonempty) :
    TauCeti.IsProper
      (fun u : H ↦ @ite EReal (u ∈ K) (Classical.propDecidable _) 0 ⊤) := by
  let : DecidablePred (· ∈ K) := fun _ ↦ Classical.propDecidable _
  simpa using TauCeti.isProper_ite hne (fun _ ↦ (0 : ℝ))

private lemma convex_epigraph_indicator {H : Type*} [AddCommMonoid H] [Module ℝ H] {K : Set H}
    (hK : Convex ℝ K) :
    Convex ℝ
      {p : H × ℝ | @ite EReal (p.1 ∈ K) (Classical.propDecidable _) 0 ⊤ ≤ p.2} := by
  let : DecidablePred (· ∈ K) := fun _ ↦ Classical.propDecidable _
  simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := K) (u := fun _ ↦ (0 : ℝ))).mp
    (convexOn_const 0 hK)

private lemma lowerSemicontinuous_indicator_closed {H : Type*} [TopologicalSpace H] {K : Set H}
    (hK : IsClosed K) :
    LowerSemicontinuous
      (fun u : H ↦ @ite EReal (u ∈ K) (Classical.propDecidable _) 0 ⊤) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  by_cases hc_top : c = ⊤
  · subst hc_top; convert isClosed_univ using 1; ext u; simp
  · by_cases hc0 : (0 : EReal) ≤ c
    · convert hK using 1; ext u; simp only [mem_preimage, mem_Iic]
      split_ifs with hu <;> simp [hu, hc0, hc_top]
    · push Not at hc0; convert isClosed_empty using 1
      ext u; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      split_ifs <;> [exact hc0; exact lt_of_lt_of_le hc0 le_top]

/-- **Legendre--Fenchel conjugate of the probability simplex indicator.** For `m ≠ 0`, the dual of
the `{0, ⊤}`-valued indicator of `probSimplex m` at `w` equals `max_i w_i`. -/
theorem fenchelConjugate_indicator_probSimplex {m : ℕ} [NeZero m]
    (w : EuclideanSpace ℝ (Fin m)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
        (fun u ↦ @ite EReal (u ∈ probSimplex m) (Classical.propDecidable _) 0 ⊤) w =
      ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i : ℝ) : EReal) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le _ fun u ↦ ?_
    split_ifs with hu
    · rw [sub_zero, innerₗ_apply_apply, EReal.coe_le_coe_iff, PiLp.inner_apply]
      calc ∑ i : Fin m, RCLike.re (w i * star (u i))
          = ∑ i : Fin m, u i * w i := Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
        _ ≤ ∑ i : Fin m, u i * M := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun j ↦ w j) (Finset.mem_univ i)) (hu.1 i)
        _ = M := by rw [← Finset.sum_mul, hu.2, one_mul]
    · simp
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin m ↦ w i)
    let u₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₀ 1
    have hu₀ : u₀ ∈ probSimplex m := single_mem_probSimplex i₀
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun u ↦ @ite EReal (u ∈ probSimplex m) (Classical.propDecidable _) 0 ⊤) u₀ w
    have hite : @ite EReal (u₀ ∈ probSimplex m) (Classical.propDecidable _) 0 ⊤ = 0 := by
      simp [hu₀]
    rw [hite, sub_zero, innerₗ_apply_apply] at hle
    have hinner : ⟪u₀, w⟫_ℝ = M := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i₀]
      · change ⟪(EuclideanSpace.single i₀ (1 : ℝ)) i₀, w i₀⟫_ℝ = Finset.univ.sup' _ _
        rw [hi₀]; simp
      · intro j _ hj; simp [u₀, hj]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    rwa [hinner] at hle

/-- The weighted Euclidean distance-squared objective
`w ↦ (1 / 2) * ∑ i, r i * (w i - v i) ^ 2` on `EuclideanSpace ℝ (Fin m)`. -/
def weightedSimplexObj {m : ℕ} (r : Fin m → ℝ) (v w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin m, r i * (w i - v i) ^ 2

/-- Unfolded definition of `weightedSimplexObj`. -/
theorem weightedSimplexObj_def {m : ℕ} (r : Fin m → ℝ) (v w : EuclideanSpace ℝ (Fin m)) :
    weightedSimplexObj r v w = (1 / 2 : ℝ) * ∑ i : Fin m, r i * (w i - v i) ^ 2 := by rfl

@[simp, grind =]
theorem weightedSimplexObj_self {m : ℕ} (r : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    weightedSimplexObj r v v = 0 := by simp [weightedSimplexObj_def]

/-- Existence of a permutation `σ` of `Fin m` sorting `i ↦ r i * v i` in nondecreasing order. -/
theorem exists_monotone_perm_mul {m : ℕ} (r : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    ∃ σ : Equiv.Perm (Fin m), Monotone (fun k : Fin m ↦ r (σ k) * v (σ k)) :=
  ⟨Tuple.sort (fun i : Fin m ↦ r i * v i), Tuple.monotone_sort (fun i : Fin m ↦ r i * v i)⟩

/-- Candidate threshold value `((∑_{j ≥ k} v_{σ(j)}) - 1) / (∑_{j ≥ k} r_{σ(j)}⁻¹)` at sorted
cutoff index `k : Fin m` for weighted projection onto `probSimplex m`. -/
def simplexThreshold {m : ℕ} (r : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin m))
    (σ : Equiv.Perm (Fin m)) (k : Fin m) : ℝ :=
  ((∑ j ∈ Finset.univ.filter (k ≤ ·), v (σ j)) - 1) /
    (∑ j ∈ Finset.univ.filter (k ≤ ·), (r (σ j))⁻¹)

/-- Unfolded definition of `simplexThreshold`. -/
theorem simplexThreshold_def {m : ℕ} (r : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin m))
    (σ : Equiv.Perm (Fin m)) (k : Fin m) :
    simplexThreshold r v σ k =
      ((∑ j ∈ Finset.univ.filter (k ≤ ·), v (σ j)) - 1) /
        (∑ j ∈ Finset.univ.filter (k ≤ ·), (r (σ j))⁻¹) := by rfl

private lemma sum_inv_filter_pos {m : ℕ} {r : Fin m → ℝ} (hr : ∀ i, 0 < r i)
    (σ : Equiv.Perm (Fin m)) (k : Fin m) :
    0 < ∑ j ∈ Finset.univ.filter (k ≤ ·), (r (σ j))⁻¹ :=
  Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hr (σ j)))
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩

private lemma sum_max_sub_eq_filter {m : ℕ} {r : Fin m → ℝ} (hr : ∀ i, 0 < r i)
    {v : EuclideanSpace ℝ (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hσ : Monotone (fun k : Fin m ↦ r (σ k) * v (σ k))) (k : Fin m) {t : ℝ}
    (ht_lo : ∀ hk : 0 < k.val, r (σ ⟨k.val - 1, by omega⟩) * v (σ ⟨k.val - 1, by omega⟩) ≤ t)
    (ht_hi : t ≤ r (σ k) * v (σ k)) :
    (∑ i : Fin m, max 0 (v i - t / r i)) =
      (∑ j ∈ Finset.univ.filter (k ≤ ·), v (σ j)) -
        t * (∑ j ∈ Finset.univ.filter (k ≤ ·), (r (σ j))⁻¹) := by
  rw [← Equiv.sum_comp σ (fun i ↦ max 0 (v i - t / r i))]
  have hsplit : (∑ j : Fin m, max 0 (v (σ j) - t / r (σ j))) =
      ∑ j ∈ Finset.univ.filter (k ≤ ·), (v (σ j) - t * (r (σ j))⁻¹) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hkj
    · have haj : t ≤ r (σ j) * v (σ j) := ht_hi.trans (hσ hkj)
      rw [max_eq_right (sub_nonneg.mpr ((div_le_iff₀' (hr (σ j))).mpr haj)), div_eq_mul_inv]
    · push Not at hkj
      have hk_lt : j.val < k.val := Fin.lt_def.mp hkj
      have hk_pos : 0 < k.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hk_lt
      have hj_le : j ≤ ⟨k.val - 1, by omega⟩ := by change j.val ≤ k.val - 1; omega
      have haj : r (σ j) * v (σ j) ≤ t := (hσ hj_le).trans (ht_lo hk_pos)
      exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀' (hr (σ j))).mpr haj))
  rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma weightedNorm_sq_diagonal {m : ℕ} {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i)
    (u : EuclideanSpace ℝ (Fin m)) :
    Matrix.weightedNorm (Matrix.diagonal r) u ^ 2 = ∑ i : Fin m, r i * (u i) ^ 2 := by
  have hAT : (Matrix.diagonal fun i ↦ Real.sqrt (r i))ᵀ *
      Matrix.diagonal (fun i ↦ Real.sqrt (r i)) = Matrix.diagonal r := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [Real.mul_self_sqrt (hr i)]
    · simp [hij]
  rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hAT, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  rw [mul_pow, Real.sq_sqrt (hr i)]

/-- **Weighted projection onto the probability simplex.** Given positive weights `r_i > 0`, a
target vector `v`, and any permutation `σ` sorting `k ↦ r_{σ(k)} v_{σ(k)}` in nondecreasing order:
1. There exists a cutoff index `k : Fin m` whose threshold `t̃ = simplexThreshold r v σ k` lies in
   the sorted bracket `[r_{σ(k-1)} v_{σ(k-1)}, r_{σ(k)} v_{σ(k)}]` (upper bound only at `k = 0`).
2. For every cutoff index `k : Fin m` satisfying that bracket, `w_i = max 0 (v_i - t̃ / r_i)` lies
   in `probSimplex m`, uniquely minimizes `weightedSimplexObj r v` over `probSimplex m`, and equals
   `TauCeti.variableMetricProx (Matrix.diagonal r) (fun u ↦ if u ∈ probSimplex m then 0 else ⊤) v`.
-/
theorem weightedSimplexProj_eq_max_sub_threshold {m : ℕ} [NeZero m]
    {r : Fin m → ℝ} (hr : ∀ i, 0 < r i) (v : EuclideanSpace ℝ (Fin m))
    {σ : Equiv.Perm (Fin m)} (hσ : Monotone (fun k : Fin m ↦ r (σ k) * v (σ k))) :
    (∃ k : Fin m,
      (∀ hk : 0 < k.val,
        r (σ ⟨k.val - 1, by omega⟩) * v (σ ⟨k.val - 1, by omega⟩) ≤ simplexThreshold r v σ k) ∧
      simplexThreshold r v σ k ≤ r (σ k) * v (σ k)) ∧
    (∀ k : Fin m,
      (∀ hk : 0 < k.val,
        r (σ ⟨k.val - 1, by omega⟩) * v (σ ⟨k.val - 1, by omega⟩) ≤ simplexThreshold r v σ k) →
      simplexThreshold r v σ k ≤ r (σ k) * v (σ k) →
      let tTilde := simplexThreshold r v σ k
      let w : EuclideanSpace ℝ (Fin m) :=
        (WithLp.equiv 2 (Fin m → ℝ)).symm (fun i ↦ max 0 (v i - tTilde / r i))
      w ∈ probSimplex m ∧
        (∀ z ∈ probSimplex m, weightedSimplexObj r v w ≤ weightedSimplexObj r v z) ∧
        (∀ z ∈ probSimplex m, weightedSimplexObj r v z ≤ weightedSimplexObj r v w → z = w) ∧
        w = TauCeti.variableMetricProx (Matrix.diagonal r)
          (fun u ↦ @ite EReal (u ∈ probSimplex m) (Classical.propDecidable _) 0 ⊤) v) := by
  let a : Fin m → ℝ := fun j ↦ r (σ j) * v (σ j)
  let g : ℝ → ℝ := fun t ↦ ∑ i : Fin m, max 0 (v i - t / r i)
  have hg_hi (k : Fin m) : simplexThreshold r v σ k ≤ a k ↔ g (a k) ≤ 1 := by
    have hprev (hk : 0 < k.val) : (⟨k.val - 1, by omega⟩ : Fin m) ≤ k := by
      change k.val - 1 ≤ k.val; omega
    have hsum := sum_max_sub_eq_filter hr hσ k (fun hk ↦ hσ (hprev hk)) le_rfl
    rw [simplexThreshold_def, div_le_iff₀ (sum_inv_filter_pos hr σ k)]
    change (∑ j ∈ Finset.univ.filter (k ≤ ·), v (σ j)) - 1 ≤
        a k * ∑ j ∈ Finset.univ.filter (k ≤ ·), (r (σ j))⁻¹ ↔ g (a k) ≤ 1
    dsimp only [g]; rw [hsum]; constructor <;> intro h <;> linarith
  have hg_lo (k : Fin m) (hk : 0 < k.val) :
      a ⟨k.val - 1, by omega⟩ ≤ simplexThreshold r v σ k ↔
        1 ≤ g (a ⟨k.val - 1, by omega⟩) := by
    have hprev : (⟨k.val - 1, by omega⟩ : Fin m) ≤ k := by change k.val - 1 ≤ k.val; omega
    have hsum := sum_max_sub_eq_filter hr hσ k (fun _ ↦ le_rfl) (hσ hprev)
    rw [simplexThreshold_def, le_div_iff₀ (sum_inv_filter_pos hr σ k)]
    change a ⟨k.val - 1, by omega⟩ * ∑ j ∈ Finset.univ.filter (k ≤ ·), (r (σ j))⁻¹ ≤
        (∑ j ∈ Finset.univ.filter (k ≤ ·), v (σ j)) - 1 ↔ 1 ≤ g (a ⟨k.val - 1, by omega⟩)
    dsimp only [g]; rw [hsum]; constructor <;> intro h <;> linarith
  refine ⟨?_, ?_⟩
  · let S : Finset (Fin m) := Finset.univ.filter (fun k : Fin m ↦ g (a k) ≤ 1)
    have hm_pos : 0 < m := NeZero.pos m
    let kLast : Fin m := ⟨m - 1, by omega⟩
    have hkLast_mem : kLast ∈ S := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hg0 : g (a kLast) = 0 := by
        dsimp only [g]; rw [← Equiv.sum_comp σ (fun i ↦ max 0 (v i - a kLast / r i))]
        refine Finset.sum_eq_zero fun j _ ↦ max_eq_left ?_
        have hj_lt : j.val < m := j.isLt
        have hj_le : j ≤ kLast := by change j.val ≤ m - 1; omega
        exact sub_nonpos.mpr ((le_div_iff₀' (hr (σ j))).mpr (hσ hj_le))
      linarith
    have hS_ne : S.Nonempty := ⟨kLast, hkLast_mem⟩
    let k₀ : Fin m := S.min' hS_ne
    refine ⟨k₀, fun hk₀ ↦ ?_, (hg_hi k₀).mpr (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2⟩
    rw [hg_lo k₀ hk₀]
    by_contra hlt; push Not at hlt
    have hprev_mem : (⟨k₀.val - 1, by omega⟩ : Fin m) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩
    have hmin_le : k₀.val ≤ k₀.val - 1 := Fin.le_def.mp (Finset.min'_le S _ hprev_mem)
    omega
  · intro k hk_lo hk_hi
    dsimp only
    let tTilde := simplexThreshold r v σ k
    let w : EuclideanSpace ℝ (Fin m) :=
      (WithLp.equiv 2 (Fin m → ℝ)).symm (fun i ↦ max 0 (v i - tTilde / r i))
    have hw_apply (i : Fin m) : w i = max 0 (v i - tTilde / r i) := rfl
    have hw_mem : w ∈ probSimplex m := by
      rw [mem_probSimplex_iff]; refine ⟨fun i ↦ le_max_left 0 _, ?_⟩
      simp only [hw_apply]; rw [sum_max_sub_eq_filter hr hσ k hk_lo hk_hi]
      dsimp only [tTilde]
      rw [simplexThreshold_def, div_mul_cancel₀ _ (sum_inv_filter_pos hr σ k).ne']; ring
    have hstrong (z : EuclideanSpace ℝ (Fin m)) (hz : z ∈ probSimplex m) :
        weightedSimplexObj r v w + (1 / 2 : ℝ) * ∑ i : Fin m, r i * (z i - w i) ^ 2 ≤
          weightedSimplexObj r v z := by
      have hdiff : weightedSimplexObj r v z - weightedSimplexObj r v w -
          (1 / 2 : ℝ) * ∑ i : Fin m, r i * (z i - w i) ^ 2 =
          ∑ i : Fin m, (r i * (w i - v i) + tTilde) * (z i - w i) := by
        have hsum_zero : ∑ i : Fin m, tTilde * (z i - w i) = 0 := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, hz.2, hw_mem.2, sub_self, mul_zero]
        have halg : weightedSimplexObj r v z - weightedSimplexObj r v w -
            (1 / 2 : ℝ) * ∑ i : Fin m, r i * (z i - w i) ^ 2 +
            ∑ i : Fin m, tTilde * (z i - w i) =
            ∑ i : Fin m, (r i * (w i - v i) + tTilde) * (z i - w i) := by
          rw [weightedSimplexObj_def, weightedSimplexObj_def]
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      have hnonneg : 0 ≤ ∑ i : Fin m, (r i * (w i - v i) + tTilde) * (z i - w i) := by
        refine Finset.sum_nonneg fun i _ ↦ ?_
        have hri : 0 < r i := hr i
        by_cases hvi : 0 ≤ v i - tTilde / r i
        · have hwi : w i = v i - tTilde / r i := by rw [hw_apply, max_eq_right hvi]
          have hterm : r i * (w i - v i) + tTilde = 0 := by rw [hwi]; field_simp [hri.ne']; ring
          rw [hterm, zero_mul]
        · push Not at hvi
          have hwi : w i = 0 := by rw [hw_apply, max_eq_left hvi.le]
          rw [hwi, zero_sub, sub_zero]
          have hlt : r i * v i < tTilde := (lt_div_iff₀' hri).mp (sub_lt_zero.mp hvi)
          exact mul_nonneg (by linarith) (hz.1 i)
      linarith
    have hmin (z : EuclideanSpace ℝ (Fin m)) (hz : z ∈ probSimplex m) :
        weightedSimplexObj r v w ≤ weightedSimplexObj r v z := by
      have hsq_nonneg : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin m, r i * (z i - w i) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i).le (sq_nonneg _))
      linarith [hstrong z hz]
    have huniq (z : EuclideanSpace ℝ (Fin m)) (hz : z ∈ probSimplex m)
        (hle : weightedSimplexObj r v z ≤ weightedSimplexObj r v w) : z = w := by
      have hsum_nonpos : ∑ i : Fin m, r i * (z i - w i) ^ 2 ≤ 0 := by linarith [hstrong z hz]
      have hterm_zero (i : Fin m) : r i * (z i - w i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hr j).le (sq_nonneg _)).mp
          (le_antisymm hsum_nonpos
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hr j).le (sq_nonneg _))) i (Finset.mem_univ i)
      ext i
      exact sub_eq_zero.mp
        (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm_zero i)).resolve_left (hr i).ne'))
    refine ⟨hw_mem, hmin, huniq, ?_⟩
    have hM_pd : (Matrix.diagonal r).PosDef := by
      let S : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (r i)
      have hST : Sᵀ * S = Matrix.diagonal r := by
        rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij; simp [Real.mul_self_sqrt (hr i).le]
        · simp [hij]
      have hS_unit : IsUnit S := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
          Finset.prod_ne_zero_iff]
        exact fun i _ ↦ (Real.sqrt_pos.mpr (hr i)).ne'
      exact (Matrix.isUnit_iff_posDef_of_transpose_mul_self hST).mp hS_unit
    refine TauCeti.eq_variableMetricProx_of_mem_variableMetricProxSet hM_pd
      (isProper_indicator_closed (probSimplex_nonempty m))
      (convex_epigraph_indicator (convex_probSimplex m))
      (lowerSemicontinuous_indicator_closed (isClosed_probSimplex m)) ?_
    rw [TauCeti.mem_variableMetricProxSet_iff]
    intro z
    by_cases hz : z ∈ probSimplex m
    · rw [TauCeti.variableMetricProxObj_def, TauCeti.variableMetricProxObj_def,
        weightedNorm_sq_diagonal (fun i ↦ (hr i).le) (w - v),
        weightedNorm_sq_diagonal (fun i ↦ (hr i).le) (z - v)]
      have hw_ind : @ite EReal (w ∈ probSimplex m) (Classical.propDecidable _) 0 ⊤ = 0 := by
        simp [hw_mem]
      have hz_ind : @ite EReal (z ∈ probSimplex m) (Classical.propDecidable _) 0 ⊤ = 0 := by
        simp [hz]
      change @ite EReal (w ∈ probSimplex m) (Classical.propDecidable _) 0 ⊤ +
          (((1 / 2 : ℝ) * ∑ i : Fin m, r i * (w - v) i ^ 2 : ℝ) : EReal) ≤
        @ite EReal (z ∈ probSimplex m) (Classical.propDecidable _) 0 ⊤ +
          (((1 / 2 : ℝ) * ∑ i : Fin m, r i * (z - v) i ^ 2 : ℝ) : EReal)
      rw [hw_ind, hz_ind, zero_add, zero_add, EReal.coe_le_coe_iff]
      exact hmin z hz
    · rw [TauCeti.variableMetricProxObj_def _ _ _ z]
      have hz_ind : @ite EReal (z ∈ probSimplex m) (Classical.propDecidable _) 0 ⊤ = ⊤ := by
        simp [hz]
      rw [hz_ind, EReal.top_add_coe]; exact le_top

/-- Counterexample showing that restricting the sorted cutoff index to `1 ≤ k.val` fails when the
input `v` lies in the strict interior of `probSimplex 2`: for `r = (1, 1)` and `v = (1/2, 1/2)` and
every permutation `σ` of `Fin 2`, the sole nonzero index `k = 1` produces
`simplexThreshold r v σ 1 = -1 / 2 < 1 / 2 = r (σ 0) * v (σ 0)`, whereas `k = 0` gives
`simplexThreshold r v σ 0 = 0` and recovers the true projection `v`. -/
theorem no_nonzero_threshold_index_for_interior_simplex_point :
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun _ ↦ (1 / 2 : ℝ))
    (∀ i, 0 < r i) ∧ v ∈ probSimplex 2 ∧
      ∀ σ : Equiv.Perm (Fin 2),
        Monotone (fun k : Fin 2 ↦ r (σ k) * v (σ k)) ∧
        simplexThreshold r v σ ⟨1, by omega⟩ = -1 / 2 ∧
        r (σ ⟨0, by omega⟩) * v (σ ⟨0, by omega⟩) = 1 / 2 ∧
        ¬ (∃ k : Fin 2, 1 ≤ k.val ∧
            r (σ ⟨k.val - 1, by omega⟩) * v (σ ⟨k.val - 1, by omega⟩) ≤
              simplexThreshold r v σ k ∧
            simplexThreshold r v σ k ≤ r (σ k) * v (σ k)) ∧
        simplexThreshold r v σ ⟨0, by omega⟩ = 0 ∧
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm
          (fun i ↦ max 0 (v i - simplexThreshold r v σ ⟨0, by omega⟩ / r i)) :
            EuclideanSpace ℝ (Fin 2)) = v := by
  dsimp only
  let r : Fin 2 → ℝ := fun _ ↦ 1
  let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun _ ↦ (1 / 2 : ℝ))
  have hv_apply (i : Fin 2) : v i = 1 / 2 := rfl
  have hr_apply (i : Fin 2) : r i = 1 := rfl
  refine ⟨fun _ ↦ zero_lt_one, ?_, fun σ ↦ ?_⟩
  · rw [mem_probSimplex_iff, Fin.sum_univ_two]
    exact ⟨fun _ ↦ by norm_num [hv_apply], by norm_num [hv_apply]⟩
  · have hfilt1 : Finset.univ.filter ((⟨1, by omega⟩ : Fin 2) ≤ ·) = {⟨1, by omega⟩} := by
      ext j; fin_cases j <;> simp
    have hfilt0 : Finset.univ.filter ((⟨0, by omega⟩ : Fin 2) ≤ ·) = Finset.univ := by
      ext j; fin_cases j <;> simp
    have ht1 : simplexThreshold r v σ ⟨1, by omega⟩ = -1 / 2 := by
      rw [simplexThreshold_def, hfilt1]; simp [hv_apply, hr_apply]; norm_num
    have ht0 : simplexThreshold r v σ ⟨0, by omega⟩ = 0 := by
      rw [simplexThreshold_def, hfilt0, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [hv_apply, hr_apply]; norm_num
    refine ⟨fun _ _ _ ↦ le_rfl, ht1, by norm_num [hr_apply, hv_apply], ?_, ht0, ?_⟩
    · rintro ⟨k, hk1, hk_lo, -⟩
      fin_cases k
      · simp at hk1
      · change r (σ ⟨0, by omega⟩) * v (σ ⟨0, by omega⟩) ≤
          simplexThreshold r v σ ⟨1, by omega⟩ at hk_lo
        rw [ht1] at hk_lo; norm_num [hr_apply, hv_apply] at hk_lo
    · ext i; rw [ht0]; change max 0 (v i - 0 / r i) = v i; simp [hv_apply]

end SimplexProjection

/-! ### Approximating the Lambert-W Function via Newton's Method -/

section LambertWNewton

/-- Log-linear root function `z ↦ (log z) / a + z - b / a` whose unique positive zero is
`W_0(a exp b) / a`. -/
def lambertWRootFun (a b z : ℝ) : ℝ := Real.log z / a + z - b / a

/-- Unfolded definition of `lambertWRootFun`. -/
theorem lambertWRootFun_def (a b z : ℝ) :
    lambertWRootFun a b z = Real.log z / a + z - b / a := by rfl

/-- Newton update `(1 - log z + b) / (a + 1 / z)` for solving `lambertWRootFun a b z = 0`. -/
def lambertWNewtonStep (a b z : ℝ) : ℝ := (1 - Real.log z + b) / (a + 1 / z)

/-- Unfolded definition of `lambertWNewtonStep`. -/
theorem lambertWNewtonStep_def (a b z : ℝ) :
    lambertWNewtonStep a b z = (1 - Real.log z + b) / (a + 1 / z) := by rfl

/-- Two-regime asymptotic initialization for the Newton iteration approximating
`W_0(a exp b) / a`. -/
def lambertWNewtonInit (a b : ℝ) : ℝ :=
  if a * Real.exp b < Real.exp 1 then Real.exp b
  else Real.log a + b - Real.log (Real.log a + b) * (1 - 1 / (2 * Real.log a + 2 * b))

/-- Unfolded definition of `lambertWNewtonInit`. -/
theorem lambertWNewtonInit_def (a b : ℝ) :
    lambertWNewtonInit a b =
      if a * Real.exp b < Real.exp 1 then Real.exp b
      else Real.log a + b - Real.log (Real.log a + b) * (1 - 1 / (2 * Real.log a + 2 * b)) := by
  rfl

/-- For `0 < a` and `0 < z`, `lambertWRootFun a b z = 0` if and only if
`z = Real.lambertW (a * Real.exp b) / a`. -/
theorem lambertWRootFun_eq_zero_iff {a z : ℝ} (ha : 0 < a) (b : ℝ) (hz : 0 < z) :
    lambertWRootFun a b z = 0 ↔ z = Real.lambertW (a * Real.exp b) / a := by
  have hlin : lambertWRootFun a b z = 0 ↔ a * z + 1 * Real.log z = b := by
    rw [lambertWRootFun_def]
    constructor <;> intro h
    · have hm := congrArg (a * ·) h; field_simp [ha.ne'] at hm; linarith
    · field_simp [ha.ne']; linarith
  rw [hlin, Real.lambertW_exp_mul_eq_iff ha zero_lt_one hz]
  simp [div_eq_inv_mul]

/-- Exact derivative `1 / (a * z) + 1` of `lambertWRootFun a b` at any `z > 0`. -/
theorem hasDerivAt_lambertWRootFun {a z : ℝ} (ha : 0 < a) (b : ℝ) (hz : 0 < z) :
    HasDerivAt (lambertWRootFun a b) (1 / (a * z) + 1) z := by
  have h1 : HasDerivAt (fun w : ℝ ↦ Real.log w / a + w - b / a) (z⁻¹ / a + 1) z :=
    (((Real.hasDerivAt_log hz.ne').div_const a).add (hasDerivAt_id z)).sub_const (b / a)
  have hderiv_eq : z⁻¹ / a + 1 = 1 / (a * z) + 1 := by field_simp [ha.ne', hz.ne']
  rw [show lambertWRootFun a b = fun w ↦ Real.log w / a + w - b / a from
    funext (lambertWRootFun_def a b), ← hderiv_eq]
  exact h1

/-- Pointwise `deriv` formula for `lambertWRootFun a b` at `z > 0`. -/
theorem deriv_lambertWRootFun {a z : ℝ} (ha : 0 < a) (b : ℝ) (hz : 0 < z) :
    deriv (lambertWRootFun a b) z = 1 / (a * z) + 1 :=
  (hasDerivAt_lambertWRootFun ha b hz).deriv

/-- Exact simplification of the Newton quotient `z - f(z) / f'(z)` to `lambertWNewtonStep a b z`
for `0 < a` and `0 < z`. -/
theorem sub_div_deriv_eq_lambertWNewtonStep {a z : ℝ} (ha : 0 < a) (b : ℝ) (hz : 0 < z) :
    z - lambertWRootFun a b z / (1 / (a * z) + 1) = lambertWNewtonStep a b z := by
  rw [lambertWRootFun_def, lambertWNewtonStep_def]
  have haz : a * z ≠ 0 := mul_ne_zero ha.ne' hz.ne'
  have hden1 : 1 / (a * z) + 1 ≠ 0 := by positivity
  have hden2 : a + 1 / z ≠ 0 := by positivity
  field_simp [ha.ne', hz.ne', haz, hden1, hden2]; ring

/-- Strict positivity of the target root `Real.lambertW (a * Real.exp b) / a` for `0 < a`. -/
theorem lambertW_div_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    0 < Real.lambertW (a * Real.exp b) / a :=
  div_pos (Real.lambertW_pos (mul_pos ha (Real.exp_pos b))) ha

/-- Fixed-point stationarity of `lambertWNewtonStep a b` at `Real.lambertW (a * Real.exp b) / a`
for `0 < a`. -/
theorem lambertWNewtonStep_fixedPoint {a : ℝ} (ha : 0 < a) (b : ℝ) :
    lambertWNewtonStep a b (Real.lambertW (a * Real.exp b) / a) =
      Real.lambertW (a * Real.exp b) / a := by
  have hz : 0 < Real.lambertW (a * Real.exp b) / a := lambertW_div_pos ha b
  rw [← sub_div_deriv_eq_lambertWNewtonStep ha b hz,
    (lambertWRootFun_eq_zero_iff ha b hz).mpr rfl, zero_div, sub_zero]

/-- Strict positivity of the Newton initialization `lambertWNewtonInit a b` across both regimes. -/
theorem lambertWNewtonInit_pos (a b : ℝ) : 0 < lambertWNewtonInit a b := by
  rw [lambertWNewtonInit_def]
  split_ifs with hlt
  · exact Real.exp_pos b
  · push Not at hlt
    have ha : 0 < a := by
      by_contra ha_le; push Not at ha_le
      linarith [mul_nonpos_of_nonpos_of_nonneg ha_le (Real.exp_pos b).le, Real.exp_pos 1]
    have hu_ge : 1 ≤ Real.log a + b := Real.exp_le_exp.mp (by rwa [Real.exp_add, Real.exp_log ha])
    let u := Real.log a + b
    have hu_pos : 0 < u := by linarith
    have hlog_nonneg : 0 ≤ Real.log u := Real.log_nonneg hu_ge
    have hlog_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have hfac_le : 1 - 1 / (2 * Real.log a + 2 * b) ≤ 1 := by
      have hdiv_pos : 0 < 1 / (2 * u) := by positivity
      rw [show 2 * Real.log a + 2 * b = 2 * u by ring]; linarith
    linarith [mul_le_of_le_one_right hlog_nonneg hfac_le]

end LambertWNewton

/-! ### Primal-Dual Weighted ROF Pointwise Steps -/

section PrimalDualROF

/-- Orthogonal projection `p ↦ (max 1 ‖p‖)⁻¹ • p` onto `Metric.closedBall 0 1`. -/
def projUnitBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : E) : E :=
  (max 1 ‖p‖)⁻¹ • p

/-- Unfolded definition of `projUnitBall`. -/
theorem projUnitBall_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : E) :
    projUnitBall p = (max 1 ‖p‖)⁻¹ • p := by rfl

@[simp, grind =]
theorem projUnitBall_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    projUnitBall (0 : E) = 0 := by simp [projUnitBall_def]

/-- `projUnitBall p` always belongs to `Metric.closedBall (0 : E) 1`. -/
theorem projUnitBall_mem_closedBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E) : projUnitBall p ∈ Metric.closedBall (0 : E) 1 := by
  rw [projUnitBall_def, Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (le_max_of_le_left zero_le_one))]
  have hmax_pos : 0 < max 1 ‖p‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖p‖)
  exact (inv_mul_le_iff₀ hmax_pos).mpr (by simpa only [mul_one] using le_max_right 1 ‖p‖)

/-- `projUnitBall` fixes every point in `Metric.closedBall (0 : E) 1`. -/
theorem projUnitBall_eq_self_of_mem_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : E} (hp : p ∈ Metric.closedBall (0 : E) 1) :
    projUnitBall p = p := by
  rw [Metric.mem_closedBall, dist_zero_right] at hp
  rw [projUnitBall_def, max_eq_left hp, inv_one, one_smul]

/-- Equivalent radial-clipping form `(min 1 ‖p‖) • (‖p‖⁻¹ • p) = projUnitBall p`. -/
theorem min_one_norm_smul_eq_projUnitBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : E) :
    (min 1 ‖p‖) • (‖p‖⁻¹ • p) = projUnitBall p := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hnorm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    rw [projUnitBall_def, smul_smul]; congr 1
    by_cases hp1 : ‖p‖ ≤ 1
    · rw [min_eq_right hp1, max_eq_left hp1, mul_inv_cancel₀ hnorm_pos.ne', inv_one]
    · push Not at hp1; rw [min_eq_left hp1.le, max_eq_right hp1.le, one_mul]

private lemma inner_sub_projUnitBall_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : E) {q : E} (hq : q ∈ Metric.closedBall (0 : E) 1) :
    ⟪q - projUnitBall p, p - projUnitBall p⟫_ℝ ≤ 0 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hq
  by_cases hp1 : ‖p‖ ≤ 1
  · have hu : projUnitBall p = p :=
      projUnitBall_eq_self_of_mem_closedBall (by rwa [Metric.mem_closedBall, dist_zero_right])
    simp [hu]
  · push Not at hp1
    have hp_pos : 0 < ‖p‖ := zero_lt_one.trans hp1
    let u := projUnitBall p
    have hu_def : u = ‖p‖⁻¹ • p := by
      change projUnitBall p = ‖p‖⁻¹ • p; rw [projUnitBall_def, max_eq_right hp1.le]
    have hu_norm : ‖u‖ = 1 := by
      rw [hu_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le),
        inv_mul_cancel₀ hp_pos.ne']
    have hdiff : p - u = (‖p‖ - 1) • u := by
      rw [hu_def, smul_smul, sub_mul, mul_inv_cancel₀ hp_pos.ne', one_mul, sub_smul, one_smul]
    change ⟪q - u, p - u⟫_ℝ ≤ 0
    rw [hdiff, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hcs : ⟪q, u⟫_ℝ ≤ 1 := by
      calc ⟪q, u⟫_ℝ ≤ ‖q‖ * ‖u‖ := real_inner_le_norm q u
        _ ≤ 1 * 1 := by rw [hu_norm]; linarith
        _ = 1 := one_mul 1
    nlinarith

/-- **Unique Euclidean unit-ball projection optimality.** For every `p : E`, `projUnitBall p`
belongs to `Metric.closedBall (0 : E) 1` and uniquely minimizes `q ↦ ‖q - p‖` over
`Metric.closedBall (0 : E) 1`. -/
theorem projUnitBall_unique_minimizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : E) :
    projUnitBall p ∈ Metric.closedBall (0 : E) 1 ∧
      (∀ q ∈ Metric.closedBall (0 : E) 1, ‖projUnitBall p - p‖ ≤ ‖q - p‖) ∧
      (∀ q ∈ Metric.closedBall (0 : E) 1, ‖q - p‖ ≤ ‖projUnitBall p - p‖ → q = projUnitBall p) := by
  let u := projUnitBall p
  have hquad (q : E) (hq : q ∈ Metric.closedBall (0 : E) 1) :
      ‖u - p‖ ^ 2 + ‖q - u‖ ^ 2 ≤ ‖q - p‖ ^ 2 := by
    have hin : ⟪q - u, p - u⟫_ℝ ≤ 0 := inner_sub_projUnitBall_nonpos p hq
    have hsub : q - p = (q - u) - (p - u) := by abel
    rw [hsub, norm_sub_sq_real (q - u) (p - u), norm_sub_rev u p]
    linarith
  refine ⟨projUnitBall_mem_closedBall p, fun q hq ↦ ?_, fun q hq hle ↦ ?_⟩
  · have hsq : ‖u - p‖ ^ 2 ≤ ‖q - p‖ ^ 2 := by linarith [hquad q hq, sq_nonneg ‖q - u‖]
    nlinarith [norm_nonneg (u - p), norm_nonneg (q - p)]
  · have hle_sq : ‖q - p‖ ^ 2 ≤ ‖u - p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg (q - p)) hle 2
    have hnorm0 : ‖q - u‖ = 0 := by nlinarith [hquad q hq, norm_nonneg (q - u)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- On a complete real inner product space `E`, `projUnitBall p` coincides with the proximal
operator `TauCeti.proximalMap` of the indicator of `Metric.closedBall (0 : E) (1 : ℝ)` for every
step size `0 < σ`. -/
theorem projUnitBall_eq_proximalMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {σ : ℝ≥0} (hσ : 0 < σ) (p : E) :
    projUnitBall p =
      TauCeti.proximalMap
        (fun q ↦ @ite EReal (q ∈ Metric.closedBall (0 : E) (1 : ℝ))
          (Classical.propDecidable _) 0 ⊤) σ p := by
  let B₁ : Set E := Metric.closedBall (0 : E) (1 : ℝ)
  have hφ := isProper_indicator_closed (K := B₁) ⟨(0 : E), Metric.mem_closedBall_self zero_le_one⟩
  have hconv := convex_epigraph_indicator (K := B₁) (convex_closedBall (0 : E) 1)
  have hlsc := lowerSemicontinuous_indicator_closed (K := B₁) Metric.isClosed_closedBall
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hσ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hσ]
  change ((σ : ℝ)⁻¹ • (p - projUnitBall p)) ∈
    TauCeti.subdifferential (innerₗ E)
      (fun q ↦ @ite EReal (q ∈ B₁) (Classical.propDecidable _) ((0 : ℝ) : EReal) ⊤)
      (projUnitBall p)
  let : DecidablePred (· ∈ B₁) := fun _ ↦ Classical.propDecidable _
  rw [TauCeti.mem_subdifferential_ite_iff (innerₗ E) (projUnitBall_mem_closedBall p)]
  intro q hq; rw [zero_add, innerₗ_apply_apply, real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (NNReal.coe_pos.mpr hσ).le)
    (inner_sub_projUnitBall_nonpos p hq)

/-- Exact completion-of-squares identity for the primal-dual weighted ROF primal update objective
with step size `0 < τ` and positive weights `0 < r i`. -/
theorem pdRofPrimalObj_eq_weightedSimplexObj_add_const {m : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {r : Fin m → ℝ} (hr : ∀ i, 0 < r i) (wTilde v w : EuclideanSpace ℝ (Fin m)) :
    (1 / 2 : ℝ) * (∑ i : Fin m, (w i - wTilde i) ^ 2) +
        τ * ((1 / 2 : ℝ) * ∑ i : Fin m, r i * (w i - v i) ^ 2) =
      weightedSimplexObj (fun i ↦ 1 + τ * r i)
        ((WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦ (wTilde i + τ * r i * v i) / (1 + τ * r i)) w +
      (1 / 2 : ℝ) * ∑ i : Fin m, (τ * r i / (1 + τ * r i)) * (wTilde i - v i) ^ 2 := by
  rw [weightedSimplexObj_def]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden : 1 + τ * r i ≠ 0 := by have := hr i; positivity
  change (1 / 2 : ℝ) * (w i - wTilde i) ^ 2 + τ * ((1 / 2 : ℝ) * (r i * (w i - v i) ^ 2)) =
    (1 / 2 : ℝ) * ((1 + τ * r i) * (w i - (wTilde i + τ * r i * v i) / (1 + τ * r i)) ^ 2) +
      (1 / 2 : ℝ) * (τ * r i / (1 + τ * r i) * (wTilde i - v i) ^ 2)
  field_simp [hden]; ring

/-- **Primal-dual weighted ROF primal update equivalence.** For `0 < τ` and `∀ i, 0 < r i`, a
point `u` minimizes the primal-dual weighted ROF quadratic objective on `probSimplex m` if and
only if `u` minimizes `weightedSimplexObj` with weights `1 + τ * r i` and centers
`(wTilde i + τ * r i * v i) / (1 + τ * r i)` on `probSimplex m`. -/
theorem isMinOn_pdRofPrimalObj_iff {m : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {r : Fin m → ℝ} (hr : ∀ i, 0 < r i) (wTilde v u : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun w : EuclideanSpace ℝ (Fin m) ↦
        (1 / 2 : ℝ) * (∑ i : Fin m, (w i - wTilde i) ^ 2) +
          τ * ((1 / 2 : ℝ) * ∑ i : Fin m, r i * (w i - v i) ^ 2)) (probSimplex m) u ↔
      IsMinOn (weightedSimplexObj (fun i ↦ 1 + τ * r i)
        ((WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦ (wTilde i + τ * r i * v i) / (1 + τ * r i)))
        (probSimplex m) u := by
  simp only [isMinOn_iff, pdRofPrimalObj_eq_weightedSimplexObj_add_const hτ hr wTilde v]
  exact forall₂_congr fun w _ ↦ add_le_add_iff_right _

end PrimalDualROF

/-! ### Pure-Material `L^2` Reinitialization -/

section Reinitialization

/-- Effective linear X-ray attenuation profile `E ↦ ∑ i, w i * g i E` associated with material
weights `w : Fin Nmat → ℝ` and pure-material attenuation curves `g : Fin Nmat → ℝ → ℝ`. -/
def effectiveAttenuation {Nmat : ℕ} (g : Fin Nmat → ℝ → ℝ) (w : Fin Nmat → ℝ) (E : ℝ) : ℝ :=
  ∑ i : Fin Nmat, w i * g i E

/-- Unfolded definition of `effectiveAttenuation`. -/
theorem effectiveAttenuation_def {Nmat : ℕ} (g : Fin Nmat → ℝ → ℝ) (w : Fin Nmat → ℝ) (E : ℝ) :
    effectiveAttenuation g w E = ∑ i : Fin Nmat, w i * g i E := by rfl

@[simp, grind =]
theorem effectiveAttenuation_single {Nmat : ℕ} (g : Fin Nmat → ℝ → ℝ) (j : Fin Nmat) (E : ℝ) :
    effectiveAttenuation g (Pi.single j (1 : ℝ)) E = g j E := by
  rw [effectiveAttenuation_def, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma exists_min_reinit_err {Nmat : ℕ} [NeZero Nmat] (Emin Emax : ℝ)
    (g : Fin Nmat → ℝ → ℝ) (w : Fin Nmat → ℝ) :
    ∃ j : Fin Nmat, ∀ i : Fin Nmat,
      (∫ E in Set.Ioo Emin Emax, (effectiveAttenuation g w E - g j E) ^ 2) ≤
        (∫ E in Set.Ioo Emin Emax, (effectiveAttenuation g w E - g i E) ^ 2) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin Nmat ↦ ∫ E in Set.Ioo Emin Emax, (effectiveAttenuation g w E - g k E) ^ 2)
    Finset.univ_nonempty
  exact ⟨j, fun i ↦ hj i (Finset.mem_univ i)⟩

private def reinitPureMaterialIndex {Nmat : ℕ} [NeZero Nmat] (Emin Emax : ℝ)
    (g : Fin Nmat → ℝ → ℝ) (w : Fin Nmat → ℝ) : Fin Nmat :=
  Classical.choose (exists_min_reinit_err Emin Emax g w)

private lemma reinitPureMaterialIndex_le {Nmat : ℕ} [NeZero Nmat] (Emin Emax : ℝ)
    (g : Fin Nmat → ℝ → ℝ) (w : Fin Nmat → ℝ) (i : Fin Nmat) :
    (∫ E in Set.Ioo Emin Emax,
      (effectiveAttenuation g w E - g (reinitPureMaterialIndex Emin Emax g w) E) ^ 2) ≤
    (∫ E in Set.Ioo Emin Emax, (effectiveAttenuation g w E - g i E) ^ 2) :=
  Classical.choose_spec (exists_min_reinit_err Emin Emax g w) i

/-- Pure-material `L^2` reinitialization operator returning the unit basis vector
`EuclideanSpace.single j 1` for the material `j` minimizing
`∫ E in Set.Ioo Emin Emax, (effectiveAttenuation g w E - g j E) ^ 2`. -/
def reinitPureMaterial {Nmat : ℕ} [NeZero Nmat] (Emin Emax : ℝ)
    (g : Fin Nmat → ℝ → ℝ) (w : Fin Nmat → ℝ) : EuclideanSpace ℝ (Fin Nmat) :=
  EuclideanSpace.single (reinitPureMaterialIndex Emin Emax g w) 1

/-- Unfolded characterization of `reinitPureMaterial` via its `L^2`-closest pure material. -/
theorem reinitPureMaterial_eq_exists_single {Nmat : ℕ} [NeZero Nmat] (Emin Emax : ℝ)
    (g : Fin Nmat → ℝ → ℝ) (w : Fin Nmat → ℝ) :
    ∃ j : Fin Nmat,
      reinitPureMaterial Emin Emax g w = EuclideanSpace.single j 1 ∧
      ∀ i : Fin Nmat,
        (∫ E in Set.Ioo Emin Emax, (effectiveAttenuation g w E - g j E) ^ 2) ≤
          (∫ E in Set.Ioo Emin Emax, (effectiveAttenuation g w E - g i E) ^ 2) :=
  ⟨reinitPureMaterialIndex Emin Emax g w, rfl, reinitPureMaterialIndex_le Emin Emax g w⟩

/-- `reinitPureMaterial` always lies in `probSimplex Nmat`. -/
theorem reinitPureMaterial_mem_probSimplex {Nmat : ℕ} [NeZero Nmat] (Emin Emax : ℝ)
    (g : Fin Nmat → ℝ → ℝ) (w : Fin Nmat → ℝ) :
    reinitPureMaterial Emin Emax g w ∈ probSimplex Nmat :=
  single_mem_probSimplex _

/-- Binary purity of `reinitPureMaterial`: every coordinate is `0` or `1`. -/
theorem reinitPureMaterial_eq_zero_or_one {Nmat : ℕ} [NeZero Nmat] (Emin Emax : ℝ)
    (g : Fin Nmat → ℝ → ℝ) (w : Fin Nmat → ℝ) (i : Fin Nmat) :
    reinitPureMaterial Emin Emax g w i = 0 ∨ reinitPureMaterial Emin Emax g w i = 1 := by
  rw [reinitPureMaterial]
  by_cases hi : i = reinitPureMaterialIndex Emin Emax g w
  · right; simp [hi]
  · left; simp [hi]

/-- Minimality of `reinitPureMaterial` in `L^2(Emin, Emax)` distance among all pure materials
`EuclideanSpace.single i 1`. -/
theorem reinitPureMaterial_le_single {Nmat : ℕ} [NeZero Nmat] (Emin Emax : ℝ)
    (g : Fin Nmat → ℝ → ℝ) (w : Fin Nmat → ℝ) (i : Fin Nmat) :
    (∫ E in Set.Ioo Emin Emax,
      (effectiveAttenuation g w E -
        effectiveAttenuation g (reinitPureMaterial Emin Emax g w) E) ^ 2) ≤
    (∫ E in Set.Ioo Emin Emax,
      (effectiveAttenuation g w E -
        effectiveAttenuation g (EuclideanSpace.single i (1 : ℝ)) E) ^ 2) := by
  simp only [reinitPureMaterial, PiLp.ofLp_single, effectiveAttenuation_single]
  exact reinitPureMaterialIndex_le Emin Emax g w i

/-- Exact pure-material recovery: when each attenuation profile `g i` belongs to
`L^2(Set.Ioo Emin Emax)` and distinct materials are not almost everywhere equal on
`Set.Ioo Emin Emax`, reinitializing `EuclideanSpace.single j₀ 1` returns
`EuclideanSpace.single j₀ 1`. -/
theorem reinitPureMaterial_single_eq_self {Nmat : ℕ} [NeZero Nmat] (Emin Emax : ℝ)
    {g : Fin Nmat → ℝ → ℝ}
    (hg_lp : ∀ i : Fin Nmat, MemLp (g i) 2 (volume.restrict (Set.Ioo Emin Emax)))
    (hg_sep : ∀ i j : Fin Nmat, i ≠ j →
      ¬ (g i =ᵐ[volume.restrict (Set.Ioo Emin Emax)] g j))
    (j₀ : Fin Nmat) :
    reinitPureMaterial Emin Emax g (EuclideanSpace.single j₀ (1 : ℝ)) =
      EuclideanSpace.single j₀ (1 : ℝ) := by
  let jStar := reinitPureMaterialIndex Emin Emax g (EuclideanSpace.single j₀ (1 : ℝ))
  suffices hj : jStar = j₀ by
    change EuclideanSpace.single jStar 1 = EuclideanSpace.single j₀ 1; rw [hj]
  have hle := reinitPureMaterialIndex_le Emin Emax g (EuclideanSpace.single j₀ (1 : ℝ)) j₀
  simp only [PiLp.ofLp_single, effectiveAttenuation_single, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero] at hle
  let μ := volume.restrict (Set.Ioo Emin Emax)
  have hint : Integrable (fun E : ℝ ↦ (g j₀ E - g jStar E) ^ 2) μ :=
    ((hg_lp j₀).sub (hg_lp jStar)).integrable_sq
  have hzero : ∫ E, (g j₀ E - g jStar E) ^ 2 ∂μ = 0 :=
    le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae_sq : (fun E : ℝ ↦ (g j₀ E - g jStar E) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp hzero
  have hae_eq : g jStar =ᵐ[μ] g j₀ := by
    filter_upwards [hae_sq] with E hE; exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hE)).symm
  by_contra hne; exact hg_sep jStar j₀ hne hae_eq

end Reinitialization

/-! ### Proximal Operator for Vectors of Exponentials and ADMM Pointwise Updates -/

section ExponentialAndSoftThreshold

/-- Weighted exponential sum `ξ ↦ ∑ j, s j * exp ((B ξ) j)` on `EuclideanSpace ℝ (Fin Nmat)`. -/
def expVecObj {q Nmat : ℕ} (B : Matrix (Fin q) (Fin Nmat) ℝ) (s : EuclideanSpace ℝ (Fin q))
    (ξ : EuclideanSpace ℝ (Fin Nmat)) : ℝ :=
  ∑ j : Fin q, s j * Real.exp ((B.toEuclideanLin ξ) j)

/-- Unfolded definition of `expVecObj`. -/
theorem expVecObj_def {q Nmat : ℕ} (B : Matrix (Fin q) (Fin Nmat) ℝ)
    (s : EuclideanSpace ℝ (Fin q)) (ξ : EuclideanSpace ℝ (Fin Nmat)) :
    expVecObj B s ξ = ∑ j : Fin q, s j * Real.exp ((B.toEuclideanLin ξ) j) := by rfl

/-- Penalized exponential-vector proximal objective
`ξ ↦ (1 / 2) * ‖ξ - Bᵀ y‖ ^ 2 + expVecObj B s ξ`. -/
def expVecProxObj {q Nmat : ℕ} (B : Matrix (Fin q) (Fin Nmat) ℝ)
    (y s : EuclideanSpace ℝ (Fin q)) (ξ : EuclideanSpace ℝ (Fin Nmat)) : ℝ :=
  (1 / 2 : ℝ) * ‖ξ - Bᵀ.toEuclideanLin y‖ ^ 2 + expVecObj B s ξ

/-- Unfolded definition of `expVecProxObj`. -/
theorem expVecProxObj_def {q Nmat : ℕ} (B : Matrix (Fin q) (Fin Nmat) ℝ)
    (y s : EuclideanSpace ℝ (Fin q)) (ξ : EuclideanSpace ℝ (Fin Nmat)) :
    expVecProxObj B y s ξ = (1 / 2 : ℝ) * ‖ξ - Bᵀ.toEuclideanLin y‖ ^ 2 + expVecObj B s ξ := by
  rfl

private def rowCLM {q Nmat : ℕ} (B : Matrix (Fin q) (Fin Nmat) ℝ) (j : Fin q) :
    EuclideanSpace ℝ (Fin Nmat) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((EuclideanSpace.projₗ j).comp B.toEuclideanLin)

private lemma rowCLM_apply {q Nmat : ℕ} (B : Matrix (Fin q) (Fin Nmat) ℝ) (j : Fin q)
    (ξ : EuclideanSpace ℝ (Fin Nmat)) :
    rowCLM B j ξ = (B.toEuclideanLin ξ) j := rfl

/-- `expVecObj B s` is `C^∞`-smooth on `EuclideanSpace ℝ (Fin Nmat)`. -/
theorem contDiff_expVecObj {q Nmat : ℕ} (B : Matrix (Fin q) (Fin Nmat) ℝ)
    (s : EuclideanSpace ℝ (Fin q)) :
    ContDiff ℝ (⊤ : ℕ∞) (expVecObj B s) := by
  rw [show expVecObj B s = fun ξ ↦ ∑ j : Fin q, s j * Real.exp (rowCLM B j ξ) from
    funext fun ξ ↦ rfl]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul (Real.contDiff_exp.comp (rowCLM B j).contDiff)

/-- For nonnegative weights `∀ j, 0 ≤ s j`, `expVecObj B s` is convex on `Set.univ`. -/
theorem convexOn_expVecObj {q Nmat : ℕ} (B : Matrix (Fin q) (Fin Nmat) ℝ)
    {s : EuclideanSpace ℝ (Fin q)} (hs : ∀ j, 0 ≤ s j) :
    ConvexOn ℝ Set.univ (expVecObj B s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [expVecObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hexp := convexOn_exp.2 (mem_univ ((B.toEuclideanLin x) j))
    (mem_univ ((B.toEuclideanLin y) j)) ha hb hab
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hexp ⊢
  calc s j * Real.exp (a * (B.toEuclideanLin x) j + b * (B.toEuclideanLin y) j)
      ≤ s j * (a * Real.exp ((B.toEuclideanLin x) j) + b * Real.exp ((B.toEuclideanLin y) j)) :=
        mul_le_mul_of_nonneg_left hexp (hs j)
    _ = a * (s j * Real.exp ((B.toEuclideanLin x) j)) +
          b * (s j * Real.exp ((B.toEuclideanLin y) j)) := by ring

/-- For nonnegative weights `∀ j, 0 ≤ s j`, `expVecProxObj B y s` is `1`-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_expVecProxObj {q Nmat : ℕ} (B : Matrix (Fin q) (Fin Nmat) ℝ)
    (y : EuclideanSpace ℝ (Fin q)) {s : EuclideanSpace ℝ (Fin q)} (hs : ∀ j, 0 ≤ s j) :
    StrongConvexOn Set.univ 1 (expVecProxObj B y s) := by
  rw [strongConvexOn_iff_convex]
  let y₀ := Bᵀ.toEuclideanLin y
  have hrew : (fun ξ : EuclideanSpace ℝ (Fin Nmat) ↦ expVecProxObj B y s ξ - 1 / 2 * ‖ξ‖ ^ 2) =
      (fun ξ ↦ -(inner ℝ y₀ ξ) + (1 / 2 : ℝ) * ‖y₀‖ ^ 2) + expVecObj B s := by
    ext ξ; simp only [Pi.add_apply, expVecProxObj_def]; rw [norm_sub_sq_real, real_inner_comm ξ y₀]
    ring
  rw [hrew]
  refine ConvexOn.add ?_ (convexOn_expVecObj B hs)
  exact ((LinearMap.convexOn (-(innerₛₗ ℝ y₀)) convex_univ).add_const ((1 / 2 : ℝ) * ‖y₀‖ ^ 2))

/-- **Unique global minimizer and proximal-map identification for `expVecProxObj`.** For
`∀ j, 0 ≤ s j`, `TauCeti.proximalMap (fun ξ ↦ (expVecObj B s ξ : EReal)) 1 (Bᵀ.toEuclideanLin y)`
is the unique global minimizer of `expVecProxObj B y s`. -/
theorem expVecProxObj_unique_minimizer_eq_proximalMap {q Nmat : ℕ}
    (B : Matrix (Fin q) (Fin Nmat) ℝ) (y : EuclideanSpace ℝ (Fin q))
    {s : EuclideanSpace ℝ (Fin q)} (hs : ∀ j, 0 ≤ s j) :
    let ξStar :=
      TauCeti.proximalMap (fun ξ ↦ (expVecObj B s ξ : EReal)) 1 (Bᵀ.toEuclideanLin y)
    (∀ ζ, expVecProxObj B y s ξStar ≤ expVecProxObj B y s ζ) ∧
      (∀ ζ, (∀ ξ, expVecProxObj B y s ζ ≤ expVecProxObj B y s ξ) → ζ = ξStar) := by
  dsimp only
  let φ : EuclideanSpace ℝ (Fin Nmat) → EReal := fun ξ ↦ (expVecObj B s ξ : EReal)
  let y₀ : EuclideanSpace ℝ (Fin Nmat) := Bᵀ.toEuclideanLin y
  have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe (expVecObj B s)
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin Nmat) × ℝ | φ p.1 ≤ p.2} := by
    rintro ⟨u₁, r₁⟩ hu₁ ⟨u₂, r₂⟩ hu₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, φ, EReal.coe_le_coe_iff] at hu₁ hu₂ ⊢
    have hc := (convexOn_expVecObj B hs).2 (mem_univ u₁) (mem_univ u₂) ha hb hab
    simp only [smul_eq_mul] at hc
    linarith [mul_le_mul_of_nonneg_left hu₁ ha, mul_le_mul_of_nonneg_left hu₂ hb]
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp (contDiff_expVecObj B s).continuous).lowerSemicontinuous
  have hres_iff (ζ : EuclideanSpace ℝ (Fin Nmat)) :
      ζ ∈ TauCeti.moreauYosidaResolvent φ 1 y₀ ↔
        ∀ ξ, expVecProxObj B y s ζ ≤ expVecProxObj B y s ξ := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    refine forall_congr' fun ξ ↦ ?_
    have hpen (w : EuclideanSpace ℝ (Fin Nmat)) :
        φ w + ((edist y₀ w ^ 2 / (2 * (1 : ℝ≥0)) : ℝ≥0∞) : EReal) =
          ((expVecProxObj B y s w : ℝ) : EReal) := by
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, dist_eq_norm,
        norm_sub_rev y₀ w, NNReal.coe_one, ← EReal.coe_add]
      congr 1; rw [expVecProxObj_def]; ring
    rw [hpen ζ, hpen ξ, EReal.coe_le_coe_iff]
  have hmem := TauCeti.proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc zero_lt_one y₀
  refine ⟨(hres_iff _).mp hmem, fun ζ hζ ↦ ?_⟩
  exact (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc zero_lt_one).mpr
    ((hres_iff ζ).mpr hζ)

/-- **Fréchet gradient of `expVecProxObj B y s`.** At every `ξ : EuclideanSpace ℝ (Fin Nmat)`,
`expVecProxObj B y s` has Hilbert gradient `ξ - Bᵀ y + Bᵀ (s ⊙ exp(B ξ))`. -/
theorem hasGradientAt_expVecProxObj {q Nmat : ℕ} (B : Matrix (Fin q) (Fin Nmat) ℝ)
    (y s : EuclideanSpace ℝ (Fin q)) (ξ : EuclideanSpace ℝ (Fin Nmat)) :
    HasGradientAt (expVecProxObj B y s)
      (ξ - Bᵀ.toEuclideanLin y +
        Bᵀ.toEuclideanLin ((WithLp.equiv 2 (Fin q → ℝ)).symm
          fun j ↦ s j * Real.exp ((B.toEuclideanLin ξ) j))) ξ := by
  let y₀ := Bᵀ.toEuclideanLin y
  have hquad : HasGradientAt
      (fun ζ : EuclideanSpace ℝ (Fin Nmat) ↦ (1 / 2 : ℝ) * ‖ζ - y₀‖ ^ 2) (ξ - y₀) ξ := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin Nmat))
      (by positivity : 0 < 2 * c)] with h hh
    have hh_le : ‖h‖ ≤ 2 * c := by simpa [dist_zero_right] using (Metric.mem_ball.mp hh).le
    have hid : (1 / 2 : ℝ) * ‖ξ + h - y₀‖ ^ 2 - (1 / 2 : ℝ) * ‖ξ - y₀‖ ^ 2 - ⟪ξ - y₀, h⟫_ℝ =
        (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
      rw [show ξ + h - y₀ = (ξ - y₀) + h by abel, norm_add_sq_real]; ring
    rw [hid, Real.norm_of_nonneg (by positivity)]
    calc (1 / 2 : ℝ) * ‖h‖ ^ 2 = ((1 / 2 : ℝ) * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
  let wξ : EuclideanSpace ℝ (Fin q) :=
    (WithLp.equiv 2 (Fin q → ℝ)).symm fun j ↦ s j * Real.exp ((B.toEuclideanLin ξ) j)
  have hexp_fderiv : HasFDerivAt (expVecObj B s)
      (∑ j : Fin q, (s j * Real.exp ((B.toEuclideanLin ξ) j)) • rowCLM B j) ξ := by
    have hterm (j : Fin q) :
        HasFDerivAt (fun ζ : EuclideanSpace ℝ (Fin Nmat) ↦ s j * Real.exp (rowCLM B j ζ))
          ((s j * Real.exp ((B.toEuclideanLin ξ) j)) • rowCLM B j) ξ := by
      have hcomp : HasFDerivAt (fun ζ ↦ Real.exp (rowCLM B j ζ))
          (Real.exp (rowCLM B j ξ) • rowCLM B j) ξ :=
        (Real.hasDerivAt_exp (rowCLM B j ξ)).comp_hasFDerivAt ξ (rowCLM B j).hasFDerivAt
      convert hcomp.const_mul (s j) using 1; ext h; simp [rowCLM_apply, mul_assoc]
    have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin q))) fun j _ ↦ hterm j
    have hfun : (∑ i ∈ (Finset.univ : Finset (Fin q)),
        fun ζ : EuclideanSpace ℝ (Fin Nmat) ↦ s i * Real.exp (rowCLM B i ζ)) = expVecObj B s := by
      ext ζ; simp [expVecObj_def, rowCLM_apply]
    rwa [hfun] at hsum
  have hexp_grad : HasGradientAt (expVecObj B s) (Bᵀ.toEuclideanLin wξ) ξ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hlin_eq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin Nmat)))
        (Bᵀ.toEuclideanLin wξ) =
        ∑ j : Fin q, (s j * Real.exp ((B.toEuclideanLin ξ) j)) • rowCLM B j := by
      ext h
      rw [InnerProductSpace.toDual_apply_apply, sum_apply,
        real_inner_comm, Matrix.inner_toEuclideanLin_eq_inner_transpose,
        Matrix.transpose_transpose, real_inner_comm, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [wξ, rowCLM_apply, mul_comm]
    rwa [hlin_eq]
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  have hsum := hquad.hasFDerivAt.add hexp_grad.hasFDerivAt
  rwa [show ((fun ζ : EuclideanSpace ℝ (Fin Nmat) ↦ (1 / 2 : ℝ) * ‖ζ - y₀‖ ^ 2) +
    expVecObj B s) = expVecProxObj B y s from funext fun ζ ↦ (expVecProxObj_def B y s ζ).symm]
      at hsum

/-- Log-sum stabilization identity `expVecObj B s ξ = ∑ j, exp ((B ξ) j + log (s j))` for
positive weights `∀ j, 0 < s j`. -/
theorem expVecObj_eq_sum_exp_add_log {q Nmat : ℕ} (B : Matrix (Fin q) (Fin Nmat) ℝ)
    {s : EuclideanSpace ℝ (Fin q)} (hs : ∀ j, 0 < s j) (ξ : EuclideanSpace ℝ (Fin Nmat)) :
    expVecObj B s ξ = ∑ j : Fin q, Real.exp ((B.toEuclideanLin ξ) j + Real.log (s j)) := by
  rw [expVecObj_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.exp_add, Real.exp_log (hs j), mul_comm]

/-- **Positive-definiteness of the Newton Hessian for `expVecProxObj`.** Whenever `∀ j, 0 < s j`,
the matrix `1 + Bᵀ * diag(exp(B ξ + log s)) * B` is symmetric positive-definite (`Matrix.PosDef`),
hence invertible at every Newton iterate `ξ`. -/
theorem posDef_expVecNewtonHessian {q Nmat : ℕ} (B : Matrix (Fin q) (Fin Nmat) ℝ)
    {s : EuclideanSpace ℝ (Fin q)} (hs : ∀ j, 0 < s j) (ξ : EuclideanSpace ℝ (Fin Nmat)) :
    ((1 : Matrix (Fin Nmat) (Fin Nmat) ℝ) +
      Bᵀ * Matrix.diagonal (fun j ↦ Real.exp ((B.toEuclideanLin ξ) j + Real.log (s j))) *
        B).PosDef := by
  let S : Matrix (Fin q) (Fin q) ℝ :=
    Matrix.diagonal fun j ↦ Real.sqrt (s j * Real.exp ((B.toEuclideanLin ξ) j))
  let D : Matrix (Fin q) (Fin q) ℝ :=
    Matrix.diagonal fun j ↦ Real.exp ((B.toEuclideanLin ξ) j + Real.log (s j))
  have hST : Sᴴ * S = D := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [D, Matrix.diagonal_apply_eq]
      rw [Real.mul_self_sqrt (mul_pos (hs i) (Real.exp_pos _)).le, Real.exp_add,
        Real.exp_log (hs i), mul_comm]
    · simp [D, hij]
  have hD : D.PosSemidef := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mpr ⟨S, hST.symm⟩
  have hBDB : (Bᵀ * D * B).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hD.conjTranspose_mul_mul_same B
  have h1_pd : (1 : Matrix (Fin Nmat) (Fin Nmat) ℝ).PosDef :=
    (Matrix.isUnit_iff_posDef_of_transpose_mul_self
      (by simp : (1 : Matrix (Fin Nmat) (Fin Nmat) ℝ)ᵀ * 1 = 1)).mp isUnit_one
  exact h1_pd.add_posSemidef hBDB

/-- Vector soft-thresholding (shrinkage) operator `v ↦ max 0 (‖v‖ - lam) • (‖v‖⁻¹ • v)` on a real
normed space. -/
def vecSoftThreshold {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (lam : ℝ) (v : H) : H :=
  max 0 (‖v‖ - lam) • (‖v‖⁻¹ • v)

/-- Unfolded definition of `vecSoftThreshold`. -/
theorem vecSoftThreshold_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (lam : ℝ) (v : H) :
    vecSoftThreshold lam v = max 0 (‖v‖ - lam) • (‖v‖⁻¹ • v) := by rfl

@[simp, grind =]
theorem vecSoftThreshold_zero_right {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (lam : ℝ) : vecSoftThreshold lam (0 : H) = 0 := by simp [vecSoftThreshold_def]

private lemma vecSoftThreshold_quadratic_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {lam : ℝ} (hlam : 0 ≤ lam) (v x : H) :
    lam * ‖vecSoftThreshold lam v‖ + (1 / 2 : ℝ) * ‖vecSoftThreshold lam v - v‖ ^ 2 +
        (1 / 2 : ℝ) * ‖x - vecSoftThreshold lam v‖ ^ 2 ≤
      lam * ‖x‖ + (1 / 2 : ℝ) * ‖x - v‖ ^ 2 := by
  by_cases hv : ‖v‖ ≤ lam
  · have hx0 : vecSoftThreshold lam v = 0 := by
      rw [vecSoftThreshold_def, max_eq_left (by linarith), zero_smul]
    rw [hx0, norm_zero, mul_zero, zero_add, zero_sub, norm_neg, sub_zero, norm_sub_sq_real]
    have hcs : ⟪x, v⟫_ℝ ≤ lam * ‖x‖ := by
      calc ⟪x, v⟫_ℝ ≤ ‖x‖ * ‖v‖ := real_inner_le_norm x v
        _ ≤ ‖x‖ * lam := mul_le_mul_of_nonneg_left hv (norm_nonneg x)
        _ = lam * ‖x‖ := mul_comm _ _
    linarith
  · push Not at hv
    have hv_pos : 0 < ‖v‖ := hlam.trans_lt hv
    let u : H := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    let xStar := vecSoftThreshold lam v
    have hxStar_eq : xStar = (‖v‖ - lam) • u := by
      change vecSoftThreshold lam v = (‖v‖ - lam) • u
      rw [vecSoftThreshold_def, max_eq_right (by linarith)]
    have hxStar_norm : ‖xStar‖ = ‖v‖ - lam := by
      rw [hxStar_eq, norm_smul, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
    have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']
    have hv_sub : v - xStar = lam • u := by
      calc v - xStar = ‖v‖ • u - (‖v‖ - lam) • u := by rw [← hv_eq, hxStar_eq]
        _ = (‖v‖ - (‖v‖ - lam)) • u := (sub_smul _ _ _).symm
        _ = lam • u := by ring_nf
    have hxv : x - v = (x - xStar) - lam • u := by rw [← hv_sub]; abel
    have hxStar_inner : ⟪xStar, u⟫_ℝ = ‖xStar‖ := by
      calc ⟪xStar, u⟫_ℝ = ⟪(‖v‖ - lam) • u, u⟫_ℝ := by rw [hxStar_eq]
        _ = ‖v‖ - lam := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm,
            one_pow, mul_one]
        _ = ‖xStar‖ := hxStar_norm.symm
    have hinner : ⟪x - xStar, lam • u⟫_ℝ = lam * ⟪x, u⟫_ℝ - lam * ‖xStar‖ := by
      rw [real_inner_smul_right, inner_sub_left, hxStar_inner]; ring
    have hexp : ‖x - v‖ ^ 2 =
        ‖x - xStar‖ ^ 2 - 2 * (lam * ⟪x, u⟫_ℝ - lam * ‖xStar‖) + ‖xStar - v‖ ^ 2 := by
      rw [hxv, norm_sub_sq_real, hinner, ← hv_sub, norm_sub_rev v xStar]
    have hcs : ⟪x, u⟫_ℝ ≤ ‖x‖ := by
      calc ⟪x, u⟫_ℝ ≤ ‖x‖ * ‖u‖ := real_inner_le_norm x u
        _ = ‖x‖ := by rw [hu_norm, mul_one]
    have hlam_cs : 0 ≤ lam * (‖x‖ - ⟪x, u⟫_ℝ) := mul_nonneg hlam (by linarith)
    change lam * ‖xStar‖ + (1 / 2 : ℝ) * ‖xStar - v‖ ^ 2 + (1 / 2 : ℝ) * ‖x - xStar‖ ^ 2 ≤
      lam * ‖x‖ + (1 / 2 : ℝ) * ‖x - v‖ ^ 2
    rw [hexp]; linarith

/-- **Unique optimality and proximal-map identification of `vecSoftThreshold`.** On a complete real
inner product space `H`, for every `0 ≤ lam` and `v : H`, `vecSoftThreshold lam v` is the unique
global minimizer of `x ↦ lam * ‖x‖ + (1 / 2) * ‖x - v‖ ^ 2` and equals
`TauCeti.proximalMap (fun x ↦ ((lam * ‖x‖ : ℝ) : EReal)) 1 v`. -/
theorem vecSoftThreshold_unique_minimizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {lam : ℝ} (hlam : 0 ≤ lam) (v : H) :
    (∀ x : H,
      lam * ‖vecSoftThreshold lam v‖ + (1 / 2 : ℝ) * ‖vecSoftThreshold lam v - v‖ ^ 2 ≤
        lam * ‖x‖ + (1 / 2 : ℝ) * ‖x - v‖ ^ 2) ∧
    (∀ x : H,
      lam * ‖x‖ + (1 / 2 : ℝ) * ‖x - v‖ ^ 2 ≤
        lam * ‖vecSoftThreshold lam v‖ + (1 / 2 : ℝ) * ‖vecSoftThreshold lam v - v‖ ^ 2 →
      x = vecSoftThreshold lam v) ∧
    vecSoftThreshold lam v =
      TauCeti.proximalMap (fun x : H ↦ ((lam * ‖x‖ : ℝ) : EReal)) 1 v := by
  have hmin (x : H) :
      lam * ‖vecSoftThreshold lam v‖ + (1 / 2 : ℝ) * ‖vecSoftThreshold lam v - v‖ ^ 2 ≤
        lam * ‖x‖ + (1 / 2 : ℝ) * ‖x - v‖ ^ 2 := by
    linarith [vecSoftThreshold_quadratic_bound hlam v x, sq_nonneg ‖x - vecSoftThreshold lam v‖]
  have huniq (x : H)
      (hle : lam * ‖x‖ + (1 / 2 : ℝ) * ‖x - v‖ ^ 2 ≤
        lam * ‖vecSoftThreshold lam v‖ + (1 / 2 : ℝ) * ‖vecSoftThreshold lam v - v‖ ^ 2) :
      x = vecSoftThreshold lam v := by
    have hnorm0 : ‖x - vecSoftThreshold lam v‖ = 0 := by
      have hb := vecSoftThreshold_quadratic_bound hlam v x
      nlinarith [norm_nonneg (x - vecSoftThreshold lam v)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  refine ⟨hmin, huniq, ?_⟩
  let φ : H → EReal := fun x ↦ ((lam * ‖x‖ : ℝ) : EReal)
  have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe (fun x : H ↦ lam * ‖x‖)
  have hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, φ, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
    have htri : ‖a • x₁ + b • x₂‖ ≤ a * ‖x₁‖ + b * ‖x₂‖ :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hmul : lam * ‖a • x₁ + b • x₂‖ ≤ a * (lam * ‖x₁‖) + b * (lam * ‖x₂‖) := by
      calc lam * ‖a • x₁ + b • x₂‖ ≤ lam * (a * ‖x₁‖ + b * ‖x₂‖) :=
            mul_le_mul_of_nonneg_left htri hlam
        _ = a * (lam * ‖x₁‖) + b * (lam * ‖x₂‖) := by ring
    linarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hx₂ hb]
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp (continuous_const.mul continuous_norm)).lowerSemicontinuous
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro x
  have hpen (w : H) :
      φ w + ((edist v w ^ 2 / (2 * (1 : ℝ≥0)) : ℝ≥0∞) : EReal) =
        ((lam * ‖w‖ + (1 / 2 : ℝ) * ‖w - v‖ ^ 2 : ℝ) : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, dist_eq_norm,
      norm_sub_rev v w, NNReal.coe_one, ← EReal.coe_add]
    congr 1; ring
  rw [hpen (vecSoftThreshold lam v), hpen x, EReal.coe_le_coe_iff]
  exact hmin x

/-- ADMM gradient-variable shrinkage specialization: for `0 < μ₁` and `0 < α`,
`vecSoftThreshold (α / μ₁) v` uniquely minimizes `x ↦ α * ‖x‖ + (μ₁ / 2) * ‖x - v‖ ^ 2`. -/
theorem admmXUpdate_unique_minimizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ₁ α : ℝ} (hμ₁ : 0 < μ₁) (hα : 0 < α) (v : H) :
    let xStar := vecSoftThreshold (α / μ₁) v
    (∀ x : H, α * ‖xStar‖ + (μ₁ / 2) * ‖xStar - v‖ ^ 2 ≤ α * ‖x‖ + (μ₁ / 2) * ‖x - v‖ ^ 2) ∧
      (∀ x : H, α * ‖x‖ + (μ₁ / 2) * ‖x - v‖ ^ 2 ≤ α * ‖xStar‖ + (μ₁ / 2) * ‖xStar - v‖ ^ 2 →
        x = xStar) := by
  obtain ⟨hmin, huniq, -⟩ := vecSoftThreshold_unique_minimizer (div_nonneg hα.le hμ₁.le) v
  have hscale (w : H) :
      α * ‖w‖ + (μ₁ / 2) * ‖w - v‖ ^ 2 =
        μ₁ * ((α / μ₁) * ‖w‖ + (1 / 2 : ℝ) * ‖w - v‖ ^ 2) := by field_simp [hμ₁.ne']
  refine ⟨fun x ↦ ?_, fun x hle ↦ huniq x ?_⟩
  · rw [hscale, hscale]; exact mul_le_mul_of_nonneg_left (hmin x) hμ₁.le
  · rw [hscale, hscale] at hle; exact le_of_mul_le_mul_left hle hμ₁

/-- Pointwise exponential Lambert-`W` identity for the optimal photon-count elimination step: for
`0 < Fhat` and `0 < σ`,
`Ihat * exp (f / σ ^ 2 - W_0(Fhat * exp (f / σ ^ 2) / σ ^ 2)) =
  Ihat * (W_0(Fhat * (exp (f / σ ^ 2) / σ ^ 2)) / (Fhat / σ ^ 2))`. -/
theorem lambertW_exp_sub_eq_div (Ihat f : ℝ) {Fhat σ : ℝ} (hF : 0 < Fhat) (hσ : 0 < σ) :
    Ihat * Real.exp (f / σ ^ 2 - Real.lambertW (Fhat * Real.exp (f / σ ^ 2) / σ ^ 2)) =
      Ihat * (Real.lambertW (Fhat * (Real.exp (f / σ ^ 2) / σ ^ 2)) / (Fhat / σ ^ 2)) := by
  congr 1
  let u := Fhat * Real.exp (f / σ ^ 2) / σ ^ 2
  have hu_eq : Fhat * (Real.exp (f / σ ^ 2) / σ ^ 2) = u := (mul_div_assoc _ _ _).symm
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hu_pos : 0 < u := div_pos (mul_pos hF (Real.exp_pos _)) hσ2
  have hu_ge : -Real.exp (-1) ≤ u := by linarith [Real.exp_pos (-1)]
  have hW_pos : 0 < Real.lambertW u := Real.lambertW_pos hu_pos
  rw [hu_eq, Real.exp_sub, Real.exp_lambertW hu_ge hW_pos.ne']
  dsimp only [u]; field_simp [hF.ne', hσ2.ne', (Real.exp_pos (f / σ ^ 2)).ne', hW_pos.ne']

end ExponentialAndSoftThreshold

end Papers.arxiv_2206_02908

end

end
