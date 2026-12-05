module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongyang Deng, Tsung-wei Hu, Ming-Jun Lai,
   "The Harmonic GBC Function Map is a Bijection if the Target Domain is Convex",
   arXiv:2204.09769, https://arxiv.org/abs/2204.09769. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Polygon.InteriorSector
public import PaperLib.Geometry.Polygon.Triangulation
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Papers.arxiv_2204_09769.AlessandriniNesi
public import Papers.arxiv_2204_09769.BoundaryAndSurjectivity
public import Papers.arxiv_2204_09769.PolygonsAndGBC
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.FilledHull

/-!
# Counterexamples for Covering, Polygon, and Boundary Jacobian Claims (`arXiv:2204.09769`)

Genuine-carrier counterexamples satisfying every standing hypothesis of the literal un-repaired
covering, polygonal GBC, and boundary-Jacobian claims in
`DHLpaper.tex`:

1. **Literal `Lemma \ref{l2}` (`lines 632-637`)**: fails without proper boundary preservation, both
   via `id` from `closedBall (0 : ℂ) 1` into `ball (0 : ℂ) 2` (`l2_id_counterexample`) and via
   `Complex.exp` on `expStripDom` into `ball (0 : ℂ) (Real.exp 2)`, where two interior image
   points `I` and `-1` have fiber cardinalities `2 ≠ 1` (`l2_exp_counterexample`).
2. **Literal `Theorem \ref{thm1}` (`lines 696-701`)**: fails when target polygon `W` is not convex:
   for `diamondPoly` mapped to the positively oriented non-convex `dartPoly`, any harmonic GBC map
   sends `0` outside `dartPoly.closedRegion` and fails injectivity on
   `diamondPoly.interiorRegion` (`thm1_counterexample`).
3. **Literal `Theorem \ref{keycondition}` (`DHLpaper.tex:794`)**: the backward (`←`) direction
   requires strict positivity `0 < det (∇U)` on `∂B`; the forward (`→`) diffeomorphism implication
   without boundary non-vanishing fails for `keyCondMap z = z - z̄ / 2 - z̄^2 / 4` on
   `ball (0 : ℂ) 1`, which is harmonic on `ball (0 : ℂ) 1`, smooth on `ℂ`, maps `ball (0 : ℂ) 1`
   diffeomorphically onto a Jordan domain `D`, and has an orientation-preserving `C^1` boundary
   parameterization onto `frontier D`, yet satisfies `(fderiv ℝ keyCondMap 1).det = 0`
   (`keycondition_counterexample`).

## Source correspondence

* `DHLpaper.tex` (`arXiv:2204.09769`):
  - Literal `Lemma \ref{l2}` (`lines 632-637`): `l2_id_counterexample`,
    `expStripDom`, `l2_exp_counterexample`.
  - Literal `Theorem \ref{thm1}` (`lines 696-701`): `diamondPoly`, `dartPoly`,
    `isPositivelyOriented_diamondPoly`, `isPositivelyOriented_dartPoly`,
    `not_convex_dartPoly_closedRegion`, `thm1_counterexample`.
  - Literal `Theorem \ref{keycondition}` (`lines 781-798`): `keyCondMap`,
    `keycondition_counterexample`.
-/

public section

namespace Papers.arxiv_2204_09769

open Complex Filter InnerProductSpace Metric Real Set TauCeti Topology
open scoped ContDiff unitInterval

section L2Counterexamples

/-- **Counterexample (a) to literal `Lemma \ref{l2}`**: `id` on `closedBall (0 : ℂ) 1` into
`ball (0 : ℂ) 2` is a local homeomorphism and harmonic, yet `(ball 0 1 ∩ id ⁻¹' {0}).ncard = 1 ≠
0 = (ball 0 1 ∩ id ⁻¹' {3 / 2}).ncard`. -/
theorem l2_id_counterexample :
    IsJordanDomain (ball (0 : ℂ) 1) ∧ IsJordanDomain (ball (0 : ℂ) 2) ∧
    IsLocalHomeomorphOn (id : ℂ → ℂ) (closedBall (0 : ℂ) 1) ∧
    HarmonicOnNhd (id : ℂ → ℂ) (ball (0 : ℂ) 1) ∧
    MapsTo (id : ℂ → ℂ) (closedBall (0 : ℂ) 1) (ball (0 : ℂ) 2) ∧
    (0 : ℂ) ∈ ball (0 : ℂ) 2 ∧ (3 / 2 : ℂ) ∈ ball (0 : ℂ) 2 ∧
    (ball (0 : ℂ) 1 ∩ (id : ℂ → ℂ) ⁻¹' {0}).ncard = 1 ∧
    (ball (0 : ℂ) 1 ∩ (id : ℂ → ℂ) ⁻¹' {3 / 2}).ncard = 0 := by
  refine ⟨isJordanDomain_ball 0 one_pos, isJordanDomain_ball 0 two_pos,
    (Homeomorph.refl ℂ).isLocalHomeomorph.isLocalHomeomorphOn.mono (subset_univ _),
    fun _ _ ↦ analyticAt_id.harmonicAt, fun z hz ↦ ?_, mem_ball_self two_pos, ?_, ?_, ?_⟩
  · rw [mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.mp hz).trans_lt one_lt_two
  · rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]; norm_num
  · have heq : ball (0 : ℂ) 1 ∩ (id : ℂ → ℂ) ⁻¹' {0} = {0} := by
      ext z; simp
    rw [heq, Set.ncard_singleton]
  · have heq : ball (0 : ℂ) 1 ∩ (id : ℂ → ℂ) ⁻¹' {3 / 2} = ∅ := by
      ext z; simp only [mem_inter_iff, mem_ball_zero_iff, mem_preimage, mem_singleton_iff,
        id_eq, mem_empty_iff_false, iff_false, not_and]
      intro hz h32
      rw [h32, norm_div, Complex.norm_ofNat] at hz
      norm_num at hz
    rw [heq, Set.ncard_empty]

/-- The open rectangle `(-1, 1) × (0, 3π)` in `ℂ`. -/
noncomputable def expStripDom : Set ℂ :=
  {z : ℂ | -1 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im < 3 * Real.pi}

/-- Definitional unfolding of `expStripDom`. -/
theorem expStripDom_def :
    expStripDom = {z : ℂ | -1 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im < 3 * Real.pi} := by rfl

/-- Membership criterion for `expStripDom`. -/
@[simp]
theorem mem_expStripDom_iff {z : ℂ} :
    z ∈ expStripDom ↔ -1 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im < 3 * Real.pi := Iff.rfl

/-- `expStripDom` is a convex Jordan domain. -/
theorem isJordanDomain_expStripDom : IsJordanDomain expStripDom := by
  have hconv : Convex ℝ expStripDom :=
    (convex_halfSpace_gt Complex.reLm.isLinear (-1)).inter
      ((convex_halfSpace_lt Complex.reLm.isLinear 1).inter
        ((convex_halfSpace_gt Complex.imLm.isLinear 0).inter
          (convex_halfSpace_lt Complex.imLm.isLinear (3 * Real.pi))))
  have hopen : IsOpen expStripDom :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hne : expStripDom.Nonempty := ⟨Complex.I, by simp; linarith [Real.two_le_pi]⟩
  have hbdd : Bornology.IsBounded expStripDom := by
    refine (isBounded_ball (x := (0 : ℂ)) (r := 1 + 3 * Real.pi)).subset (fun z hz ↦ ?_)
    rw [mem_ball_zero_iff]
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ < 1 + 3 * Real.pi := add_lt_add (abs_lt.mpr ⟨hz.1, hz.2.1⟩)
        (by rw [abs_of_pos hz.2.2.1]; exact hz.2.2.2)
  exact isJordanDomain_of_convex hconv hopen hne hbdd

/-- `Complex.exp` is a local homeomorphism on `closure expStripDom` (in fact on all of `ℂ`). -/
theorem isLocalHomeomorphOn_exp_closure_expStripDom :
    IsLocalHomeomorphOn Complex.exp (closure expStripDom) := by
  refine (isLocalHomeomorphOn_of_harmonicOnNhd_of_det_ne_zero isOpen_univ
    (fun _ _ ↦ (Complex.differentiable_exp.analyticAt _).harmonicAt) fun z _ ↦ ?_).mono
      (subset_univ _)
  rw [det_fderiv_real_eq_complexJacobian,
    Complex.complexJacobian_of_differentiableAt (Complex.differentiable_exp z),
    Complex.deriv_exp]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (Complex.exp_ne_zero z))

/-- `Complex.exp` maps `closure expStripDom` into `ball (0 : ℂ) (Real.exp 2)`. -/
theorem mapsTo_exp_closure_expStripDom :
    MapsTo Complex.exp (closure expStripDom) (ball (0 : ℂ) (Real.exp 2)) := by
  have hcl_sub : closure expStripDom ⊆ {z : ℂ | z.re ≤ 1} :=
    (IsClosed.closure_subset_iff (isClosed_le Complex.continuous_re continuous_const)).mpr
      fun _ hz ↦ hz.2.1.le
  intro z hz
  rw [mem_ball_zero_iff, Complex.norm_exp]
  exact Real.exp_lt_exp.mpr ((hcl_sub hz).trans_lt one_lt_two)

/-- **Counterexample (b) to literal `Lemma \ref{l2}`**: `Complex.exp` on `expStripDom` into
`ball (0 : ℂ) (Real.exp 2)` is a harmonic local homeomorphism mapping `closure expStripDom` into
`ball 0 (Real.exp 2)`, yet two interior image points `I` and `-1` have distinct fiber
cardinalities `2` and `1`. -/
theorem l2_exp_counterexample :
    IsJordanDomain expStripDom ∧ IsJordanDomain (ball (0 : ℂ) (Real.exp 2)) ∧
    IsLocalHomeomorphOn Complex.exp (closure expStripDom) ∧
    HarmonicOnNhd Complex.exp expStripDom ∧
    MapsTo Complex.exp (closure expStripDom) (ball (0 : ℂ) (Real.exp 2)) ∧
    Complex.I ∈ Complex.exp '' expStripDom ∧
    (-1 : ℂ) ∈ Complex.exp '' expStripDom ∧
    (expStripDom ∩ Complex.exp ⁻¹' {Complex.I}).ncard = 2 ∧
    (expStripDom ∩ Complex.exp ⁻¹' {(-1 : ℂ)}).ncard = 1 := by
  have hI_fib : expStripDom ∩ Complex.exp ⁻¹' {Complex.I} =
      {((Real.pi / 2 : ℝ) : ℂ) * Complex.I, ((5 * Real.pi / 2 : ℝ) : ℂ) * Complex.I} := by
    ext z
    simp only [mem_inter_iff, mem_expStripDom_iff, mem_preimage, mem_singleton_iff, mem_insert_iff]
    constructor
    · rintro ⟨⟨_, _, hz0, hz3⟩, hexp⟩
      rw [← Complex.exp_pi_div_two_mul_I, Complex.exp_eq_exp_iff_exists_int] at hexp
      obtain ⟨k, rfl⟩ := hexp
      have him : (Real.pi / 2 : ℝ) + (k : ℝ) * (2 * Real.pi) =
          (((Real.pi / 2 : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I))).im := by
        simp
      rw [← him] at hz0 hz3
      have h0_lt : (0 : ℝ) < 1 / 2 + 2 * (k : ℝ) := by nlinarith [Real.pi_pos]
      have hlt_3 : 1 / 2 + 2 * (k : ℝ) < 3 := by nlinarith [Real.pi_pos]
      have hk_range : k = 0 ∨ k = 1 := by
        have h1 : (-1 : ℤ) < 4 * k := by
          exact_mod_cast (by linarith : (-1 : ℝ) < 4 * (k : ℝ))
        have h2 : 4 * k < 5 := by
          exact_mod_cast (by linarith : (4 * (k : ℝ)) < 5)
        omega
      rcases hk_range with rfl | rfl
      · left; simp
      · right; push_cast; ring
    · rintro (rfl | rfl)
      · refine ⟨⟨by norm_num, by norm_num, ?_, ?_⟩, ?_⟩
        · simp [Real.pi_pos]
        · simp; linarith [Real.pi_pos]
        · simp [Complex.exp_pi_div_two_mul_I]
      · refine ⟨⟨by norm_num, by norm_num, ?_, ?_⟩, ?_⟩
        · simp [Real.pi_pos]
        · simp; linarith [Real.pi_pos]
        · rw [show ((5 * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
            (Real.pi / 2 : ℂ) * Complex.I + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
            push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          exact Complex.exp_pi_div_two_mul_I
  have hm1_fib : expStripDom ∩ Complex.exp ⁻¹' {(-1 : ℂ)} =
      {((Real.pi : ℝ) : ℂ) * Complex.I} := by
    ext z
    simp only [mem_inter_iff, mem_expStripDom_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, _, hz0, hz3⟩, hexp⟩
      rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at hexp
      obtain ⟨k, rfl⟩ := hexp
      have him : Real.pi + (k : ℝ) * (2 * Real.pi) =
          ((Real.pi : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I)).im := by
        simp
      rw [← him] at hz0 hz3
      have h0_lt : (0 : ℝ) < 1 + 2 * (k : ℝ) := by nlinarith [Real.pi_pos]
      have hlt_3 : 1 + 2 * (k : ℝ) < 3 := by nlinarith [Real.pi_pos]
      have hk0 : k = 0 := by
        have h1 : (-1 : ℤ) < 2 * k := by exact_mod_cast (by linarith : (-1 : ℝ) < 2 * (k : ℝ))
        have h2 : 2 * k < 2 := by exact_mod_cast (by linarith : (2 * (k : ℝ)) < 2)
        omega
      subst hk0; simp
    · rintro rfl
      refine ⟨⟨by norm_num, by norm_num, ?_, ?_⟩, Complex.exp_pi_mul_I⟩
      · simp [Real.pi_pos]
      · simp; linarith [Real.pi_pos]
  have hI_mem : Complex.I ∈ Complex.exp '' expStripDom :=
    ⟨((Real.pi / 2 : ℝ) : ℂ) * Complex.I, by
      have hmem : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I ∈
          expStripDom ∩ Complex.exp ⁻¹' {Complex.I} := by rw [hI_fib]; simp
      exact hmem.1, by simp [Complex.exp_pi_div_two_mul_I]⟩
  have hm1_mem : (-1 : ℂ) ∈ Complex.exp '' expStripDom :=
    ⟨((Real.pi : ℝ) : ℂ) * Complex.I, by
      have hmem : ((Real.pi : ℝ) : ℂ) * Complex.I ∈
          expStripDom ∩ Complex.exp ⁻¹' {(-1 : ℂ)} := by rw [hm1_fib]; simp
      exact hmem.1, Complex.exp_pi_mul_I⟩
  have hpair_ne :
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I ≠ ((5 * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero] at him
    linarith [Real.pi_pos]
  refine ⟨isJordanDomain_expStripDom, isJordanDomain_ball 0 (Real.exp_pos 2),
    isLocalHomeomorphOn_exp_closure_expStripDom,
    fun _ _ ↦ (Complex.differentiable_exp.analyticAt _).harmonicAt,
    mapsTo_exp_closure_expStripDom, hI_mem, hm1_mem, ?_, ?_⟩
  · rw [hI_fib, Set.ncard_pair hpair_ne]
  · rw [hm1_fib, Set.ncard_singleton]

end L2Counterexamples

section Thm1Counterexample

/-- Positively oriented diamond polygon `(1, i, -1, -i)` in `ℂ`. -/
noncomputable def diamondPoly : Polygon ℂ 4 := ⟨![1, Complex.I, -1, -Complex.I]⟩

/-- Definitional unfolding of `diamondPoly`. -/
theorem diamondPoly_def : diamondPoly = ⟨![1, Complex.I, -1, -Complex.I]⟩ := by rfl

@[simp] theorem diamondPoly_zero : diamondPoly 0 = 1 := by simp [diamondPoly_def]
@[simp] theorem diamondPoly_one : diamondPoly 1 = Complex.I := by simp [diamondPoly_def]
@[simp] theorem diamondPoly_two : diamondPoly 2 = -1 := by simp [diamondPoly_def]
@[simp] theorem diamondPoly_three : diamondPoly 3 = -Complex.I := by simp [diamondPoly_def]

/-- Positively oriented non-convex dart polygon `(2, -2 + i, 0, -2 - i)` in `ℂ`. -/
noncomputable def dartPoly : Polygon ℂ 4 := ⟨![2, -2 + Complex.I, 0, -2 - Complex.I]⟩

/-- Definitional unfolding of `dartPoly`. -/
theorem dartPoly_def : dartPoly = ⟨![2, -2 + Complex.I, 0, -2 - Complex.I]⟩ := by rfl

@[simp] theorem dartPoly_zero : dartPoly 0 = 2 := by simp [dartPoly_def]
@[simp] theorem dartPoly_one : dartPoly 1 = -2 + Complex.I := by simp [dartPoly_def]
@[simp] theorem dartPoly_two : dartPoly 2 = 0 := by simp [dartPoly_def]
@[simp] theorem dartPoly_three : dartPoly 3 = -2 - Complex.I := by simp [dartPoly_def]

/-- `diamondPoly` is simple. -/
theorem isSimple_diamondPoly : diamondPoly.IsSimple ℝ := by
  refine ⟨fun i ↦ by fin_cases i <;> simp [finRotate_apply, Complex.ext_iff],
    fun i j x hij hi hj ↦ ?_⟩
  rw [Polygon.edgeSet, affineSegment_eq_segment] at hi hj
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hi
  obtain ⟨u, v, hu, hv, huv, heq⟩ := hj
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  fin_cases i <;> fin_cases j <;> simp [finRotate_apply] at hij hre him
  all_goals first
    | linarith
    | (refine Or.inl ⟨by decide, Complex.ext ?_ ?_⟩ <;> simp <;> linarith)
    | (refine Or.inr ⟨by decide, Complex.ext ?_ ?_⟩ <;> simp <;> linarith)

/-- `diamondPoly` is positively oriented. -/
theorem isPositivelyOriented_diamondPoly : diamondPoly.IsPositivelyOriented := by
  refine (isSimple_diamondPoly.isPositivelyOriented_iff_im_div_pos_at_lexMin (i := 2)
    (fun k ↦ by fin_cases k <;> simp)).mpr ?_
  have hrot : finRotate 4 2 = 3 ∧ (finRotate 4).symm 2 = 1 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  simp [Polygon.inVec_def, Polygon.outVec_def, hrot, Complex.div_im, Complex.normSq_apply]
  norm_num

/-- `dartPoly` is simple. -/
theorem isSimple_dartPoly : dartPoly.IsSimple ℝ := by
  refine ⟨fun i ↦ by fin_cases i <;> simp [finRotate_apply, Complex.ext_iff],
    fun i j x hij hi hj ↦ ?_⟩
  rw [Polygon.edgeSet, affineSegment_eq_segment] at hi hj
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hi
  obtain ⟨u, v, hu, hv, huv, heq⟩ := hj
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  fin_cases i <;> fin_cases j <;> simp [finRotate_apply] at hij hre him
  all_goals first
    | linarith
    | (refine Or.inl ⟨by decide, Complex.ext ?_ ?_⟩ <;> simp <;> linarith)
    | (refine Or.inr ⟨by decide, Complex.ext ?_ ?_⟩ <;> simp <;> linarith)

/-- `dartPoly` is positively oriented. -/
theorem isPositivelyOriented_dartPoly : dartPoly.IsPositivelyOriented := by
  refine (isSimple_dartPoly.isPositivelyOriented_iff_im_div_pos_at_lexMin (i := 3)
    (fun k ↦ by fin_cases k <;> simp)).mpr ?_
  have hrot : finRotate 4 3 = 0 ∧ (finRotate 4).symm 3 = 2 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  simp [Polygon.inVec_def, Polygon.outVec_def, hrot, Complex.div_im, Complex.normSq_apply]
  norm_num

/-- Every negative real number `(-t : ℂ)` (`t > 0`) lies outside `dartPoly.closedRegion`. -/
theorem not_mem_dartPoly_closedRegion_neg_ofReal {t : ℝ} (ht : 0 < t) :
    (-t : ℂ) ∉ dartPoly.closedRegion := by
  let R : Set ℂ := {z : ℂ | z.re < 0 ∧ z.im = 0}
  have hR_disj : Disjoint R (dartPoly.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro z hzR hzb
    obtain ⟨j, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp hzb
    have hre := hzR.1
    have him := hzR.2
    fin_cases j <;>
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, finRotate_apply] at hre him <;>
      linarith [hs.1, hs.2]
  have hR_conv : Convex ℝ R := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | _
      · rw [zero_add] at hab; subst hab; simp [hy.1]
      · nlinarith [hx.1, hy.1, hb]
    · simp [hx.2, hy.2]
  have ht_mem : (-t : ℂ) ∈ R := ⟨by simpa using ht, by simp⟩
  have hR_sub : R ⊆ connectedComponentIn (dartPoly.boundary ℝ)ᶜ (-t : ℂ) :=
    hR_conv.isPreconnected.subset_connectedComponentIn ht_mem (Set.disjoint_left.mp hR_disj)
  have h_unbdd : ¬ Bornology.IsBounded (connectedComponentIn (dartPoly.boundary ℝ)ᶜ (-t : ℂ)) := by
    intro hbdd
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
    have hposC : 0 < max C 0 + 1 := by linarith [le_max_right C 0]
    have hmem : (-(max C 0 + 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) C :=
      hC (hR_sub ⟨by simp, by simp⟩)
    rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hposC.le] at hmem
    linarith [le_max_left C 0]
  rw [Polygon.closedRegion_def, mem_filledHull_iff]
  exact h_unbdd

/-- `dartPoly.closedRegion` is not convex. -/
theorem not_convex_dartPoly_closedRegion : ¬ Convex ℝ dartPoly.closedRegion := by
  intro hconv
  have h1 : (-2 + Complex.I) ∈ dartPoly.closedRegion :=
    dartPoly.boundary_subset_closedRegion (dartPoly_one ▸ dartPoly.apply_mem_boundary ℝ 1)
  have h3 : (-2 - Complex.I) ∈ dartPoly.closedRegion :=
    dartPoly.boundary_subset_closedRegion (dartPoly_three ▸ dartPoly.apply_mem_boundary ℝ 3)
  have hmid : (1 / 2 : ℝ) • (-2 + Complex.I) + (1 / 2 : ℝ) • (-2 - Complex.I) = (-2 : ℂ) := by
    apply Complex.ext <;> simp; norm_num
  have h2 : (-2 : ℂ) ∈ dartPoly.closedRegion := by
    rw [← hmid]
    exact hconv h1 h3 (by norm_num) (by norm_num) (by norm_num)
  exact not_mem_dartPoly_closedRegion_neg_ofReal two_pos h2

private lemma boundary_diamondPoly_abs_sum {z : ℂ} (hz : z ∈ diamondPoly.boundary ℝ) :
    |z.re| + |z.im| = 1 := by
  obtain ⟨j, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp hz
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hr0 : finRotate 4 0 = 1 := by decide
  have hr1 : finRotate 4 1 = 2 := by decide
  have hr2 : finRotate 4 2 = 3 := by decide
  have hr3 : finRotate 4 3 = 0 := by decide
  fin_cases j
  · have hre : (diamondPoly.edgePath ℝ 0 s).re = 1 - s := by
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, hr0]
    have him : (diamondPoly.edgePath ℝ 0 s).im = s := by
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, hr0]
    dsimp; rw [hre, him, abs_of_nonneg (by linarith), abs_of_nonneg hs0]; ring
  · have hre : (diamondPoly.edgePath ℝ 1 s).re = -s := by
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, hr1]
    have him : (diamondPoly.edgePath ℝ 1 s).im = 1 - s := by
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, hr1]
    dsimp; rw [hre, him, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
  · have hre : (diamondPoly.edgePath ℝ 2 s).re = -(1 - s) := by
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, hr2]
    have him : (diamondPoly.edgePath ℝ 2 s).im = -s := by
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, hr2]
    dsimp; rw [hre, him, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  · have hre : (diamondPoly.edgePath ℝ 3 s).re = s := by
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, hr3]
    have him : (diamondPoly.edgePath ℝ 3 s).im = -(1 - s) := by
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, hr3]
    dsimp; rw [hre, him, abs_of_nonneg hs0, abs_of_nonpos (by linarith)]; ring

private lemma Icc_subset_diamondPoly_closedRegion {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (t : ℂ) ∈ diamondPoly.closedRegion := by
  have h0_int : (0 : ℂ) ∈ diamondPoly.interiorRegion := by
    have hev := isPositivelyOriented_diamondPoly.left_eventually_mem_interiorRegion 0 (1 / 2 : ℝ)
      ⟨by norm_num, by norm_num⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hmem⟩ := hev
    let h : ℝ := min (δ / 2) (1 / 4)
    have hh_pos : 0 < h := lt_min (half_pos hδ) (by norm_num)
    have hh_lt : h < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    have hh_mem : diamondPoly.edgePath ℝ 0 (1 / 2 : ℝ) + h • (Complex.I * diamondPoly.outVec 0) ∈
        diamondPoly.interiorRegion := by
      refine hmem ?_ hh_pos
      rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
      exact (min_le_left (δ / 2) (1 / 4)).trans_lt (half_lt_self hδ)
    have hpt_eq : diamondPoly.edgePath ℝ 0 (1 / 2 : ℝ) + h • (Complex.I * diamondPoly.outVec 0) =
        ((1 / 2 - h : ℝ) : ℂ) * (1 + Complex.I) := by
      simp only [Polygon.edgePath, Polygon.outVec_def, AffineMap.lineMap_apply_module,
        show finRotate 4 0 = 1 by decide, diamondPoly_zero, diamondPoly_one, Complex.real_smul]
      apply Complex.ext <;> simp <;> ring
    let seg : Set ℂ := {z : ℂ | ∃ s ∈ Icc (0 : ℝ) (1 / 2 - h), z = (s : ℂ) * (1 + Complex.I)}
    have hseg_eq : seg = (fun s : ℝ ↦ (s : ℂ) * (1 + Complex.I)) '' Icc 0 (1 / 2 - h) := by
      ext z; simp [seg, eq_comm]
    have hseg_pre : IsPreconnected seg := by
      rw [hseg_eq]
      exact (convex_Icc 0 (1 / 2 - h)).isPreconnected.image _
        ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
    have hseg_disj : Disjoint seg (diamondPoly.boundary ℝ) := by
      rw [Set.disjoint_left]
      rintro z ⟨s, hs, rfl⟩ hzb
      have habs := boundary_diamondPoly_abs_sum hzb
      have hre : ((s : ℂ) * (1 + Complex.I)).re = s := by simp
      have him : ((s : ℂ) * (1 + Complex.I)).im = s := by simp
      rw [hre, him, abs_of_nonneg hs.1] at habs
      linarith [hs.2, hh_pos]
    have hfh := hseg_pre.subset_filledHull hseg_disj
      ⟨((1 / 2 - h : ℝ) : ℂ) * (1 + Complex.I),
        ⟨1 / 2 - h, ⟨by linarith, le_rfl⟩, rfl⟩,
        hpt_eq ▸ diamondPoly.interiorRegion_subset_closedRegion hh_mem⟩
    refine Polygon.mem_interiorRegion_iff.mpr
      ⟨hfh ⟨0, ⟨le_rfl, by linarith⟩, by simp⟩, fun hzb ↦ ?_⟩
    have := boundary_diamondPoly_abs_sum hzb
    simp at this
  let segI : Set ℂ := (fun s : ℝ ↦ (s : ℂ)) '' Ioo (-1 : ℝ) 1
  have hsegI_pre : IsPreconnected segI :=
    (convex_Ioo (-1 : ℝ) 1).isPreconnected.image _ Complex.continuous_ofReal.continuousOn
  have hsegI_disj : Disjoint segI (diamondPoly.boundary ℝ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hzb
    have := boundary_diamondPoly_abs_sum hzb
    simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, add_zero] at this
    linarith [abs_lt.mpr hs]
  have hsegI_fh : segI ⊆ diamondPoly.closedRegion := hsegI_pre.subset_filledHull hsegI_disj
    ⟨0, ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩,
      diamondPoly.interiorRegion_subset_closedRegion h0_int⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hlt1
  · exact diamondPoly.boundary_subset_closedRegion
      (by simpa using diamondPoly.apply_mem_boundary ℝ 2)
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
    · exact diamondPoly.boundary_subset_closedRegion
        (by simpa using diamondPoly.apply_mem_boundary ℝ 0)
    · exact hsegI_fh ⟨t, ⟨hlt1, hlt2⟩, rfl⟩

private lemma Ioo_subset_diamondPoly_interiorRegion {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (t : ℂ) ∈ diamondPoly.interiorRegion := by
  refine Polygon.mem_interiorRegion_iff.mpr
    ⟨Icc_subset_diamondPoly_closedRegion (Ioo_subset_Icc_self ht), fun hzb ↦ ?_⟩
  have := boundary_diamondPoly_abs_sum hzb
  simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, add_zero] at this
  linarith [abs_lt.mpr ht]

private lemma harmonicAt_comp_conj {u : ℂ → ℝ} {z : ℂ} (hu : HarmonicAt u (starRingEnd ℂ z)) :
    HarmonicAt (fun w ↦ u (starRingEnd ℂ w)) z := by
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt u) (starRingEnd ℂ z) hu
  obtain ⟨g, hga, hgre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hru
  let gt : ℂ → ℂ := fun w ↦ starRingEnd ℂ (g (starRingEnd ℂ w))
  have hgt_diff : DifferentiableOn ℂ gt (ball z r) := by
    intro w hw
    have hw_conj : starRingEnd ℂ w ∈ ball (starRingEnd ℂ z) r := by
      simpa [mem_ball, dist_eq_norm, ← map_sub, Complex.norm_conj] using hw
    have hg_at := (hga (starRingEnd ℂ w) hw_conj).differentiableAt.hasDerivAt
    have hgt_at : HasDerivAt gt (starRingEnd ℂ (deriv g (starRingEnd ℂ w))) w := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hconj_t : Tendsto (fun t : ℂ ↦ starRingEnd ℂ t) (𝓝[≠] w)
          (𝓝[≠] (starRingEnd ℂ w)) :=
        tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht h ↦
          ht (by simpa using congrArg (starRingEnd ℂ) h)⟩
      have hsl := Complex.continuous_conj.continuousAt.tendsto.comp
        ((hasDerivAt_iff_tendsto_slope.mp hg_at).comp hconj_t)
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp only [Function.comp_apply, gt, slope_def_field, map_div₀, map_sub,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    exact hgt_at.differentiableAt.differentiableWithinAt
  have hgt_ana : AnalyticAt ℂ gt z := hgt_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hev : (fun w ↦ (gt w).re) =ᶠ[𝓝 z] fun w ↦ u (starRingEnd ℂ w) := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    have hw_conj : starRingEnd ℂ w ∈ ball (starRingEnd ℂ z) r := by
      simpa [mem_ball, dist_eq_norm, ← map_sub, Complex.norm_conj] using hw
    simpa [gt] using hgre hw_conj
  exact (harmonicAt_congr_nhds hev).mp hgt_ana.harmonicAt_re

private lemma harmonicAt_comp_mul_I {u : ℂ → ℝ} {z : ℂ} (hu : HarmonicAt u (Complex.I * z)) :
    HarmonicAt (fun w ↦ u (Complex.I * w)) z := by
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt u) (Complex.I * z) hu
  obtain ⟨g, hga, hgre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hru
  have hana : AnalyticAt ℂ (fun w : ℂ ↦ g (Complex.I * w)) z :=
    (hga (Complex.I * z) (mem_ball_self hr)).comp (analyticAt_const.mul analyticAt_id)
  have hev : (fun w ↦ (g (Complex.I * w)).re) =ᶠ[𝓝 z] fun w ↦ u (Complex.I * w) := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    apply hgre
    simpa [mem_ball, dist_eq_norm, ← mul_sub] using hw
  exact (harmonicAt_congr_nhds hev).mp hana.harmonicAt_re

private lemma mem_filledHull_iff_of_continuousLinearEquiv (e : ℂ ≃L[ℝ] ℂ) {K : Set ℂ}
    (hK : e '' K = K) {z : ℂ} :
    e z ∈ filledHull K ↔ z ∈ filledHull K := by
  have he_inv : ∀ w, w ∈ K ↔ e w ∈ K := fun w ↦ by
    refine ⟨fun hw ↦ hK ▸ ⟨w, hw, rfl⟩, fun hew ↦ ?_⟩
    obtain ⟨y, hy, hyw⟩ := hK ▸ hew
    rwa [← e.injective hyw]
  have he_compl : ∀ {S : Set ℂ}, S ⊆ Kᶜ → e '' S ⊆ Kᶜ := by
    intro S hS x hx hmem
    obtain ⟨w, hw, rfl⟩ := hx
    exact hS hw ((he_inv w).mpr hmem)
  have he_symm_compl : ∀ {S : Set ℂ}, S ⊆ Kᶜ → e.symm '' S ⊆ Kᶜ := by
    intro S hS x hx hmem
    obtain ⟨w, hw, rfl⟩ := hx
    exact hS hw (by simpa using (he_inv (e.symm w)).mp hmem)
  have hcomp_eq : e '' connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ (e z) := by
    by_cases hz : z ∈ K
    · have h1 : connectedComponentIn Kᶜ z = ∅ :=
        connectedComponentIn_eq_empty (show z ∉ Kᶜ from not_notMem.mpr hz)
      have h2 : connectedComponentIn Kᶜ (e z) = ∅ :=
        connectedComponentIn_eq_empty (show e z ∉ Kᶜ from not_notMem.mpr ((he_inv z).mp hz))
      simp [h1, h2]
    · have hz' : z ∈ Kᶜ := hz
      have hez' : e z ∈ Kᶜ := fun hmem ↦ hz ((he_inv z).mpr hmem)
      refine Subset.antisymm ?_ ?_
      · exact (isPreconnected_connectedComponentIn.image e
          e.continuous.continuousOn).subset_connectedComponentIn
          ⟨z, mem_connectedComponentIn hz', rfl⟩
          (he_compl (connectedComponentIn_subset Kᶜ z))
      · intro w hw
        have hback : e.symm '' connectedComponentIn Kᶜ (e z) ⊆ connectedComponentIn Kᶜ z := by
          refine (isPreconnected_connectedComponentIn.image e.symm
            e.symm.continuous.continuousOn).subset_connectedComponentIn ?_
            (he_symm_compl (connectedComponentIn_subset Kᶜ (e z)))
          exact ⟨e z, mem_connectedComponentIn hez', e.symm_apply_apply z⟩
        exact ⟨e.symm w, hback ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
  rw [mem_filledHull_iff, mem_filledHull_iff, ← hcomp_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ e.lipschitzWith.isBounded_image h⟩
  have himg : connectedComponentIn Kᶜ z = e.symm '' (e '' connectedComponentIn Kᶜ z) := by
    ext x
    simp only [mem_image, e.symm_apply_apply, exists_exists_and_eq_and]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy⟩
  rw [himg]
  exact e.symm.lipschitzWith.isBounded_image h

private lemma diamondPoly_boundary_image_mul_I :
    (fun z : ℂ ↦ Complex.I * z) '' diamondPoly.boundary ℝ = diamondPoly.boundary ℝ := by
  have hmem : ∀ z ∈ diamondPoly.boundary ℝ, Complex.I * z ∈ diamondPoly.boundary ℝ := by
    intro z hz
    obtain ⟨j, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp hz
    refine Polygon.mem_boundary_iff.mpr ⟨finRotate 4 j, s, hs, ?_⟩
    fin_cases j <;>
      · apply Complex.ext <;>
          simp [Polygon.edgePath, AffineMap.lineMap_apply_module, finRotate_apply,
            Complex.real_smul]
  refine Subset.antisymm (image_subset_iff.mpr hmem) fun w hw ↦ ?_
  refine ⟨-Complex.I * w, ?_, ?_⟩
  · have h1 := hmem w hw
    have h2 := hmem _ h1
    have h3 := hmem _ h2
    have heq : -Complex.I * w = Complex.I * (Complex.I * (Complex.I * w)) := by
      apply Complex.ext <;> simp
    rw [heq]; exact h3
  · apply Complex.ext <;> simp

private lemma diamondPoly_boundary_image_conj :
    (starRingEnd ℂ : ℂ → ℂ) '' diamondPoly.boundary ℝ = diamondPoly.boundary ℝ := by
  have hmem : ∀ z ∈ diamondPoly.boundary ℝ, starRingEnd ℂ z ∈ diamondPoly.boundary ℝ := by
    intro z hz
    obtain ⟨j, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp hz
    fin_cases j
    · refine Polygon.mem_boundary_iff.mpr ⟨3, 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, finRotate_apply, Complex.real_smul]
      ring
    · refine Polygon.mem_boundary_iff.mpr ⟨2, 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, finRotate_apply, Complex.real_smul]
      ring
    · refine Polygon.mem_boundary_iff.mpr ⟨1, 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, finRotate_apply, Complex.real_smul]
      ring
    · refine Polygon.mem_boundary_iff.mpr ⟨0, 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, finRotate_apply, Complex.real_smul]
      ring
  refine Subset.antisymm ?_ fun w hw ↦ ⟨starRingEnd ℂ w, hmem w hw, Complex.conj_conj w⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hx
  exact hmem z hz

private lemma diamondPoly_closedRegion_mul_I {z : ℂ} (hz : z ∈ diamondPoly.closedRegion) :
    Complex.I * z ∈ diamondPoly.closedRegion := by
  let e : ℂ ≃L[ℝ] ℂ :=
    { toLinearEquiv :=
        { toFun := fun w ↦ Complex.I * w
          invFun := fun w ↦ -Complex.I * w
          map_add' := fun a b ↦ mul_add _ _ _
          map_smul' := fun r a ↦ by simp [Complex.real_smul]; ring
          left_inv := fun w ↦ by apply Complex.ext <;> simp
          right_inv := fun w ↦ by apply Complex.ext <;> simp }
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  exact (mem_filledHull_iff_of_continuousLinearEquiv e diamondPoly_boundary_image_mul_I).mpr hz

private lemma diamondPoly_interiorRegion_mul_I {z : ℂ} (hz : z ∈ diamondPoly.interiorRegion) :
    Complex.I * z ∈ diamondPoly.interiorRegion := by
  refine Polygon.mem_interiorRegion_iff.mpr
    ⟨diamondPoly_closedRegion_mul_I (diamondPoly.interiorRegion_subset_closedRegion hz), ?_⟩
  intro hbdry
  have h2 : Complex.I * (Complex.I * z) ∈ diamondPoly.boundary ℝ :=
    diamondPoly_boundary_image_mul_I ▸ ⟨_, hbdry, rfl⟩
  have h3 : Complex.I * (Complex.I * (Complex.I * z)) ∈ diamondPoly.boundary ℝ :=
    diamondPoly_boundary_image_mul_I ▸ ⟨_, h2, rfl⟩
  have h4 : Complex.I * (Complex.I * (Complex.I * (Complex.I * z))) ∈ diamondPoly.boundary ℝ :=
    diamondPoly_boundary_image_mul_I ▸ ⟨_, h3, rfl⟩
  have hid : Complex.I * (Complex.I * (Complex.I * (Complex.I * z))) = z := by
    apply Complex.ext <;> simp
  exact (Polygon.mem_interiorRegion_iff.mp hz).2 (hid ▸ h4)

private lemma diamondPoly_closedRegion_conj {z : ℂ} (hz : z ∈ diamondPoly.closedRegion) :
    starRingEnd ℂ z ∈ diamondPoly.closedRegion := by
  let e : ℂ ≃L[ℝ] ℂ :=
    { toLinearEquiv := Complex.conjAe.toLinearEquiv
      continuous_toFun := Complex.continuous_conj
      continuous_invFun := Complex.continuous_conj }
  exact (mem_filledHull_iff_of_continuousLinearEquiv e diamondPoly_boundary_image_conj).mpr hz

private lemma diamondPoly_interiorRegion_conj {z : ℂ} (hz : z ∈ diamondPoly.interiorRegion) :
    starRingEnd ℂ z ∈ diamondPoly.interiorRegion := by
  refine Polygon.mem_interiorRegion_iff.mpr
    ⟨diamondPoly_closedRegion_conj (diamondPoly.interiorRegion_subset_closedRegion hz), ?_⟩
  intro hbdry
  have hconj : starRingEnd ℂ (starRingEnd ℂ z) ∈ diamondPoly.boundary ℝ :=
    diamondPoly_boundary_image_conj ▸ ⟨_, hbdry, rfl⟩
  rw [Complex.conj_conj] at hconj
  exact (Polygon.mem_interiorRegion_iff.mp hz).2 hconj

/-- **Counterexample to literal `Theorem \ref{thm1}` (missing convexity of target polygon `W`)**:
for the positively oriented diamond `diamondPoly` and positively oriented non-convex dart
`dartPoly`, any harmonic GBC family `ϕ` on `diamondPoly` sends `0` to `-1/2 ∉ dartPoly.closedRegion`
and yields a GBC map `gbcMap dartPoly ϕ` that fails to be injective on
`diamondPoly.interiorRegion`. -/
theorem thm1_counterexample :
    diamondPoly.IsPositivelyOriented ∧ dartPoly.IsPositivelyOriented ∧
    ¬ Convex ℝ dartPoly.closedRegion ∧
    ∃ ϕ : Fin 4 → ℂ → ℝ, IsHarmonicGBCFamily diamondPoly ϕ ∧
      gbcMap dartPoly ϕ 0 = (-1 / 2 : ℂ) ∧
      (-1 / 2 : ℂ) ∉ dartPoly.closedRegion ∧
      ∃ z₁ ∈ diamondPoly.interiorRegion, ∃ z₂ ∈ diamondPoly.interiorRegion,
        z₁ ≠ z₂ ∧ gbcMap dartPoly ϕ z₁ = gbcMap dartPoly ϕ z₂ := by
  obtain ⟨ϕ, hϕ⟩ := exists_isHarmonicGBCFamily isSimple_diamondPoly
  have hrot (i : Fin 4) {z : ℂ} (hz : z ∈ diamondPoly.closedRegion) :
      ϕ ((finRotate 4) i) (Complex.I * z) = ϕ i z := by
    let ψ : Fin 4 → ℂ → ℝ := fun k w ↦ ϕ (finRotate 4 k) (Complex.I * w)
    have hψ : IsHarmonicGBCFamily diamondPoly ψ := by
      refine isHarmonicGBCFamily_iff.mpr ⟨isGBCFamily_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, fun k ↦ ?_⟩
      · intro w hw
        have hsum := hϕ.isGBCFamily.sum_eq_one (diamondPoly_closedRegion_mul_I hw)
        dsimp [ψ]
        rw [Equiv.sum_comp (finRotate 4) fun k ↦ ϕ k (Complex.I * w)]
        exact hsum
      · intro w hw
        have hsum := hϕ.isGBCFamily.sum_smul_eq (diamondPoly_closedRegion_mul_I hw)
        have hvert (k : Fin 4) : diamondPoly (finRotate 4 k) = Complex.I * diamondPoly k := by
          fin_cases k <;> simp [finRotate_apply]
        have hrot_sum :
            ∑ k : Fin 4, ϕ (finRotate 4 k) (Complex.I * w) • diamondPoly (finRotate 4 k) =
              Complex.I * w := by
          simpa using
            (Equiv.sum_comp (finRotate 4) fun k ↦ ϕ k (Complex.I * w) • diamondPoly k).trans hsum
        have hmul :
            Complex.I * ∑ k : Fin 4, ψ k w • diamondPoly k = Complex.I * w := by
          calc Complex.I * ∑ k : Fin 4, ψ k w • diamondPoly k
              = ∑ k : Fin 4, ψ k w • (Complex.I * diamondPoly k) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                simp [Complex.real_smul]; ring
            _ = Complex.I * w := by
              simp only [← hvert]
              exact hrot_sum
        exact mul_left_cancel₀ Complex.I_ne_zero hmul
      · intro k w hw
        exact hϕ.isGBCFamily.nonneg _ (diamondPoly_closedRegion_mul_I hw)
      · intro k j s hs
        have hpath : Complex.I * diamondPoly.edgePath ℝ j s =
            diamondPoly.edgePath ℝ (finRotate 4 j) s := by
          fin_cases j <;>
            · apply Complex.ext <;>
                simp [Polygon.edgePath, AffineMap.lineMap_apply_module, finRotate_apply,
                  Complex.real_smul]
        have hj : Complex.I * diamondPoly j = diamondPoly (finRotate 4 j) := by
          fin_cases j <;> simp [finRotate_apply]
        have hj' : Complex.I * diamondPoly (finRotate 4 j) =
            diamondPoly (finRotate 4 (finRotate 4 j)) := by
          fin_cases j <;> simp [finRotate_apply]
        dsimp [ψ]; rw [hpath, hj, hj']
        exact hϕ.isGBCFamily.edgePath_eq (finRotate 4 k) (finRotate 4 j) hs
      · intro k j
        have hj : Complex.I * diamondPoly j = diamondPoly (finRotate 4 j) := by
          fin_cases j <;> simp [finRotate_apply]
        dsimp [ψ]; rw [hj, hϕ.isGBCFamily.vertex_eq]
        simp
      · refine ⟨?_, ?_⟩
        · exact (hϕ.continuousOn _).comp (continuous_const.mul continuous_id).continuousOn
            fun _ hw ↦ diamondPoly_closedRegion_mul_I hw
        · exact fun w hw ↦ harmonicAt_comp_mul_I (hϕ.harmonicOnNhd _ _
            (diamondPoly_interiorRegion_mul_I hw))
    exact eqOn_of_isHarmonicGBCFamily isSimple_diamondPoly hψ hϕ i hz
  have h0_mem : (0 : ℂ) ∈ diamondPoly.closedRegion := by
    simpa using Icc_subset_diamondPoly_closedRegion (t := 0) ⟨by norm_num, by norm_num⟩
  have h0_eq : ∀ i j : Fin 4, ϕ i 0 = ϕ j 0 := by
    have hstep (i : Fin 4) : ϕ (finRotate 4 i) 0 = ϕ i 0 := by
      simpa using hrot i h0_mem
    have h01 : ϕ 1 0 = ϕ 0 0 := by simpa [finRotate_apply] using hstep 0
    have h12 : ϕ 2 0 = ϕ 1 0 := by simpa [finRotate_apply] using hstep 1
    have h23 : ϕ 3 0 = ϕ 2 0 := by simpa [finRotate_apply] using hstep 2
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk] <;> linarith
  have h0_quarter (i : Fin 4) : ϕ i 0 = 1 / 4 := by
    have hsum := hϕ.isGBCFamily.sum_eq_one h0_mem
    simp only [Fin.sum_univ_four] at hsum
    linarith [h0_eq 0 i, h0_eq 1 i, h0_eq 2 i, h0_eq 3 i]
  have h0_map : gbcMap dartPoly ϕ 0 = (-1 / 2 : ℂ) := by
    rw [gbcMap_apply, Fin.sum_univ_four, h0_quarter 0, h0_quarter 1, h0_quarter 2, h0_quarter 3]
    apply Complex.ext
    · simp [Complex.real_smul]; norm_num
    · simp [Complex.real_smul]
  have hconj_symm {z : ℂ} (hz : z ∈ diamondPoly.closedRegion) :
      ϕ 1 (starRingEnd ℂ z) = ϕ 3 z ∧ ϕ 3 (starRingEnd ℂ z) = ϕ 1 z ∧
      ϕ 0 (starRingEnd ℂ z) = ϕ 0 z ∧ ϕ 2 (starRingEnd ℂ z) = ϕ 2 z := by
    let σFun : Fin 4 → Fin 4 := ![0, 3, 2, 1]
    have hσ_inj : Function.Injective σFun := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp [σFun] at h ⊢
    have hr0 : finRotate 4 0 = 1 := by decide
    have hr1 : finRotate 4 1 = 2 := by decide
    have hr2 : finRotate 4 2 = 3 := by decide
    have hr3 : finRotate 4 3 = 0 := by decide
    let ψ : Fin 4 → ℂ → ℝ := fun k w ↦ ϕ (σFun k) (starRingEnd ℂ w)
    have hψ : IsHarmonicGBCFamily diamondPoly ψ := by
      refine isHarmonicGBCFamily_iff.mpr ⟨isGBCFamily_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, fun k ↦ ?_⟩
      · intro w hw
        have hsum := hϕ.isGBCFamily.sum_eq_one (diamondPoly_closedRegion_conj hw)
        simp only [ψ, Fin.sum_univ_four, σFun, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        rw [Fin.sum_univ_four] at hsum
        linarith
      · intro w hw
        have hsum := hϕ.isGBCFamily.sum_smul_eq (diamondPoly_closedRegion_conj hw)
        have hvert (k : Fin 4) : diamondPoly (σFun k) = starRingEnd ℂ (diamondPoly k) := by
          fin_cases k <;> simp [σFun]
        have hsum' : ∑ k : Fin 4, ϕ (σFun k) (starRingEnd ℂ w) • diamondPoly (σFun k) =
            starRingEnd ℂ w := by
          simp only [Fin.sum_univ_four, σFun, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val] at hsum ⊢
          calc ϕ 0 (starRingEnd ℂ w) • diamondPoly 0 + ϕ 3 (starRingEnd ℂ w) • diamondPoly 3 +
                ϕ 2 (starRingEnd ℂ w) • diamondPoly 2 + ϕ 1 (starRingEnd ℂ w) • diamondPoly 1
              = ϕ 0 (starRingEnd ℂ w) • diamondPoly 0 + ϕ 1 (starRingEnd ℂ w) • diamondPoly 1 +
                ϕ 2 (starRingEnd ℂ w) • diamondPoly 2 + ϕ 3 (starRingEnd ℂ w) • diamondPoly 3 := by
                abel
            _ = starRingEnd ℂ w := hsum
        have hconj_sum := congrArg (starRingEnd ℂ) hsum'
        rw [Complex.conj_conj, map_sum] at hconj_sum
        refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) hconj_sum
        dsimp [ψ]
        simp only [map_mul, Complex.conj_ofReal, hvert k, Complex.conj_conj]
      · intro k w hw
        exact hϕ.isGBCFamily.nonneg _ (diamondPoly_closedRegion_conj hw)
      · intro k j s hs
        fin_cases j
        · have hpath : starRingEnd ℂ (diamondPoly.edgePath ℝ 0 s) =
              diamondPoly.edgePath ℝ 3 (1 - s) := by
            simp [Polygon.edgePath, AffineMap.lineMap_apply_module, hr0, hr3,
              Complex.real_smul]
            ring
          dsimp [ψ]
          rw [hpath, hϕ.isGBCFamily.edgePath_eq (σFun k) 3 ⟨by linarith [hs.2], by linarith [hs.1]⟩]
          simp [hr0, hr3]; ring
        · have hpath : starRingEnd ℂ (diamondPoly.edgePath ℝ 1 s) =
              diamondPoly.edgePath ℝ 2 (1 - s) := by
            simp [Polygon.edgePath, AffineMap.lineMap_apply_module, hr1, hr2,
              Complex.real_smul]
            ring
          dsimp [ψ]
          rw [hpath, hϕ.isGBCFamily.edgePath_eq (σFun k) 2 ⟨by linarith [hs.2], by linarith [hs.1]⟩]
          simp [hr1, hr2]; ring
        · have hpath : starRingEnd ℂ (diamondPoly.edgePath ℝ 2 s) =
              diamondPoly.edgePath ℝ 1 (1 - s) := by
            simp [Polygon.edgePath, AffineMap.lineMap_apply_module, hr1, hr2,
              Complex.real_smul]
            ring
          dsimp [ψ]
          rw [hpath, hϕ.isGBCFamily.edgePath_eq (σFun k) 1 ⟨by linarith [hs.2], by linarith [hs.1]⟩]
          simp [hr1, hr2]; ring
        · have hpath : starRingEnd ℂ (diamondPoly.edgePath ℝ 3 s) =
              diamondPoly.edgePath ℝ 0 (1 - s) := by
            simp [Polygon.edgePath, AffineMap.lineMap_apply_module, hr0, hr3,
              Complex.real_smul]
            ring
          dsimp [ψ]
          rw [hpath, hϕ.isGBCFamily.edgePath_eq (σFun k) 0 ⟨by linarith [hs.2], by linarith [hs.1]⟩]
          simp [hr0, hr3]; ring
      · intro k j
        have hj : starRingEnd ℂ (diamondPoly j) = diamondPoly (σFun j) := by
          fin_cases j <;> simp [σFun]
        dsimp [ψ]; rw [hj, hϕ.isGBCFamily.vertex_eq]
        simp [hσ_inj.eq_iff]
      · refine ⟨?_, ?_⟩
        · exact (hϕ.continuousOn _).comp Complex.continuous_conj.continuousOn
            fun _ hw ↦ diamondPoly_closedRegion_conj hw
        · exact fun w hw ↦ harmonicAt_comp_conj (hϕ.harmonicOnNhd _ _
            (diamondPoly_interiorRegion_conj hw))
    have heq := fun k ↦ eqOn_of_isHarmonicGBCFamily isSimple_diamondPoly hψ hϕ k hz
    exact ⟨heq 3, heq 1, heq 0, heq 2⟩
  let g : ℝ → ℝ := fun t ↦ (gbcMap dartPoly ϕ (t : ℂ)).re
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) := by
    refine Complex.continuous_re.continuousOn.comp ?_ (fun _ _ ↦ mem_univ _)
    exact (continuousOn_gbcMap dartPoly hϕ).comp Complex.continuous_ofReal.continuousOn
      fun t ht ↦ Icc_subset_diamondPoly_closedRegion ht
  have hg_real {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : (gbcMap dartPoly ϕ (t : ℂ)).im = 0 := by
    have hsym := hconj_symm (Icc_subset_diamondPoly_closedRegion ht)
    have hconj_t : starRingEnd ℂ (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
    rw [hconj_t] at hsym
    have h13 : ϕ 1 (t : ℂ) = ϕ 3 (t : ℂ) := hsym.1
    simp [gbcMap_apply, Fin.sum_univ_four, h13]
  have hg_m1 : g (-1) = 0 := by
    have h2 : ((-1 : ℝ) : ℂ) = diamondPoly 2 := by simp
    change (gbcMap dartPoly ϕ ((-1 : ℝ) : ℂ)).re = 0
    rw [h2, gbcMap_vertex dartPoly hϕ.isGBCFamily 2, dartPoly_two, Complex.zero_re]
  have hg_0 : g 0 = -1 / 2 := by
    change (gbcMap dartPoly ϕ ((0 : ℝ) : ℂ)).re = -1 / 2
    rw [Complex.ofReal_zero, h0_map]
    norm_num
  have hg_1 : g 1 = 2 := by
    have h0v : ((1 : ℝ) : ℂ) = diamondPoly 0 := by simp
    change (gbcMap dartPoly ϕ ((1 : ℝ) : ℂ)).re = 2
    rw [h0v, gbcMap_vertex dartPoly hϕ.isGBCFamily 0, dartPoly_zero]
    norm_num
  have hc_mem_left : (-1 / 4 : ℝ) ∈ Icc (g 0) (g (-1)) := by
    rw [hg_0, hg_m1]; constructor <;> norm_num
  have hc_mem_right : (-1 / 4 : ℝ) ∈ Icc (g 0) (g 1) := by
    rw [hg_0, hg_1]; constructor <;> norm_num
  obtain ⟨t₁, ht₁_icc, ht₁_eq⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0)
    (hg_cont.mono (Icc_subset_Icc_right zero_le_one)) hc_mem_left
  obtain ⟨t₂, ht₂_icc, ht₂_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    (hg_cont.mono (Icc_subset_Icc_left (by norm_num : (-1 : ℝ) ≤ 0))) hc_mem_right
  have ht₁_oo : t₁ ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht₁_icc.1 fun h ↦ ?_, lt_of_le_of_lt ht₁_icc.2 zero_lt_one⟩
    rw [← h, hg_m1] at ht₁_eq; norm_num at ht₁_eq
  have ht₂_oo : t₂ ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) ht₂_icc.1,
      lt_of_le_of_ne ht₂_icc.2 fun h ↦ ?_⟩
    rw [h, hg_1] at ht₂_eq; norm_num at ht₂_eq
  have ht₁_ne_0 : t₁ ≠ 0 := fun h ↦ by rw [h, hg_0] at ht₁_eq; norm_num at ht₁_eq
  have ht₂_pos : 0 < t₂ :=
    lt_of_le_of_ne ht₂_icc.1 fun h ↦ by rw [← h, hg_0] at ht₂_eq; norm_num at ht₂_eq
  have ht₁_neg : t₁ < 0 := lt_of_le_of_ne ht₁_icc.2 ht₁_ne_0
  have hne_pt : (t₁ : ℂ) ≠ (t₂ : ℂ) := fun h ↦ by
    have := Complex.ofReal_injective h; linarith
  have heq_pt : gbcMap dartPoly ϕ (t₁ : ℂ) = gbcMap dartPoly ϕ (t₂ : ℂ) := by
    apply Complex.ext
    · exact ht₁_eq.trans ht₂_eq.symm
    · exact (hg_real (Ioo_subset_Icc_self ht₁_oo)).trans
        (hg_real (Ioo_subset_Icc_self ht₂_oo)).symm
  have hnot_mem : (-1 / 2 : ℂ) ∉ dartPoly.closedRegion := by
    simpa [neg_div] using not_mem_dartPoly_closedRegion_neg_ofReal (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨isPositivelyOriented_diamondPoly, isPositivelyOriented_dartPoly,
    not_convex_dartPoly_closedRegion, ϕ, hϕ, h0_map, hnot_mem,
    (t₁ : ℂ), Ioo_subset_diamondPoly_interiorRegion ht₁_oo,
    (t₂ : ℂ), Ioo_subset_diamondPoly_interiorRegion ht₂_oo, hne_pt, heq_pt⟩

end Thm1Counterexample

section KeyConditionCounterexample

/-- **Counterexample map to literal `Theorem \ref{keycondition}`**:
`U(z) = z - z̄ / 2 - z̄^2 / 4` on `closedBall (0 : ℂ) 1`. It is harmonic on `ball (0 : ℂ) 1`,
`C^∞` on `ℂ`, maps `ball (0 : ℂ) 1` diffeomorphically onto a Jordan domain `D`, and has an
orientation-preserving `C¹` boundary parameterization onto `frontier D`, yet `(fderiv ℝ U 1).det
= 0`. -/
noncomputable def keyCondMap (z : ℂ) : ℂ :=
  z - starRingEnd ℂ z / 2 - (starRingEnd ℂ z) ^ 2 / 4

/-- Definitional unfolding of `keyCondMap`. -/
theorem keyCondMap_def (z : ℂ) :
    keyCondMap z = z - starRingEnd ℂ z / 2 - (starRingEnd ℂ z) ^ 2 / 4 := by rfl

/-- `keyCondMap` is harmonic on all of `ℂ`. -/
theorem harmonicOnNhd_keyCondMap : HarmonicOnNhd keyCondMap univ := by
  have heq : keyCondMap =
      fun z : ℂ ↦ z - (starRingEnd ℂ z / 2 + (starRingEnd ℂ z) ^ 2 / 4) := by
    ext z; dsimp [keyCondMap]; ring
  intro z _
  have h1 : HarmonicAt (fun w : ℂ ↦ w) z := analyticAt_id.harmonicAt
  have h2_re : HarmonicAt (fun w : ℂ ↦ (w / 2 + w ^ 2 / 4).re) z :=
    ((analyticAt_id.div analyticAt_const two_ne_zero).add
      ((analyticAt_id.pow 2).div analyticAt_const (by norm_num))).harmonicAt_re
  have h2_im : HarmonicAt (fun w : ℂ ↦ -(w / 2 + w ^ 2 / 4).im) z :=
    ((analyticAt_id.div analyticAt_const two_ne_zero).add
      ((analyticAt_id.pow 2).div analyticAt_const (by norm_num))).harmonicAt_im.neg
  have h2 : HarmonicAt (fun w : ℂ ↦ starRingEnd ℂ w / 2 + (starRingEnd ℂ w) ^ 2 / 4) z := by
    have hre_im : ∀ q : ℂ, starRingEnd ℂ q =
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℂ)) q.re +
        ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I) (-q.im) := fun q ↦ by
      apply Complex.ext <;> simp [Complex.real_smul]
    have hconj_eq : (fun w : ℂ ↦ starRingEnd ℂ w / 2 + (starRingEnd ℂ w) ^ 2 / 4) =
        fun w : ℂ ↦
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℂ)) (w / 2 + w ^ 2 / 4).re +
          ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I) (-(w / 2 + w ^ 2 / 4).im) := by
      ext w
      have hc : starRingEnd ℂ (w / 2 + w ^ 2 / 4) =
          starRingEnd ℂ w / 2 + (starRingEnd ℂ w) ^ 2 / 4 := by
        simp only [map_add, map_div₀, map_pow, map_ofNat]
      rw [← hc, hre_im]
    rw [hconj_eq]
    exact (h2_re.comp_CLM ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℂ))).add
      (h2_im.comp_CLM ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I))
  rw [heq]
  exact h1.sub h2

/-- `keyCondMap` is `C^∞` on all of `ℂ`. -/
theorem contDiff_keyCondMap : ContDiff ℝ ⊤ keyCondMap := by
  have hconj : ContDiff ℝ ⊤ (fun z : ℂ ↦ starRingEnd ℂ z) :=
    Complex.conjCLE.contDiff
  exact (contDiff_id.sub (hconj.div_const 2)).sub ((hconj.pow 2).div_const 4)

/-- Real Fréchet derivative of `keyCondMap` at `z : ℂ`. -/
theorem hasFDerivAt_keyCondMap (z : ℂ) :
    HasFDerivAt keyCondMap
      (ContinuousLinearMap.id ℝ ℂ -
        ((1 / 2 : ℝ) • Complex.conjCLE.toContinuousLinearMap +
          ((starRingEnd ℂ z / 2) • Complex.conjCLE.toContinuousLinearMap))) z := by
  have h1 : HasFDerivAt (fun w : ℂ ↦ w) (ContinuousLinearMap.id ℝ ℂ) z := hasFDerivAt_id z
  have hconj : HasFDerivAt (fun w : ℂ ↦ starRingEnd ℂ w)
      Complex.conjCLE.toContinuousLinearMap z := Complex.conjCLE.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ ↦ starRingEnd ℂ w / 2)
      ((1 / 2 : ℝ) • Complex.conjCLE.toContinuousLinearMap) z := by
    convert hconj.const_smul (1 / 2 : ℝ) using 1
    · ext w; simp [div_eq_mul_inv, Complex.real_smul]; ring
  have hsq : HasFDerivAt (fun w : ℂ ↦ (starRingEnd ℂ w) ^ 2 / 4)
      ((starRingEnd ℂ z / 2) • Complex.conjCLE.toContinuousLinearMap) z := by
    have hp := hconj.pow 2
    have hsm : HasFDerivAt (fun w : ℂ ↦ (1 / 4 : ℝ) • (starRingEnd ℂ w) ^ 2)
        ((1 / 4 : ℝ) • ((2 • (starRingEnd ℂ z ^ (2 - 1))) •
          Complex.conjCLE.toContinuousLinearMap)) z :=
      hp.const_smul (1 / 4 : ℝ)
    convert hsm using 1
    · ext w; simp [div_eq_mul_inv, Complex.real_smul]; ring
    · ext v; simp [Complex.real_smul, smul_eq_mul]; ring
  have hsub := (h1.sub h2).sub hsq
  convert hsub using 1
  · ext v; rfl
  · ext v; simp [sub_sub]

/-- Real Jacobian determinant of `keyCondMap` equals `1 - ‖1 + z‖ ^ 2 / 4`. -/
theorem det_fderiv_keyCondMap (z : ℂ) :
    (fderiv ℝ keyCondMap z).det = 1 - ‖1 + z‖ ^ 2 / 4 := by
  rw [det_fderiv_real_eq_complexJacobian, Complex.complexJacobian_apply]
  have hf : fderiv ℝ keyCondMap z =
      ContinuousLinearMap.id ℝ ℂ -
        ((1 / 2 : ℝ) • Complex.conjCLE.toContinuousLinearMap +
          ((starRingEnd ℂ z / 2) • Complex.conjCLE.toContinuousLinearMap)) :=
    (hasFDerivAt_keyCondMap z).fderiv
  have h_pw : Complex.planarWirtingerDeriv keyCondMap z = 1 := by
    rw [Complex.planarWirtingerDeriv_eq_fderiv, hf]
    apply Complex.ext
    · simp [Complex.real_smul]; ring
    · simp [Complex.real_smul]
  have h_pwb : Complex.planarWirtingerDerivBar keyCondMap z = -(1 + starRingEnd ℂ z) / 2 := by
    rw [Complex.planarWirtingerDerivBar_eq_fderiv, hf]
    apply Complex.ext
    · simp [Complex.real_smul]; ring
    · simp [Complex.real_smul]; ring
  rw [h_pw, h_pwb, norm_one, one_pow, norm_div, norm_neg, Complex.norm_ofNat]
  have hconj_norm : ‖1 + starRingEnd ℂ z‖ = ‖1 + z‖ := by
    have h1 : 1 + starRingEnd ℂ z = starRingEnd ℂ (1 + z) := by simp
    rw [h1, Complex.norm_conj]
  rw [hconj_norm]; ring

/-- `keyCondMap` is injective on `closedBall (0 : ℂ) 1`. -/
theorem injOn_keyCondMap_closedBall : InjOn keyCondMap (closedBall (0 : ℂ) 1) := by
  intro z₁ hz₁ z₂ hz₂ hEq
  by_contra hne
  have hdiff_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub :
      (z₁ - z₂) - starRingEnd ℂ (z₁ - z₂) * (2 + starRingEnd ℂ z₁ + starRingEnd ℂ z₂) / 4 = 0 := by
    have h0 := sub_eq_zero.mpr hEq
    dsimp [keyCondMap] at h0
    rw [← h0]
    simp only [map_sub]
    ring
  have heq_mul : z₁ - z₂ =
      starRingEnd ℂ (z₁ - z₂) * (2 + starRingEnd ℂ z₁ + starRingEnd ℂ z₂) / 4 :=
    sub_eq_zero.mp hsub
  have hnorm_eq := congrArg norm heq_mul
  rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_ofNat] at hnorm_eq
  have hnorm_ge : ‖2 + starRingEnd ℂ z₁ + starRingEnd ℂ z₂‖ = 4 := by
    have hpos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr hdiff_ne
    nlinarith
  have hz1_le : ‖starRingEnd ℂ z₁‖ ≤ 1 := by
    rw [Complex.norm_conj]; exact mem_closedBall_zero_iff.mp hz₁
  have hz2_le : ‖starRingEnd ℂ z₂‖ ≤ 1 := by
    rw [Complex.norm_conj]; exact mem_closedBall_zero_iff.mp hz₂
  have hsum_le :
      ‖2 + starRingEnd ℂ z₁ + starRingEnd ℂ z₂‖ ≤
        ‖(2 : ℂ)‖ + ‖starRingEnd ℂ z₁‖ + ‖starRingEnd ℂ z₂‖ := by
    calc ‖2 + starRingEnd ℂ z₁ + starRingEnd ℂ z₂‖
        ≤ ‖2 + starRingEnd ℂ z₁‖ + ‖starRingEnd ℂ z₂‖ := norm_add_le _ _
      _ ≤ (‖(2 : ℂ)‖ + ‖starRingEnd ℂ z₁‖) + ‖starRingEnd ℂ z₂‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = ‖(2 : ℂ)‖ + ‖starRingEnd ℂ z₁‖ + ‖starRingEnd ℂ z₂‖ := rfl
  have h2norm : ‖(2 : ℂ)‖ = 2 := Complex.norm_ofNat 2
  have htri1 : ‖(2 : ℂ) + starRingEnd ℂ z₁‖ + ‖starRingEnd ℂ z₂‖ ≤ 4 := by
    linarith [norm_add_le (2 : ℂ) (starRingEnd ℂ z₁), hz1_le, hz2_le, h2norm]
  have hz1_one : ‖starRingEnd ℂ z₁‖ = 1 := by
    have : ‖2 + starRingEnd ℂ z₁‖ ≤ 2 + ‖starRingEnd ℂ z₁‖ := by
      simpa [h2norm] using norm_add_le (2 : ℂ) (starRingEnd ℂ z₁)
    nlinarith
  have hz2_one : ‖starRingEnd ℂ z₂‖ = 1 := by
    rw [h2norm] at hsum_le; linarith
  have hsr1 : SameRay ℝ (2 : ℂ) (starRingEnd ℂ z₁) := by
    refine sameRay_iff_norm_add.mpr ?_
    have : ‖(2 : ℂ) + starRingEnd ℂ z₁‖ ≤ 2 + ‖starRingEnd ℂ z₁‖ := by
      simpa [h2norm] using norm_add_le (2 : ℂ) (starRingEnd ℂ z₁)
    have hge1 : 4 - ‖starRingEnd ℂ z₂‖ ≤ ‖2 + starRingEnd ℂ z₁‖ := by
      linarith [norm_add_le (2 + starRingEnd ℂ z₁) (starRingEnd ℂ z₂), hnorm_ge]
    rw [h2norm]; linarith
  have hsr2 : SameRay ℝ (2 + starRingEnd ℂ z₁) (starRingEnd ℂ z₂) := by
    refine sameRay_iff_norm_add.mpr ?_
    have hge1 : ‖2 + starRingEnd ℂ z₁‖ ≤ 4 - ‖starRingEnd ℂ z₂‖ := by linarith [htri1]
    have hge2 : 4 ≤ ‖2 + starRingEnd ℂ z₁‖ + ‖starRingEnd ℂ z₂‖ :=
      hnorm_ge.symm.le.trans (norm_add_le _ _)
    linarith
  obtain ⟨r₁, hr₁_nn, hr₁⟩ := hsr1.exists_nonneg_left (by norm_num : (2 : ℂ) ≠ 0)
  have hz1_eq1 : starRingEnd ℂ z₁ = 1 := by
    have hnorm : ‖r₁ • (2 : ℂ)‖ = 1 := by rw [hr₁, hz1_one]
    rw [norm_smul, Real.norm_of_nonneg hr₁_nn, h2norm] at hnorm
    have hr1_val : r₁ = 1 / 2 := by linarith
    rw [hr1_val] at hr₁
    norm_num [Complex.real_smul] at hr₁
    exact hr₁.symm
  have h3ne : (2 : ℂ) + starRingEnd ℂ z₁ ≠ 0 := by rw [hz1_eq1]; norm_num
  obtain ⟨r₂, hr₂_nn, hr₂⟩ := hsr2.exists_nonneg_left h3ne
  have hz2_eq1 : starRingEnd ℂ z₂ = 1 := by
    rw [hz1_eq1, show (2 : ℂ) + 1 = (3 : ℝ) • (1 : ℂ) by norm_num] at hr₂
    have hnorm : ‖r₂ • ((3 : ℝ) • (1 : ℂ))‖ = 1 := by rw [hr₂, hz2_one]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr₂_nn, Real.norm_of_nonneg (by norm_num),
      norm_one, mul_one] at hnorm
    have hr2_val : r₂ = 1 / 3 := by linarith
    rw [hr2_val, smul_smul] at hr₂
    norm_num at hr₂
    exact hr₂.symm
  have hz1_val : z₁ = 1 := by simpa using congrArg (starRingEnd ℂ) hz1_eq1
  have hz2_val : z₂ = 1 := by simpa using congrArg (starRingEnd ℂ) hz2_eq1
  exact hne (hz1_val.trans hz2_val.symm)

/-- **Counterexample to literal `Theorem \ref{keycondition}`**: `keyCondMap` on `ball (0 : ℂ) 1`
onto `D := keyCondMap '' ball (0 : ℂ) 1` satisfies every diffeomorphism/harmonicity/orientation
hypothesis of `Theorem \ref{keycondition}`, yet `(fderiv ℝ keyCondMap 1).det = 0` at `1 ∈
sphere (0 : ℂ) 1`. -/
theorem keycondition_counterexample :
    let D : Set ℂ := keyCondMap '' ball (0 : ℂ) 1
    IsJordanDomain D ∧
    HarmonicOnNhd keyCondMap (ball (0 : ℂ) 1) ∧
    ContDiffOn ℝ ⊤ keyCondMap (closedBall (0 : ℂ) 1) ∧
    IsC1OrientationPreservingBoundary D keyCondMap ∧
    BijOn keyCondMap (closedBall (0 : ℂ) 1) (closure D) ∧
    BijOn keyCondMap (ball (0 : ℂ) 1) D ∧
    ContDiffOn ℝ ⊤ (Function.invFunOn keyCondMap (ball (0 : ℂ) 1)) D ∧
    (1 : ℂ) ∈ sphere (0 : ℂ) 1 ∧
    (fderiv ℝ keyCondMap 1).det = 0 := by
  intro D
  have hharm : HarmonicOnNhd keyCondMap (ball (0 : ℂ) 1) :=
    harmonicOnNhd_keyCondMap.mono (subset_univ _)
  have hcd_cb : ContDiffOn ℝ ⊤ keyCondMap (closedBall (0 : ℂ) 1) :=
    contDiff_keyCondMap.contDiffOn
  have hcont_cb : ContinuousOn keyCondMap (closedBall (0 : ℂ) 1) := hcd_cb.continuousOn
  have hinj_cb : InjOn keyCondMap (closedBall (0 : ℂ) 1) := injOn_keyCondMap_closedBall
  have hdet_ball : ∀ z ∈ ball (0 : ℂ) 1, (fderiv ℝ keyCondMap z).det ≠ 0 := by
    intro z hz
    rw [det_fderiv_keyCondMap]
    have hlt : ‖1 + z‖ < 2 := calc
      ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ < 1 + 1 := by rw [norm_one]; linarith [mem_ball_zero_iff.mp hz]
      _ = 2 := by norm_num
    have hsq : ‖1 + z‖ ^ 2 < 4 := by nlinarith [norm_nonneg (1 + z)]
    linarith
  have hcl_eq : closure D = keyCondMap '' closedBall (0 : ℂ) 1 := by
    have himg_comp : IsCompact (keyCondMap '' closedBall (0 : ℂ) 1) :=
      (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hcont_cb
    refine Subset.antisymm
      (himg_comp.isClosed.closure_subset_iff.mpr (image_mono ball_subset_closedBall)) ?_
    have hcont_cl : ContinuousOn keyCondMap (closure (ball (0 : ℂ) 1)) :=
      (closure_ball (0 : ℂ) one_ne_zero).symm ▸ hcont_cb
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact hcont_cl.image_closure
  have hopenD : IsOpen D :=
    (contDiffOn_top_invFunOn_of_harmonicOnNhd isOpen_ball hharm hdet_ball
      (hinj_cb.mono ball_subset_closedBall)).1
  have hfr_eq : frontier D = keyCondMap '' sphere (0 : ℂ) 1 := by
    rw [hopenD.frontier_eq, hcl_eq]
    ext w
    simp only [Set.mem_sdiff, mem_image]
    constructor
    · rintro ⟨⟨z, hzcb, rfl⟩, hnotD⟩
      refine ⟨z, ?_, rfl⟩
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hzcb) with hlt | heq
      · exact False.elim (hnotD ⟨z, mem_ball_zero_iff.mpr hlt, rfl⟩)
      · exact mem_sphere_zero_iff_norm.mpr heq
    · rintro ⟨z, hzs, rfl⟩
      refine ⟨⟨z, sphere_subset_closedBall hzs, rfl⟩, ?_⟩
      rintro ⟨x, hxb, hEq⟩
      have hxz : x = z := hinj_cb (ball_subset_closedBall hxb) (sphere_subset_closedBall hzs) hEq
      subst hxz
      linarith [mem_ball_zero_iff.mp hxb, mem_sphere_zero_iff_norm.mp hzs]
  have hJ_fr : IsJordanCurve (frontier D) := by
    rw [hfr_eq]
    exact (isJordanCurve_sphere (0 : ℂ) one_pos).image (hcont_cb.mono sphere_subset_closedBall)
      (hinj_cb.mono sphere_subset_closedBall)
  have hD_conn : IsConnected D :=
    (IsConnected.image ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
      keyCondMap (hcont_cb.mono ball_subset_closedBall))
  have hD_bdd : Bornology.IsBounded D :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hcont_cb).isBounded.subset
      (image_mono ball_subset_closedBall)
  have hDJ : IsJordanDomain D := ⟨hopenD, hD_conn, hD_bdd, hJ_fr⟩
  have hbij_fr : BijOn keyCondMap (frontier (ball (0 : ℂ) 1)) (frontier D) := by
    rw [frontier_ball (0 : ℂ) one_ne_zero, hfr_eq]
    exact ⟨mapsTo_image _ _, hinj_cb.mono sphere_subset_closedBall, Subset.rfl⟩
  have horient : IsOrientationPreservingOnBoundary (ball (0 : ℂ) 1) D keyCondMap := by
    have hV : IsJordanDomain (ball (0 : ℂ) 1) := isJordanDomain_ball 0 one_pos
    let eV : closedBall (0 : ℂ) 1 ≃ₜ closure (ball (0 : ℂ) 1) :=
      Homeomorph.setCongr (closure_ball (0 : ℂ) one_ne_zero).symm
    have heV : ∀ z : closedBall (0 : ℂ) 1, (eV z : ℂ) = id (z : ℂ) := fun _ ↦ rfl
    have h0D : (0 : ℂ) ∈ D := ⟨0, mem_ball_self one_pos, by simp [keyCondMap]⟩
    refine isOrientationPreservingOnBoundary_of_circleHomeomorph hV hDJ
      ((closure_ball (0 : ℂ) one_ne_zero).symm ▸ hcont_cb) hbij_fr
      (boundaryHomeomorphOfCaratheodory hV (bijOn_id _) eV heV) (mem_ball_self one_pos) h0D ?_
    have hdeg_id :
        (dirCircleMap (frontierLoop (boundaryHomeomorphOfCaratheodory hV (bijOn_id _) eV heV))
          0 (frontierLoop_ne_of_mem hV (mem_ball_self one_pos) _)).circleDegree = 1 :=
      circleDegree_dirLoop_caratheodory_eq_one hV differentiableOn_id (bijOn_id _) eV heV
        (mem_ball_self one_pos)
    rw [hdeg_id]
    let bV := boundaryHomeomorphOfCaratheodory hV (bijOn_id _) eV heV
    let bF := frontierHomeomorphOfBijOn hV
      ((closure_ball (0 : ℂ) one_ne_zero).symm ▸ hcont_cb) hbij_fr
    let loopD := dirCircleMap (frontierLoop (bV.trans bF)) 0 (frontierLoop_ne_of_mem hDJ h0D _)
    rw [ContinuousMap.circleDegree_def]
    have hdeg := Circle.degree_eq_of_norm_sub_lt
      (Circle.expLoop.map loopD.continuous) Circle.expLoop
      (z := fun t ↦ keyCondMap (Circle.expLoop t : ℂ))
      (w := fun t ↦ (Circle.expLoop t : ℂ))
      (fun t ↦ by
        change (loopD (Circle.expLoop t) : ℂ) = _
        rw [coe_dirCircleMap_apply, frontierLoop_apply, Homeomorph.trans_apply,
          coe_frontierHomeomorphOfBijOn_apply, coe_boundaryHomeomorphOfCaratheodory_apply,
          id_eq, sub_zero])
      (fun t ↦ by rw [Circle.norm_coe, Complex.ofReal_one, div_one])
      (fun t ↦ by
        let u : ℂ := Circle.expLoop t
        have hu1 : ‖u‖ = 1 := Circle.norm_coe _
        have hsub : keyCondMap u - u = -starRingEnd ℂ u / 2 - (starRingEnd ℂ u) ^ 2 / 4 := by
          dsimp [keyCondMap]; ring
        rw [hsub, hu1]
        calc ‖-starRingEnd ℂ u / 2 - (starRingEnd ℂ u) ^ 2 / 4‖
            ≤ ‖-starRingEnd ℂ u / 2‖ + ‖(starRingEnd ℂ u) ^ 2 / 4‖ := norm_sub_le _ _
          _ = 1 / 2 + 1 / 4 := by
            rw [norm_div, norm_neg, Complex.norm_conj, hu1, Complex.norm_ofNat, norm_div,
              norm_pow, Complex.norm_conj, hu1, one_pow, Complex.norm_ofNat]
          _ < 1 := by norm_num)
    rw [hdeg, Circle.degree_expLoop]
  have htan : ∀ u : Circle,
      fderivWithin ℝ keyCondMap (closedBall (0 : ℂ) 1) (u : ℂ) (Complex.I * (u : ℂ)) ≠ 0 := by
    intro u h0
    let z : ℂ := (u : ℂ)
    have hz_norm : ‖z‖ = 1 := Circle.norm_coe u
    have hdiff : DifferentiableAt ℝ keyCondMap z :=
      (contDiff_keyCondMap.contDiffAt).differentiableAt (by simp)
    change fderivWithin ℝ keyCondMap (closedBall (0 : ℂ) 1) z (Complex.I * z) = 0 at h0
    rw [fderivWithin_closedBall_eq_fderiv (sphere_subset_closedBall u.2) hdiff,
      (hasFDerivAt_keyCondMap z).fderiv] at h0
    have h0' :
        Complex.I * z -
          ((1 / 2 : ℂ) * starRingEnd ℂ (Complex.I * z) +
            (starRingEnd ℂ z / 2) * starRingEnd ℂ (Complex.I * z)) = 0 := by
      simpa [Complex.real_smul, smul_eq_mul] using h0
    have hconj_I : ‖starRingEnd ℂ (Complex.I * z)‖ = 1 := by
      rw [Complex.norm_conj, norm_mul, Complex.norm_I, hz_norm, mul_one]
    have heq_I : Complex.I * z =
        starRingEnd ℂ (Complex.I * z) * (1 + starRingEnd ℂ z) / 2 := by
      have : Complex.I * z -
          starRingEnd ℂ (Complex.I * z) * (1 + starRingEnd ℂ z) / 2 = 0 := by
        rw [← h0']; ring
      exact sub_eq_zero.mp this
    have hnorm := congrArg norm heq_I
    rw [norm_div, norm_mul, norm_mul, hconj_I, one_mul, Complex.norm_I, hz_norm, one_mul,
      Complex.norm_ofNat] at hnorm
    have hnorm2 : ‖1 + starRingEnd ℂ z‖ = 2 := by linarith
    have hsr : SameRay ℝ (1 : ℂ) (starRingEnd ℂ z) := by
      refine sameRay_iff_norm_add.mpr ?_
      have : ‖(1 : ℂ)‖ + ‖starRingEnd ℂ z‖ = 2 := by
        rw [norm_one, Complex.norm_conj, hz_norm]; norm_num
      linarith [hnorm2]
    obtain ⟨r, hr_nn, hr⟩ := hsr.exists_nonneg_left (by norm_num : (1 : ℂ) ≠ 0)
    have hnr : r = 1 := by
      have : ‖r • (1 : ℂ)‖ = 1 := by rw [hr, Complex.norm_conj, hz_norm]
      simpa [norm_smul, Real.norm_of_nonneg hr_nn] using this
    have hz_eq : z = 1 := by
      have hc : starRingEnd ℂ z = 1 := by simpa [hnr] using hr.symm
      simpa using congrArg (starRingEnd ℂ) hc
    rw [hz_eq] at h0'
    have him := congrArg Complex.im h0'
    simp at him
    norm_num at him
  have hB : IsC1OrientationPreservingBoundary D keyCondMap :=
    isC1OrientationPreservingBoundary_iff.mpr ⟨hDJ, hcd_cb.of_le le_top, horient, htan⟩
  have hbij_cb : BijOn keyCondMap (closedBall (0 : ℂ) 1) (closure D) := by
    rw [hcl_eq]
    exact ⟨mapsTo_image _ _, hinj_cb, Subset.rfl⟩
  have hbij_ball : BijOn keyCondMap (ball (0 : ℂ) 1) D :=
    ⟨mapsTo_image _ _, hinj_cb.mono ball_subset_closedBall, Subset.rfl⟩
  have hinv : ContDiffOn ℝ ⊤ (Function.invFunOn keyCondMap (ball (0 : ℂ) 1)) D :=
    (contDiffOn_top_invFunOn_of_harmonicOnNhd isOpen_ball hharm hdet_ball
      (hinj_cb.mono ball_subset_closedBall)).2
  have hdet1 : (fderiv ℝ keyCondMap 1).det = 0 := by
    rw [det_fderiv_keyCondMap]; norm_num
  exact ⟨hDJ, hharm, hcd_cb, hB, hbij_cb, hbij_ball, hinv, by simp, hdet1⟩

end KeyConditionCounterexample

end Papers.arxiv_2204_09769
