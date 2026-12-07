module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "An approximation problem in
   the space of bounded operators", arXiv:2203.10266, https://arxiv.org/abs/2203.10266. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.L1Predual.Basic
public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import PaperLib.Analysis.NormedSpace.MultiSmooth
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import PaperLib.Analysis.Normed.L1Predual.Lindenstrauss
import PaperLib.Analysis.Normed.BanachLattice.BandProjection
import PaperLib.Analysis.Normed.BanachLattice.Duality
import PaperLib.Analysis.Normed.BanachLattice.Kakutani
import PaperLib.Analysis.Normed.BanachLattice.OrderedDual
import PaperLib.Analysis.PolyhedralBanach.SequenceBall
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The $L^1$-Property, Biduals of $L^1$-Preduals and Abstract $L_1$-Spaces, and $\ell_1^n$ Operators

This module formalizes the $L^1$-property, bidual $L^1$-predual and abstract $L_1$-space dual
characterizations, and the $\ell_1^n$ multi-smoothness and separation lemmas for Arpita Mal,
*An approximation problem in the space of bounded operators*:

## Main declarations

- `HasL1Property`: every finite pairwise non-antipodal subset of extreme points of the closed unit
  ball is linearly independent, together with `hasL1Property_iff_fintype`,
  `HasL1Property.nontrivial`, and `hasL1Property_iff_of_linearIsometryEquiv`.
- `hasL1Property_of_hasALNorm`, `hasL1Property_lp_one`, and
  `hasL1Property_strongDual_of_isL1Predual`: abstract $L_1$-spaces (`HasALNorm`), $L^1(\mu)$ spaces
  (`MeasureTheory.Lp ℝ 1 μ`), and duals `StrongDual ℝ Z` of nontrivial $L^1$-preduals `Z`, proved
  under standard Lean axioms via solid-norm extreme-point atomicity and disjointness.
- `hasL1Property_bidual_strongDual_of_isL1Predual` and `hasL1Property_bidual_of_hasALNorm`: bidual
  $L^1$-property for duals of $L^1$-preduals
  (`PaperLib.Analysis.Normed.L1Predual.IsL1Predual.doubleDual` via Lindenstrauss's equivalence) and
  for nontrivial abstract $L_1$-spaces (under standard Lean axioms via `BanachLattice.kakutaniEquiv`
  and `OrderedDual.instHasALNorm`).
- `exists_strongDual_apply_eq_one_and_forall_ne_eq_zero`, `isFiniteMultiSmooth_of_piLp_one`, and
  `normAttainmentSet_inter_extremePoints_piLp_one`: linear-independence functional separation,
  $\ell_1^n$ operator finite-order multi-smoothness, and extreme norm-attainment classification.

## Source correspondence

Read against `main.tex` (`arXiv:2203.10266v1`):
* Definition 2.5 (`main.tex:238-241`): `HasL1Property`, `hasL1Property_of_hasALNorm`,
  `hasL1Property_lp_one`, `hasL1Property_strongDual_of_isL1Predual`.
* Remark 2.7 (`main.tex:250-252`): `hasL1Property_bidual_strongDual_of_isL1Predual`,
  `hasL1Property_bidual_of_hasALNorm`.
* $\ell_1^n$ multi-smoothness and extreme norm-attainment prerequisites (`main.tex:270, 297-304`):
  `exists_strongDual_apply_eq_one_and_forall_ne_eq_zero`, `isFiniteMultiSmooth_of_piLp_one`,
  `normAttainmentSet_inter_extremePoints_piLp_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_10266

/-! ### The $L^1$-property -/

section HasL1PropertyDef

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

variable (X) in
/-- A real seminormed space `X` satisfies the **$L^1$-property** if every finite collection of
extreme points of the closed unit ball `Metric.closedBall (0 : X) 1` containing no pair of equal or
antipodal vectors is linearly independent over `ℝ`. -/
def HasL1Property : Prop :=
  ∀ (n : ℕ) (v : Fin n → X),
    (∀ i, v i ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) →
    (∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ -v j) →
    LinearIndependent ℝ v

variable (X) in
/-- Definitional equality for `HasL1Property`. -/
theorem hasL1Property_def :
    HasL1Property X =
      (∀ (n : ℕ) (v : Fin n → X),
        (∀ i, v i ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) →
        (∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ -v j) →
        LinearIndependent ℝ v) := by
  rfl

/-- Unfolding characterization of `HasL1Property`. -/
@[simp, grind =]
theorem hasL1Property_iff :
    HasL1Property X ↔
      ∀ (n : ℕ) (v : Fin n → X),
        (∀ i, v i ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) →
        (∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ -v j) →
        LinearIndependent ℝ v := by
  rfl

/-- Finite-type indexed characterization of `HasL1Property`. -/
theorem hasL1Property_iff_fintype :
    HasL1Property X ↔
      ∀ (ι : Type*) [Fintype ι] (v : ι → X),
        (∀ i, v i ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) →
        (∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ -v j) →
        LinearIndependent ℝ v := by
  constructor
  · intro hX ι _ v hv_ext hv_neq
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    have hli : LinearIndependent ℝ (v ∘ e.symm) := by
      refine (hasL1Property_iff.mp hX) (Fintype.card ι) (v ∘ e.symm)
        (fun i ↦ hv_ext (e.symm i)) fun i j hij ↦ ?_
      exact hv_neq (e.symm i) (e.symm j) (fun h ↦ hij (e.symm.injective h))
    have hv_eq : v = (v ∘ e.symm) ∘ e := by
      ext i
      simp
    rw [hv_eq]
    exact hli.comp e e.injective
  · intro hfin
    rw [hasL1Property_iff]
    intro n v hv_ext hv_neq
    let e : ULift (Fin n) ≃ Fin n := Equiv.ulift
    have hli : LinearIndependent ℝ (v ∘ e) := by
      refine hfin (ULift (Fin n)) (v ∘ e) (fun i ↦ hv_ext (e i)) fun i j hij ↦ ?_
      exact hv_neq (e i) (e j) (fun h ↦ hij (e.injective h))
    have hv_eq : v = (v ∘ e) ∘ e.symm := by
      ext i
      simp
    rw [hv_eq]
    exact hli.comp e.symm e.symm.injective

/-- Every space satisfying the $L^1$-property is nontrivial (since `{0}` has `0` as an extreme
point of its closed unit ball, violating linear independence for `n = 1`). -/
theorem HasL1Property.nontrivial (hX : HasL1Property X) : Nontrivial X := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have hball : Metric.closedBall (0 : X) 1 = {0} := by
    ext x
    simp [Subsingleton.elim x 0]
  have h0_ext : (0 : X) ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
    rw [hball, extremePoints_singleton]
    rfl
  have hli : LinearIndependent ℝ (fun _ : Fin 1 ↦ (0 : X)) :=
    (hasL1Property_iff.mp hX) 1 (fun _ ↦ 0) (fun _ ↦ h0_ext) (fun i j hij ↦ absurd
      (Subsingleton.elim i j) hij)
  exact hli.ne_zero 0 rfl

end HasL1PropertyDef

section HasL1PropertyEquiv

private lemma mem_extremePoints_closedBall_map {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) {x : X} (hx : x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) :
    e x ∈ (Metric.closedBall (0 : Y) 1).extremePoints ℝ := by
  have hx_ball : e x ∈ Metric.closedBall (0 : Y) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right, e.norm_map] using hx.1
  refine mem_extremePoints_iff_left.mpr ⟨hx_ball, fun u hu v hv huv ↦ ?_⟩
  have hu' : e.symm u ∈ Metric.closedBall (0 : X) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right, e.symm.norm_map] using hu
  have hv' : e.symm v ∈ Metric.closedBall (0 : X) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right, e.symm.norm_map] using hv
  have hseg : x ∈ openSegment ℝ (e.symm u) (e.symm v) := by
    rcases huv with ⟨a, b, ha, hb, hab, hcomb⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    have hmap := congrArg e.symm hcomb
    simpa [map_add, map_smul] using hmap
  have hux := (mem_extremePoints_iff_left.mp hx).2 (e.symm u) hu' (e.symm v) hv' hseg
  simpa using congrArg e hux

private lemma hasL1Property_of_linearIsometryEquiv {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) (hY : HasL1Property Y) : HasL1Property X := by
  intro n v hv_ext hv_neq
  have hli : LinearIndependent ℝ (fun i ↦ e (v i)) := by
    refine (hasL1Property_iff.mp hY) n (fun i ↦ e (v i))
      (fun i ↦ mem_extremePoints_closedBall_map e (hv_ext i)) fun i j hij ↦ ?_
    refine ⟨fun heq ↦ (hv_neq i j hij).1 (e.injective heq), fun heq ↦ ?_⟩
    exact (hv_neq i j hij).2 (e.injective (by simpa [map_neg] using heq))
  have hcomp : (fun i ↦ e (v i)) = e.toLinearEquiv ∘ v := rfl
  rw [hcomp] at hli
  exact hli.of_comp e.toLinearEquiv.toLinearMap

/-- A linear isometry equivalence `e : X ≃ₗᵢ[ℝ] Y` preserves and reflects `HasL1Property`. -/
theorem hasL1Property_iff_of_linearIsometryEquiv {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) : HasL1Property X ↔ HasL1Property Y :=
  ⟨hasL1Property_of_linearIsometryEquiv e.symm, hasL1Property_of_linearIsometryEquiv e⟩

end HasL1PropertyEquiv

/-! ### Abstract $L_1$-spaces, $L^1(\mu)$ spaces, and duals of $L^1$-preduals -/

section AbstractL1

private lemma abs_add_eq_add_abs_of_abs_inf_eq_zero {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {x y : G} (h : |x| ⊓ |y| = 0) : |x + y| = |x| + |y| := by
  have hle {a b : G} (hab : |a| ⊓ |b| = 0) : |a| ≤ |a + b| := by
    have h1 : |a| = 0 ⊔ (|a| - |b|) := by rw [← sub_self |a|, ← sub_inf, hab, sub_zero]
    have h2 : |a| - |b| ≤ |a + b| :=
      sub_le_iff_le_add.mpr (by simpa [abs_neg] using abs_add_le (a + b) (-b))
    exact h1 ▸ sup_le (abs_nonneg _) h2
  have hsup : |x| + |y| = |x| ⊔ |y| := by rw [← inf_add_sup |x| |y|, h, zero_add]
  exact le_antisymm (abs_add_le x y)
    (hsup ▸ sup_le (hle h) (add_comm y x ▸ hle (inf_comm |x| |y| ▸ h)))

private lemma abs_smul_eq_abs_smul_of_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] (c : ℝ) {a : E} (ha : 0 ≤ a) :
    |c • a| = |c| • a := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg (smul_nonneg hc ha), abs_of_nonneg hc]
  · have hneg : 0 ≤ -(c • a) := by
      rw [← neg_smul]
      exact smul_nonneg (neg_nonneg.mpr hc) ha
    rw [← abs_neg (c • a), abs_of_nonneg hneg, ← neg_smul, abs_of_nonpos hc]

private lemma smul_inf_eq_zero_of_inf_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] {a b : E} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ⊓ b = 0) {c : ℝ} (hc : 0 ≤ c) : (c • a) ⊓ b = 0 := by
  obtain ⟨m, hm⟩ := exists_nat_ge c
  have hle : c • a ≤ (m : ℝ) • a := by
    rw [← sub_nonneg, ← sub_smul]
    exact smul_nonneg (sub_nonneg.mpr hm) ha
  have hm_cast : (m : ℝ) • a = m • a := Nat.cast_smul_eq_nsmul ℝ m a
  have hinf_m : b ⊓ m • a = 0 := BanachLattice.inf_nsmul_eq_zero hb ha (inf_comm a b ▸ hab) m
  have h0 : 0 ≤ (c • a) ⊓ b := le_inf (smul_nonneg hc ha) hb
  have h1 : (c • a) ⊓ b ≤ m • a ⊓ b := inf_le_inf_right b (hm_cast ▸ hle)
  rw [inf_comm (m • a) b, hinf_m] at h1
  exact le_antisymm h1 h0

private lemma sum_smul_inf_eq_zero {ι : Type*} {E : Type*} [AddCommGroup E]
    [Module ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] (a : ι → E)
    (ha : ∀ i, 0 ≤ a i) (hdisj : Pairwise fun i j ↦ a i ⊓ a j = 0) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (s : Finset ι) {j : ι} (hj : j ∉ s) :
    (∑ i ∈ s, c i • a i) ⊓ a j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inf_eq_left.mpr (ha j)]
  | @insert i s his ih =>
    have hij : i ≠ j := fun h ↦ hj (h ▸ Finset.mem_insert_self i s)
    have hjs : j ∉ s := fun h ↦ hj (Finset.mem_insert_of_mem h)
    rw [Finset.sum_insert his]
    have h0 : 0 ≤ c i • a i + ∑ k ∈ s, c k • a k :=
      add_nonneg (smul_nonneg (hc i) (ha i))
        (Finset.sum_nonneg fun k _ ↦ smul_nonneg (hc k) (ha k))
    have hle : (c i • a i + ∑ k ∈ s, c k • a k) ⊓ a j ≤
        (c i • a i) ⊓ a j + (∑ k ∈ s, c k • a k) ⊓ a j :=
      BanachLattice.add_inf_le_add_inf (smul_nonneg (hc i) (ha i))
        (Finset.sum_nonneg fun k _ ↦ smul_nonneg (hc k) (ha k)) (ha j)
    have h1 : (c i • a i) ⊓ a j = 0 :=
      smul_inf_eq_zero_of_inf_eq_zero (ha i) (ha j) (hdisj hij) (hc i)
    rw [h1, ih hjs, add_zero] at hle
    exact le_antisymm hle (le_inf h0 (ha j))

private lemma abs_sum_smul_eq_sum_abs_smul {ι : Type*} {E : Type*}
    [AddCommGroup E] [Module ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    (a : ι → E) (ha : ∀ i, 0 ≤ a i) (hdisj : Pairwise fun i j ↦ a i ⊓ a j = 0)
    (d : ι → ℝ) (s : Finset ι) :
    |∑ i ∈ s, d i • a i| = ∑ i ∈ s, |d i| • a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
    have hinf : |d j • a j| ⊓ |∑ i ∈ s, d i • a i| = 0 := by
      rw [abs_smul_eq_abs_smul_of_nonneg (d j) (ha j), ih]
      have hsum_inf : (∑ i ∈ s, |d i| • a i) ⊓ a j = 0 :=
        sum_smul_inf_eq_zero a ha hdisj (fun i ↦ |d i|) (fun _ ↦ abs_nonneg _) s hjs
      rw [inf_comm] at hsum_inf
      exact smul_inf_eq_zero_of_inf_eq_zero (ha j)
        (Finset.sum_nonneg fun i _ ↦ smul_nonneg (abs_nonneg (d i)) (ha i))
        hsum_inf (abs_nonneg (d j))
    rw [abs_add_eq_add_abs_of_abs_inf_eq_zero hinf, ih, abs_smul_eq_abs_smul_of_nonneg (d j) (ha j)]

private lemma norm_sum_smul_eq_sum_of_hasALNorm {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [HasALNorm E] (a : ι → E) (ha : ∀ i, 0 ≤ a i) (hanorm : ∀ i, ‖a i‖ = 1)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (s : Finset ι) :
    ‖∑ i ∈ s, c i • a i‖ = ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
    rw [norm_add_eq_add_of_nonneg (smul_nonneg (hc j) (ha j))
      (Finset.sum_nonneg fun i _ ↦ smul_nonneg (hc i) (ha i))]
    rw [norm_smul, Real.norm_of_nonneg (hc j), hanorm j, mul_one, ih]

private lemma mem_extremePoints_neg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ) :
    -x ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ := by
  exact mem_extremePoints_closedBall_map (LinearIsometryEquiv.neg ℝ) hx

private lemma nonneg_or_nonpos_of_mem_extremePoints_closedBall_hasALNorm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [HasSolidNorm E] [HasALNorm E] [Nontrivial E] {x : E}
    (hx : x ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ) :
    0 ≤ x ∨ x ≤ 0 := by
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hx)
  have hinf_pos_neg : x⁺ ⊓ x⁻ = 0 := posPart_inf_negPart_eq_zero x
  have hinf_abs : |x⁺| ⊓ |x⁻| = 0 := by
    rwa [abs_of_nonneg (posPart_nonneg x), abs_of_nonneg (negPart_nonneg x)]
  have hnorm_split : ‖x⁺‖ + ‖x⁻‖ = 1 := by
    calc ‖x⁺‖ + ‖x⁻‖ = ‖x⁺ + x⁻‖ :=
          (norm_add_eq_add_of_nonneg (posPart_nonneg x) (negPart_nonneg x)).symm
      _ = ‖x⁺ - x⁻‖ := norm_add_eq_norm_sub_of_abs_inf_eq_zero hinf_abs
      _ = ‖x‖ := by rw [posPart_sub_negPart]
      _ = 1 := hx_norm
  by_contra hneither
  push Not at hneither
  have hpos_ne : x⁺ ≠ 0 := fun h0 ↦ hneither.2 (posPart_eq_zero.mp h0)
  have hneg_ne : x⁻ ≠ 0 := fun h0 ↦ hneither.1 (negPart_eq_zero.mp h0)
  have ha_pos : 0 < ‖x⁺‖ := norm_pos_iff.mpr hpos_ne
  have hb_pos : 0 < ‖x⁻‖ := norm_pos_iff.mpr hneg_ne
  let u : E := ‖x⁺‖⁻¹ • x⁺
  let v : E := -(‖x⁻‖⁻¹ • x⁻)
  have hu_ball : u ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff]
    simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
    rw [inv_mul_cancel₀ ha_pos.ne']
  have hv_ball : v ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff]
    simp only [v, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)]
    rw [inv_mul_cancel₀ hb_pos.ne']
  have hseg : x ∈ openSegment ℝ u v := by
    refine ⟨‖x⁺‖, ‖x⁻‖, ha_pos, hb_pos, hnorm_split, ?_⟩
    simp only [u, v, smul_neg, smul_smul, mul_inv_cancel₀ ha_pos.ne',
      mul_inv_cancel₀ hb_pos.ne', one_smul, ← sub_eq_add_neg, posPart_sub_negPart]
  have hux : u = x := (mem_extremePoints_iff_left.mp hx).2 u hu_ball v hv_ball hseg
  have hu_nonneg : 0 ≤ u := smul_nonneg (inv_nonneg.mpr ha_pos.le) (posPart_nonneg x)
  exact hneither.1 (hux ▸ hu_nonneg)

private lemma eq_norm_smul_of_nonneg_le_extremePoint_hasALNorm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E] [HasALNorm E] [Nontrivial E] {u w : E}
    (hu : u ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ)
    (hw0 : 0 ≤ w) (hwu : w ≤ u) : w = ‖w‖ • u := by
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hu)
  have hsub0 : 0 ≤ u - w := sub_nonneg.mpr hwu
  have hnorm_sum : ‖w‖ + ‖u - w‖ = 1 := by
    rw [← norm_add_eq_add_of_nonneg hw0 hsub0, add_sub_cancel, hu_norm]
  have htle : ‖w‖ ≤ 1 := by
    simpa [hu_norm] using norm_le_norm_of_nonneg_of_le hw0 hwu
  rcases eq_or_lt_of_le (norm_nonneg w) with ht0 | ht_pos
  · have hwz : w = 0 := norm_eq_zero.mp ht0.symm
    rw [hwz, norm_zero, zero_smul]
  · rcases eq_or_lt_of_le htle with ht1 | ht_lt
    · have hsub_norm : ‖u - w‖ = 0 := by linarith
      have hw_eq : w = u := (sub_eq_zero.mp (norm_eq_zero.mp hsub_norm)).symm
      rw [hw_eq, hu_norm, one_smul]
    · have h1mt_pos : 0 < 1 - ‖w‖ := sub_pos.mpr ht_lt
      have hsub_norm : ‖u - w‖ = 1 - ‖w‖ := by linarith
      let p : E := ‖w‖⁻¹ • w
      let q : E := (1 - ‖w‖)⁻¹ • (u - w)
      have hp_ball : p ∈ Metric.closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff]
        simp only [p, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
        rw [inv_mul_cancel₀ ht_pos.ne']
      have hq_ball : q ∈ Metric.closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff]
        simp only [q, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1mt_pos.le), hsub_norm]
        rw [inv_mul_cancel₀ h1mt_pos.ne']
      have hseg : u ∈ openSegment ℝ p q := by
        refine ⟨‖w‖, 1 - ‖w‖, ht_pos, h1mt_pos, add_sub_cancel _ _, ?_⟩
        simp only [p, q, smul_smul, mul_inv_cancel₀ ht_pos.ne',
          mul_inv_cancel₀ h1mt_pos.ne', one_smul, add_sub_cancel]
      have hpu : p = u := (mem_extremePoints_iff_left.mp hu).2 p hp_ball q hq_ball hseg
      have := congrArg (fun z : E ↦ ‖w‖ • z) hpu
      simpa [p, smul_smul, mul_inv_cancel₀ ht_pos.ne'] using this

private lemma inf_eq_zero_of_mem_extremePoints_closedBall_hasALNorm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E] [HasALNorm E] [Nontrivial E] {a b : E}
    (ha : a ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ) (ha0 : 0 ≤ a)
    (hb : b ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ) (hb0 : 0 ≤ b)
    (hab : a ≠ b) : a ⊓ b = 0 := by
  by_contra hne
  let w : E := a ⊓ b
  have hw0 : 0 ≤ w := le_inf ha0 hb0
  have hwa : w = ‖w‖ • a := eq_norm_smul_of_nonneg_le_extremePoint_hasALNorm ha hw0 inf_le_left
  have hwb : w = ‖w‖ • b := eq_norm_smul_of_nonneg_le_extremePoint_hasALNorm hb hw0 inf_le_right
  have hw_norm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have heq : ‖w‖ • a = ‖w‖ • b := hwa.symm.trans hwb
  exact hab (smul_right_injective E hw_norm_ne heq)

/-- Every nontrivial abstract $L_1$-space satisfies the $L^1$-property (proved under standard Lean
axioms via extreme-point sign definiteness, atomicity, and disjoint additivity). -/
theorem hasL1Property_of_hasALNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [HasALNorm E]
    [Nontrivial E] :
    HasL1Property E := by
  classical
  rw [hasL1Property_iff]
  intro n v hv_ext hv_neq
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let a : Fin n → E := fun i ↦ |v i|
  let ε : Fin n → ℝ := fun i ↦ if 0 ≤ v i then 1 else -1
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ abs_nonneg (v i)
  have ha_ext : ∀ i, a i ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ := by
    intro i
    rcases nonneg_or_nonpos_of_mem_extremePoints_closedBall_hasALNorm (hv_ext i) with h | h
    · simpa [a, abs_of_nonneg h] using hv_ext i
    · simpa [a, abs_of_nonpos h] using mem_extremePoints_neg (hv_ext i)
  have ha_norm : ∀ i, ‖a i‖ = 1 := fun i ↦
    mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere (ha_ext i))
  have hv_eq : ∀ i, v i = ε i • a i := by
    intro i
    rcases nonneg_or_nonpos_of_mem_extremePoints_closedBall_hasALNorm (hv_ext i) with h | h
    · dsimp only [a, ε]
      split_ifs
      · simp [abs_of_nonneg h]
    · dsimp only [a, ε]
      split_ifs with h0
      · exfalso
        have hv0 : v i = 0 := le_antisymm h h0
        have : ‖a i‖ = 0 := by simp [a, hv0]
        linarith [ha_norm i]
      · simp [abs_of_nonpos h]
  have hdisj : Pairwise fun i j ↦ a i ⊓ a j = 0 := by
    intro i j hij
    have hab : a i ≠ a j := by
      intro heq
      rcases nonneg_or_nonpos_of_mem_extremePoints_closedBall_hasALNorm (hv_ext i) with hi | hi <;>
      rcases nonneg_or_nonpos_of_mem_extremePoints_closedBall_hasALNorm (hv_ext j) with hj | hj
      · exact (hv_neq i j hij).1 (by simpa [a, abs_of_nonneg hi, abs_of_nonneg hj] using heq)
      · exact (hv_neq i j hij).2 (by simpa [a, abs_of_nonneg hi, abs_of_nonpos hj] using heq)
      · have hneg : -v i = v j := by
          simpa [a, abs_of_nonpos hi, abs_of_nonneg hj] using heq
        exact (hv_neq i j hij).2 (by simpa using congrArg Neg.neg hneg)
      · have hneg : -v i = -v j := by
          simpa [a, abs_of_nonpos hi, abs_of_nonpos hj] using heq
        exact (hv_neq i j hij).1 (neg_inj.mp hneg)
    exact inf_eq_zero_of_mem_extremePoints_closedBall_hasALNorm
      (ha_ext i) (ha0 i) (ha_ext j) (ha0 j) hab
  let d : Fin n → ℝ := fun i ↦ c i * ε i
  have hd_abs : ∀ i, |d i| = |c i| := fun i ↦ by
    dsimp only [d, ε]
    split_ifs <;> simp
  have hsum_zero : ∑ i : Fin n, d i • a i = 0 := by
    simpa only [d, mul_smul, ← hv_eq] using hc
  have habs_sum : ∑ i : Fin n, |c i| • a i = 0 := by
    have h1 := abs_sum_smul_eq_sum_abs_smul a ha0 hdisj d Finset.univ
    rw [hsum_zero, abs_zero] at h1
    simpa [hd_abs] using h1.symm
  have hnorm_sum : ∑ i : Fin n, |c i| = 0 := by
    have h2 := norm_sum_smul_eq_sum_of_hasALNorm a ha0 ha_norm
      (fun i ↦ |c i|) (fun i ↦ abs_nonneg (c i)) Finset.univ
    rw [habs_sum, norm_zero] at h2
    exact h2.symm
  intro i
  exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (c j)).mp
    hnorm_sum i (Finset.mem_univ i))

private lemma l1_integral_of_nonneg {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    (g : MeasureTheory.Lp ℝ 1 μ) (hg : 0 ≤ g) : MeasureTheory.L1.integral g = ‖g‖ := by
  have hg_ae : 0 ≤ᵐ[μ] g := (MeasureTheory.Lp.coeFn_nonneg g).mpr hg
  have hpos : MeasureTheory.Lp.posPart g = g := by
    apply Subtype.ext
    apply MeasureTheory.AEEqFun.ext
    filter_upwards [MeasureTheory.Lp.coeFn_posPart g, hg_ae] with a ha hga
    rw [ha]
    exact max_eq_left hga
  have hneg : MeasureTheory.Lp.negPart g = 0 := by
    apply Subtype.ext
    apply MeasureTheory.AEEqFun.ext
    filter_upwards [MeasureTheory.Lp.coeFn_negPart_eq_max g, hg_ae,
      MeasureTheory.Lp.coeFn_zero ℝ 1 μ] with a ha hga h0
    rw [ha, h0, Pi.zero_apply]
    exact max_eq_right (neg_nonpos.mpr hga)
  rw [MeasureTheory.L1.integral_eq_norm_posPart_sub, hpos, hneg, norm_zero, sub_zero]

/-- Every nontrivial real $L^1(\mu)$ space satisfies the $L^1$-property (proved under standard Lean
axioms). -/
theorem hasL1Property_lp_one {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    [Nontrivial (MeasureTheory.Lp ℝ 1 μ)] :
    HasL1Property (MeasureTheory.Lp ℝ 1 μ) := by
  let instPos : PosSMulMono ℝ (MeasureTheory.Lp ℝ 1 μ) :=
    PosSMulMono.of_smul_nonneg fun c hc f hf ↦ by
      rw [← MeasureTheory.Lp.coeFn_nonneg] at hf ⊢
      filter_upwards [MeasureTheory.Lp.coeFn_smul c f, hf] with x hfx hx
      rw [hfx, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hc hx
  let instAL : HasALNorm (MeasureTheory.Lp ℝ 1 μ) :=
    ⟨fun f g hf hg ↦ by
      have h1 := l1_integral_of_nonneg f hf
      have h2 := l1_integral_of_nonneg g hg
      have h12 := l1_integral_of_nonneg (f + g) (add_nonneg hf hg)
      rw [← h1, ← h2, ← h12, MeasureTheory.L1.integral_add]⟩
  exact @hasL1Property_of_hasALNorm (MeasureTheory.Lp ℝ 1 μ) _ _ _ _ instPos _ instAL _

private lemma nontrivial_strongDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : Nontrivial (StrongDual ℝ E) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨f, hf1, _⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hf1
    exact zero_ne_one hf1
  exact ⟨⟨f, 0, hf0⟩⟩

/-- The strong dual of any nontrivial real $L^1$-predual space satisfies the $L^1$-property
(proved under standard Lean axioms). -/
theorem hasL1Property_strongDual_of_isL1Predual {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [Nontrivial Z] (hZ : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z) :
    HasL1Property (StrongDual ℝ Z) := by
  rcases hZ with ⟨α, mα, μ, ⟨e⟩⟩
  let _ : MeasurableSpace α := mα
  have hnt1 : Nontrivial (StrongDual ℝ Z) := nontrivial_strongDual
  have _ : Nontrivial (MeasureTheory.Lp ℝ 1 μ) := @Equiv.nontrivial _ _ e.symm.toEquiv hnt1
  exact (hasL1Property_iff_of_linearIsometryEquiv e).mpr (hasL1Property_lp_one μ)

end AbstractL1

/-! ### Biduals of $L^1$-preduals and abstract $L_1$-spaces -/

section Remark27

/-- If `W` is a nontrivial real $L^1$-predual Banach space, then its bidual
`StrongDual ℝ (StrongDual ℝ W)` is again an $L^1$-predual and therefore the bidual of
`X := StrongDual ℝ W` satisfies the $L^1$-property. -/
theorem hasL1Property_bidual_strongDual_of_isL1Predual {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] [Nontrivial W]
    (hW : PaperLib.Analysis.Normed.L1Predual.IsL1Predual W) :
    PaperLib.Analysis.Normed.L1Predual.IsL1Predual (StrongDual ℝ (StrongDual ℝ W)) ∧
      HasL1Property (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ W))) := by
  have hW2 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual (StrongDual ℝ (StrongDual ℝ W)) :=
    hW.doubleDual
  have hnt1 : Nontrivial (StrongDual ℝ W) := nontrivial_strongDual
  have hnt2 : Nontrivial (StrongDual ℝ (StrongDual ℝ W)) := @nontrivial_strongDual _ _ _ hnt1
  exact ⟨hW2, @hasL1Property_strongDual_of_isL1Predual _ _ _ hnt2 hW2⟩

private noncomputable def strongDualOrderedDualEquiv (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    StrongDual ℝ (StrongDual ℝ X) ≃ₗᵢ[ℝ] OrderedDual (OrderedDual X) :=
  let ePre : StrongDual ℝ (StrongDual ℝ X) ≃ₗᵢ[ℝ] StrongDual ℝ (OrderedDual X) :=
    { toFun := fun Φ ↦
        Φ.comp (OrderedDual.ofOrderedDual (X := X)).toLinearIsometry.toContinuousLinearMap
      invFun := fun Ψ ↦
        Ψ.comp (OrderedDual.toOrderedDual (X := X)).toLinearIsometry.toContinuousLinearMap
      map_add' := fun Φ₁ Φ₂ ↦ by
        ext φ
        rfl
      map_smul' := fun c Φ ↦ by
        ext φ
        rfl
      left_inv := fun Φ ↦ by
        ext f
        simp
      right_inv := fun Ψ ↦ by
        ext φ
        simp
      norm_map' := fun Φ ↦ by
        refine le_antisymm ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun φ ↦ ?_
          simpa [OrderedDual.norm_ofOrderedDual] using Φ.le_opNorm (OrderedDual.ofOrderedDual φ)
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
          let f' : StrongDual ℝ (OrderedDual X) :=
            Φ.comp (OrderedDual.ofOrderedDual (X := X)).toLinearIsometry.toContinuousLinearMap
          have h := f'.le_opNorm (OrderedDual.toOrderedDual f)
          simpa [f', OrderedDual.norm_toOrderedDual] using h }
  ePre.trans (OrderedDual.toOrderedDual (X := OrderedDual X))

section Remark27AL

universe u

/-- If `X` is a nontrivial abstract $L_1$-space (under standard Lean axioms), then `StrongDual ℝ X`
is linearly isometric to `C(K, ℝ)` for a compact Hausdorff space `K` and
`StrongDual ℝ (StrongDual ℝ X)` satisfies the $L^1$-property. -/
theorem hasL1Property_bidual_of_hasALNorm {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [HasALNorm X] [Nontrivial X] :
    (∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K),
        Nonempty (StrongDual ℝ X ≃ₗᵢ[ℝ] C(K, ℝ))) ∧
      HasL1Property (StrongDual ℝ (StrongDual ℝ X)) := by
  have he : BanachLattice.IsAMSpaceWithUnit (OrderedDual X)
      (OrderedDual.toOrderedDual (NormedSpace.alNormFunctional (E := X))) :=
    OrderedDual.isAMSpaceWithUnit_alNormFunctional X
  let eKak := (OrderedDual.toOrderedDual (X := X)).trans (BanachLattice.kakutaniEquiv he)
  have hnt1 : Nontrivial (StrongDual ℝ X) := nontrivial_strongDual
  have hnt2 : Nontrivial (StrongDual ℝ (StrongDual ℝ X)) := @nontrivial_strongDual _ _ _ hnt1
  have e2 : StrongDual ℝ (StrongDual ℝ X) ≃ₗᵢ[ℝ] OrderedDual (OrderedDual X) :=
    strongDualOrderedDualEquiv X
  have hnt_ord2 : Nontrivial (OrderedDual (OrderedDual X)) :=
    @Equiv.nontrivial _ _ e2.symm.toEquiv hnt2
  have hl1_ord2 : HasL1Property (OrderedDual (OrderedDual X)) :=
    @hasL1Property_of_hasALNorm (OrderedDual (OrderedDual X)) _ _ _ _ _ _ _ hnt_ord2
  refine ⟨⟨_, inferInstance, inferInstance, inferInstance, ⟨eKak⟩⟩, ?_⟩
  exact (hasL1Property_iff_of_linearIsometryEquiv e2).mpr hl1_ord2

end Remark27AL

end Remark27

/-! ### Functional separation and $\ell_1^n$ multi-smoothness (`[MP20, Cor. 2.3]`) -/

section SeparationAndPiLpOne

/-- Separation of linearly independent vectors in a real normed space by a continuous linear
functional: given `hv : LinearIndependent ℝ v` and `i₀ : Fin m`, there exists `φ : StrongDual ℝ E`
with `φ (v i₀) = 1` and `φ (v i) = 0` for all `i ≠ i₀`. -/
theorem exists_strongDual_apply_eq_one_and_forall_ne_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {v : Fin m → E} (hv : LinearIndependent ℝ v) (i₀ : Fin m) :
    ∃ φ : StrongDual ℝ E, φ (v i₀) = 1 ∧ ∀ i : Fin m, i ≠ i₀ → φ (v i) = 0 := by
  let S : Set E := v '' {i : Fin m | i ≠ i₀}
  let K : Submodule ℝ E := Submodule.span ℝ S
  have hS_fin : S.Finite := (Set.toFinite _).image v
  have _ : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ hS_fin
  have hK_closed : IsClosed (K : Set E) := Submodule.isClosed_of_finiteDimensional K
  have hv_notMem : v i₀ ∉ (K : Set E) := hv.notMem_span_image (by simp)
  obtain ⟨f, u, hK_lt, hlt_v⟩ :=
    geometric_hahn_banach_closed_point K.convex hK_closed hv_notMem
  have hu_pos : 0 < u := by simpa using hK_lt 0 K.zero_mem
  have hK_zero : ∀ a ∈ K, f a = 0 := by
    intro a ha
    by_contra hfa
    have hmem : (u / f a) • a ∈ K := K.smul_mem (u / f a) ha
    have hlt := hK_lt ((u / f a) • a) hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hfa] at hlt
    exact lt_irrefl u hlt
  have hfv_pos : 0 < f (v i₀) := hu_pos.trans hlt_v
  refine ⟨(f (v i₀))⁻¹ • f, ?_, fun i hi ↦ ?_⟩
  · simp [hfv_pos.ne']
  · have hvi_mem : v i ∈ K := Submodule.subset_span ⟨i, hi, rfl⟩
    simp [hK_zero (v i) hvi_mem]

private lemma piLp_one_eq_sum_proj_basisFun {n : ℕ} (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    x = ∑ i : Fin n, x i • PiLp.basisFun 1 ℝ (Fin n) i := by
  ext j
  simp [PiLp.basisFun_apply, Pi.single_apply]

private lemma opNorm_sum_smulRightL_le {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (y : Fin n → Y) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ‖∑ i : Fin n, ContinuousLinearMap.smulRightL ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) Y
      (PiLp.proj (p := 1) (fun _ : Fin n ↦ ℝ) i) (y i)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, sum_apply]
  calc
    ‖∑ i : Fin n, ContinuousLinearMap.smulRightL ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) Y
        (PiLp.proj (p := 1) (fun _ : Fin n ↦ ℝ) i) (y i) x‖
        ≤ ∑ i : Fin n, ‖ContinuousLinearMap.smulRightL ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) Y
            (PiLp.proj (p := 1) (fun _ : Fin n ↦ ℝ) i) (y i) x‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, ‖x i‖ * ‖y i‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [ContinuousLinearMap.smulRightL_apply_apply, PiLp.proj_apply, norm_smul]
    _ ≤ ∑ i : Fin n, ‖x i‖ * 1 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy i) (norm_nonneg _)
    _ = ‖x‖ := by simp [PiLp.norm_eq_of_L1]

private lemma exists_norm_le_one_and_lt_apply {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (f : StrongDual ℝ Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Y, ‖y‖ ≤ 1 ∧ ‖f‖ - ε < f y := by
  by_cases hf : ‖f‖ = 0
  · refine ⟨0, by simp, ?_⟩
    simpa [hf] using hε
  · have hr_lt : max 0 (‖f‖ - ε) < ‖f‖ := max_lt (norm_pos_iff.mpr (norm_ne_zero_iff.mp hf))
      (sub_lt_self ‖f‖ hε)
    have hnot : ¬ (∀ z : Y, ‖f z‖ ≤ max 0 (‖f‖ - ε) * ‖z‖) := by
      intro hle
      have := ContinuousLinearMap.opNorm_le_bound f (le_max_left 0 (‖f‖ - ε)) hle
      linarith
    push Not at hnot
    obtain ⟨z, hz⟩ := hnot
    have hz_ne : z ≠ 0 := by
      intro hz0
      simp [hz0] at hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    let y₀ : Y := ‖z‖⁻¹ • z
    have hy₀_norm : ‖y₀‖ = 1 := by
      simp [y₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne']
    have hy₀_lt : max 0 (‖f‖ - ε) < ‖f y₀‖ := by
      have hmul := mul_lt_mul_of_pos_left hz (inv_pos.mpr hz_pos)
      have hy₀_eq : ‖z‖⁻¹ * ‖f z‖ = ‖f y₀‖ := by
        simp [y₀, map_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le)]
      rw [hy₀_eq] at hmul
      calc max 0 (‖f‖ - ε) = ‖z‖⁻¹ * (max 0 (‖f‖ - ε) * ‖z‖) := by
            rw [mul_left_comm, inv_mul_cancel₀ hz_pos.ne', mul_one]
        _ < ‖f y₀‖ := hmul
    rcases le_total 0 (f y₀) with hfy | hfy
    · refine ⟨y₀, hy₀_norm.le, (le_max_right 0 (‖f‖ - ε)).trans_lt ?_⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg hfy] at hy₀_lt
    · refine ⟨-y₀, by simpa using hy₀_norm.le, (le_max_right 0 (‖f‖ - ε)).trans_lt ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonpos hfy] at hy₀_lt
      simpa using hy₀_lt

/-- Finite-order multi-smoothness of operators from $\ell_1^n$ (`[MP20, Cor. 2.3]`): if every
nonzero element of `Y` is multi-smooth of finite order, then every nonzero operator
`S : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y` is multi-smooth of finite order. -/
theorem isFiniteMultiSmooth_of_piLp_one {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : ∀ y : Y, y ≠ 0 → NormedSpace.IsFiniteMultiSmooth y)
    {n : ℕ} {S : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y} (hS : S ≠ 0) :
    NormedSpace.IsFiniteMultiSmooth S := by
  classical
  rw [NormedSpace.isFiniteMultiSmooth_iff]
  refine ⟨hS, ?_⟩
  let e : Fin n → PiLp 1 (fun _ : Fin n ↦ ℝ) := fun i ↦ PiLp.basisFun 1 ℝ (Fin n) i
  let B : Fin n → Y →L[ℝ] (PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y) := fun i ↦
    ContinuousLinearMap.smulRightL ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) Y
      (PiLp.proj (p := 1) (fun _ : Fin n ↦ ℝ) i)
  have hdecomp : ∀ A : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y, A = ∑ i : Fin n, B i (A (e i)) := by
    intro A
    ext x
    conv_lhs => rw [piLp_one_eq_sum_proj_basisFun x]
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [B, e, ContinuousLinearMap.smulRightL_apply_apply, PiLp.proj_apply, PiLp.basisFun_apply]
  let Ψ :
      StrongDual ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y) →ₗ[ℝ] (Fin n → StrongDual ℝ Y) :=
    { toFun := fun Φ i ↦ Φ.comp (B i)
      map_add' := fun Φ₁ Φ₂ ↦ by
        ext i y
        simp
      map_smul' := fun c Φ ↦ by
        ext i y
        simp }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro Φ hΦ
    ext A
    rw [hdecomp A, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := congrArg (fun f ↦ f i (A (e i))) hΦ
    simpa [Ψ] using hi
  have hΨ_norm :
      ∀ Φ : StrongDual ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y), ∑ i : Fin n, ‖Ψ Φ i‖ ≤ ‖Φ‖ := by
    intro Φ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hεn : 0 < ε / n := div_pos hε (Nat.cast_pos.mpr hn)
      choose y hy_norm hy_lt using
        fun i : Fin n ↦ exists_norm_le_one_and_lt_apply (Ψ Φ i) hεn
      have hA_norm : ‖∑ i : Fin n, B i (y i)‖ ≤ 1 := opNorm_sum_smulRightL_le y hy_norm
      have hsum_lt : ∑ i : Fin n, ‖Ψ Φ i‖ - ε < Φ (∑ i : Fin n, B i (y i)) := by
        have hlt_sum : ∑ i : Fin n, (‖Ψ Φ i‖ - ε / n) < ∑ i : Fin n, Ψ Φ i (y i) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hy_lt i
        have hsum_sub : ∑ i : Fin n, (‖Ψ Φ i‖ - ε / n) = ∑ i : Fin n, ‖Ψ Φ i‖ - ε := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
        have hΦ_eq : Φ (∑ i : Fin n, B i (y i)) = ∑ i : Fin n, Ψ Φ i (y i) := by
          rw [map_sum]
          rfl
        linarith
      have hΦ_le : Φ (∑ i : Fin n, B i (y i)) ≤ ‖Φ‖ := by
        calc Φ (∑ i : Fin n, B i (y i)) ≤ |Φ (∑ i : Fin n, B i (y i))| := le_abs_self _
          _ = ‖Φ (∑ i : Fin n, B i (y i))‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖Φ‖ * ‖∑ i : Fin n, B i (y i)‖ := Φ.le_opNorm _
          _ ≤ ‖Φ‖ * 1 := mul_le_mul_of_nonneg_left hA_norm (norm_nonneg _)
          _ = ‖Φ‖ := mul_one _
      linarith
  have he_norm : ∀ i : Fin n, ‖e i‖ = 1 := by
    intro i
    simp [e, PiLp.basisFun_apply, PiLp.norm_single]
  have hS_pos : 0 < ‖S‖ := norm_pos_iff.mpr hS
  let W : Fin n → Submodule ℝ (StrongDual ℝ Y) := fun i ↦
    if S (e i) = 0 then ⊥
    else Submodule.span ℝ (PaperLib.BishopPhelpsBollobas.normingStates ℝ Y (S (e i)))
  have hW_fin : ∀ i : Fin n, FiniteDimensional ℝ (W i) := by
    intro i
    by_cases hi : S (e i) = 0
    · have hWi : W i = ⊥ := by simp [W, hi]
      rw [hWi]
      infer_instance
    · have hWi :
          W i = Submodule.span ℝ (PaperLib.BishopPhelpsBollobas.normingStates ℝ Y (S (e i))) := by
        simp [W, hi]
      rw [hWi]
      exact (hY (S (e i)) hi).span_finiteDimensional
  let Wprod : Submodule ℝ (Fin n → StrongDual ℝ Y) := Submodule.pi Set.univ fun i ↦ W i
  have hmem_Wprod :
      ∀ Φ ∈ PaperLib.BishopPhelpsBollobas.normingStates ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y) S,
        Ψ Φ ∈ Wprod := by
    intro Φ hΦ i _
    obtain ⟨hΦ_norm, hΦ_S⟩ := PaperLib.BishopPhelpsBollobas.mem_normingStates_iff.mp hΦ
    have hsum1 : ∑ j : Fin n, Ψ Φ j (S (e j)) = ‖S‖ := by
      have h1 : Φ S = ∑ j : Fin n, Ψ Φ j (S (e j)) := by
        conv_lhs => rw [hdecomp S, map_sum]
        rfl
      exact h1.symm.trans hΦ_S
    have hle1 : ∀ j : Fin n, Ψ Φ j (S (e j)) ≤ ‖Ψ Φ j‖ * ‖S (e j)‖ := fun j ↦
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((Ψ Φ j).le_opNorm _))
    have hle2 : ∀ j : Fin n, ‖Ψ Φ j‖ * ‖S (e j)‖ ≤ ‖Ψ Φ j‖ * ‖S‖ := fun j ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simpa [he_norm j] using S.le_opNorm (e j)
    have hchain_le : ∑ j : Fin n, ‖Ψ Φ j‖ * ‖S‖ ≤ ‖S‖ := by
      rw [← Finset.sum_mul]
      calc (∑ j : Fin n, ‖Ψ Φ j‖) * ‖S‖ ≤ ‖Φ‖ * ‖S‖ :=
            mul_le_mul_of_nonneg_right (hΨ_norm Φ) (norm_nonneg S)
        _ = ‖S‖ := by rw [hΦ_norm, one_mul]
    have heq_sum1 : ∑ j : Fin n, Ψ Φ j (S (e j)) = ∑ j : Fin n, ‖Ψ Φ j‖ * ‖S (e j)‖ := by
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hle1 j
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hle2 j
      linarith
    have heq_sum2 : ∑ j : Fin n, ‖Ψ Φ j‖ * ‖S (e j)‖ = ∑ j : Fin n, ‖Ψ Φ j‖ * ‖S‖ := by
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hle2 j
      linarith
    have hi_eq1 : Ψ Φ i (S (e i)) = ‖Ψ Φ i‖ * ‖S (e i)‖ := by
      have hsub_eq : ∑ j ∈ Finset.univ, (‖Ψ Φ j‖ * ‖S (e j)‖ - Ψ Φ j (S (e j))) = 0 := by
        rw [Finset.sum_sub_distrib, heq_sum1, sub_self]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hle1 j)).mp
        hsub_eq i (Finset.mem_univ i)
      linarith
    have hi_eq2 : ‖Ψ Φ i‖ * ‖S (e i)‖ = ‖Ψ Φ i‖ * ‖S‖ := by
      have hsub_eq : ∑ j ∈ Finset.univ, (‖Ψ Φ j‖ * ‖S‖ - ‖Ψ Φ j‖ * ‖S (e j)‖) = 0 := by
        rw [Finset.sum_sub_distrib, heq_sum2, sub_self]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hle2 j)).mp
        hsub_eq i (Finset.mem_univ i)
      linarith
    change Ψ Φ i ∈ W i
    by_cases hSei : S (e i) = 0
    · have hWi : W i = ⊥ := by simp [W, hSei]
      rw [hWi, Submodule.mem_bot]
      rw [hSei, norm_zero, mul_zero] at hi_eq2
      have hnorm0 : ‖Ψ Φ i‖ = 0 := by
        rcases mul_eq_zero.mp hi_eq2.symm with h | h
        · exact h
        · exact absurd h hS_pos.ne'
      exact norm_eq_zero.mp hnorm0
    · have hWi :
          W i = Submodule.span ℝ (PaperLib.BishopPhelpsBollobas.normingStates ℝ Y (S (e i))) := by
        simp [W, hSei]
      rw [hWi]
      by_cases hψ0 : Ψ Φ i = 0
      · rw [hψ0]
        exact Submodule.zero_mem _
      · have hψ_pos : 0 < ‖Ψ Φ i‖ := norm_pos_iff.mpr hψ0
        let g : StrongDual ℝ Y := ‖Ψ Φ i‖⁻¹ • Ψ Φ i
        have hg_mem : g ∈ PaperLib.BishopPhelpsBollobas.normingStates ℝ Y (S (e i)) := by
          rw [PaperLib.BishopPhelpsBollobas.mem_normingStates_iff]
          refine ⟨?_, ?_⟩
          · simp [g, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hψ_pos.le),
              inv_mul_cancel₀ hψ_pos.ne']
          · simp [g, hi_eq1, ← mul_assoc, inv_mul_cancel₀ hψ_pos.ne']
        have hψ_eq : Ψ Φ i = ‖Ψ Φ i‖ • g := by
          simp [g, smul_smul, mul_inv_cancel₀ hψ_pos.ne']
        rw [hψ_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hg_mem)
  have hspan_le :
      Submodule.span ℝ (PaperLib.BishopPhelpsBollobas.normingStates ℝ
          (PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y) S) ≤
        Wprod.comap Ψ :=
    Submodule.span_le.mpr hmem_Wprod
  let eW : Wprod ≃ₗ[ℝ] (i : Fin n) → W i :=
    { toFun := fun f i ↦ ⟨f.1 i, f.2 i trivial⟩
      invFun := fun g ↦ ⟨fun i ↦ (g i).1, fun i _ ↦ (g i).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : ∀ i : Fin n, FiniteDimensional ℝ (W i) := hW_fin
  let _ : FiniteDimensional ℝ ((i : Fin n) → W i) := Module.Finite.pi
  let _ : FiniteDimensional ℝ Wprod := eW.symm.finiteDimensional
  let Ψres : (Wprod.comap Ψ) →ₗ[ℝ] Wprod :=
    (Ψ.domRestrict (Wprod.comap Ψ)).codRestrict Wprod fun f ↦ f.2
  have hΨres_inj : Function.Injective Ψres := by
    intro x y hxy
    apply Subtype.ext
    exact hΨ_inj (congrArg Subtype.val hxy)
  let _ : FiniteDimensional ℝ (Wprod.comap Ψ) :=
    FiniteDimensional.of_injective Ψres hΨres_inj
  exact Submodule.finiteDimensional_of_le hspan_le

/-- Classification of extreme norm-attaining vectors for any nonzero bounded linear operator out
of $\ell_1^n$: `S.normAttainmentSet ∩ (closedBall 0 1).extremePoints ℝ` has the form
`{x | ∃ j : Fin m, x = v j ∨ x = -v j}` for a linearly independent family `v : Fin m → E₁` on
the unit sphere. -/
theorem normAttainmentSet_inter_extremePoints_piLp_one {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {n : ℕ} {S : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y} (hS : S ≠ 0) :
    ∃ (m : ℕ) (v : Fin m → PiLp 1 (fun _ : Fin n ↦ ℝ)),
      LinearIndependent ℝ v ∧
      (∀ j : Fin m, v j ∈ Metric.sphere (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) 1) ∧
      S.normAttainmentSet ∩
          (Metric.closedBall (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) 1).extremePoints ℝ =
        {x | ∃ j : Fin m, x = v j ∨ x = -v j} := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    apply hS
    ext x
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  · have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let e : Fin n → PiLp 1 (fun _ : Fin n ↦ ℝ) := fun i ↦ PiLp.basisFun 1 ℝ (Fin n) i
    let I : Finset (Fin n) := Finset.univ.filter (fun i ↦ e i ∈ S.normAttainmentSet)
    let m : ℕ := I.card
    let eI : Fin m ≃ I := (Fintype.equivFinOfCardEq (by simp [m])).symm
    let v : Fin m → PiLp 1 (fun _ : Fin n ↦ ℝ) := fun j ↦ e (eI j).1
    refine ⟨m, v, ?_, ?_, ?_⟩
    · have hli_e : LinearIndependent ℝ e := (PiLp.basisFun 1 ℝ (Fin n)).linearIndependent
      exact hli_e.comp (fun j : Fin m ↦ (eI j).1) (Subtype.coe_injective.comp eI.injective)
    · intro j
      rw [mem_sphere_zero_iff_norm]
      simp [v, e, PiLp.basisFun_apply, PiLp.norm_single]
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx_att, hx_ext⟩
        rw [NormedSpace.mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun] at hx_ext
        rcases hx_ext with ⟨i, c, hc_norm, rfl⟩
        have hc_pm : c = 1 ∨ c = -1 := by
          simpa [Real.norm_eq_abs] using abs_eq (zero_le_one' ℝ) |>.mp hc_norm
        have hei_att : e i ∈ S.normAttainmentSet := by
          rcases hc_pm with rfl | rfl
          · simpa [e] using hx_att
          · simpa [e, ContinuousLinearMap.neg_mem_normAttainmentSet_iff] using hx_att
        have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei_att⟩
        refine ⟨eI.symm ⟨i, hiI⟩, ?_⟩
        rcases hc_pm with rfl | rfl
        · left
          simp [v, e]
        · right
          simp [v, e]
      · rintro ⟨j, rfl | rfl⟩
        · have hj_att : v j ∈ S.normAttainmentSet := by
            simpa [v] using (Finset.mem_filter.mp (eI j).2).2
          have hj_ext : v j ∈
              (Metric.closedBall (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) 1).extremePoints ℝ := by
            rw [NormedSpace.mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun]
            exact ⟨(eI j).1, 1, by simp, by simp [v, e]⟩
          exact ⟨hj_att, hj_ext⟩
        · have hj_att : v j ∈ S.normAttainmentSet := by
            simpa [v] using (Finset.mem_filter.mp (eI j).2).2
          have hj_neg_att : -v j ∈ S.normAttainmentSet :=
            (ContinuousLinearMap.neg_mem_normAttainmentSet_iff S).mpr hj_att
          have hj_neg_ext : -v j ∈
              (Metric.closedBall (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) 1).extremePoints ℝ := by
            rw [NormedSpace.mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun]
            exact ⟨(eI j).1, -1, by simp, by simp [v, e]⟩
          exact ⟨hj_neg_att, hj_neg_ext⟩

end SeparationAndPiLpOne

end Papers.arxiv_2203_10266
