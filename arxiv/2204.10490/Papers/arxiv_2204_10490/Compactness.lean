module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Piercing families of
   convex sets in the plane that avoid a certain subfamily with lines", arXiv:2204.10490v1,
   https://arxiv.org/abs/2204.10490v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2204_10490.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2204_10490.CircleGeometry

/-!
# Compactness, Open-Disk Scaling, and $C(k)$-Free Non-Monotonicity Witness

This module formalizes the reduction steps at the beginning of Section 3 and the
non-monotonicity example of Figure `fig:C(5)-free` in Section 1 of Daniel McGinnis,
"Piercing families of convex sets in the plane that avoid a certain subfamily with lines"
(`arXiv:2204.10490v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_10490.isPiercedByLines_of_forall_finite_subset`: Eckhoff's compactness
  reduction for $T^n$ line-piercing on planar compact sets.
- `Papers.arxiv_2204_10490.isPiercedByLines_convexBody_of_forall_finite_subset`:
  specialization to families of `ConvexBody (EuclideanSpace ℝ (Fin 2))`.
- `Papers.arxiv_2204_10490.scaleConvexBody`,
  `Papers.arxiv_2204_10490.exists_scale_subset_ball_one`,
  `Papers.arxiv_2204_10490.isPiercedByLines_convexBody_of_ball`: finite open-unit-disk
  reduction for $T^n$ piercing of $C(k)$-free convex-body families.
- `Papers.arxiv_2204_10490.nonMonotoneWitnessBody`,
  `Papers.arxiv_2204_10490.coe_nonMonotoneWitnessBody`,
  `Papers.arxiv_2204_10490.nonMonotoneWitnessBody_pairwise_disjoint`,
  `Papers.arxiv_2204_10490.nonMonotoneWitnessBody_injective`,
  `Papers.arxiv_2204_10490.nonMonotoneWitnessFamily`,
  `Papers.arxiv_2204_10490.nonMonotoneWitnessFamily_def`,
  `Papers.arxiv_2204_10490.mem_nonMonotoneWitnessFamily_iff`,
  `Papers.arxiv_2204_10490.nonMonotoneWitnessFamily_isCkFree_five`,
  `Papers.arxiv_2204_10490.nonMonotoneWitnessFamily_isCkFree_three`,
  `Papers.arxiv_2204_10490.nonMonotoneWitnessFamily_not_isCkFree_four`: explicit
  five-set family (four axis-aligned squares and a separating horizontal segment) that is
  $C(5)$-free and $C(3)$-free but not $C(4)$-free.

## Source correspondence

- `main.tex:253`: `isPiercedByLines_of_forall_finite_subset`,
  `isPiercedByLines_convexBody_of_forall_finite_subset`, `scaleConvexBody`,
  `exists_scale_subset_ball_one`, `isPiercedByLines_convexBody_of_ball`.
- `main.tex:134, 138-143`: `nonMonotoneWitnessBody`, `coe_nonMonotoneWitnessBody`,
  `nonMonotoneWitnessBody_pairwise_disjoint`, `nonMonotoneWitnessBody_injective`,
  `nonMonotoneWitnessFamily`, `nonMonotoneWitnessFamily_isCkFree_five`,
  `nonMonotoneWitnessFamily_isCkFree_three`, `nonMonotoneWitnessFamily_not_isCkFree_four`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_10490

open Metric Set
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Eckhoff's compactness reduction for line piercing -/

private noncomputable def normalLine (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' (c • u) (ℝ ∙ EuclideanGeometry.rot90 u)

private lemma isLine_normalLine {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (c : ℝ) :
    IsLine (normalLine u c) := by
  rw [isLine_iff, normalLine, AffineSubspace.direction_mk']
  have hrot : EuclideanGeometry.rot90 u ≠ 0 := by
    intro h0
    have hnorm : ‖EuclideanGeometry.rot90 u‖ = 1 := by simp [hu]
    simp [h0] at hnorm
  exact finrank_span_singleton hrot

private lemma coe_normalLine {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (c : ℝ) :
    (normalLine u c : Set (EuclideanSpace ℝ (Fin 2))) = {p | ⟪p, u⟫ = c} := by
  ext p
  rw [SetLike.mem_coe, normalLine, AffineSubspace.mem_mk', Submodule.mem_span_singleton,
    vsub_eq_sub, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs⟩
    have hp : p = c • u + s • EuclideanGeometry.rot90 u := by
      calc p = (p - c • u) + c • u := by abel
        _ = s • EuclideanGeometry.rot90 u + c • u := by rw [hs]
        _ = c • u + s • EuclideanGeometry.rot90 u := add_comm _ _
    have horth : ⟪EuclideanGeometry.rot90 u, u⟫ = 0 := by simp
    have hu_sq : ⟪u, u⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rw [hp, inner_add_left, real_inner_smul_left, real_inner_smul_left, horth, hu_sq]
    ring
  · intro hpu
    have hdiff : ⟪p - c • u, u⟫ = 0 := by
      have hu_sq : ⟪u, u⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hu, one_pow]
      rw [inner_sub_left, real_inner_smul_left, hu_sq, hpu]
      ring
    have hdecomp := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hu (p - c • u)
    rw [hdiff, zero_smul, zero_add] at hdecomp
    exact ⟨⟪p - c • u, EuclideanGeometry.rot90 u⟫, hdecomp.symm⟩

private lemma lineParam_mem_Icc (c : ℝ) :
    (2 * c) / (1 + Real.sqrt (1 + 4 * c ^ 2)) ∈ Set.Icc (-1 : ℝ) 1 := by
  set d := Real.sqrt (1 + 4 * c ^ 2)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd_sq : d ^ 2 = 1 + 4 * c ^ 2 := Real.sq_sqrt (by positivity)
  have hden : 0 < 1 + d := by linarith
  have hlt1 : 2 * c < 1 + d := by
    by_contra hle
    push Not at hle
    nlinarith
  have hgt1 : -(1 + d) < 2 * c := by
    by_contra hge
    push Not at hge
    nlinarith
  exact ⟨(le_div_iff₀ hden).mpr (by linarith), (div_le_iff₀ hden).mpr (by linarith)⟩

private lemma lineParam_eq (c : ℝ) :
    (1 - ((2 * c) / (1 + Real.sqrt (1 + 4 * c ^ 2))) ^ 2) * c =
      (2 * c) / (1 + Real.sqrt (1 + 4 * c ^ 2)) := by
  set d := Real.sqrt (1 + 4 * c ^ 2)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd_sq : d ^ 2 = 1 + 4 * c ^ 2 := Real.sq_sqrt (by positivity)
  have hden : 1 + d ≠ 0 := by linarith
  field_simp [hden]
  linear_combination c * hd_sq

/-- Eckhoff's compactness reduction for line piercing (`main.tex:253`): if every finite
subfamily of a family `ℱ` of compact planar sets is $T^n$, then `ℱ` is $T^n$. -/
theorem isPiercedByLines_of_forall_finite_subset
    {n : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ F ∈ ℱ, IsCompact F)
    (hfin : ∀ S : Finset (Set (EuclideanSpace ℝ (Fin 2))),
      (S : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ ℱ →
        IsPiercedByLines n (S : Set (Set (EuclideanSpace ℝ (Fin 2))))) :
    IsPiercedByLines n ℱ := by
  classical
  rw [isPiercedByLines_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hemp : ℱ = ∅
    · subst hemp
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun _ hF ↦ absurd hF (Set.notMem_empty _)⟩
    · obtain ⟨F, hF⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨_, -, hpierce⟩ := isPiercedByLines_iff.mp (hfin {F} (by simpa using hF))
      obtain ⟨i, -⟩ := hpierce F (by simp)
      exact Fin.elim0 i
  · let Z := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × ↥(Set.Icc (-1 : ℝ) 1)
    let K := Fin n → Z
    have : CompactSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    have : CompactSpace ↥(Set.Icc (-1 : ℝ) 1) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    let E : Set (EuclideanSpace ℝ (Fin 2)) → Set Z := fun F ↦
      {z : Z | ∃ p ∈ F, (1 - z.2.1 ^ 2) * ⟪p, z.1.1⟫ = z.2.1}
    let C : Set (EuclideanSpace ℝ (Fin 2)) → Set K := fun F ↦
      {w : K | ∃ i : Fin n, w i ∈ E F}
    have hE_closed : ∀ F ∈ ℱ, IsClosed (E F) := fun F hF ↦ by
      let R : Set (Z × EuclideanSpace ℝ (Fin 2)) :=
        {qp | (1 - qp.1.2.1 ^ 2) * ⟪qp.2, qp.1.1.1⟫ = qp.1.2.1}
      have hR_closed : IsClosed R := by
        have hlhs : Continuous (fun qp : Z × EuclideanSpace ℝ (Fin 2) ↦
            (1 - qp.1.2.1 ^ 2) * ⟪qp.2, qp.1.1.1⟫) :=
          (continuous_const.sub ((continuous_subtype_val.comp
            (continuous_snd.comp continuous_fst)).pow 2)).mul
            (Continuous.inner continuous_snd
              (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))
        have hrhs : Continuous (fun qp : Z × EuclideanSpace ℝ (Fin 2) ↦ qp.1.2.1) :=
          continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
        exact isClosed_eq hlhs hrhs
      have hcomp_prod : IsCompact ((Set.univ ×ˢ F) ∩ R) :=
        (isCompact_univ.prod (hcomp F hF)).inter_right hR_closed
      have hEq : E F = Prod.fst '' ((Set.univ ×ˢ F) ∩ R) := by
        ext z
        simp [E, R]
      rw [hEq]
      exact (hcomp_prod.image continuous_fst).isClosed
    have hC_closed : ∀ F ∈ ℱ, IsClosed (C F) := fun F hF ↦ by
      have hEq : C F = ⋃ i : Fin n, (fun w : K ↦ w i) ⁻¹' E F := by
        ext w
        simp [C]
      rw [hEq]
      exact isClosed_iUnion_of_finite fun i ↦ (hE_closed F hF).preimage (continuous_apply i)
    have hInter_ne : (⋂ F : ↥ℱ, C F.1).Nonempty := by
      by_contra hemp
      have hdisj : Disjoint (Set.univ : Set K) (⋂ F : ↥ℱ, C F.1) :=
        Set.disjoint_left.mpr fun _ _ h ↦ hemp ⟨_, h⟩
      obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subfamily_closed
        (fun F : ↥ℱ ↦ C F.1) (fun F ↦ hC_closed F.1 F.2) hdisj
      let S : Finset (Set (EuclideanSpace ℝ (Fin 2))) := u.image Subtype.val
      have hSℱ : (S : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ ℱ := by
        intro F hF
        simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hF
        rcases hF with ⟨F', _, rfl⟩
        exact F'.2
      obtain ⟨L, hL, hpierce⟩ := isPiercedByLines_iff.mp (hfin S hSℱ)
      have hL_repr : ∀ i : Fin n, ∃ u_i : EuclideanSpace ℝ (Fin 2), ∃ c_i : ℝ,
          ‖u_i‖ = 1 ∧ (L i : Set (EuclideanSpace ℝ (Fin 2))) = {p | ⟪p, u_i⟫ = c_i} :=
        fun i ↦ isLine_iff_exists_unit_inner_eq.mp (hL i)
      choose u_vec c_val hu_norm hL_eq using hL_repr
      let w : K := fun i ↦
        (⟨u_vec i, mem_sphere_zero_iff_norm.mpr (hu_norm i)⟩,
         ⟨(2 * c_val i) / (1 + Real.sqrt (1 + 4 * c_val i ^ 2)), lineParam_mem_Icc (c_val i)⟩)
      have hw_mem : w ∈ ⋂ F ∈ u, C F.1 := by
        simp only [Set.mem_iInter]
        intro F hFu
        have hFS : F.1 ∈ S := Finset.mem_image_of_mem Subtype.val hFu
        obtain ⟨i, p, hpF, hpL⟩ := hpierce F.1 hFS
        have hpu : ⟪p, u_vec i⟫ = c_val i := by
          rw [hL_eq i, Set.mem_ofPred_eq] at hpL
          exact hpL
        refine ⟨i, p, hpF, ?_⟩
        change (1 - ((2 * c_val i) / (1 + Real.sqrt (1 + 4 * c_val i ^ 2))) ^ 2) *
            ⟪p, u_vec i⟫ =
          (2 * c_val i) / (1 + Real.sqrt (1 + 4 * c_val i ^ 2))
        rw [hpu, lineParam_eq]
      exact Set.disjoint_left.mp hu (Set.mem_univ w) hw_mem
    obtain ⟨wStar, hwStar⟩ := hInter_ne
    let L₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      lineThrough 0 (EuclideanSpace.single 0 1)
    have hL₀ : IsLine L₀ := isLine_lineThrough (by
      intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp at this)
    let L : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := fun i ↦
      if |(wStar i).2.1| < 1 then
        normalLine (wStar i).1.1 ((wStar i).2.1 / (1 - (wStar i).2.1 ^ 2))
      else L₀
    refine ⟨L, fun i ↦ ?_, fun F hF ↦ ?_⟩
    · dsimp [L]
      split_ifs
      · exact isLine_normalLine (mem_sphere_zero_iff_norm.mp (wStar i).1.2) _
      · exact hL₀
    · have hwF : wStar ∈ C F := (Set.mem_iInter.mp hwStar) ⟨F, hF⟩
      obtain ⟨i, p, hpF, hpeq⟩ := hwF
      have hmemIcc := (wStar i).2.2
      have hlt1 : |(wStar i).2.1| < 1 := by
        by_contra hge
        have hsq1 : (wStar i).2.1 ^ 2 = 1 := by
          rcases hmemIcc with ⟨h1, h2⟩
          have habs : 1 ≤ |(wStar i).2.1| := not_lt.mp hge
          rcases abs_cases (wStar i).2.1 with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
        have ht0 : (wStar i).2.1 = 0 := by
          rw [hsq1, sub_self, zero_mul] at hpeq
          exact hpeq.symm
        rw [ht0] at hsq1
        norm_num at hsq1
      have hdenom : 1 - (wStar i).2.1 ^ 2 ≠ 0 := by
        have hsq : (wStar i).2.1 ^ 2 < 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (wStar i).2.1]
        linarith
      refine ⟨i, p, hpF, ?_⟩
      dsimp [L]
      split_ifs
      rw [coe_normalLine (mem_sphere_zero_iff_norm.mp (wStar i).1.2), Set.mem_ofPred_eq]
      exact (eq_div_iff hdenom).mpr (by linear_combination hpeq)

/-- Specialization of `isPiercedByLines_of_forall_finite_subset` to families of planar convex
bodies (`main.tex:253`). -/
theorem isPiercedByLines_convexBody_of_forall_finite_subset
    {n : ℕ} {ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2)))}
    (hfin : ∀ S : Finset (ConvexBody (EuclideanSpace ℝ (Fin 2))),
      (S : Set (ConvexBody (EuclideanSpace ℝ (Fin 2)))) ⊆ ℱ →
        IsPiercedByLines n ((↑) '' (S : Set (ConvexBody (EuclideanSpace ℝ (Fin 2)))))) :
    IsPiercedByLines n ((↑) '' ℱ) := by
  classical
  refine isPiercedByLines_of_forall_finite_subset ?_ ?_
  · rintro _ ⟨K, _, rfl⟩
    exact K.isCompact
  · intro S hSℱ
    have hpre : ∀ x : S, ∃ K ∈ ℱ, (K : Set (EuclideanSpace ℝ (Fin 2))) = x.1 := fun x ↦
      hSℱ x.2
    choose g hgℱ hgeq using hpre
    let T : Finset (ConvexBody (EuclideanSpace ℝ (Fin 2))) := S.attach.image g
    have hTℱ : (T : Set (ConvexBody (EuclideanSpace ℝ (Fin 2)))) ⊆ ℱ := by
      intro K hK
      simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
        true_and, Subtype.exists] at hK
      rcases hK with ⟨F, hFS, rfl⟩
      exact hgℱ ⟨F, hFS⟩
    have himg : ((↑) '' (T : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))))) =
        (S : Set (Set (EuclideanSpace ℝ (Fin 2)))) := by
      ext F
      simp only [T, Set.mem_image, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨K, ⟨x, _, rfl⟩, rfl⟩
        exact (hgeq x).symm ▸ x.2
      · intro hFS
        exact ⟨g ⟨F, hFS⟩, ⟨⟨F, hFS⟩, Finset.mem_attach _ _, rfl⟩, hgeq ⟨F, hFS⟩⟩
    rw [← himg]
    exact hfin T hTℱ

/-! ### 2. Open-unit-ball scaling reduction -/

/-- Scale a planar convex body about the origin by a nonzero factor `c`. -/
noncomputable def scaleConvexBody (c : ℝ) (hc : c ≠ 0)
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  ⟨AffineEquiv.homothetyUnitsMulHom (0 : EuclideanSpace ℝ (Fin 2)) (Units.mk0 c hc) ''
      (K : Set (EuclideanSpace ℝ (Fin 2))),
    K.convex.affine_image _,
    K.isCompact.image (by
      have heq : (AffineEquiv.homothetyUnitsMulHom (0 : EuclideanSpace ℝ (Fin 2))
          (Units.mk0 c hc) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
          fun x ↦ c • x := by
        ext x
        simp [AffineMap.homothety_apply]
      rw [heq]
      exact continuous_const_smul c),
    K.nonempty.image _⟩

/-- Definitional unfolding of the underlying set of `scaleConvexBody`. -/
lemma scaleConvexBody_def (c : ℝ) (hc : c ≠ 0)
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    (scaleConvexBody c hc K : Set (EuclideanSpace ℝ (Fin 2))) =
      AffineEquiv.homothetyUnitsMulHom (0 : EuclideanSpace ℝ (Fin 2)) (Units.mk0 c hc) ''
        (K : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- Carrier set of `scaleConvexBody c hc K` as a homothety image. -/
lemma coe_scaleConvexBody (c : ℝ) (hc : c ≠ 0)
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    (scaleConvexBody c hc K : Set (EuclideanSpace ℝ (Fin 2))) =
      AffineEquiv.homothetyUnitsMulHom (0 : EuclideanSpace ℝ (Fin 2)) (Units.mk0 c hc) ''
        (K : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- Carrier set of `scaleConvexBody c hc K` as scalar multiplication `c • (K : Set _)`. -/
@[simp]
lemma coe_scaleConvexBody_eq_smul (c : ℝ) (hc : c ≠ 0)
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    (scaleConvexBody c hc K : Set (EuclideanSpace ℝ (Fin 2))) =
      c • (K : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_scaleConvexBody]
  ext x
  simp [Set.mem_smul_set, AffineMap.homothety_apply]

/-- `scaleConvexBody c hc K` equals scalar multiplication `c • K` on `ConvexBody`. -/
lemma scaleConvexBody_eq_smul (c : ℝ) (hc : c ≠ 0)
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    scaleConvexBody c hc K = c • K := by
  apply ConvexBody.ext
  rw [coe_scaleConvexBody_eq_smul, ConvexBody.coe_smul]

/-- Any finite family of planar convex bodies can be uniformly scaled into the open unit
disk `Metric.ball 0 1` (`main.tex:253`). -/
theorem exists_scale_subset_ball_one
    {ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2)))} (hℱ : ℱ.Finite) :
    ∃ (r : ℝ) (hr : 0 < r),
      ∀ K ∈ ℱ,
        (scaleConvexBody r⁻¹ (inv_ne_zero hr.ne') K : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  classical
  have hball_fin : ∀ S : Finset (ConvexBody (EuclideanSpace ℝ (Fin 2))),
      ∃ r : ℝ, 0 < r ∧ ∀ K ∈ S,
        (K : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨1, one_pos, fun _ h ↦ by simp at h⟩
    | @insert K S _ ih =>
      obtain ⟨r₁, hr₁, hS₁⟩ := ih
      obtain ⟨r₂, hr₂, hK₂⟩ := K.isBounded.subset_ball_lt 0 0
      refine ⟨max r₁ r₂, lt_max_of_lt_left hr₁, fun L hL ↦ ?_⟩
      simp only [Finset.mem_insert] at hL
      rcases hL with rfl | hLS
      · exact hK₂.trans (Metric.ball_subset_ball (le_max_right r₁ r₂))
      · exact (hS₁ L hLS).trans (Metric.ball_subset_ball (le_max_left r₁ r₂))
  obtain ⟨r, hr0, hrsub⟩ := hball_fin hℱ.toFinset
  refine ⟨r, hr0, fun K hK x hx ↦ ?_⟩
  rw [coe_scaleConvexBody_eq_smul] at hx
  obtain ⟨y, hyK, rfl⟩ := hx
  have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r :=
    hrsub K (hℱ.mem_toFinset.mpr hK) hyK
  rw [mem_ball_zero_iff] at hy_ball ⊢
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
  calc r⁻¹ * ‖y‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hy_ball (inv_pos.mpr hr0)
    _ = 1 := inv_mul_cancel₀ hr0.ne'

/-- Reduction to finite families inside the open unit disk (`main.tex:253`): if every finite
$C(k)$-free family of convex bodies contained in `Metric.ball 0 1` is $T^n$, then every
$C(k)$-free family of planar convex bodies is $T^n$. -/
theorem isPiercedByLines_convexBody_of_ball {k n : ℕ}
    (hball : ∀ ℱ' : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))),
      ℱ'.Finite →
      (∀ K ∈ ℱ', (K : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      IsCkFree k ((↑) '' ℱ') →
      IsPiercedByLines n ((↑) '' ℱ'))
    {ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2)))}
    (hfree : IsCkFree k ((↑) '' ℱ)) :
    IsPiercedByLines n ((↑) '' ℱ) := by
  refine isPiercedByLines_convexBody_of_forall_finite_subset fun S hSℱ ↦ ?_
  have hS_free : IsCkFree k ((↑) '' (S : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))))) :=
    hfree.mono (Set.image_mono hSℱ)
  obtain ⟨r, hr0, hsub⟩ := exists_scale_subset_ball_one S.finite_toSet
  let hr' : r⁻¹ ≠ 0 := inv_ne_zero hr0.ne'
  let e := AffineEquiv.homothetyUnitsMulHom (0 : EuclideanSpace ℝ (Fin 2)) (Units.mk0 r⁻¹ hr')
  let ℱ' : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))) :=
    scaleConvexBody r⁻¹ hr' '' (S : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))))
  have hℱ'_fin : ℱ'.Finite := S.finite_toSet.image _
  have hℱ'_ball : ∀ K' ∈ ℱ', (K' : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rintro _ ⟨K, hK, rfl⟩
    exact hsub K hK
  have hImg : ((↑) '' ℱ') =
      (fun F ↦ e '' F) '' ((↑) '' (S : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))))) := by
    ext F
    simp only [ℱ', Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨K, hK, rfl⟩, rfl⟩
      exact ⟨(K : Set _), ⟨K, hK, rfl⟩, (coe_scaleConvexBody r⁻¹ hr' K).symm⟩
    · rintro ⟨_, ⟨K, hK, rfl⟩, rfl⟩
      exact ⟨scaleConvexBody r⁻¹ hr' K, ⟨K, hK, rfl⟩, coe_scaleConvexBody r⁻¹ hr' K⟩
  have hℱ'_free : IsCkFree k ((↑) '' ℱ') := by
    rw [hImg, isCkFree_image_affineEquiv_iff]
    exact hS_free
  have hpierce' := hball ℱ' hℱ'_fin hℱ'_ball hℱ'_free
  rw [hImg, isPiercedByLines_image_affineEquiv_iff] at hpierce'
  exact hpierce'

/-! ### 3. Non-monotonicity witness for Figure `fig:C(5)-free` -/

private def boxSet (x₀ x₁ y₀ y₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | x₀ ≤ p 0 ∧ p 0 ≤ x₁ ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₁}

private lemma boxSet_eq_image (x₀ x₁ y₀ y₁ : ℝ) :
    boxSet x₀ x₁ y₀ y₁ =
      (fun xy : ℝ × ℝ ↦
        xy.1 • EuclideanSpace.single 0 (1 : ℝ) +
          xy.2 • EuclideanSpace.single 1 (1 : ℝ)) ''
        (Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁) := by
  ext p
  simp only [boxSet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨hx₀, hx₁, hy₀, hy₁⟩
    refine ⟨p 0, p 1, ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩, ?_⟩
    ext k
    fin_cases k <;> simp
  · rintro ⟨x, y, ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩, rfl⟩
    simp [hx₀, hx₁, hy₀, hy₁]

private noncomputable def boxBody (x₀ x₁ y₀ y₁ : ℝ) (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := boxSet x₀ x₁ y₀ y₁
  convex' := by
    intro p hp q hq a b ha hb hab
    rcases hp with ⟨hpx₀, hpx₁, hpy₀, hpy₁⟩
    rcases hq with ⟨hqx₀, hqx₁, hqy₀, hqy₁⟩
    simp only [boxSet, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc x₀ = (a + b) * x₀ := by rw [hab, one_mul]
        _ = a * x₀ + b * x₀ := add_mul a b x₀
        _ ≤ a * p 0 + b * q 0 :=
          add_le_add (mul_le_mul_of_nonneg_left hpx₀ ha) (mul_le_mul_of_nonneg_left hqx₀ hb)
    · calc a * p 0 + b * q 0 ≤ a * x₁ + b * x₁ :=
          add_le_add (mul_le_mul_of_nonneg_left hpx₁ ha) (mul_le_mul_of_nonneg_left hqx₁ hb)
        _ = (a + b) * x₁ := (add_mul a b x₁).symm
        _ = x₁ := by rw [hab, one_mul]
    · calc y₀ = (a + b) * y₀ := by rw [hab, one_mul]
        _ = a * y₀ + b * y₀ := add_mul a b y₀
        _ ≤ a * p 1 + b * q 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hpy₀ ha) (mul_le_mul_of_nonneg_left hqy₀ hb)
    · calc a * p 1 + b * q 1 ≤ a * y₁ + b * y₁ :=
          add_le_add (mul_le_mul_of_nonneg_left hpy₁ ha) (mul_le_mul_of_nonneg_left hqy₁ hb)
        _ = (a + b) * y₁ := (add_mul a b y₁).symm
        _ = y₁ := by rw [hab, one_mul]
  isCompact' := by
    rw [boxSet_eq_image]
    exact (isCompact_Icc.prod isCompact_Icc).image
      ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
  nonempty' := by
    refine ⟨WithLp.toLp 2 ![x₀, y₀], ?_⟩
    simp [boxSet, hx, hy]

/-- The five planar convex bodies forming the non-monotonicity witness of Figure
`fig:C(5)-free` (`main.tex:134, 138-143`): four axis-aligned squares in quadrants
`Q₂`, `Q₁`, `Q₄`, `Q₃` (`0`..`3`) together with the separating horizontal segment
`[-5, 5] × {0}` (`4`). -/
noncomputable def nonMonotoneWitnessBody : Fin 5 → ConvexBody (EuclideanSpace ℝ (Fin 2))
  | 0 => boxBody (-5) (-1) 1 5 (by norm_num) (by norm_num)
  | 1 => boxBody 1 5 1 5 (by norm_num) (by norm_num)
  | 2 => boxBody 1 5 (-5) (-1) (by norm_num) (by norm_num)
  | 3 => boxBody (-5) (-1) (-5) (-1) (by norm_num) (by norm_num)
  | 4 => boxBody (-5) 5 0 0 (by norm_num) (by norm_num)

/-- Carrier sets of the five convex bodies in `nonMonotoneWitnessBody`. -/
lemma coe_nonMonotoneWitnessBody (i : Fin 5) :
    (nonMonotoneWitnessBody i : Set (EuclideanSpace ℝ (Fin 2))) =
      ![{p | -5 ≤ p 0 ∧ p 0 ≤ -1 ∧ 1 ≤ p 1 ∧ p 1 ≤ 5},
        {p | 1 ≤ p 0 ∧ p 0 ≤ 5 ∧ 1 ≤ p 1 ∧ p 1 ≤ 5},
        {p | 1 ≤ p 0 ∧ p 0 ≤ 5 ∧ -5 ≤ p 1 ∧ p 1 ≤ -1},
        {p | -5 ≤ p 0 ∧ p 0 ≤ -1 ∧ -5 ≤ p 1 ∧ p 1 ≤ -1},
        {p | -5 ≤ p 0 ∧ p 0 ≤ 5 ∧ 0 ≤ p 1 ∧ p 1 ≤ 0}] i := by
  fin_cases i <;> simp [nonMonotoneWitnessBody, boxBody, boxSet]

/-- The five convex bodies in `nonMonotoneWitnessBody` are pairwise disjoint. -/
theorem nonMonotoneWitnessBody_pairwise_disjoint :
    Pairwise (fun i j : Fin 5 ↦
      Disjoint (nonMonotoneWitnessBody i : Set (EuclideanSpace ℝ (Fin 2)))
        (nonMonotoneWitnessBody j : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro p hpi hpj
  rw [coe_nonMonotoneWitnessBody] at hpi hpj
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (rcases hpi with ⟨_, _, _, _⟩; rcases hpj with ⟨_, _, _, _⟩; linarith)

private lemma witness_coe_injective :
    Function.Injective (fun i : Fin 5 ↦
      (nonMonotoneWitnessBody i : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  have hdisj : Disjoint (nonMonotoneWitnessBody i : Set (EuclideanSpace ℝ (Fin 2)))
      (nonMonotoneWitnessBody j : Set (EuclideanSpace ℝ (Fin 2))) :=
    nonMonotoneWitnessBody_pairwise_disjoint hne
  rw [hij, disjoint_self, Set.bot_eq_empty] at hdisj
  obtain ⟨p, hp⟩ := (nonMonotoneWitnessBody j).nonempty
  rw [hdisj] at hp
  exact hp

/-- The five convex bodies in `nonMonotoneWitnessBody` are pairwise distinct. -/
theorem nonMonotoneWitnessBody_injective :
    Function.Injective nonMonotoneWitnessBody :=
  fun _ _ h ↦ witness_coe_injective (congrArg ConvexBody.carrier h)

/-- The five-set family of Figure `fig:C(5)-free` (`main.tex:134, 138-143`). -/
noncomputable def nonMonotoneWitnessFamily : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))) :=
  Set.range nonMonotoneWitnessBody

/-- Definitional unfolding of `nonMonotoneWitnessFamily`. -/
lemma nonMonotoneWitnessFamily_def :
    nonMonotoneWitnessFamily = Set.range nonMonotoneWitnessBody := by
  rfl

/-- Membership characterization for `nonMonotoneWitnessFamily`. -/
@[simp]
lemma mem_nonMonotoneWitnessFamily_iff (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    K ∈ nonMonotoneWitnessFamily ↔ ∃ i : Fin 5, nonMonotoneWitnessBody i = K := by
  rfl

private noncomputable def lp2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma lp2_mid_eq {px py ux uy vx vy : ℝ}
    (hx : (1 / 2 : ℝ) * ux + (1 / 2 : ℝ) * vx = px)
    (hy : (1 / 2 : ℝ) * uy + (1 / 2 : ℝ) * vy = py) :
    (1 / 2 : ℝ) • lp2 ux uy + (1 / 2 : ℝ) • lp2 vx vy = lp2 px py := by
  ext k
  fin_cases k
  · simpa [lp2] using hx
  · simpa [lp2] using hy

private lemma mem_hull_left {i j : Fin 5} {x y : ℝ}
    (h : lp2 x y ∈ (nonMonotoneWitnessBody i : Set (EuclideanSpace ℝ (Fin 2)))) :
    lp2 x y ∈ convexHull ℝ ((nonMonotoneWitnessBody i : Set (EuclideanSpace ℝ (Fin 2))) ∪
      (nonMonotoneWitnessBody j : Set (EuclideanSpace ℝ (Fin 2)))) :=
  subset_convexHull ℝ _ (Or.inl h)

private lemma mem_hull_right {i j : Fin 5} {x y : ℝ}
    (h : lp2 x y ∈ (nonMonotoneWitnessBody j : Set (EuclideanSpace ℝ (Fin 2)))) :
    lp2 x y ∈ convexHull ℝ ((nonMonotoneWitnessBody i : Set (EuclideanSpace ℝ (Fin 2))) ∪
      (nonMonotoneWitnessBody j : Set (EuclideanSpace ℝ (Fin 2)))) :=
  subset_convexHull ℝ _ (Or.inr h)

private lemma mem_hull_mid {i j : Fin 5} {ux uy vx vy px py : ℝ}
    (hu : lp2 ux uy ∈ (nonMonotoneWitnessBody i : Set (EuclideanSpace ℝ (Fin 2))))
    (hv : lp2 vx vy ∈ (nonMonotoneWitnessBody j : Set (EuclideanSpace ℝ (Fin 2))))
    (hx : (1 / 2 : ℝ) * ux + (1 / 2 : ℝ) * vx = px := by norm_num)
    (hy : (1 / 2 : ℝ) * uy + (1 / 2 : ℝ) * vy = py := by norm_num) :
    lp2 px py ∈ convexHull ℝ ((nonMonotoneWitnessBody i : Set (EuclideanSpace ℝ (Fin 2))) ∪
      (nonMonotoneWitnessBody j : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [← lp2_mid_eq hx hy]
  exact (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ (Or.inl hu)) (subset_convexHull ℝ _ (Or.inr hv))
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩

private noncomputable def witnessRep : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => lp2 (-2) 2
  | 1 => lp2 2 2
  | 2 => lp2 2 (-2)
  | 3 => lp2 (-2) (-2)
  | 4 => lp2 0 0

private lemma witnessRep_mem (i : Fin 5) :
    witnessRep i ∈ (nonMonotoneWitnessBody i : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_nonMonotoneWitnessBody]
  fin_cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [witnessRep, lp2] <;> norm_num

private lemma mid_top_bot_mem_seg {a b : Fin 5} (ha : a.1 < 2) (hb1 : 2 ≤ b.1) (hb2 : b.1 < 4) :
    ((1 / 2 : ℝ) • witnessRep a + (1 / 2 : ℝ) • witnessRep b) ∈
      (nonMonotoneWitnessBody 4 : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hax : -2 ≤ witnessRep a 0 ∧ witnessRep a 0 ≤ 2 := by
    fin_cases a <;> simp at ha ⊢ <;> norm_num [witnessRep, lp2]
  have hay : witnessRep a 1 = 2 := by
    fin_cases a <;> simp at ha ⊢ <;> norm_num [witnessRep, lp2]
  have hbx : -2 ≤ witnessRep b 0 ∧ witnessRep b 0 ≤ 2 := by
    fin_cases b <;> simp at hb1 hb2 ⊢ <;> norm_num [witnessRep, lp2]
  have hby : witnessRep b 1 = -2 := by
    fin_cases b <;> simp at hb1 hb2 ⊢ <;> norm_num [witnessRep, lp2]
  rw [coe_nonMonotoneWitnessBody]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hay, hby] <;>
    linarith

private lemma witness_hull_disjoint_seg_imp {a b : Fin 5}
    (hdisj : Disjoint (nonMonotoneWitnessBody 4 : Set (EuclideanSpace ℝ (Fin 2)))
      (convexHull ℝ ((nonMonotoneWitnessBody a : Set (EuclideanSpace ℝ (Fin 2))) ∪
        (nonMonotoneWitnessBody b : Set (EuclideanSpace ℝ (Fin 2)))))) :
    (a.1 < 2 ∧ b.1 < 2) ∨ (2 ≤ a.1 ∧ a.1 < 4 ∧ 2 ≤ b.1 ∧ b.1 < 4) := by
  have hcross : ∀ {u v : Fin 5}, u.1 < 2 → 2 ≤ v.1 → v.1 < 4 →
      Disjoint (nonMonotoneWitnessBody 4 : Set (EuclideanSpace ℝ (Fin 2)))
        (convexHull ℝ ((nonMonotoneWitnessBody u : Set (EuclideanSpace ℝ (Fin 2))) ∪
          (nonMonotoneWitnessBody v : Set (EuclideanSpace ℝ (Fin 2))))) → False := by
    intro u v hu hv1 hv2 huv
    have hmid_mem : ((1 / 2 : ℝ) • witnessRep u + (1 / 2 : ℝ) • witnessRep v) ∈
        convexHull ℝ ((nonMonotoneWitnessBody u : Set (EuclideanSpace ℝ (Fin 2))) ∪
          (nonMonotoneWitnessBody v : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (Or.inl (witnessRep_mem u)))
        (subset_convexHull ℝ _ (Or.inr (witnessRep_mem v)))
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    exact Set.disjoint_left.mp huv (mid_top_bot_mem_seg hu hv1 hv2) hmid_mem
  by_cases ha4 : a = 4
  · subst ha4
    exact absurd (subset_convexHull ℝ _ (Or.inl (witnessRep_mem 4)))
      (Set.disjoint_left.mp hdisj (witnessRep_mem 4))
  · by_cases hb4 : b = 4
    · subst hb4
      exact absurd (subset_convexHull ℝ _ (Or.inr (witnessRep_mem 4)))
        (Set.disjoint_left.mp hdisj (witnessRep_mem 4))
    · have ha_lt : a.1 < 4 := by omega
      have hb_lt : b.1 < 4 := by omega
      by_cases ha2 : a.1 < 2 <;> by_cases hb2 : b.1 < 2
      · exact Or.inl ⟨ha2, hb2⟩
      · exact absurd hdisj (hcross ha2 (by omega) hb_lt)
      · rw [Set.union_comm] at hdisj
        exact absurd hdisj (hcross hb2 (by omega) ha_lt)
      · exact Or.inr ⟨by omega, ha_lt, by omega, hb_lt⟩

/-- The family `nonMonotoneWitnessFamily` is $C(5)$-free (`main.tex:134, 138-143`): any
five-cycle `F` uses the separating horizontal segment `nonMonotoneWitnessBody 4` at some
index `m`, forcing both disjoint opposite pairs `{m + 2, m + 3}` and `{m + 1, m + 2}` to
stay on the same side of the horizontal segment, which puts three distinct squares on the
same side of `y = 0`. -/
theorem nonMonotoneWitnessFamily_isCkFree_five :
    IsCkFree 5 ((↑) '' nonMonotoneWitnessFamily) := by
  rw [isCkFree_def]
  rintro ⟨F, hF, hC5⟩
  obtain ⟨hinjF, hdisjF⟩ := (isCk_of_four_le_iff_add (by omega : 4 ≤ 5) F).mp hC5
  have hpre : ∀ i : Fin 5, ∃ j : Fin 5,
      (nonMonotoneWitnessBody j : Set (EuclideanSpace ℝ (Fin 2))) = F i := fun i ↦ by
    rcases hF i with ⟨K, ⟨j, rfl⟩, hK⟩
    exact ⟨j, hK⟩
  choose g hg using hpre
  have hg_inj : Function.Injective g := fun i j hij ↦
    hinjF (by rw [← hg i, ← hg j, hij])
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩
  obtain ⟨m, hm⟩ := hg_bij.surjective 4
  have hedge1 : Disjoint ({m, m + 1} : Finset (Fin 5)) {m + 2, (m + 2) + 1} := by
    fin_cases m <;> decide
  have hedge2 : Disjoint ({m + 4, (m + 4) + 1} : Finset (Fin 5)) {m + 1, (m + 1) + 1} := by
    fin_cases m <;> decide
  have hm_succ4 : (m + 4) + 1 = m := by
    fin_cases m <;> decide
  have hm_succ2 : (m + 2) + 1 = m + 3 := by
    fin_cases m <;> decide
  have hm_succ1 : (m + 1) + 1 = m + 2 := by
    fin_cases m <;> decide
  have hseg1 : Disjoint (nonMonotoneWitnessBody 4 : Set (EuclideanSpace ℝ (Fin 2)))
      (convexHull ℝ ((nonMonotoneWitnessBody (g (m + 2)) : Set (EuclideanSpace ℝ (Fin 2))) ∪
        (nonMonotoneWitnessBody (g (m + 3)) : Set (EuclideanSpace ℝ (Fin 2))))) := by
    have hsub : (nonMonotoneWitnessBody 4 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        convexHull ℝ (F m ∪ F (m + 1)) := by
      rw [← hm, hg m]
      exact Set.subset_union_left.trans (subset_convexHull ℝ _)
    have hdj := hdisjF m (m + 2) hedge1
    rw [hm_succ2, ← hg (m + 2), ← hg (m + 3)] at hdj
    exact hdj.mono_left hsub
  have hseg2 : Disjoint (nonMonotoneWitnessBody 4 : Set (EuclideanSpace ℝ (Fin 2)))
      (convexHull ℝ ((nonMonotoneWitnessBody (g (m + 1)) : Set (EuclideanSpace ℝ (Fin 2))) ∪
        (nonMonotoneWitnessBody (g (m + 2)) : Set (EuclideanSpace ℝ (Fin 2))))) := by
    have hsub : (nonMonotoneWitnessBody 4 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        convexHull ℝ (F (m + 4) ∪ F ((m + 4) + 1)) := by
      rw [hm_succ4, ← hm, hg m]
      exact Set.subset_union_right.trans (subset_convexHull ℝ _)
    have hdj := hdisjF (m + 4) (m + 1) hedge2
    rw [hm_succ1, ← hg (m + 1), ← hg (m + 2)] at hdj
    exact hdj.mono_left hsub
  have hne12 : (g (m + 1)).1 ≠ (g (m + 2)).1 :=
    Fin.val_ne_of_ne (hg_inj.ne (by fin_cases m <;> decide))
  have hne23 : (g (m + 2)).1 ≠ (g (m + 3)).1 :=
    Fin.val_ne_of_ne (hg_inj.ne (by fin_cases m <;> decide))
  have hne13 : (g (m + 1)).1 ≠ (g (m + 3)).1 :=
    Fin.val_ne_of_ne (hg_inj.ne (by fin_cases m <;> decide))
  have hside23 := witness_hull_disjoint_seg_imp hseg1
  have hside12 := witness_hull_disjoint_seg_imp hseg2
  omega

private lemma isTightTriple_symm12 {A B C : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsTightTriple A B C) : IsTightTriple B A C := by
  rw [isTightTriple_def] at h ⊢
  obtain ⟨p, ⟨hpAB, hpBC⟩, hpCA⟩ := h
  exact ⟨p, ⟨by rwa [Set.union_comm], by rwa [Set.union_comm]⟩, by rwa [Set.union_comm]⟩

private lemma isTightTriple_symm23 {A B C : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsTightTriple A B C) : IsTightTriple A C B := by
  rw [isTightTriple_def] at h ⊢
  obtain ⟨p, ⟨hpAB, hpBC⟩, hpCA⟩ := h
  exact ⟨p, ⟨by rwa [Set.union_comm], by rwa [Set.union_comm]⟩, by rwa [Set.union_comm]⟩

private lemma pt0 (x y : ℝ) (h : -5 ≤ x ∧ x ≤ -1 ∧ 1 ≤ y ∧ y ≤ 5 := by norm_num) :
    lp2 x y ∈ (nonMonotoneWitnessBody 0 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_nonMonotoneWitnessBody]; exact h

private lemma pt1 (x y : ℝ) (h : 1 ≤ x ∧ x ≤ 5 ∧ 1 ≤ y ∧ y ≤ 5 := by norm_num) :
    lp2 x y ∈ (nonMonotoneWitnessBody 1 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_nonMonotoneWitnessBody]; exact h

private lemma pt2 (x y : ℝ) (h : 1 ≤ x ∧ x ≤ 5 ∧ -5 ≤ y ∧ y ≤ -1 := by norm_num) :
    lp2 x y ∈ (nonMonotoneWitnessBody 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_nonMonotoneWitnessBody]; exact h

private lemma pt3 (x y : ℝ) (h : -5 ≤ x ∧ x ≤ -1 ∧ -5 ≤ y ∧ y ≤ -1 := by norm_num) :
    lp2 x y ∈ (nonMonotoneWitnessBody 3 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_nonMonotoneWitnessBody]; exact h

private lemma pt4 (x y : ℝ) (h : -5 ≤ x ∧ x ≤ 5 ∧ 0 ≤ y ∧ y ≤ 0 := by norm_num) :
    lp2 x y ∈ (nonMonotoneWitnessBody 4 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_nonMonotoneWitnessBody]; exact h

private lemma witness_isTightTriple_of_lt {a b c : Fin 5} (hab : a < b) (hbc : b < c) :
    IsTightTriple (nonMonotoneWitnessBody a : Set (EuclideanSpace ℝ (Fin 2)))
      (nonMonotoneWitnessBody b : Set (EuclideanSpace ℝ (Fin 2)))
      (nonMonotoneWitnessBody c : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [isTightTriple_def]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    try exact absurd (hab.trans hbc) (by decide)
  all_goals
    try exact absurd hab (by decide)
  all_goals
    try exact absurd hbc (by decide)
  · exact ⟨lp2 2 2, ⟨mem_hull_right (pt1 2 2), mem_hull_left (pt1 2 2)⟩,
      mem_hull_mid (pt2 5 (-1)) (pt0 (-1) 5)⟩
  · exact ⟨lp2 (-2) 2, ⟨mem_hull_left (pt0 (-2) 2), mem_hull_mid (pt1 1 5) (pt3 (-5) (-1))⟩,
      mem_hull_right (pt0 (-2) 2)⟩
  · exact ⟨lp2 0 1, ⟨mem_hull_mid (pt0 (-1) 1) (pt1 1 1), mem_hull_mid (pt1 1 2) (pt4 (-1) 0)⟩,
      mem_hull_mid (pt4 1 0) (pt0 (-1) 2)⟩
  · exact ⟨lp2 (-2) (-2),
      ⟨mem_hull_mid (pt0 (-5) 1) (pt2 1 (-5)), mem_hull_right (pt3 (-2) (-2))⟩,
      mem_hull_left (pt3 (-2) (-2))⟩
  · exact ⟨lp2 0 0, ⟨mem_hull_mid (pt0 (-2) 2) (pt2 2 (-2)), mem_hull_right (pt4 0 0)⟩,
      mem_hull_left (pt4 0 0)⟩
  · exact ⟨lp2 (-2) 0, ⟨mem_hull_mid (pt0 (-2) 2) (pt3 (-2) (-2)), mem_hull_right (pt4 (-2) 0)⟩,
      mem_hull_left (pt4 (-2) 0)⟩
  · exact ⟨lp2 2 (-2), ⟨mem_hull_right (pt2 2 (-2)), mem_hull_left (pt2 2 (-2))⟩,
      mem_hull_mid (pt3 (-1) (-5)) (pt1 5 1)⟩
  · exact ⟨lp2 2 0, ⟨mem_hull_mid (pt1 2 2) (pt2 2 (-2)), mem_hull_right (pt4 2 0)⟩,
      mem_hull_left (pt4 2 0)⟩
  · exact ⟨lp2 0 0, ⟨mem_hull_mid (pt1 2 2) (pt3 (-2) (-2)), mem_hull_right (pt4 0 0)⟩,
      mem_hull_left (pt4 0 0)⟩
  · exact ⟨lp2 0 (-1),
      ⟨mem_hull_mid (pt2 1 (-1)) (pt3 (-1) (-1)), mem_hull_mid (pt3 (-1) (-2)) (pt4 1 0)⟩,
      mem_hull_mid (pt4 (-1) 0) (pt2 1 (-2))⟩

private lemma witness_isTightTriple_of_ne {a b c : Fin 5}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    IsTightTriple (nonMonotoneWitnessBody a : Set (EuclideanSpace ℝ (Fin 2)))
      (nonMonotoneWitnessBody b : Set (EuclideanSpace ℝ (Fin 2)))
      (nonMonotoneWitnessBody c : Set (EuclideanSpace ℝ (Fin 2))) := by
  suffices hsort : ∀ x y z : Fin 5, x < y → y ≠ z → z ≠ x →
      IsTightTriple (nonMonotoneWitnessBody x : Set (EuclideanSpace ℝ (Fin 2)))
        (nonMonotoneWitnessBody y : Set (EuclideanSpace ℝ (Fin 2)))
        (nonMonotoneWitnessBody z : Set (EuclideanSpace ℝ (Fin 2))) by
    rcases lt_or_gt_of_ne hab with hab' | hba'
    · exact hsort a b c hab' hbc hca
    · exact isTightTriple_symm12 (hsort b a c hba' hca.symm hbc.symm)
  intro x y z hxy hyz hzx
  rcases lt_or_gt_of_ne hyz with hyz' | hzy'
  · exact witness_isTightTriple_of_lt hxy hyz'
  · refine isTightTriple_symm23 ?_
    rcases lt_or_gt_of_ne hzx.symm with hxz' | hzx'
    · exact witness_isTightTriple_of_lt hxz' hzy'
    · exact isTightTriple_symm12 (witness_isTightTriple_of_lt hzx' hxy)

/-- The family `nonMonotoneWitnessFamily` is $C(3)$-free (`main.tex:134, 138-143`), because
every three distinct sets in the five-set family form a tight triple. -/
theorem nonMonotoneWitnessFamily_isCkFree_three :
    IsCkFree 3 ((↑) '' nonMonotoneWitnessFamily) := by
  rw [isCkFree_def]
  rintro ⟨F, hF, hC3⟩
  rw [isCk_three_iff] at hC3
  have hpre : ∀ i : Fin 3, ∃ j : Fin 5,
      (nonMonotoneWitnessBody j : Set (EuclideanSpace ℝ (Fin 2))) = F i := fun i ↦ by
    rcases hF i with ⟨K, ⟨j, rfl⟩, hK⟩
    exact ⟨j, hK⟩
  choose g hg using hpre
  have hg_inj : Function.Injective g := fun i j hij ↦
    hC3.1 (by rw [← hg i, ← hg j, hij])
  have htight := witness_isTightTriple_of_ne (a := g 0) (b := g 1) (c := g 2)
    (fun h ↦ absurd (hg_inj h) (by decide))
    (fun h ↦ absurd (hg_inj h) (by decide))
    (fun h ↦ absurd (hg_inj h) (by decide))
  rw [hg 0, hg 1, hg 2] at htight
  exact hC3.2.2 htight

private lemma convex_lt_coord (k : Fin 2) (c : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | c < p k} := by
  intro p hp q hq a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simpa [show b = 1 by linarith] using hq
  · have hp' : c < p k := hp
    have hq' : c < q k := hq
    change c < (a • p + b • q) k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := add_mul a b c
      _ < a * p k + b * q k :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp' hapos)
          (mul_le_mul_of_nonneg_left hq'.le hb)

private lemma convex_coord_lt (k : Fin 2) (c : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | p k < c} := by
  intro p hp q hq a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simpa [show b = 1 by linarith] using hq
  · have hp' : p k < c := hp
    have hq' : q k < c := hq
    change (a • p + b • q) k < c
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc a * p k + b * q k < a * c + b * c :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp' hapos)
          (mul_le_mul_of_nonneg_left hq'.le hb)
      _ = (a + b) * c := (add_mul a b c).symm
      _ = c := by rw [hab, one_mul]

private lemma witness_subset_pos_y {i : Fin 5} (hi : i = 0 ∨ i = 1) :
    (nonMonotoneWitnessBody i : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | 0 < p 1} := by
  intro p hp
  rw [coe_nonMonotoneWitnessBody] at hp
  rcases hi with rfl | rfl <;> rcases hp with ⟨_, _, _, _⟩ <;> dsimp only [Set.mem_ofPred_eq] <;>
    linarith

private lemma witness_subset_neg_y {i : Fin 5} (hi : i = 2 ∨ i = 3) :
    (nonMonotoneWitnessBody i : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 1 < 0} := by
  intro p hp
  rw [coe_nonMonotoneWitnessBody] at hp
  rcases hi with rfl | rfl <;> rcases hp with ⟨_, _, _, _⟩ <;> dsimp only [Set.mem_ofPred_eq] <;>
    linarith

private lemma witness_subset_pos_x {i : Fin 5} (hi : i = 1 ∨ i = 2) :
    (nonMonotoneWitnessBody i : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0} := by
  intro p hp
  rw [coe_nonMonotoneWitnessBody] at hp
  rcases hi with rfl | rfl <;> rcases hp with ⟨_, _, _, _⟩ <;> dsimp only [Set.mem_ofPred_eq] <;>
    linarith

private lemma witness_subset_neg_x {i : Fin 5} (hi : i = 3 ∨ i = 0) :
    (nonMonotoneWitnessBody i : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 0 < 0} := by
  intro p hp
  rw [coe_nonMonotoneWitnessBody] at hp
  rcases hi with rfl | rfl <;> rcases hp with ⟨_, _, _, _⟩ <;> dsimp only [Set.mem_ofPred_eq] <;>
    linarith

/-- The family `nonMonotoneWitnessFamily` is not $C(4)$-free (`main.tex:134, 138-143`), as
its four axis-aligned squares in cyclic quadrant order form a $C(4)$. -/
theorem nonMonotoneWitnessFamily_not_isCkFree_four :
    ¬ IsCkFree 4 ((↑) '' nonMonotoneWitnessFamily) := by
  rw [isCkFree_def]
  intro hfree
  apply hfree
  let F : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ (nonMonotoneWitnessBody ⟨i.1, by omega⟩ : Set (EuclideanSpace ℝ (Fin 2)))
  refine ⟨F, fun i ↦ ⟨nonMonotoneWitnessBody ⟨i.1, by omega⟩, ⟨_, rfl⟩, rfl⟩, ?_⟩
  rw [isCk_of_four_le_iff_add (le_refl 4)]
  refine ⟨fun i j hij ↦ Fin.ext (Fin.mk.inj (witness_coe_injective hij)), fun i j hdisj ↦ ?_⟩
  have hdy : Disjoint {p : EuclideanSpace ℝ (Fin 2) | 0 < p 1}
      {p : EuclideanSpace ℝ (Fin 2) | p 1 < 0} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      dsimp only [Set.mem_ofPred_eq] at h1 h2
      linarith
  have hdx : Disjoint {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0}
      {p : EuclideanSpace ℝ (Fin 2) | p 0 < 0} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      dsimp only [Set.mem_ofPred_eq] at h1 h2
      linarith
  fin_cases i <;> fin_cases j <;> first | exact absurd hdisj (by decide) | dsimp only [F]
  · rw [show ((⟨0, by decide⟩ : Fin 4) + 1) = 1 by decide,
      show ((⟨2, by decide⟩ : Fin 4) + 1) = 3 by decide]
    exact hdy.mono
      (convexHull_min (Set.union_subset (witness_subset_pos_y (Or.inl rfl))
        (witness_subset_pos_y (Or.inr rfl))) (convex_lt_coord 1 0))
      (convexHull_min (Set.union_subset (witness_subset_neg_y (Or.inl rfl))
        (witness_subset_neg_y (Or.inr rfl))) (convex_coord_lt 1 0))
  · rw [show ((⟨1, by decide⟩ : Fin 4) + 1) = 2 by decide,
      show ((⟨3, by decide⟩ : Fin 4) + 1) = 0 by decide]
    exact hdx.mono
      (convexHull_min (Set.union_subset (witness_subset_pos_x (Or.inl rfl))
        (witness_subset_pos_x (Or.inr rfl))) (convex_lt_coord 0 0))
      (convexHull_min (Set.union_subset (witness_subset_neg_x (Or.inl rfl))
        (witness_subset_neg_x (Or.inr rfl))) (convex_coord_lt 0 0))
  · rw [show ((⟨2, by decide⟩ : Fin 4) + 1) = 3 by decide,
      show ((⟨0, by decide⟩ : Fin 4) + 1) = 1 by decide]
    exact hdy.symm.mono
      (convexHull_min (Set.union_subset (witness_subset_neg_y (Or.inl rfl))
        (witness_subset_neg_y (Or.inr rfl))) (convex_coord_lt 1 0))
      (convexHull_min (Set.union_subset (witness_subset_pos_y (Or.inl rfl))
        (witness_subset_pos_y (Or.inr rfl))) (convex_lt_coord 1 0))
  · rw [show ((⟨3, by decide⟩ : Fin 4) + 1) = 0 by decide,
      show ((⟨1, by decide⟩ : Fin 4) + 1) = 2 by decide]
    exact hdx.symm.mono
      (convexHull_min (Set.union_subset (witness_subset_neg_x (Or.inl rfl))
        (witness_subset_neg_x (Or.inr rfl))) (convex_coord_lt 0 0))
      (convexHull_min (Set.union_subset (witness_subset_pos_x (Or.inl rfl))
        (witness_subset_pos_x (Or.inr rfl))) (convex_lt_coord 0 0))

end Papers.arxiv_2204_10490
