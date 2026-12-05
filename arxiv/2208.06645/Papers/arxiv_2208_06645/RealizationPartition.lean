module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John K. Aceti, Jeremy Brazas, "Elements of
   higher homotopy groups undetectable by polyhedral approximation", arXiv:2208.06645 (v1),
   https://arxiv.org/abs/2208.06645, DOI: https://doi.org/10.2140/pjm.2023.322.221. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.PartitionOfUnity
public import Papers.arxiv_2208_06645.NerveCanonicalMap

import all Papers.arxiv_2208_06645.OpenCover
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.Lattice

/-!
# Partitions of Unity on Weak Simplicial Realizations and Normal Pointed Covers

Milnor's locally finite bumped partition of unity subordinate to the open vertex stars of any weak
simplicial realization `|K|`, together with the partition-of-unity characterization of
`PointedOpenCover.IsNormal`, unconditional closure of normal pointed open covers under binary
intersections, and normality of pulled-back open-star covers on arbitrary topological spaces.

## Main declarations

- `Papers.arxiv_2208_06645.exists_partitionOfUnity_openStarRealization`: locally finite partition
  of unity `ρ` on `|K|` subordinate to `K.openStarRealization` with `ρ v₀ k₀ = 1`.
- `Papers.arxiv_2208_06645.PointedOpenCover.isNormal_iff_exists_partitionOfUnity`: equivalence
  between `𝒰.IsNormal` and existence of a subordinate partition of unity evaluating to `1` at `x₀`.
- `Papers.arxiv_2208_06645.PointedOpenCover.IsNormal.inter`: binary intersections of normal
  pointed open covers are normal on any topological space.
- `Papers.arxiv_2208_06645.isNormal_openStarPreimageCover`: pulling back the open-star cover of
  `|K|` along a based continuous map `f : C(X, |K|)` produces a normal pointed open cover.

## Source correspondence

- `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v1`,
  Section 1, line 202; Section 2.2, lines 259–275): normal pointed open covers `Λ`, subordinate
  partitions of unity with `ϕ_{U₀}(x₀) = 1`, directedness under refinement, and polyhedral
  open-star pullbacks.

## Formalization Notes

None.
-/

public section
noncomputable section

open Set Filter TopologicalSpace AbstractSimplicialComplex
open scoped Topology

universe u v

namespace Papers.arxiv_2208_06645

/-! ### Milnor's bumped partition of unity on a weak simplicial realization -/

private theorem continuous_sum_finset {α Z : Type*} [TopologicalSpace Z] (s : Finset α)
    {g : α → Z → ℝ} (hg : ∀ a ∈ s, Continuous (g a)) : Continuous fun z ↦ ∑ a ∈ s, g a z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

section RealizationHelpers

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

private theorem coord_add_sum_le_one (y : Realization K) {S : Finset ι} {v : ι} (hv : v ∉ S) :
    y.1 v + ∑ u ∈ S, y.1 u ≤ 1 := by
  classical
  have htot : ∑ u ∈ insert v S ∪ y.1.support, y.1 u = 1 :=
    (Finsupp.sum_of_support_subset y.1 Finset.subset_union_right (fun _ r ↦ r)
      (fun _ _ ↦ rfl)).symm.trans (Realization.sum_eq_one K y)
  rw [← Finset.sum_insert hv, ← htot]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    fun w _ _ ↦ Realization.nonneg K y w

private def maxCoord (y : Realization K) : ℝ :=
  y.1.support.sup' (K.isRelLowerSet_faces.prop_of_mem (K.support_mem y)) fun w ↦ y.1 w

private theorem maxCoord_pos (y : Realization K) : 0 < maxCoord K y := by
  obtain ⟨w, hw, hmax⟩ := Finset.exists_mem_eq_sup'
    (K.isRelLowerSet_faces.prop_of_mem (K.support_mem y)) fun w ↦ y.1 w
  unfold maxCoord; rw [hmax]; exact Realization.pos_of_mem_support K y hw

private theorem le_maxCoord (y : Realization K) (w : ι) : y.1 w ≤ maxCoord K y := by
  by_cases hw : w ∈ y.1.support
  · exact Finset.le_sup' (fun u ↦ y.1 u) hw
  · exact (Finsupp.notMem_support_iff.mp hw).symm ▸ (maxCoord_pos K y).le

private theorem continuous_maxCoord : Continuous (maxCoord K) := by
  refine continuous_iff_faceInclusion.mpr fun ω ↦ ?_
  have hω : ω.1.Nonempty := K.isRelLowerSet_faces.prop_of_mem ω.2
  have heq : maxCoord K ∘ faceInclusion K ω =
      fun x : StandardSimplex ω.1 ↦ ω.1.sup' hω (fun w ↦ x.1 w) := by
    funext x; change maxCoord K (faceInclusion K ω x) = ω.1.sup' hω fun w ↦ x.1 w
    refine le_antisymm ?_ (Finset.sup'_le hω _ fun w _ ↦ ?_)
    · unfold maxCoord; refine Finset.sup'_le _ _ fun w hw ↦ ?_
      have hw' : w ∈ ω.1 := StandardSimplex.support_subset x (by simpa [faceInclusion_val] using hw)
      rw [faceInclusion_val]; exact Finset.le_sup' (f := fun u ↦ x.1 u) hw'
    · have hle := le_maxCoord K (faceInclusion K ω x) w; rwa [faceInclusion_val] at hle
  rw [heq]
  exact Continuous.finset_sup'_apply hω (f := fun w (x : StandardSimplex ω.1) ↦ x.1 w) fun w _ ↦
    (continuous_apply w).comp
      (continuous_induced_dom : Continuous fun x : StandardSimplex ω.1 ↦ (x.1 : ι → ℝ))

private def milnorRaw (v : ι) (y : Realization K) : ℝ := max 0 (y.1 v - maxCoord K y / 2)

private theorem milnorRaw_nonneg (v : ι) (y : Realization K) : 0 ≤ milnorRaw K v y :=
  le_max_left 0 _

private def distToBase {K : AbstractSimplicialComplex ι} (k₀ y : Realization K) : ℝ :=
  ∑ u ∈ k₀.1.support, |y.1 u - k₀.1 u|

private theorem distToBase_nonneg {K : AbstractSimplicialComplex ι} (k₀ y : Realization K) :
    0 ≤ distToBase k₀ y := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem distToBase_eq_zero_iff {K : AbstractSimplicialComplex ι} (k₀ y : Realization K) :
    distToBase k₀ y = 0 ↔ y = k₀ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; simp [distToBase]⟩
  have hterm (u) (hu : u ∈ k₀.1.support) : y.1 u = k₀.1 u := sub_eq_zero.mp (abs_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp h0 u hu))
  have hsum_y : ∑ u ∈ k₀.1.support, y.1 u = 1 :=
    (Finset.sum_congr rfl hterm).trans (Realization.sum_eq_one K k₀)
  refine Subtype.ext (Finsupp.ext fun w ↦ ?_)
  by_cases hw : w ∈ k₀.1.support
  · exact hterm w hw
  · have := Finsupp.notMem_support_iff.mp hw
    have := coord_add_sum_le_one K y hw
    have := Realization.nonneg K y w; linarith

private def bumpedRaw [DecidableEq ι] (v₀ : ι) (k₀ : Realization K) (v : ι)
    (y : Realization K) : ℝ :=
  if v = v₀ then milnorRaw K v₀ y + max 0 (k₀.1 v₀ / 2 - distToBase k₀ y)
  else min (distToBase k₀ y) (milnorRaw K v y)

private theorem continuous_bumpedRaw [DecidableEq ι] (v₀ : ι) (k₀ : Realization K) (v : ι) :
    Continuous (bumpedRaw K v₀ k₀ v) := by
  have hm (w : ι) : Continuous (milnorRaw K w) := continuous_const.max
    (((continuous_apply w).comp (continuous_realization_coe K)).sub
      ((continuous_maxCoord K).div_const 2))
  have hd : Continuous (distToBase k₀) := continuous_sum_finset k₀.1.support fun u _ ↦
    (((continuous_apply u).comp (continuous_realization_coe K)).sub continuous_const).abs
  unfold bumpedRaw; split_ifs
  · exact (hm v₀).add (continuous_const.max (continuous_const.sub hd))
  · exact hd.min (hm v)

private theorem bumpedRaw_nonneg [DecidableEq ι] (v₀ : ι) (k₀ : Realization K) (v : ι)
    (y : Realization K) : 0 ≤ bumpedRaw K v₀ k₀ v y := by
  unfold bumpedRaw; split_ifs
  · exact add_nonneg (milnorRaw_nonneg K v₀ y) (le_max_left 0 _)
  · exact le_min (distToBase_nonneg k₀ y) (milnorRaw_nonneg K v y)

private theorem exists_nhds_bumpedRaw_support_subset [DecidableEq ι] (v₀ : ι)
    (k₀ y₀ : Realization K) : ∃ O ∈ 𝓝 y₀, ∀ y ∈ O,
      Function.support (fun v ↦ bumpedRaw K v₀ k₀ v y) ⊆
        ((insert v₀ y₀.1.support : Finset ι) : Set ι) := by
  let S := y₀.1.support
  let N : ℕ := S.card
  have hN_pos : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (K.isRelLowerSet_faces.prop_of_mem (K.support_mem y₀)).card_pos
  let O : Set (Realization K) := {y | (2 * (N : ℝ)) / (2 * (N : ℝ) + 1) < ∑ u ∈ S, y.1 u}
  have hO_open : IsOpen O := isOpen_lt continuous_const
    (continuous_sum_finset S fun u _ ↦ (continuous_apply u).comp (continuous_realization_coe K))
  have hy₀_mem : y₀ ∈ O := by
    change (2 * (N : ℝ)) / (2 * (N : ℝ) + 1) < ∑ u ∈ S, y₀.1 u
    rw [show ∑ u ∈ S, y₀.1 u = 1 from Realization.sum_eq_one K y₀, div_lt_one (by positivity)]
    linarith
  refine ⟨O, hO_open.mem_nhds hy₀_mem, fun y hy v hv ↦ ?_⟩
  by_contra hnot; rw [Finset.mem_coe, Finset.mem_insert, not_or] at hnot
  have hy_lt : (2 * (N : ℝ)) / (2 * (N : ℝ) + 1) < ∑ u ∈ S, y.1 u := hy
  have hv_le := coord_add_sum_le_one K y hnot.2
  have h1 : 1 - (2 * (N : ℝ)) / (2 * (N : ℝ) + 1) = 1 / (2 * (N : ℝ) + 1) := by field_simp; ring
  have hsum_le : ∑ u ∈ S, y.1 u ≤ (N : ℝ) * maxCoord K y := by
    simpa [N, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul S (fun u ↦ y.1 u) (maxCoord K y) fun u _ ↦ le_maxCoord K y u
  have hmul : (N : ℝ) * (2 / (2 * (N : ℝ) + 1)) < (N : ℝ) * maxCoord K y := by
    have : (N : ℝ) * (2 / (2 * (N : ℝ) + 1)) = (2 * (N : ℝ)) / (2 * (N : ℝ) + 1) := by ring
    linarith
  have hmax_gt : 2 / (2 * (N : ℝ) + 1) < maxCoord K y := lt_of_mul_lt_mul_left hmul hN_pos.le
  have hhalf : 1 / (2 * (N : ℝ) + 1) = (2 / (2 * (N : ℝ) + 1)) / 2 := by ring
  have hm0 : milnorRaw K v y = 0 := max_eq_left (by linarith)
  exact Function.mem_support.mp hv (by simp [bumpedRaw, hnot.1, hm0, distToBase_nonneg k₀ y])

private theorem support_bumpedRaw_subset [DecidableEq ι] {v₀ : ι} {k₀ : Realization K}
    (hk₀ : k₀ ∈ K.openStarRealization v₀) (v : ι) :
    Function.support (bumpedRaw K v₀ k₀ v) ⊆ K.openStarRealization v := by
  intro y hy
  have hpos := (bumpedRaw_nonneg K v₀ k₀ v y).lt_of_ne' (Function.mem_support.mp hy)
  have pos_of_milnor {w : ι} (hm : 0 < milnorRaw K w y) : 0 < y.1 w := by
    have := maxCoord_pos K y; rcases lt_max_iff.mp hm with h0 | h1 <;> linarith
  rw [K.mem_openStarRealization]; unfold bumpedRaw at hpos; split_ifs at hpos with hv
  · subst hv; by_cases hm : 0 < milnorRaw K v y
    · exact pos_of_milnor hm
    · rw [le_antisymm (not_lt.mp hm) (milnorRaw_nonneg K v y), zero_add] at hpos
      have hdist : distToBase k₀ y < k₀.1 v / 2 := by
        rcases lt_max_iff.mp hpos with h0 | h1 <;> linarith
      have habs : |y.1 v - k₀.1 v| ≤ distToBase k₀ y := Finset.single_le_sum
        (f := fun u ↦ |y.1 u - k₀.1 u|) (fun _ _ ↦ abs_nonneg _)
        (K.mem_openStarRealization_iff_mem_support.mp hk₀)
      have := abs_sub_comm (y.1 v) (k₀.1 v) ▸ le_abs_self (k₀.1 v - y.1 v)
      have := K.mem_openStarRealization.mp hk₀; linarith
  · exact pos_of_milnor (lt_min_iff.mp hpos).2

private theorem finsum_bumpedRaw_pos [DecidableEq ι] {v₀ : ι} {k₀ : Realization K}
    (hk₀ : k₀ ∈ K.openStarRealization v₀) (y : Realization K) :
    0 < ∑ᶠ v, bumpedRaw K v₀ k₀ v y := by
  obtain ⟨_, hO, hsub⟩ := exists_nhds_bumpedRaw_support_subset K v₀ k₀ y
  rw [finsum_eq_sum_of_support_subset _ (hsub y (mem_of_mem_nhds hO))]
  by_cases hy : y = k₀
  · subst hy
    have hkpos : 0 < y.1 v₀ := K.mem_openStarRealization.mp hk₀
    have hd0 : distToBase y y = 0 := (distToBase_eq_zero_iff y y).mpr rfl
    have hv₀_pos : 0 < bumpedRaw K v₀ y v₀ y := by
      simpa [bumpedRaw] using add_pos_of_nonneg_of_pos (milnorRaw_nonneg K v₀ y)
        (lt_max_of_lt_right (by linarith))
    exact lt_of_lt_of_le hv₀_pos (Finset.single_le_sum
      (fun v _ ↦ bumpedRaw_nonneg K v₀ y v y) (Finset.mem_insert_self v₀ y.1.support))
  · have hd_pos : 0 < distToBase k₀ y :=
      (distToBase_nonneg k₀ y).lt_of_ne' fun h0 ↦ hy ((distToBase_eq_zero_iff k₀ y).mp h0)
    obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup'
      (K.isRelLowerSet_faces.prop_of_mem (K.support_mem y)) fun w ↦ y.1 w
    have hmax_eq : maxCoord K y = y.1 v := hmax
    have hm_pos : 0 < milnorRaw K v y :=
      lt_max_of_lt_right (by have := maxCoord_pos K y; linarith)
    have hvp : 0 < bumpedRaw K v₀ k₀ v y := by
      unfold bumpedRaw; split_ifs with hv₀
      · subst hv₀; exact add_pos_of_pos_of_nonneg hm_pos (le_max_left 0 _)
      · exact lt_min hd_pos hm_pos
    exact lt_of_lt_of_le hvp (Finset.single_le_sum
      (fun w _ ↦ bumpedRaw_nonneg K v₀ k₀ w y) (Finset.mem_insert_of_mem hv))

end RealizationHelpers

/-- Milnor's locally finite partition of unity subordinate to the open vertex-star cover of any
weak simplicial realization `|K|`, bumped to take value `1` on `v₀` at a chosen point
`k₀ ∈ K.openStarRealization v₀`. -/
theorem exists_partitionOfUnity_openStarRealization {ι : Type u}
    (K : AbstractSimplicialComplex ι) (v₀ : ι) (k₀ : Realization K)
    (hk₀ : k₀ ∈ K.openStarRealization v₀) :
    ∃ ρ : PartitionOfUnity ι (Realization K) Set.univ,
      (∀ v : ι, Function.support (ρ v) ⊆ K.openStarRealization v) ∧
        ρ v₀ k₀ = 1 := by
  classical
  let raw := bumpedRaw K v₀ k₀
  let sumRaw : Realization K → ℝ := fun y ↦ ∑ᶠ w, raw w y
  have hnhds := exists_nhds_bumpedRaw_support_subset K v₀ k₀
  have hpt (y : Realization K) : Function.support (fun v ↦ raw v y) ⊆
      ((insert v₀ y.1.support : Finset ι) : Set ι) :=
    let ⟨_, hO, h⟩ := hnhds y; h y (mem_of_mem_nhds hO)
  have hsum_cont : Continuous sumRaw := continuous_iff_continuousAt.mpr fun y₀ ↦ by
    obtain ⟨O, hO, hsub⟩ := hnhds y₀
    have hev : sumRaw =ᶠ[𝓝 y₀] fun y ↦ ∑ w ∈ insert v₀ y₀.1.support, raw w y :=
      Filter.eventually_of_mem hO fun y hy ↦ finsum_eq_sum_of_support_subset _ (hsub y hy)
    exact ((continuous_sum_finset _ fun w _ ↦
      continuous_bumpedRaw K v₀ k₀ w).continuousAt).congr_of_eventuallyEq hev
  have hpos : ∀ y, 0 < sumRaw y := finsum_bumpedRaw_pos K hk₀
  let f : ι → C(Realization K, ℝ) := fun v ↦ ⟨fun y ↦ raw v y / sumRaw y,
    (continuous_bumpedRaw K v₀ k₀ v).div hsum_cont fun y ↦ (hpos y).ne'⟩
  have hsupp_eq (v : ι) : Function.support (f v) = Function.support (raw v) := by
    ext y; simp [f, (hpos y).ne']
  have hsum_one (y : Realization K) : ∑ᶠ v, f v y = 1 := by
    have hsub_f : Function.support (fun v ↦ f v y) ⊆
        ((insert v₀ y.1.support : Finset ι) : Set ι) := fun v hv ↦
      hpt y (by simpa [f, (hpos y).ne'] using hv)
    have hf_eq : ∑ v ∈ insert v₀ y.1.support, f v y =
        (∑ v ∈ insert v₀ y.1.support, raw v y) * (sumRaw y)⁻¹ := by
      simp only [f, ContinuousMap.coe_mk, div_eq_mul_inv, Finset.sum_mul]
    rw [finsum_eq_sum_of_support_subset _ hsub_f, hf_eq,
      ← finsum_eq_sum_of_support_subset _ (hpt y), mul_inv_cancel₀ (hpos y).ne']
  refine ⟨{ toFun := f
            locallyFinite' := fun y₀ ↦ by
              obtain ⟨O, hO, hsub⟩ := hnhds y₀
              refine ⟨O, hO, (insert v₀ y₀.1.support).finite_toSet.subset fun v ⟨y, hyf, hyO⟩ ↦ ?_⟩
              dsimp only at hyf; rw [hsupp_eq v] at hyf; exact hsub y hyO hyf
            nonneg' := fun v y ↦ div_nonneg (bumpedRaw_nonneg K v₀ k₀ v y) (hpos y).le
            sum_eq_one' := fun y _ ↦ hsum_one y
            sum_le_one' := fun y ↦ (hsum_one y).le }, fun v ↦ ?_, ?_⟩
  · change Function.support (f v) ⊆ K.openStarRealization v
    rw [hsupp_eq v]; exact support_bumpedRaw_subset K hk₀ v
  · have hzero : ∀ w ≠ v₀, raw w k₀ = 0 := fun w hw ↦ by
      simp [raw, bumpedRaw, hw, (distToBase_eq_zero_iff k₀ k₀).mpr rfl, milnorRaw_nonneg K w k₀]
    have hsum_k₀ : sumRaw k₀ = raw v₀ k₀ := finsum_eq_single (fun w ↦ raw w k₀) v₀ hzero
    change raw v₀ k₀ / sumRaw k₀ = 1; rw [← hsum_k₀, div_self (hpos k₀).ne']

/-! ### Normal pointed open covers, binary intersections, and open-star pullbacks -/

private def pullbackPartitionOfUnity {α X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (σ : PartitionOfUnity α Y Set.univ) (f : C(X, Y)) : PartitionOfUnity α X Set.univ where
  toFun a := (σ a).comp f
  locallyFinite' x := by
    obtain ⟨V, hV, hfin⟩ := σ.locallyFinite (f x)
    exact ⟨f ⁻¹' V, f.continuous.continuousAt hV, hfin.subset fun _ ⟨y, hy₁, hy₂⟩ ↦ ⟨f y, hy₁, hy₂⟩⟩
  nonneg' a x := σ.nonneg a (f x)
  sum_eq_one' x _ := σ.sum_eq_one (mem_univ (f x))
  sum_le_one' x := σ.sum_le_one (f x)

private def prodPartitionOfUnity {α₁ α₂ X : Type*} [TopologicalSpace X]
    (ρ₁ : PartitionOfUnity α₁ X Set.univ) (ρ₂ : PartitionOfUnity α₂ X Set.univ) :
    PartitionOfUnity (α₁ × α₂) X Set.univ :=
  have hsum (x : X) : ∑ᶠ p : α₁ × α₂, ρ₁ p.1 x * ρ₂ p.2 x = 1 := by
    have hsub : Function.support (fun p : α₁ × α₂ ↦ ρ₁ p.1 x * ρ₂ p.2 x) ⊆
        ((ρ₁.finsupport x ×ˢ ρ₂.finsupport x : Finset (α₁ × α₂)) : Set (α₁ × α₂)) := fun p hp ↦
      Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨(ρ₁.mem_finsupport x).mpr (left_ne_zero_of_mul hp),
          (ρ₂.mem_finsupport x).mpr (right_ne_zero_of_mul hp)⟩)
    rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_product]; dsimp only
    rw [← Finset.sum_mul_sum, ρ₁.sum_finsupport (mem_univ x), ρ₂.sum_finsupport (mem_univ x),
      mul_one]
  { toFun := fun p ↦ ρ₁ p.1 * ρ₂ p.2
    locallyFinite' := fun x ↦ by
      obtain ⟨O₁, hO₁, hfin₁⟩ := ρ₁.locallyFinite x
      obtain ⟨O₂, hO₂, hfin₂⟩ := ρ₂.locallyFinite x
      exact ⟨O₁ ∩ O₂, Filter.inter_mem hO₁ hO₂, (hfin₁.prod hfin₂).subset fun _ ⟨y, hyp, hyO⟩ ↦
        ⟨⟨y, left_ne_zero_of_mul hyp, hyO.1⟩, ⟨y, right_ne_zero_of_mul hyp, hyO.2⟩⟩⟩
    nonneg' := fun p x ↦ mul_nonneg (ρ₁.nonneg p.1 x) (ρ₂.nonneg p.2 x)
    sum_eq_one' := fun x _ ↦ hsum x
    sum_le_one' := fun x ↦ (hsum x).le }

private def mapPartitionOfUnity {α β X : Type*} [DecidableEq β] [TopologicalSpace X] (φ : α → β)
    (ρ : PartitionOfUnity α X Set.univ) : PartitionOfUnity β X Set.univ :=
  let g (b : β) (x : X) : ℝ := ∑ a ∈ ρ.finsupport x, if φ a = b then ρ a x else 0
  have hg_sub {x : X} {I : Finset α} (hI : ρ.finsupport x ⊆ I) (b : β) :
      g b x = ∑ a ∈ I, if φ a = b then ρ a x else 0 :=
    Finset.sum_subset hI fun a _ ha ↦ by
      simp [show ρ a x = 0 from not_not.mp fun hne ↦ ha ((ρ.mem_finsupport x).mpr hne)]
  have hg_supp {x : X} {b : β} (hb : g b x ≠ 0) : ∃ a ∈ ρ.finsupport x, φ a = b := by
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact ⟨a, ha, by by_contra h; simp [h] at hne⟩
  have hsum (x : X) : ∑ᶠ b : β, g b x = 1 := by
    have hsub : Function.support (g · x) ⊆ ((ρ.finsupport x).image φ : Set β) := fun b hb ↦ by
      obtain ⟨a, ha, rfl⟩ := hg_supp hb
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem φ ha)
    rw [finsum_eq_sum_of_support_subset _ hsub]; dsimp only [g]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun a ha ↦ ?_).trans (ρ.sum_finsupport (mem_univ x))
    simp [Finset.mem_image_of_mem φ ha]
  { toFun := fun b ↦ ⟨g b, continuous_iff_continuousAt.mpr fun x₁ ↦ by
      obtain ⟨I, hI⟩ := ρ.exists_finset_nhds x₁
      have hev : g b =ᶠ[𝓝 x₁] fun y ↦ ∑ a ∈ I, if φ a = b then ρ a y else 0 :=
        hI.mono fun y hy ↦ hg_sub (by rw [← Finset.coe_subset, ρ.coe_finsupport]; exact hy.2) b
      exact ((continuous_sum_finset I fun a _ ↦ by
        split_ifs <;> [exact (ρ a).continuous; exact continuous_const]).continuousAt
        ).congr_of_eventuallyEq hev⟩
    locallyFinite' := fun x₁ ↦ by
      obtain ⟨I, hI⟩ := ρ.exists_finset_nhds x₁
      refine ⟨{y | Function.support (ρ · y) ⊆ (I : Set α)}, hI.mono fun _ hy ↦ hy.2,
        (I.image φ).finite_toSet.subset fun b ⟨y, hyb, hyI⟩ ↦ ?_⟩
      obtain ⟨a, ha, rfl⟩ := hg_supp hyb
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem φ (hyI ((ρ.mem_finsupport y).mp ha)))
    nonneg' := fun b x ↦ Finset.sum_nonneg fun a _ ↦ by
      split_ifs <;> [exact ρ.nonneg a x; exact le_rfl]
    sum_eq_one' := fun x _ ↦ hsum x
    sum_le_one' := fun x ↦ (hsum x).le }

/-- On any topological space, a pointed open cover is normal if and only if it admits a locally
finite partition of unity subordinate to its nonempty members that evaluates to `1` on the
distinguished base member at `x₀`. -/
theorem PointedOpenCover.isNormal_iff_exists_partitionOfUnity {X : Type u}
    [TopologicalSpace X] {x₀ : X} (𝒰 : PointedOpenCover X x₀) :
    𝒰.IsNormal ↔
      ∃ ρ : PartitionOfUnity 𝒰.toOpenCover.NerveVertex X Set.univ,
        (∀ v : 𝒰.toOpenCover.NerveVertex, Function.support (ρ v) ⊆ (v.1 : Set X)) ∧
          ρ 𝒰.baseNerveVertex x₀ = 1 := by
  rw [PointedOpenCover.isNormal_def]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨ρ, hsub, hbase⟩ ↦
    ⟨𝒰.canonicalMapOfPartitionOfUnity ρ hsub,
      𝒰.isCanonicalMap_canonicalMapOfPartitionOfUnity ρ hsub hbase⟩⟩
  have hbase_star : 𝒰.baseVertex ∈ 𝒰.nerve.openStarRealization 𝒰.baseNerveVertex := by
    rw [𝒰.nerve.mem_openStarRealization, 𝒰.baseVertex_val, Finsupp.single_eq_same]
    exact zero_lt_one
  obtain ⟨σ, hσ_sub, hσ_base⟩ :=
    exists_partitionOfUnity_openStarRealization 𝒰.nerve 𝒰.baseNerveVertex 𝒰.baseVertex hbase_star
  have hp_def := PointedOpenCover.isCanonicalMap_def.mp hp
  refine ⟨pullbackPartitionOfUnity σ p, fun v x hx ↦ hp_def.1 v (hσ_sub v hx), ?_⟩
  change σ 𝒰.baseNerveVertex (p x₀) = 1; rw [hp_def.2, hσ_base]

private theorem isNormal_of_indexed_partitionOfUnity {X : Type u} [TopologicalSpace X] {x₀ : X}
    (𝒰 : PointedOpenCover X x₀) {α : Type*} (ρ : PartitionOfUnity α X Set.univ)
    (φ : α → 𝒰.toOpenCover.NerveVertex) (hsub : ∀ a : α, Function.support (ρ a) ⊆ ((φ a).1 : Set X))
    (a₀ : α) (ha₀ : ρ a₀ x₀ = 1) (hφ₀ : φ a₀ = 𝒰.baseNerveVertex) : 𝒰.IsNormal := by
  classical
  let ρ' := mapPartitionOfUnity φ ρ
  refine (𝒰.isNormal_iff_exists_partitionOfUnity).mpr ⟨ρ', fun u x hx ↦ ?_, ?_⟩
  · obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hφ : φ a = u := by by_contra h; simp [h] at hne
    exact hφ ▸ hsub a ((ρ.mem_finsupport x).mp ha)
  · refine le_antisymm (ρ'.le_one 𝒰.baseNerveVertex x₀) ?_
    have ha₀_mem : a₀ ∈ ρ.finsupport x₀ := (ρ.mem_finsupport x₀).mpr (ha₀.trans_ne one_ne_zero)
    exact le_trans (by simp [hφ₀, ha₀]) (Finset.single_le_sum
      (f := fun a ↦ if φ a = 𝒰.baseNerveVertex then ρ a x₀ else 0)
      (fun a _ ↦ by split_ifs <;> [exact ρ.nonneg a x₀; exact le_rfl]) ha₀_mem)

/-- Binary intersections of normal pointed open covers are normal on any topological space. -/
theorem PointedOpenCover.IsNormal.inter {X : Type u} [TopologicalSpace X] {x₀ : X}
    {𝒰₁ 𝒰₂ : PointedOpenCover X x₀} (h₁ : 𝒰₁.IsNormal) (h₂ : 𝒰₂.IsNormal) :
    (𝒰₁.inter 𝒰₂).IsNormal := by
  classical
  obtain ⟨ρ₁, hsub₁, hbase₁⟩ := (𝒰₁.isNormal_iff_exists_partitionOfUnity).mp h₁
  obtain ⟨ρ₂, hsub₂, hbase₂⟩ := (𝒰₂.isNormal_iff_exists_partitionOfUnity).mp h₂
  let φ : 𝒰₁.toOpenCover.NerveVertex × 𝒰₂.toOpenCover.NerveVertex →
      (𝒰₁.inter 𝒰₂).toOpenCover.NerveVertex := fun p ↦
    if hne : ((p.1.1 ⊓ p.2.1 : Opens X) : Set X).Nonempty then
      ⟨p.1.1 ⊓ p.2.1, ⟨p.1.1, p.1.2.1, p.2.1, p.2.2.1, rfl⟩, hne⟩
    else (𝒰₁.inter 𝒰₂).baseNerveVertex
  refine isNormal_of_indexed_partitionOfUnity (𝒰₁.inter 𝒰₂) (prodPartitionOfUnity ρ₁ ρ₂) φ
    (fun p x hx ↦ ?_) (𝒰₁.baseNerveVertex, 𝒰₂.baseNerveVertex) ?_ ?_
  · have hx₁₂ : x ∈ ((p.1.1 ⊓ p.2.1 : Opens X) : Set X) :=
      ⟨hsub₁ p.1 (left_ne_zero_of_mul hx), hsub₂ p.2 (right_ne_zero_of_mul hx)⟩
    have hne : ((p.1.1 ⊓ p.2.1 : Opens X) : Set X).Nonempty := ⟨x, hx₁₂⟩
    simp only [φ, hne, dite_true]; exact hx₁₂
  · change ρ₁ 𝒰₁.baseNerveVertex x₀ * ρ₂ 𝒰₂.baseNerveVertex x₀ = 1; rw [hbase₁, hbase₂, mul_one]
  · have hne : ((𝒰₁.baseNerveVertex.1 ⊓ 𝒰₂.baseNerveVertex.1 : Opens X) : Set X).Nonempty := by
      rw [PointedOpenCover.coe_baseNerveVertex, PointedOpenCover.coe_baseNerveVertex]
      exact ⟨x₀, 𝒰₁.basepoint_mem, 𝒰₂.basepoint_mem⟩
    apply Subtype.ext; dsimp only [φ]; rw [dite_eq_left_of_eq_true (eq_true hne)]
    change (𝒰₁.baseNerveVertex.1 ⊓ 𝒰₂.baseNerveVertex.1 : Opens X) =
      (𝒰₁.inter 𝒰₂).baseNerveVertex.1
    rw [PointedOpenCover.coe_baseNerveVertex, PointedOpenCover.coe_baseNerveVertex,
      PointedOpenCover.coe_baseNerveVertex]; rfl

/-- Pulling back the open-star cover of any weak simplicial realization `|K|` along a based
continuous map `f : C(X, |K|)` yields a normal pointed open cover of `(X, x₀)`, regardless of
the separation properties of `X` or the universe of the vertex type `ι`. -/
theorem isNormal_openStarPreimageCover {X : Type u} [TopologicalSpace X] {x₀ : X}
    {ι : Type*} (K : AbstractSimplicialComplex ι) (k₀ : Realization K) (v₀ : ι)
    (hv₀ : k₀ ∈ K.openStarRealization v₀) (f : C(X, Realization K)) (hf : f x₀ = k₀) :
    ({ toOpenCover := OpenCover.ofIndexed
         (fun v : ι ↦ ⟨f ⁻¹' K.openStarRealization v,
           (K.isOpen_openStarRealization v).preimage f.continuous⟩)
         (fun x ↦ K.exists_mem_openStarRealization (f x))
       baseSet := ⟨f ⁻¹' K.openStarRealization v₀,
         (K.isOpen_openStarRealization v₀).preimage f.continuous⟩
       baseSet_mem := OpenCover.mem_ofIndexed_iff.mpr ⟨v₀, rfl⟩
       basepoint_mem := (hf.symm ▸ hv₀ : f x₀ ∈ K.openStarRealization v₀) } :
      PointedOpenCover X x₀).IsNormal := by
  classical
  let U_fun : ι → Opens X := fun v ↦
    ⟨f ⁻¹' K.openStarRealization v, (K.isOpen_openStarRealization v).preimage f.continuous⟩
  let 𝒰 : PointedOpenCover X x₀ :=
    { toOpenCover := OpenCover.ofIndexed U_fun fun x ↦ K.exists_mem_openStarRealization (f x)
      baseSet := U_fun v₀
      baseSet_mem := ⟨v₀, rfl⟩
      basepoint_mem := (hf.symm ▸ hv₀ : f x₀ ∈ K.openStarRealization v₀) }
  obtain ⟨σ, hσ_sub, hσ_base⟩ := exists_partitionOfUnity_openStarRealization K v₀ k₀ hv₀
  let φ : ι → 𝒰.toOpenCover.NerveVertex := fun v ↦
    if hne : (U_fun v : Set X).Nonempty then ⟨U_fun v, ⟨v, rfl⟩, hne⟩ else 𝒰.baseNerveVertex
  refine isNormal_of_indexed_partitionOfUnity 𝒰 (pullbackPartitionOfUnity σ f) φ
    (fun v x hx ↦ ?_) v₀ ?_ ?_
  · have hx_mem : x ∈ (U_fun v : Set X) := hσ_sub v hx
    have hne : (U_fun v : Set X).Nonempty := ⟨x, hx_mem⟩
    simp only [φ, hne, dite_true]; exact hx_mem
  · change σ v₀ (f x₀) = 1; rw [hf, hσ_base]
  · have hne : (U_fun v₀ : Set X).Nonempty :=
      ⟨x₀, (hf.symm ▸ hv₀ : f x₀ ∈ K.openStarRealization v₀)⟩
    apply Subtype.ext; dsimp only [φ]; rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact (PointedOpenCover.coe_baseNerveVertex 𝒰).symm

end Papers.arxiv_2208_06645
