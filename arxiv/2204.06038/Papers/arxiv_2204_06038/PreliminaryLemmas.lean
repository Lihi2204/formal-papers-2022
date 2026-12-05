module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rory McClenagan, "Perfectly packing a cube
   by cubes of nearly harmonic sidelength", arXiv:2204.06038, https://arxiv.org/abs/2204.06038v1,
   DOI: https://doi.org/10.4153/s0008439523000140. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06038.PackingDefs

import Mathlib.Data.Finset.Sort
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic

/-!
# Preliminary Lemmas on Brick Width, Compactness, Weighted Surface Area, and Snugness

This module proves the four preliminary lemmas from Section 2 of Rory McClenagan's paper under
standard Lean axioms:

* `brick_exists_width_ge`: existence of a brick of width at least
  `(vol(B) / surf_δ(B)) ^ (1 / (1 - δ))`.
* `hasBrickPackingIn_of_forall_finset`, `hasBrickPackingIn_of_forall_nat`,
  `hasPerfectBrickPackingIn_of_forall_finset`, and `hasPerfectBrickPackingIn_of_forall_nat`:
  compactness principle for countable brick packings and perfect brick packings in a compact
  subset `Ω ⊆ EuclideanSpace ℝ (Fin d)`.
* `brickFamilyWeightedSurf_le_surf_rpow`: the crude power bound
  `surf_δ(B) ≤ surf(B) ^ (1 + δ / (d - 1))`.
* `exists_remainderPartition_of_isSnugPacking`: partitioning `B₀ \ ⋃ i, P i` into finitely many
  remainder bricks whose total `δ`-weighted surface area tends to `0` as `ε ^ (d - 1 + δ)`.
* `exists_snug_remainderPartition_witness`: unconditional two-dimensional witness establishing
  non-vacuity of `IsSnugPacking` and `exists_remainderPartition_of_isSnugPacking` on non-cubes.

## Source correspondence

* `main.tex` Section 2:
  inequality `\label{gen-surf_relation}`, Lemma `\label{r-brick_width}`,
  Lemma `\label{r-compactness}`, and Lemma `\label{r-snug}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_06038

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Minimum width from volume and weighted surface area -/

section BrickWidth

/-- If `0 < d` and `0 ≤ δ < 1`, any finite nonempty family of bricks `B` contains a brick whose
width is at least `(brickFamilyVol B / brickFamilyWeightedSurf δ B) ^ (1 / (1 - δ))`. -/
theorem brick_exists_width_ge {d : ℕ} (hd : 0 < d) {δ : ℝ} :
    0 ≤ δ → δ < 1 → ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (B : ι → Brick d),
    ∃ i : ι, (brickFamilyVol B / brickFamilyWeightedSurf δ B) ^ ((1 : ℝ) / (1 - δ)) ≤
      (B i).width := by
  intro _ hδ1 ι _ _ B
  obtain ⟨i₀, hi₀⟩ := exists_width_eq_brickMaxWidth B
  refine ⟨i₀, ?_⟩
  let W := brickMaxWidth B
  have hW_pos : 0 < W := brickMaxWidth_pos B hd
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hvol_le : brickFamilyVol B ≤ brickFamilyWeightedSurf δ B * W ^ (1 - δ) := by
    rw [brickFamilyVol_def, brickFamilyWeightedSurf_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hvol_i : (B i).vol = (B i).weightedSurf δ * (B i).width ^ (1 - δ) := by
      rw [(B i).weightedSurf_eq_vol_mul_width_rpow δ hd, mul_assoc,
        ← Real.rpow_add ((B i).width_pos hd), sub_add_sub_cancel, sub_self, Real.rpow_zero,
        mul_one]
    rw [hvol_i]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (B i).width_nonneg (width_le_brickMaxWidth B i) h1δ_pos.le)
      ((B i).weightedSurf_nonneg δ)
  have hsurf_pos : 0 < brickFamilyWeightedSurf δ B := by
    rw [brickFamilyWeightedSurf_def]
    exact Finset.sum_pos (fun i _ ↦ (B i).weightedSurf_pos δ hd) Finset.univ_nonempty
  have hdiv_le : brickFamilyVol B / brickFamilyWeightedSurf δ B ≤ W ^ (1 - δ) :=
    (div_le_iff₀ hsurf_pos).mpr (by simpa [mul_comm] using hvol_le)
  have hrpow := Real.rpow_le_rpow (div_nonneg (brickFamilyVol_nonneg B) hsurf_pos.le)
    hdiv_le (one_div_nonneg.mpr h1δ_pos.le)
  rw [← Real.rpow_mul hW_pos.le, mul_one_div_cancel h1δ_pos.ne', Real.rpow_one] at hrpow
  exact hrpow.trans_eq hi₀.symm

end BrickWidth

/-! ### Crude bound on weighted surface area in terms of unweighted surface area -/

section WeightedSurfBound

private theorem rpow_add_rpow_le_add_rpow {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    x ^ p + y ^ p ≤ (x + y) ^ p := by
  have hp0 : p ≠ 0 := by linarith
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [Real.zero_rpow hp0]
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp [Real.zero_rpow hp0]
  have hxy_pos : 0 < x + y := add_pos hx_pos hy_pos
  have h1 : (x / (x + y)) ^ p ≤ x / (x + y) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos hx_pos hxy_pos) (div_le_one_of_le₀ (le_add_of_nonneg_right hy) hxy_pos.le) hp
  have h2 : (y / (x + y)) ^ p ≤ y / (x + y) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos hy_pos hxy_pos) (div_le_one_of_le₀ (le_add_of_nonneg_left hx) hxy_pos.le) hp
  have hsum : (x / (x + y)) ^ p + (y / (x + y)) ^ p ≤ 1 := by
    calc
      (x / (x + y)) ^ p + (y / (x + y)) ^ p ≤ x / (x + y) + y / (x + y) := add_le_add h1 h2
      _ = (x + y) / (x + y) := (add_div x y (x + y)).symm
      _ = 1 := div_self hxy_pos.ne'
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hxy_pos.le p)
  rw [add_mul, Real.div_rpow hx hxy_pos.le, Real.div_rpow hy hxy_pos.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hxy_pos p).ne',
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hxy_pos p).ne', one_mul] at hmul
  exact hmul

private theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, f i ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow (show p ≠ 0 by linarith)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (add_le_add_right (ih hs0) _).trans
      (rpow_add_rpow_le_add_rpow ha0 (Finset.sum_nonneg hs0) hp)

private theorem brick_weightedSurf_le_surf_rpow {d : ℕ} (hd : 1 < d) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (B₀ : Brick d) :
    B₀.weightedSurf δ ≤ B₀.surf ^ ((1 : ℝ) + δ / ((d - 1 : ℕ) : ℝ)) := by
  have hd0 : 0 < d := by omega
  have hm_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let i₀ : Fin d := ⟨0, hd0⟩
  let w := B₀.sortedSide i₀
  let A := ∏ i ∈ Finset.univ.erase i₀, B₀.sortedSide i
  have hw_pos : 0 < w := B₀.sortedSide_pos i₀
  have hA_pos : 0 < A := Finset.prod_pos fun i _ ↦ B₀.sortedSide_pos i
  have hw_pow_le : w ^ ((d - 1 : ℕ) : ℝ) ≤ A := by
    rw [Real.rpow_natCast]
    have hcard : (Finset.univ.erase i₀).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    calc
      w ^ (d - 1) = ∏ _ ∈ Finset.univ.erase i₀, w := by
        rw [Finset.prod_const, hcard]
      _ ≤ A := Finset.prod_le_prod₀ (fun _ _ ↦ hw_pos.le) fun i _ ↦
        B₀.monotone_sortedSide (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hw_rpow_le : w ^ δ ≤ A ^ (δ / ((d - 1 : ℕ) : ℝ)) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hw_pos.le _) hw_pow_le
      (div_nonneg hδ0 hm_pos.le)
    rw [← Real.rpow_mul hw_pos.le, mul_div_cancel₀ δ hm_pos.ne'] at h1
    exact h1
  have hwsurf : B₀.weightedSurf δ ≤ A ^ ((1 : ℝ) + δ / ((d - 1 : ℕ) : ℝ)) := by
    rw [B₀.weightedSurf_eq_of_pos δ hd0]
    calc
      w ^ δ * A ≤ A ^ (δ / ((d - 1 : ℕ) : ℝ)) * A :=
        mul_le_mul_of_nonneg_right hw_rpow_le hA_pos.le
      _ = A ^ ((1 : ℝ) + δ / ((d - 1 : ℕ) : ℝ)) := by
        conv_lhs => rhs; rw [← Real.rpow_one A]
        rw [← Real.rpow_add hA_pos, add_comm]
  have hA_le_surf : A ≤ B₀.surf := by
    have h0 : B₀.weightedSurf 0 = A := by
      rw [B₀.weightedSurf_eq_of_pos 0 hd0, Real.rpow_zero, one_mul]
    linarith [B₀.two_mul_weightedSurf_zero_le_surf (by omega)]
  exact hwsurf.trans (Real.rpow_le_rpow hA_pos.le hA_le_surf
    (by linarith [div_nonneg hδ0 hm_pos.le]))

/-- Crude bound relating `δ`-weighted surface area to unweighted surface area for any finite
brick family in dimension `d > 1`. -/
theorem brickFamilyWeightedSurf_le_surf_rpow {d : ℕ} (hd : 1 < d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) :
    (δ < 1) → ∀ {ι : Type*} [Fintype ι] (B : ι → Brick d),
    brickFamilyWeightedSurf δ B ≤
      (brickFamilySurf B) ^ ((1 : ℝ) + δ / ((d - 1 : ℕ) : ℝ)) := by
  intro _ ι _ B
  have hm_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let p : ℝ := 1 + δ / ((d - 1 : ℕ) : ℝ)
  have hp : 1 ≤ p := le_add_of_nonneg_right (div_nonneg hδ0 hm_pos.le)
  calc
    brickFamilyWeightedSurf δ B = ∑ i : ι, (B i).weightedSurf δ := rfl
    _ ≤ ∑ i : ι, (B i).surf ^ p :=
      Finset.sum_le_sum fun i _ ↦ brick_weightedSurf_le_surf_rpow hd hδ0 (B i)
    _ ≤ (∑ i : ι, (B i).surf) ^ p :=
      sum_rpow_le_rpow_sum Finset.univ (fun i ↦ (B i).surf) (fun i _ ↦ (B i).surf_nonneg) hp
    _ = (brickFamilySurf B) ^ p := rfl

end WeightedSurfBound

/-! ### Compactness principle for countable brick packings -/

section Compactness

private noncomputable def decodeBrick {d : ℕ} {ι : Type*} {R : ℝ} (B : ι → Brick d)
    (f : ι → Equiv.Perm (Fin d) × (Fin d → Set.Icc (-R) R)) (i : ι) : Brick d :=
  ⟨fun k ↦ ((f i).2 k : ℝ),
   fun k ↦ ((f i).2 k : ℝ) + (B i).sortedSide ((f i).1.symm k),
   fun k ↦ lt_add_of_pos_right ((f i).2 k : ℝ) ((B i).sortedSide_pos ((f i).1.symm k))⟩

private theorem isConfigurationOf_decodeBrick {d : ℕ} {ι : Type*} {R : ℝ} (B : ι → Brick d)
    (f : ι → Equiv.Perm (Fin d) × (Fin d → Set.Icc (-R) R)) :
    IsConfigurationOf B (decodeBrick B f) := by
  intro i
  have hside : (decodeBrick B f i).sideLen = (B i).sortedSide ∘ (f i).1.symm := by
    ext k; simp [Brick.sideLen_def, decodeBrick]
  rw [Brick.sortedSide_def, hside, Tuple.comp_perm_comp_sort_eq_comp_sort,
    Tuple.sort_eq_refl_iff_monotone.mpr (B i).monotone_sortedSide]
  rfl

private theorem mem_toSet_iff_exists_unitCoord {d : ℕ} (b : Brick d)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ b.toSet ↔ ∃ y : Fin d → Set.Icc (0 : ℝ) 1,
      WithLp.toLp 2 (fun k ↦ (1 - (y k : ℝ)) * b.lower k + (y k : ℝ) * b.upper k) = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hy_mem (k : Fin d) : (x k - b.lower k) / (b.upper k - b.lower k) ∈ Set.Icc (0 : ℝ) 1 := by
      have hpos : 0 < b.upper k - b.lower k := sub_pos.mpr (b.lower_lt_upper k)
      exact ⟨div_nonneg (sub_nonneg.mpr (hx k).1) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right (hx k).2 _)⟩
    refine ⟨fun k ↦ ⟨(x k - b.lower k) / (b.upper k - b.lower k), hy_mem k⟩, ?_⟩
    ext k
    have hne : b.upper k - b.lower k ≠ 0 := (sub_pos.mpr (b.lower_lt_upper k)).ne'
    simp only
    field_simp [hne]
    ring
  · rintro ⟨y, rfl⟩ k
    simp only
    have hle : b.lower k ≤ b.upper k := b.lower_le_upper k
    have hy0 : 0 ≤ (y k : ℝ) := (y k).2.1
    have hy1 : (y k : ℝ) ≤ 1 := (y k).2.2
    constructor <;> nlinarith

/-- If every finite subcollection of a brick family `B` can be packed into a compact set `Ω`,
then the entire family `B` can be packed into `Ω`. -/
theorem hasBrickPackingIn_of_forall_finset {d : ℕ} {ι : Type*}
    {B : ι → Brick d} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (hfin : ∀ s : Finset ι, HasBrickPackingIn (fun i : s ↦ B i.1) Ω) :
    HasBrickPackingIn B Ω := by
  classical
  obtain ⟨C, hC⟩ := hΩ.isBounded.exists_norm_le
  let R : ℝ := max C 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hx_mem_Icc {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (k : Fin d) :
      x k ∈ Set.Icc (-R) R := by
    have hnorm : |x k| ≤ R :=
      (PiLp.norm_apply_le x k).trans ((hC x hx).trans (le_max_left C 1))
    exact abs_le.mp hnorm
  let _ : TopologicalSpace (Equiv.Perm (Fin d)) := ⊥
  have _ : DiscreteTopology (Equiv.Perm (Fin d)) := ⟨rfl⟩
  have _ : CompactSpace (Equiv.Perm (Fin d)) := Finite.compactSpace
  have _ : CompactSpace (Set.Icc (-R) R) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Param := Π i : ι, Equiv.Perm (Fin d) × (Fin d → Set.Icc (-R) R)
  have hlower_cont (i : ι) (k : Fin d) :
      Continuous (fun f : Param ↦ (decodeBrick B f i).lower k) :=
    continuous_subtype_val.comp
      ((continuous_apply k).comp (continuous_snd.comp (continuous_apply i)))
  have hupper_cont (i : ι) (k : Fin d) :
      Continuous (fun f : Param ↦ (decodeBrick B f i).upper k) := by
    have hφ : Continuous (fun σ : Equiv.Perm (Fin d) ↦ (B i).sortedSide (σ.symm k)) :=
      continuous_of_discreteTopology
    exact (hlower_cont i k).add (hφ.comp (continuous_fst.comp (continuous_apply i)))
  let K : Finset ι → Set Param := fun s ↦
    {f : Param | IsBrickPackingIn (fun i : s ↦ decodeBrick B f i.1) Ω}
  have hK_closed (s : Finset ι) : IsClosed (K s) := by
    have h1 : IsClosed {f : Param | ∀ i : s, (decodeBrick B f i.1).toSet ⊆ Ω} := by
      have heq : {f : Param | ∀ i : s, (decodeBrick B f i.1).toSet ⊆ Ω} =
          ⋂ (i : s) (y : Fin d → Set.Icc (0 : ℝ) 1),
            {f : Param | WithLp.toLp 2 (fun k ↦
              (1 - (y k : ℝ)) * (decodeBrick B f i.1).lower k +
                (y k : ℝ) * (decodeBrick B f i.1).upper k) ∈ Ω} := by
        ext f; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        refine ⟨fun h i y ↦ h i ((mem_toSet_iff_exists_unitCoord _ _).mpr ⟨y, rfl⟩),
          fun h i x hx ↦ ?_⟩
        obtain ⟨y, rfl⟩ := (mem_toSet_iff_exists_unitCoord _ x).mp hx
        exact h i y
      rw [heq]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun y ↦ hΩ.isClosed.preimage ?_
      refine (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.continuous.comp (continuous_pi fun k ↦ ?_)
      exact (continuous_const.mul (hlower_cont i.1 k)).add
        (continuous_const.mul (hupper_cont i.1 k))
    have h2 : IsClosed {f : Param | IsBrickPacking (fun i : s ↦ decodeBrick B f i.1)} := by
      have heq : {f : Param | IsBrickPacking (fun i : s ↦ decodeBrick B f i.1)} =
          ⋂ (i : s) (j : s) (_ : i ≠ j),
            ⋃ (k : Fin d),
              {f : Param | (decodeBrick B f i.1).upper k ≤ (decodeBrick B f j.1).lower k} ∪
              {f : Param | (decodeBrick B f j.1).upper k ≤ (decodeBrick B f i.1).lower k} := by
        ext f
        simp only [isBrickPacking_iff, Pairwise, Brick.disjoint_interior_iff_exists_coord_sep,
          Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_union]
      rw [heq]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_iUnion_of_finite fun k ↦
          (isClosed_le (hupper_cont i.1 k) (hlower_cont j.1 k)).union
            (isClosed_le (hupper_cont j.1 k) (hlower_cont i.1 k))
    exact h2.inter h1
  have hK_nonempty (s : Finset ι) : (K s).Nonempty := by
    obtain ⟨P, hconf, hpack⟩ := hfin s
    let y₀ : Fin d → Set.Icc (-R) R := fun _ ↦ ⟨0, by linarith, by linarith⟩
    let f : Param := fun i ↦
      if hi : i ∈ s then
        let x_lo : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (P ⟨i, hi⟩).lower
        (Tuple.sort (P ⟨i, hi⟩).sideLen, fun k ↦
          ⟨(P ⟨i, hi⟩).lower k,
            hx_mem_Icc (hpack.subset ⟨i, hi⟩ (a := x_lo)
              (fun l ↦ ⟨le_rfl, (P ⟨i, hi⟩).lower_le_upper l⟩)) k⟩)
      else (Equiv.refl (Fin d), y₀)
    have hf_eq (i : s) : decodeBrick B f i.1 = P i := by
      have hi_eq : (⟨i.1, i.2⟩ : s) = i := Subtype.ext rfl
      ext k
      · simp [decodeBrick, f, i.2]
      · simp only [decodeBrick, f, i.2, ↓reduceDIte, hi_eq]
        have hsort := congrFun (hconf i) ((Tuple.sort (P i).sideLen).symm k)
        simp only [Brick.sortedSide_apply, Equiv.apply_symm_apply] at hsort ⊢
        have hside : (P i).sideLen k = (P i).upper k - (P i).lower k := rfl
        linarith
    refine ⟨f, ?_⟩
    have hcongr : (fun i : s ↦ decodeBrick B f i.1) = P := funext hf_eq
    simpa only [K, Set.mem_ofPred_eq, hcongr] using hpack
  have hK_dir : Directed (· ⊇ ·) K := by
    intro s₁ s₂
    refine ⟨s₁ ∪ s₂, fun f hf ↦ ?_, fun f hf ↦ ?_⟩
    · exact ⟨fun i j hij ↦ hf.1 (show (⟨i.1, Finset.mem_union_left _ i.2⟩ : ↥(s₁ ∪ s₂)) ≠
        ⟨j.1, Finset.mem_union_left _ j.2⟩ by simpa using hij),
        fun i ↦ hf.2 ⟨i.1, Finset.mem_union_left _ i.2⟩⟩
    · exact ⟨fun i j hij ↦ hf.1 (show (⟨i.1, Finset.mem_union_right _ i.2⟩ : ↥(s₁ ∪ s₂)) ≠
        ⟨j.1, Finset.mem_union_right _ j.2⟩ by simpa using hij),
        fun i ↦ hf.2 ⟨i.1, Finset.mem_union_right _ i.2⟩⟩
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hK_dir hK_nonempty
    (fun s ↦ isCompact_univ.of_isClosed_subset (hK_closed s) (Set.subset_univ _))
    hK_closed
  rw [Set.mem_iInter] at hf
  refine ⟨decodeBrick B f, isConfigurationOf_decodeBrick B f, ?_, ?_⟩
  · intro i j hij
    exact (hf {i, j}).1 (show (⟨i, Finset.mem_insert_self i {j}⟩ : ({i, j} : Finset ι)) ≠
      ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ by simpa using hij)
  · intro i
    exact (hf {i}).2 ⟨i, Finset.mem_singleton_self i⟩

/-- Sequential (`ℕ`-indexed) form of `hasBrickPackingIn_of_forall_finset`: if every initial
segment `Fin N` of bricks can be packed into compact `Ω`, then the whole sequence can be packed
into `Ω`. -/
theorem hasBrickPackingIn_of_forall_nat {d : ℕ}
    {B : ℕ → Brick d} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (hfin : ∀ N : ℕ, HasBrickPackingIn (fun i : Fin N ↦ B i.1) Ω) :
    HasBrickPackingIn B Ω := by
  refine hasBrickPackingIn_of_forall_finset hΩ fun s ↦ ?_
  let N := s.sup id + 1
  obtain ⟨P, hconf, hpack⟩ := hfin N
  let emb : s → Fin N := fun i ↦ ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
  have hemb_inj : Function.Injective emb := fun i j hij ↦ Subtype.ext (Fin.mk.inj hij)
  refine ⟨fun i ↦ P (emb i), fun i ↦ hconf (emb i), ?_, fun i ↦ hpack.subset (emb i)⟩
  exact fun i j hij ↦ hpack.1 (hemb_inj.ne hij)

/-- If every finite subcollection of a countable brick family `B` can be packed into compact `Ω`
and the brick volumes sum to `volume Ω`, then `B` admits a perfect packing in `Ω`. -/
theorem hasPerfectBrickPackingIn_of_forall_finset {d : ℕ} {ι : Type*} [Countable ι]
    {B : ι → Brick d} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (hfin : ∀ s : Finset ι, HasBrickPackingIn (fun i : s ↦ B i.1) Ω)
    (hvol : ∑' i : ι, ENNReal.ofReal (B i).vol = MeasureTheory.volume Ω) :
    HasPerfectBrickPackingIn B Ω := by
  obtain ⟨P, hconf, hpack⟩ := hasBrickPackingIn_of_forall_finset hΩ hfin
  refine ⟨P, hconf, isPerfectBrickPackingIn_of_tsum_ofReal_vol_eq_volume hpack
    hΩ.measure_lt_top.ne ?_⟩
  simp_rw [hconf.vol_eq]
  exact hvol

/-- Sequential (`ℕ`-indexed) form of `hasPerfectBrickPackingIn_of_forall_finset`. -/
theorem hasPerfectBrickPackingIn_of_forall_nat {d : ℕ}
    {B : ℕ → Brick d} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (hfin : ∀ N : ℕ, HasBrickPackingIn (fun i : Fin N ↦ B i.1) Ω)
    (hvol : ∑' n : ℕ, ENNReal.ofReal (B n).vol = MeasureTheory.volume Ω) :
    HasPerfectBrickPackingIn B Ω := by
  obtain ⟨P, hconf, hpack⟩ := hasBrickPackingIn_of_forall_nat hΩ hfin
  refine ⟨P, hconf, isPerfectBrickPackingIn_of_tsum_ofReal_vol_eq_volume hpack
    hΩ.measure_lt_top.ne ?_⟩
  simp_rw [hconf.vol_eq]
  exact hvol

end Compactness

/-! ### Snug packings and remainder partition surface area bound -/

section SnugRemainder

private noncomputable def cutSet {d : ℕ} {ι : Type*} [Fintype ι] (B₀ : Brick d) (P : ι → Brick d)
    (k : Fin d) : Finset ℝ :=
  {B₀.lower k, B₀.upper k} ∪
    (Finset.univ.image fun i : ι ↦ (P i).lower k) ∪
    (Finset.univ.image fun i : ι ↦ (P i).upper k)

private theorem cutSet_card_le {d : ℕ} {ι : Type*} [Fintype ι] (B₀ : Brick d) (P : ι → Brick d)
    (k : Fin d) : (cutSet B₀ P k).card ≤ 2 * Fintype.card ι + 2 := by
  calc
    (cutSet B₀ P k).card
        ≤ ({B₀.lower k, B₀.upper k} ∪ (Finset.univ.image fun i : ι ↦ (P i).lower k)).card +
            (Finset.univ.image fun i : ι ↦ (P i).upper k).card := Finset.card_union_le _ _
    _ ≤ ({B₀.lower k, B₀.upper k} : Finset ℝ).card +
          (Finset.univ.image fun i : ι ↦ (P i).lower k).card +
          (Finset.univ.image fun i : ι ↦ (P i).upper k).card :=
        add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ 2 + Fintype.card ι + Fintype.card ι :=
        add_le_add (add_le_add Finset.card_le_two Finset.card_image_le) Finset.card_image_le
    _ = 2 * Fintype.card ι + 2 := by omega

private theorem two_le_cutSet_card {d : ℕ} {ι : Type*} [Fintype ι] (B₀ : Brick d) (P : ι → Brick d)
    (k : Fin d) : 2 ≤ (cutSet B₀ P k).card := by
  have hsub : ({B₀.lower k, B₀.upper k} : Finset ℝ) ⊆ cutSet B₀ P k :=
    Finset.subset_union_left.trans Finset.subset_union_left
  calc
    2 = ({B₀.lower k, B₀.upper k} : Finset ℝ).card :=
      (Finset.card_pair (B₀.lower_lt_upper k).ne).symm
    _ ≤ (cutSet B₀ P k).card := Finset.card_le_card hsub

private theorem mem_cutSet_bounds {d : ℕ} {ι : Type*} [Fintype ι] {B₀ : Brick d} {P : ι → Brick d}
    (hP : ∀ i, (P i).toSet ⊆ B₀.toSet) {k : Fin d} {z : ℝ} (hz : z ∈ cutSet B₀ P k) :
    B₀.lower k ≤ z ∧ z ≤ B₀.upper k := by
  simp only [cutSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hz
  rcases hz with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact ⟨le_rfl, B₀.lower_le_upper k⟩
  · exact ⟨B₀.lower_le_upper k, le_rfl⟩
  · have hlo : WithLp.toLp 2 (P i).lower ∈ B₀.toSet :=
      hP i (fun l ↦ ⟨le_rfl, (P i).lower_le_upper l⟩)
    exact hlo k
  · have hhi : WithLp.toLp 2 (P i).upper ∈ B₀.toSet :=
      hP i (fun l ↦ ⟨(P i).lower_le_upper l, le_rfl⟩)
    exact hhi k

private noncomputable def cutEmb {d : ℕ} {ι : Type*} [Fintype ι] (B₀ : Brick d) (P : ι → Brick d)
    (k : Fin d) : Fin (cutSet B₀ P k).card ↪o ℝ :=
  (cutSet B₀ P k).orderEmbOfFin rfl

private theorem exists_cutEmb_eq {d : ℕ} {ι : Type*} [Fintype ι] (B₀ : Brick d) (P : ι → Brick d)
    {k : Fin d} {z : ℝ} (hz : z ∈ cutSet B₀ P k) :
    ∃ m : Fin (cutSet B₀ P k).card, cutEmb B₀ P k m = z :=
  Set.mem_range.mp ((Finset.range_orderEmbOfFin (cutSet B₀ P k) rfl).symm ▸ hz)

private theorem cutEmb_zero {d : ℕ} {ι : Type*} [Fintype ι] {B₀ : Brick d} {P : ι → Brick d}
    (hP : ∀ i, (P i).toSet ⊆ B₀.toSet) (k : Fin d) :
    cutEmb B₀ P k ⟨0, by have := two_le_cutSet_card B₀ P k; omega⟩ = B₀.lower k := by
  have h2 := two_le_cutSet_card B₀ P k
  have hmem0 : cutEmb B₀ P k ⟨0, by omega⟩ ∈ cutSet B₀ P k := Finset.orderEmbOfFin_mem _ _ _
  obtain ⟨m, hm⟩ := exists_cutEmb_eq B₀ P (by simp [cutSet] : B₀.lower k ∈ cutSet B₀ P k)
  have hle1 := (mem_cutSet_bounds hP hmem0).1
  have hle2 : cutEmb B₀ P k ⟨0, by omega⟩ ≤ cutEmb B₀ P k m :=
    (cutEmb B₀ P k).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  rw [hm] at hle2
  exact le_antisymm hle2 hle1

private theorem cutEmb_last {d : ℕ} {ι : Type*} [Fintype ι] {B₀ : Brick d} {P : ι → Brick d}
    (hP : ∀ i, (P i).toSet ⊆ B₀.toSet) (k : Fin d) :
    cutEmb B₀ P k ⟨(cutSet B₀ P k).card - 1, by have := two_le_cutSet_card B₀ P k; omega⟩ =
      B₀.upper k := by
  have h2 := two_le_cutSet_card B₀ P k
  have hmem1 : cutEmb B₀ P k ⟨(cutSet B₀ P k).card - 1, by omega⟩ ∈ cutSet B₀ P k :=
    Finset.orderEmbOfFin_mem _ _ _
  obtain ⟨m, hm⟩ := exists_cutEmb_eq B₀ P (by simp [cutSet] : B₀.upper k ∈ cutSet B₀ P k)
  have hle1 := (mem_cutSet_bounds hP hmem1).2
  have hle2 : cutEmb B₀ P k m ≤ cutEmb B₀ P k ⟨(cutSet B₀ P k).card - 1, by omega⟩ :=
    (cutEmb B₀ P k).monotone (Nat.le_sub_one_of_lt m.isLt)
  rw [hm] at hle2
  exact le_antisymm hle1 hle2

private noncomputable def gridBrick {d : ℕ} {ι : Type*} [Fintype ι] (B₀ : Brick d)
    (P : ι → Brick d) (g : ∀ k : Fin d, Fin ((cutSet B₀ P k).card - 1)) : Brick d where
  lower k := cutEmb B₀ P k ⟨(g k).1, by have := (g k).2; omega⟩
  upper k := cutEmb B₀ P k ⟨(g k).1 + 1, by have := (g k).2; omega⟩
  lower_lt_upper k :=
    (cutEmb B₀ P k).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))

private theorem gridBrick_toSet_subset {d : ℕ} {ι : Type*} [Fintype ι] {B₀ : Brick d}
    {P : ι → Brick d} (hP : ∀ i, (P i).toSet ⊆ B₀.toSet)
    (g : ∀ k : Fin d, Fin ((cutSet B₀ P k).card - 1)) :
    (gridBrick B₀ P g).toSet ⊆ B₀.toSet := by
  intro x hx k
  have hlo := (mem_cutSet_bounds hP
    (Finset.orderEmbOfFin_mem (cutSet B₀ P k) rfl ⟨(g k).1, by have := (g k).2; omega⟩)).1
  have hhi := (mem_cutSet_bounds hP
    (Finset.orderEmbOfFin_mem (cutSet B₀ P k) rfl ⟨(g k).1 + 1, by have := (g k).2; omega⟩)).2
  exact ⟨hlo.trans (hx k).1, (hx k).2.trans hhi⟩

private theorem not_mem_cutSet_of_between_gridBrick {d : ℕ} {ι : Type*} [Fintype ι]
    (B₀ : Brick d) (P : ι → Brick d)
    (g : ∀ k : Fin d, Fin ((cutSet B₀ P k).card - 1)) {k : Fin d} {z : ℝ}
    (hlo : (gridBrick B₀ P g).lower k < z) (hhi : z < (gridBrick B₀ P g).upper k) :
    z ∉ cutSet B₀ P k := by
  intro hz
  obtain ⟨m, hm⟩ := exists_cutEmb_eq B₀ P hz
  rcases le_or_gt m.1 (g k).1 with hle | hgt
  · have : z ≤ (gridBrick B₀ P g).lower k := by
      rw [← hm]; exact (cutEmb B₀ P k).monotone (Fin.mk_le_mk.mpr hle)
    linarith
  · have : (gridBrick B₀ P g).upper k ≤ z := by
      rw [← hm]; exact (cutEmb B₀ P k).monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt))
    linarith

private theorem exists_cut_interval {d : ℕ} {ι : Type*} [Fintype ι] {B₀ : Brick d}
    {P : ι → Brick d} (hP : ∀ i, (P i).toSet ⊆ B₀.toSet) (k : Fin d) {x : ℝ}
    (hxlo : B₀.lower k ≤ x) (hxhi : x ≤ B₀.upper k) :
    ∃ r : Fin ((cutSet B₀ P k).card - 1),
      cutEmb B₀ P k ⟨r.1, by have := r.2; omega⟩ ≤ x ∧
        x ≤ cutEmb B₀ P k ⟨r.1 + 1, by have := r.2; omega⟩ := by
  have h2 := two_le_cutSet_card B₀ P k
  let N := (cutSet B₀ P k).card - 1
  have haux : ∀ (n : ℕ) (hn : n < N), x ≤ cutEmb B₀ P k ⟨n + 1, by omega⟩ →
      ∃ r : Fin N, cutEmb B₀ P k ⟨r.1, by have := r.2; omega⟩ ≤ x ∧
        x ≤ cutEmb B₀ P k ⟨r.1 + 1, by have := r.2; omega⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn hle
      refine ⟨⟨0, hn⟩, ?_, hle⟩
      simpa [cutEmb_zero hP k] using hxlo
    | succ n ih =>
      intro hn hle
      by_cases hmid : x ≤ cutEmb B₀ P k ⟨n + 1, by omega⟩
      · exact ih (by omega) hmid
      · exact ⟨⟨n + 1, hn⟩, le_of_not_ge hmid, hle⟩
  refine haux (N - 1) (by omega) ?_
  have hlast : (⟨N - 1 + 1, by dsimp [N]; omega⟩ : Fin (cutSet B₀ P k).card) =
      ⟨(cutSet B₀ P k).card - 1, by omega⟩ := by ext; simp [N]; omega
  rw [hlast, cutEmb_last hP k]
  exact hxhi

private theorem toSet_eq_iUnion_gridBrick {d : ℕ} {ι : Type*} [Fintype ι] {B₀ : Brick d}
    {P : ι → Brick d} (hP : ∀ i, (P i).toSet ⊆ B₀.toSet) :
    B₀.toSet = ⋃ g : (∀ k : Fin d, Fin ((cutSet B₀ P k).card - 1)), (gridBrick B₀ P g).toSet := by
  refine le_antisymm (fun x hx ↦ ?_) (Set.iUnion_subset fun g ↦ gridBrick_toSet_subset hP g)
  choose g hg using fun k : Fin d ↦ exists_cut_interval hP k (hx k).1 (hx k).2
  exact Set.mem_iUnion.mpr ⟨g, fun k ↦ hg k⟩

private theorem gridBrick_pairwise_disjoint {d : ℕ} {ι : Type*} [Fintype ι] (B₀ : Brick d)
    (P : ι → Brick d) :
    Pairwise fun g₁ g₂ : (∀ k : Fin d, Fin ((cutSet B₀ P k).card - 1)) ↦
      Disjoint (interior (gridBrick B₀ P g₁).toSet) (interior (gridBrick B₀ P g₂).toSet) := by
  intro g₁ g₂ hne
  rw [Brick.disjoint_interior_iff_exists_coord_sep]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  refine ⟨k, ?_⟩
  rcases Nat.lt_trichotomy (g₁ k).1 (g₂ k).1 with hlt | heq | hgt
  · exact Or.inl ((cutEmb B₀ P k).monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt)))
  · exact absurd (Fin.ext heq) hk
  · exact Or.inr ((cutEmb B₀ P k).monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt)))

private theorem gridBrick_openSet_dichotomy {d : ℕ} {ι : Type*} [Fintype ι] (B₀ : Brick d)
    (P : ι → Brick d) (g : ∀ k : Fin d, Fin ((cutSet B₀ P k).card - 1)) (i : ι) :
    (gridBrick B₀ P g).openSet ⊆ (P i).openSet ∨
      Disjoint (gridBrick B₀ P g).openSet (P i).openSet := by
  by_cases hdisj : Disjoint (gridBrick B₀ P g).openSet (P i).openSet
  · exact Or.inr hdisj
  left
  rw [Set.not_disjoint_iff] at hdisj
  obtain ⟨x, hxg, hxi⟩ := hdisj
  intro y hy k
  obtain ⟨m₁, hm₁⟩ := exists_cutEmb_eq B₀ P (by simp [cutSet] : (P i).lower k ∈ cutSet B₀ P k)
  have hm₁_le : m₁.1 ≤ (g k).1 := by
    by_contra hgt
    have hle : (gridBrick B₀ P g).upper k ≤ (P i).lower k := by
      rw [← hm₁]; exact (cutEmb B₀ P k).monotone (Fin.mk_le_mk.mpr (by omega))
    linarith [(hxg k).2, (hxi k).1]
  have hlo_le : (P i).lower k ≤ (gridBrick B₀ P g).lower k := by
    rw [← hm₁]; exact (cutEmb B₀ P k).monotone (Fin.mk_le_mk.mpr hm₁_le)
  obtain ⟨m₂, hm₂⟩ := exists_cutEmb_eq B₀ P (by simp [cutSet] : (P i).upper k ∈ cutSet B₀ P k)
  have hm₂_ge : (g k).1 + 1 ≤ m₂.1 := by
    by_contra hlt
    have hle : (P i).upper k ≤ (gridBrick B₀ P g).lower k := by
      rw [← hm₂]; exact (cutEmb B₀ P k).monotone (Fin.mk_le_mk.mpr (by omega))
    linarith [(hxg k).1, (hxi k).2]
  have hhi_le : (gridBrick B₀ P g).upper k ≤ (P i).upper k := by
    rw [← hm₂]; exact (cutEmb B₀ P k).monotone (Fin.mk_le_mk.mpr hm₂_ge)
  exact ⟨hlo_le.trans_lt (hy k).1, (hy k).2.trans_le hhi_le⟩

private theorem gridBrick_openSet_subset_of_eq_lower {d : ℕ} {ι : Type*} [Fintype ι]
    (B₀ : Brick d) (P : ι → Brick d) (g : ∀ k : Fin d, Fin ((cutSet B₀ P k).card - 1))
    {i : ι} {k₀ : Fin d} {x : EuclideanSpace ℝ (Fin d)}
    (hxg : x ∈ (gridBrick B₀ P g).toSet) (hxi : x ∈ (P i).toSet)
    (hxl : ∀ l ≠ k₀, x l ∉ cutSet B₀ P l)
    (heq : (P i).lower k₀ = (gridBrick B₀ P g).lower k₀) :
    (gridBrick B₀ P g).openSet ⊆ (P i).openSet := by
  intro y hy l
  by_cases hlk : l = k₀
  · subst hlk
    obtain ⟨m₂, hm₂⟩ := exists_cutEmb_eq B₀ P (by simp [cutSet] : (P i).upper l ∈ cutSet B₀ P l)
    have hm₂_ge : (g l).1 + 1 ≤ m₂.1 := by
      by_contra hlt
      have hle : (P i).upper l ≤ (gridBrick B₀ P g).lower l := by
        rw [← hm₂]; exact (cutEmb B₀ P l).monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [heq, (P i).lower_lt_upper l]
    have hhi_le : (gridBrick B₀ P g).upper l ≤ (P i).upper l := by
      rw [← hm₂]; exact (cutEmb B₀ P l).monotone (Fin.mk_le_mk.mpr hm₂_ge)
    exact ⟨heq ▸ (hy l).1, (hy l).2.trans_le hhi_le⟩
  · have hlo_lt : (P i).lower l < x l :=
      lt_of_le_of_ne (hxi l).1 fun h ↦ hxl l hlk (h ▸ by simp [cutSet])
    have hhi_lt : x l < (P i).upper l :=
      lt_of_le_of_ne (hxi l).2 fun h ↦ hxl l hlk (h ▸ by simp [cutSet])
    obtain ⟨m₁, hm₁⟩ := exists_cutEmb_eq B₀ P (by simp [cutSet] : (P i).lower l ∈ cutSet B₀ P l)
    have hm₁_le : m₁.1 ≤ (g l).1 := by
      by_contra hgt
      have hle : (gridBrick B₀ P g).upper l ≤ (P i).lower l := by
        rw [← hm₁]; exact (cutEmb B₀ P l).monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [(hxg l).2]
    obtain ⟨m₂, hm₂⟩ := exists_cutEmb_eq B₀ P (by simp [cutSet] : (P i).upper l ∈ cutSet B₀ P l)
    have hm₂_ge : (g l).1 + 1 ≤ m₂.1 := by
      by_contra hlt
      have hle : (P i).upper l ≤ (gridBrick B₀ P g).lower l := by
        rw [← hm₂]; exact (cutEmb B₀ P l).monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [(hxg l).1]
    exact ⟨((by rw [← hm₁]; exact (cutEmb B₀ P l).monotone (Fin.mk_le_mk.mpr hm₁_le)) :
        (P i).lower l ≤ (gridBrick B₀ P g).lower l).trans_lt (hy l).1,
      (hy l).2.trans_le (by rw [← hm₂]; exact (cutEmb B₀ P l).monotone (Fin.mk_le_mk.mpr hm₂_ge))⟩

private theorem gridBrick_openSet_subset_of_eq_upper {d : ℕ} {ι : Type*} [Fintype ι]
    (B₀ : Brick d) (P : ι → Brick d) (g : ∀ k : Fin d, Fin ((cutSet B₀ P k).card - 1))
    {i : ι} {k₀ : Fin d} {x : EuclideanSpace ℝ (Fin d)}
    (hxg : x ∈ (gridBrick B₀ P g).toSet) (hxi : x ∈ (P i).toSet)
    (hxl : ∀ l ≠ k₀, x l ∉ cutSet B₀ P l)
    (heq : (P i).upper k₀ = (gridBrick B₀ P g).upper k₀) :
    (gridBrick B₀ P g).openSet ⊆ (P i).openSet := by
  intro y hy l
  by_cases hlk : l = k₀
  · subst hlk
    obtain ⟨m₁, hm₁⟩ := exists_cutEmb_eq B₀ P (by simp [cutSet] : (P i).lower l ∈ cutSet B₀ P l)
    have hm₁_le : m₁.1 ≤ (g l).1 := by
      by_contra hgt
      have hle : (gridBrick B₀ P g).upper l ≤ (P i).lower l := by
        rw [← hm₁]; exact (cutEmb B₀ P l).monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [heq, (P i).lower_lt_upper l]
    have hlo_le : (P i).lower l ≤ (gridBrick B₀ P g).lower l := by
      rw [← hm₁]; exact (cutEmb B₀ P l).monotone (Fin.mk_le_mk.mpr hm₁_le)
    exact ⟨hlo_le.trans_lt (hy l).1, heq ▸ (hy l).2⟩
  · have hlo_lt : (P i).lower l < x l :=
      lt_of_le_of_ne (hxi l).1 fun h ↦ hxl l hlk (h ▸ by simp [cutSet])
    have hhi_lt : x l < (P i).upper l :=
      lt_of_le_of_ne (hxi l).2 fun h ↦ hxl l hlk (h ▸ by simp [cutSet])
    obtain ⟨m₁, hm₁⟩ := exists_cutEmb_eq B₀ P (by simp [cutSet] : (P i).lower l ∈ cutSet B₀ P l)
    have hm₁_le : m₁.1 ≤ (g l).1 := by
      by_contra hgt
      have hle : (gridBrick B₀ P g).upper l ≤ (P i).lower l := by
        rw [← hm₁]; exact (cutEmb B₀ P l).monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [(hxg l).2]
    obtain ⟨m₂, hm₂⟩ := exists_cutEmb_eq B₀ P (by simp [cutSet] : (P i).upper l ∈ cutSet B₀ P l)
    have hm₂_ge : (g l).1 + 1 ≤ m₂.1 := by
      by_contra hlt
      have hle : (P i).upper l ≤ (gridBrick B₀ P g).lower l := by
        rw [← hm₂]; exact (cutEmb B₀ P l).monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [(hxg l).1]
    exact ⟨((by rw [← hm₁]; exact (cutEmb B₀ P l).monotone (Fin.mk_le_mk.mpr hm₁_le)) :
        (P i).lower l ≤ (gridBrick B₀ P g).lower l).trans_lt (hy l).1,
      (hy l).2.trans_le (by rw [← hm₂]; exact (cutEmb B₀ P l).monotone (Fin.mk_le_mk.mpr hm₂_ge))⟩

private theorem connected_inter_frontier_of_inter_of_sdiff {X : Type*} [TopologicalSpace X]
    {s E : Set X} (hs : IsConnected s) (h1 : (s ∩ E).Nonempty) (h2 : (s \ E).Nonempty) :
    (s ∩ frontier E).Nonempty := by
  by_contra hnot
  rw [Set.not_nonempty_iff_eq_empty] at hnot
  have hcov : s ⊆ interior E ∪ interior Eᶜ := by
    intro x hx
    have hx_not_fr : x ∉ frontier E := fun hfr ↦ by
      have : x ∈ s ∩ frontier E := ⟨hx, hfr⟩
      rwa [hnot] at this
    by_cases hxE : x ∈ E
    · left
      by_contra hx_not_int
      exact hx_not_fr ⟨subset_closure hxE, hx_not_int⟩
    · right
      rw [interior_compl]
      exact fun hx_cl ↦ hx_not_fr ⟨hx_cl, fun hx_int ↦ hxE (interior_subset hx_int)⟩
  rcases hs.isPreconnected.subset_or_subset isOpen_interior isOpen_interior
    (Set.disjoint_left.mpr fun _ hx1 hx2 ↦
      have h2' : _ ∈ Eᶜ := interior_subset hx2
      h2' (interior_subset hx1)) hcov with hsub | hsub
  · obtain ⟨x, hxs, hxE⟩ := h2
    exact hxE (interior_subset (hsub hxs))
  · obtain ⟨x, hxs, hxE⟩ := h1
    have hxc : x ∈ interior Eᶜ := hsub hxs
    exact (interior_subset hxc) hxE

private abbrev GridIdx {d : ℕ} {ι : Type*} [Fintype ι] (B₀ : Brick d) (P : ι → Brick d) :=
  ∀ k : Fin d, Fin ((cutSet B₀ P k).card - 1)

private def IsRemCell {d : ℕ} {ι : Type*} [Fintype ι] (B₀ : Brick d) (P : ι → Brick d)
    (g : GridIdx B₀ P) : Prop :=
  ∀ i : ι, Disjoint (gridBrick B₀ P g).openSet (P i).openSet

private theorem remCell_isBrickRemainderPartition {d : ℕ} {ι : Type*} [Fintype ι]
    {B₀ : Brick d} {P : ι → Brick d} (hP_pack : IsBrickPackingIn P B₀.toSet)
    {m : ℕ} (e : Fin m ≃ {g : GridIdx B₀ P // IsRemCell B₀ P g}) :
    IsBrickRemainderPartition B₀.toSet P (fun j ↦ gridBrick B₀ P (e j).1) := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (i₁ | j₁) (i₂ | j₂) hne
    · exact hP_pack.1 (fun h ↦ hne (congrArg Sum.inl h))
    · simp only [Sum.elim_inl, Sum.elim_inr, Brick.interior_toSet_eq_openSet]
      exact ((e j₂).2 i₁).symm
    · simp only [Sum.elim_inr, Sum.elim_inl, Brick.interior_toSet_eq_openSet]
      exact (e j₁).2 i₂
    · exact gridBrick_pairwise_disjoint B₀ P
        (fun h ↦ hne (congrArg Sum.inr (e.injective (Subtype.ext h))))
  · rintro (i | j)
    · exact hP_pack.subset i
    · exact gridBrick_toSet_subset hP_pack.subset (e j).1
  · refine le_antisymm ?_
      (Set.union_subset (Set.iUnion_subset hP_pack.subset)
        (Set.iUnion_subset fun j ↦ gridBrick_toSet_subset hP_pack.subset (e j).1))
    rw [toSet_eq_iUnion_gridBrick hP_pack.subset]
    refine Set.iUnion_subset fun g ↦ ?_
    by_cases hrem : IsRemCell B₀ P g
    · have hmem_g : (gridBrick B₀ P g).toSet =
          (gridBrick B₀ P (e (e.symm ⟨g, hrem⟩)).1).toSet := by simp
      rw [hmem_g]
      exact Set.subset_union_of_subset_right
        (Set.subset_iUnion (fun j ↦ (gridBrick B₀ P (e j).1).toSet) (e.symm ⟨g, hrem⟩))
        (⋃ i, (P i).toSet)
    · dsimp only [IsRemCell] at hrem; push Not at hrem
      obtain ⟨i, hi⟩ := hrem
      have hsub_open : (gridBrick B₀ P g).openSet ⊆ (P i).openSet :=
        (gridBrick_openSet_dichotomy B₀ P g i).resolve_right hi
      have hsub_toSet : (gridBrick B₀ P g).toSet ⊆ (P i).toSet := by
        rw [← (gridBrick B₀ P g).closure_openSet_eq_toSet, ← (P i).closure_openSet_eq_toSet]
        exact closure_mono hsub_open
      exact Set.subset_union_of_subset_left
        (hsub_toSet.trans (Set.subset_iUnion (fun i ↦ (P i).toSet) i))
        (⋃ j, (gridBrick B₀ P (e j).1).toSet)

private theorem frontier_iUnion_remCell_subset {d : ℕ} {ι : Type*} [Fintype ι]
    {B₀ : Brick d} {P : ι → Brick d} (hP_pack : IsBrickPackingIn P B₀.toSet)
    {m : ℕ} (e : Fin m ≃ {g : GridIdx B₀ P // IsRemCell B₀ P g}) :
    frontier (⋃ j : Fin m, (gridBrick B₀ P (e j).1).toSet) ⊆
      (frontier B₀.toSet \ ⋃ i : ι, frontier (P i).toSet) ∪
        (⋃ i : ι, frontier (P i).toSet \
          (frontier B₀.toSet ∪ ⋃ (l : ι) (_ : l ≠ i), frontier (P l).toSet)) ∪
        (⋃ (k₁ : Fin d) (k₂ : Fin d) (_ : k₁ ≠ k₂)
          (c₁ ∈ cutSet B₀ P k₁) (c₂ ∈ cutSet B₀ P k₂),
          {y : EuclideanSpace ℝ (Fin d) | y k₁ = c₁ ∧ y k₂ = c₂}) := by
  let R : Fin m → Brick d := fun j ↦ gridBrick B₀ P (e j).1
  let E : Set (EuclideanSpace ℝ (Fin d)) := ⋃ j : Fin m, (R j).toSet
  have hE_closed : IsClosed E := isClosed_iUnion_of_finite fun j ↦ (R j).isClosed_toSet
  have hE_sub : E ⊆ B₀.toSet :=
    Set.iUnion_subset fun j ↦ gridBrick_toSet_subset hP_pack.subset (e j).1
  intro x hx
  by_cases hx_ridge : x ∈
      ⋃ (k₁ : Fin d) (k₂ : Fin d) (_ : k₁ ≠ k₂)
        (c₁ ∈ cutSet B₀ P k₁) (c₂ ∈ cutSet B₀ P k₂),
        {y : EuclideanSpace ℝ (Fin d) | y k₁ = c₁ ∧ y k₂ = c₂}
  · exact Or.inr hx_ridge
  left
  have hxE : x ∈ E := hE_closed.closure_eq ▸ hx.1
  have hx_not_intE : x ∉ interior E := hx.2
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hxE
  have hx_not_open0 : x ∉ (R j₀).openSet := fun hopen ↦
    hx_not_intE (interior_mono (Set.subset_iUnion (fun j ↦ (R j).toSet) j₀)
      ((R j₀).interior_toSet_eq_openSet.symm ▸ hopen))
  have hx_fr0 : x ∈ frontier (R j₀).toSet := by
    rw [Brick.frontier_toSet_eq]; exact ⟨hj₀, hx_not_open0⟩
  rw [Brick.frontier_toSet_eq_iUnion] at hx_fr0
  obtain ⟨k₀, _, hcoord0⟩ := Set.mem_iUnion.mp hx_fr0
  have hxk0_cut : x k₀ ∈ cutSet B₀ P k₀ := by
    rcases hcoord0 with hlo | hhi
    · rw [hlo]; exact Finset.orderEmbOfFin_mem (cutSet B₀ P k₀) rfl _
    · rw [hhi]; exact Finset.orderEmbOfFin_mem (cutSet B₀ P k₀) rfl _
  have hxl_not_cut : ∀ l ≠ k₀, x l ∉ cutSet B₀ P l := by
    intro l hlk hxl
    exact hx_ridge (Set.mem_iUnion.mpr ⟨k₀, Set.mem_iUnion.mpr ⟨l,
      Set.mem_iUnion.mpr ⟨hlk.symm, Set.mem_biUnion hxk0_cut
        (Set.mem_biUnion hxl ⟨rfl, rfl⟩)⟩⟩⟩)
  have hnot_sub_open : ∀ (g : GridIdx B₀ P), IsRemCell B₀ P g → ∀ i,
      ¬ ((gridBrick B₀ P g).openSet ⊆ (P i).openSet) := by
    intro g hrem i hsub
    obtain ⟨y, hy⟩ := (gridBrick B₀ P g).openSet_nonempty
    exact Set.disjoint_left.mp (hrem i) hy (hsub hy)
  have hfr_coord : ∀ (l : ι), x ∈ frontier (P l).toSet →
      x ∈ (P l).toSet ∧ (x k₀ = (P l).lower k₀ ∨ x k₀ = (P l).upper k₀) := by
    intro l hxl_fr
    have hxl_toSet : x ∈ (P l).toSet := (P l).isClosed_toSet.closure_eq ▸ hxl_fr.1
    rw [Brick.frontier_toSet_eq_iUnion] at hxl_fr
    obtain ⟨m, _, hm⟩ := Set.mem_iUnion.mp hxl_fr
    by_cases hmk : m = k₀
    · subst hmk; exact ⟨hxl_toSet, hm⟩
    · rcases hm with h1 | h2
      · exact absurd (h1 ▸ by simp [cutSet]) (hxl_not_cut m hmk)
      · exact absurd (h2 ▸ by simp [cutSet]) (hxl_not_cut m hmk)
  by_cases hxk0_B₀ : x k₀ = B₀.lower k₀ ∨ x k₀ = B₀.upper k₀
  · left
    refine ⟨?_, ?_⟩
    · rw [Brick.frontier_toSet_eq_iUnion]
      exact Set.mem_iUnion.mpr ⟨k₀, hE_sub hxE, hxk0_B₀⟩
    · rw [Set.mem_iUnion]
      rintro ⟨i, hxi_fr⟩
      obtain ⟨hxi_toSet, hxi_k₀⟩ := hfr_coord i hxi_fr
      have hPi_bounds : B₀.lower k₀ ≤ (P i).lower k₀ ∧ (P i).upper k₀ ≤ B₀.upper k₀ :=
        ⟨(mem_cutSet_bounds hP_pack.subset (by simp [cutSet])).1,
         (mem_cutSet_bounds hP_pack.subset (by simp [cutSet])).2⟩
      rcases hxk0_B₀ with hlo | hhi
      · have hR_lo : (R j₀).lower k₀ ≤ B₀.lower k₀ := by
          have h1' := (hj₀ k₀).1; rwa [hlo] at h1'
        have hmem_Rlo : WithLp.toLp 2 (R j₀).lower ∈ (gridBrick B₀ P (e j₀).1).toSet :=
          fun l ↦ ⟨le_rfl, (R j₀).lower_le_upper l⟩
        have hR_ge : B₀.lower k₀ ≤ (R j₀).lower k₀ :=
          (gridBrick_toSet_subset hP_pack.subset (e j₀).1 hmem_Rlo k₀).1
        have hPi_lo : (P i).lower k₀ = (R j₀).lower k₀ := by
          rcases hxi_k₀ with h1 | h2
          · have h1' : (P i).lower k₀ = B₀.lower k₀ := h1.symm.trans hlo
            linarith [hR_lo, hR_ge]
          · have h2' : (P i).upper k₀ = B₀.lower k₀ := h2.symm.trans hlo
            linarith [hPi_bounds.1, (P i).lower_lt_upper k₀]
        exact hnot_sub_open (e j₀).1 (e j₀).2 i
          (gridBrick_openSet_subset_of_eq_lower B₀ P (e j₀).1 hj₀ hxi_toSet hxl_not_cut hPi_lo)
      · have hR_hi : B₀.upper k₀ ≤ (R j₀).upper k₀ := by
          have h2' := (hj₀ k₀).2; rwa [hhi] at h2'
        have hmem_Rhi : WithLp.toLp 2 (R j₀).upper ∈ (gridBrick B₀ P (e j₀).1).toSet :=
          fun l ↦ ⟨(R j₀).lower_le_upper l, le_rfl⟩
        have hR_le : (R j₀).upper k₀ ≤ B₀.upper k₀ :=
          (gridBrick_toSet_subset hP_pack.subset (e j₀).1 hmem_Rhi k₀).2
        have hPi_hi : (P i).upper k₀ = (R j₀).upper k₀ := by
          rcases hxi_k₀ with h1 | h2
          · have h1' : (P i).lower k₀ = B₀.upper k₀ := h1.symm.trans hhi
            linarith [hPi_bounds.2, (P i).lower_lt_upper k₀]
          · have h2' : (P i).upper k₀ = B₀.upper k₀ := h2.symm.trans hhi
            linarith [hR_hi, hR_le]
        exact hnot_sub_open (e j₀).1 (e j₀).2 i
          (gridBrick_openSet_subset_of_eq_upper B₀ P (e j₀).1 hj₀ hxi_toSet hxl_not_cut hPi_hi)
  · push Not at hxk0_B₀
    right
    have hB₀_open : x ∈ B₀.openSet := by
      intro l
      by_cases hlk : l = k₀
      · subst hlk
        exact ⟨lt_of_le_of_ne (hE_sub hxE l).1 hxk0_B₀.1.symm,
          lt_of_le_of_ne (hE_sub hxE l).2 hxk0_B₀.2⟩
      · exact ⟨lt_of_le_of_ne (hE_sub hxE l).1 (fun h ↦ hxl_not_cut l hlk (h ▸ by simp [cutSet])),
          lt_of_le_of_ne (hE_sub hxE l).2 (fun h ↦ hxl_not_cut l hlk (h ▸ by simp [cutSet]))⟩
    have hx_not_B₀_fr : x ∉ frontier B₀.toSet := fun hfr ↦ by
      rw [B₀.frontier_toSet_eq] at hfr; exact hfr.2 hB₀_open
    have hR₀_open_l : ∀ l ≠ k₀, (R j₀).lower l < x l ∧ x l < (R j₀).upper l := by
      intro l hlk
      exact ⟨lt_of_le_of_ne (hj₀ l).1
          (fun h ↦ hxl_not_cut l hlk (h ▸ Finset.orderEmbOfFin_mem _ rfl _)),
        lt_of_le_of_ne (hj₀ l).2
          (fun h ↦ hxl_not_cut l hlk (h ▸ Finset.orderEmbOfFin_mem _ rfl _))⟩
    let r := (e j₀).1 k₀
    rcases hcoord0 with hlo_eq | hhi_eq
    · have hr_pos : 0 < r.1 := by
        by_contra hr0
        have h2 := two_le_cutSet_card B₀ P k₀
        have hr_eq : r.1 = 0 := by omega
        have hidx : (⟨r.1, by have := r.2; omega⟩ : Fin (cutSet B₀ P k₀).card) =
            ⟨0, by omega⟩ := by ext; exact hr_eq
        have : (R j₀).lower k₀ = B₀.lower k₀ := by
          simp only [R, gridBrick, r, hidx]; exact cutEmb_zero hP_pack.subset k₀
        exact hxk0_B₀.1 (hlo_eq.trans this)
      let g' : GridIdx B₀ P := Function.update (e j₀).1 k₀ ⟨r.1 - 1, by omega⟩
      have hg'_k₀_upper : (gridBrick B₀ P g').upper k₀ = x k₀ := by
        have hidx : (⟨(g' k₀).1 + 1, by have := (g' k₀).2; omega⟩ :
            Fin (cutSet B₀ P k₀).card) = ⟨r.1, by have := r.2; omega⟩ := by
          ext; simp [g']; omega
        simpa [gridBrick, hidx, R, r] using hlo_eq.symm
      have hx_in_g' : x ∈ (gridBrick B₀ P g').toSet := by
        intro l
        by_cases hlk : l = k₀
        · subst hlk
          rw [← hg'_k₀_upper]
          exact ⟨(gridBrick B₀ P g').lower_le_upper l, le_rfl⟩
        · have hgl : g' l = (e j₀).1 l := Function.update_of_ne hlk _ _
          simpa [gridBrick, hgl, R] using hj₀ l
      have hnot_rem_g' : ¬ IsRemCell B₀ P g' := by
        intro hrem'
        let j' := e.symm ⟨g', hrem'⟩
        have hR'_eq : R j' = gridBrick B₀ P g' := by simp [R, j']
        let U_nb : Set (EuclideanSpace ℝ (Fin d)) :=
          {y | (∀ l ≠ k₀, (R j₀).lower l < y l ∧ y l < (R j₀).upper l) ∧
            (gridBrick B₀ P g').lower k₀ < y k₀ ∧ y k₀ < (R j₀).upper k₀}
        have hU_open : IsOpen U_nb := by
          have hpre : U_nb = PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ) ⁻¹'
              Set.univ.pi (fun l ↦ if l = k₀ then
                Set.Ioo ((gridBrick B₀ P g').lower k₀) ((R j₀).upper k₀)
              else Set.Ioo ((R j₀).lower l) ((R j₀).upper l)) := by
            ext y; simp only [U_nb, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
            refine ⟨fun ⟨h1, h2⟩ l ↦ ?_, fun h ↦
              ⟨fun l hlk ↦ by simpa [hlk, PiLp.homeomorph] using h l,
               by simpa [PiLp.homeomorph] using h k₀⟩⟩
            split_ifs with hlk
            · subst hlk; exact h2
            · exact h1 l hlk
          rw [hpre]
          exact (isOpen_set_pi Set.finite_univ fun l _ ↦ by split_ifs <;> exact isOpen_Ioo).preimage
            (PiLp.homeomorph _ _).continuous
        have hx_in_U : x ∈ U_nb := ⟨hR₀_open_l,
          hg'_k₀_upper ▸ (gridBrick B₀ P g').lower_lt_upper k₀,
          hlo_eq ▸ (R j₀).lower_lt_upper k₀⟩
        have hU_sub_E : U_nb ⊆ E := by
          intro y ⟨hy1, hy2, hy3⟩
          by_cases hyk : y k₀ ≤ x k₀
          · refine Set.mem_iUnion.mpr ⟨j', fun l ↦ ?_⟩
            rw [hR'_eq]
            by_cases hlk : l = k₀
            · subst hlk; exact ⟨hy2.le, hg'_k₀_upper ▸ hyk⟩
            · have hgl : g' l = (e j₀).1 l := Function.update_of_ne hlk _ _
              simp only [gridBrick, hgl, R] at hy1 ⊢
              exact ⟨(hy1 l hlk).1.le, (hy1 l hlk).2.le⟩
          · refine Set.mem_iUnion.mpr ⟨j₀, fun l ↦ ?_⟩
            by_cases hlk : l = k₀
            · subst hlk; exact ⟨hlo_eq ▸ le_of_not_ge hyk, hy3.le⟩
            · exact ⟨(hy1 l hlk).1.le, (hy1 l hlk).2.le⟩
        exact hx_not_intE (mem_interior.mpr ⟨U_nb, hU_sub_E, hU_open, hx_in_U⟩)
      dsimp only [IsRemCell] at hnot_rem_g'; push Not at hnot_rem_g'
      obtain ⟨i, hi⟩ := hnot_rem_g'
      have hsub_g'_open : (gridBrick B₀ P g').openSet ⊆ (P i).openSet :=
        (gridBrick_openSet_dichotomy B₀ P g' i).resolve_right hi
      have hsub_g'_toSet : (gridBrick B₀ P g').toSet ⊆ (P i).toSet := by
        rw [← (gridBrick B₀ P g').closure_openSet_eq_toSet, ← (P i).closure_openSet_eq_toSet]
        exact closure_mono hsub_g'_open
      have hxi_toSet : x ∈ (P i).toSet := hsub_g'_toSet hx_in_g'
      have hxi_fr : x ∈ frontier (P i).toSet := by
        rw [Brick.frontier_toSet_eq_iUnion]
        refine Set.mem_iUnion.mpr ⟨k₀, hxi_toSet, Or.inr (le_antisymm (hxi_toSet k₀).2 ?_)⟩
        by_contra hlt
        push Not at hlt
        have hx_open_i : x ∈ (P i).openSet := by
          intro l
          by_cases hlk : l = k₀
          · subst hlk
            have hmem_lo :
                WithLp.toLp 2 (gridBrick B₀ P g').lower ∈ (gridBrick B₀ P g').toSet :=
              fun m ↦ ⟨le_rfl, (gridBrick B₀ P g').lower_le_upper m⟩
            have hlo_lt : (P i).lower l < x l := by
              have h1 := (hsub_g'_toSet hmem_lo l).1
              have h2 := (gridBrick B₀ P g').lower_lt_upper l
              linarith [hg'_k₀_upper]
            exact ⟨hlo_lt, hlt⟩
          · exact ⟨lt_of_le_of_ne (hxi_toSet l).1
                (fun h ↦ hxl_not_cut l hlk (h ▸ by simp [cutSet])),
              lt_of_le_of_ne (hxi_toSet l).2
                (fun h ↦ hxl_not_cut l hlk (h ▸ by simp [cutSet]))⟩
        have hx_cl : x ∈ closure (R j₀).openSet := by
          rw [(R j₀).closure_openSet_eq_toSet]; exact hj₀
        obtain ⟨y, hyi, hyR⟩ :=
          mem_closure_iff.mp hx_cl (P i).openSet (P i).isOpen_openSet hx_open_i
        exact Set.disjoint_left.mp ((e j₀).2 i) hyR hyi
      refine Set.mem_iUnion.mpr ⟨i, hxi_fr, ?_⟩
      rw [Set.mem_union, Set.mem_iUnion]
      rintro (hBfr | ⟨l, hl⟩)
      · exact hx_not_B₀_fr hBfr
      · obtain ⟨hli, hxl_fr⟩ := Set.mem_iUnion.mp hl
        obtain ⟨hxl_toSet, hxl_k₀⟩ := hfr_coord l hxl_fr
        rcases hxl_k₀ with hlo_l | hhi_l
        · exact hnot_sub_open (e j₀).1 (e j₀).2 l
            (gridBrick_openSet_subset_of_eq_lower B₀ P (e j₀).1 hj₀ hxl_toSet hxl_not_cut
              (hlo_l.symm.trans hlo_eq))
        · have hsub_g' := gridBrick_openSet_subset_of_eq_upper B₀ P g' hx_in_g' hxl_toSet
            hxl_not_cut (hhi_l.symm.trans hg'_k₀_upper.symm)
          have hdisj_li : Disjoint (P l).openSet (P i).openSet := by
            simpa only [Brick.interior_toSet_eq_openSet] using hP_pack.1 hli
          obtain ⟨y, hy⟩ := (gridBrick B₀ P g').openSet_nonempty
          exact Set.disjoint_left.mp hdisj_li (hsub_g' hy) (hsub_g'_open hy)
    · have hr_lt : r.1 + 1 < (cutSet B₀ P k₀).card - 1 := by
        by_contra hge
        have hr_eq : r.1 + 1 = (cutSet B₀ P k₀).card - 1 := by have := r.2; omega
        have hidx : (⟨r.1 + 1, by have := r.2; omega⟩ : Fin (cutSet B₀ P k₀).card) =
            ⟨(cutSet B₀ P k₀).card - 1, by have := two_le_cutSet_card B₀ P k₀; omega⟩ := by
          ext; exact hr_eq
        have : (R j₀).upper k₀ = B₀.upper k₀ := by
          simp only [R, gridBrick, r, hidx]; exact cutEmb_last hP_pack.subset k₀
        exact hxk0_B₀.2 (hhi_eq.trans this)
      let g' : GridIdx B₀ P := Function.update (e j₀).1 k₀ ⟨r.1 + 1, hr_lt⟩
      have hg'_k₀_lower : (gridBrick B₀ P g').lower k₀ = x k₀ := by
        simpa [gridBrick, g', R, r] using hhi_eq.symm
      have hx_in_g' : x ∈ (gridBrick B₀ P g').toSet := by
        intro l
        by_cases hlk : l = k₀
        · subst hlk
          rw [← hg'_k₀_lower]
          exact ⟨le_rfl, (gridBrick B₀ P g').lower_le_upper l⟩
        · have hgl : g' l = (e j₀).1 l := Function.update_of_ne hlk _ _
          simpa [gridBrick, hgl, R] using hj₀ l
      have hnot_rem_g' : ¬ IsRemCell B₀ P g' := by
        intro hrem'
        let j' := e.symm ⟨g', hrem'⟩
        have hR'_eq : R j' = gridBrick B₀ P g' := by simp [R, j']
        let U_nb : Set (EuclideanSpace ℝ (Fin d)) :=
          {y | (∀ l ≠ k₀, (R j₀).lower l < y l ∧ y l < (R j₀).upper l) ∧
            (R j₀).lower k₀ < y k₀ ∧ y k₀ < (gridBrick B₀ P g').upper k₀}
        have hU_open : IsOpen U_nb := by
          have hpre : U_nb = PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ) ⁻¹'
              Set.univ.pi (fun l ↦ if l = k₀ then
                Set.Ioo ((R j₀).lower k₀) ((gridBrick B₀ P g').upper k₀)
              else Set.Ioo ((R j₀).lower l) ((R j₀).upper l)) := by
            ext y; simp only [U_nb, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
            refine ⟨fun ⟨h1, h2⟩ l ↦ ?_, fun h ↦
              ⟨fun l hlk ↦ by simpa [hlk, PiLp.homeomorph] using h l,
               by simpa [PiLp.homeomorph] using h k₀⟩⟩
            split_ifs with hlk
            · subst hlk; exact h2
            · exact h1 l hlk
          rw [hpre]
          exact (isOpen_set_pi Set.finite_univ fun l _ ↦ by split_ifs <;> exact isOpen_Ioo).preimage
            (PiLp.homeomorph _ _).continuous
        have hx_in_U : x ∈ U_nb := ⟨hR₀_open_l,
          hhi_eq ▸ (R j₀).lower_lt_upper k₀,
          hg'_k₀_lower ▸ (gridBrick B₀ P g').lower_lt_upper k₀⟩
        have hU_sub_E : U_nb ⊆ E := by
          intro y ⟨hy1, hy2, hy3⟩
          by_cases hyk : x k₀ ≤ y k₀
          · refine Set.mem_iUnion.mpr ⟨j', fun l ↦ ?_⟩
            rw [hR'_eq]
            by_cases hlk : l = k₀
            · subst hlk; exact ⟨hg'_k₀_lower ▸ hyk, hy3.le⟩
            · have hgl : g' l = (e j₀).1 l := Function.update_of_ne hlk _ _
              simp only [gridBrick, hgl, R] at hy1 ⊢
              exact ⟨(hy1 l hlk).1.le, (hy1 l hlk).2.le⟩
          · refine Set.mem_iUnion.mpr ⟨j₀, fun l ↦ ?_⟩
            by_cases hlk : l = k₀
            · subst hlk; exact ⟨hy2.le, hhi_eq ▸ le_of_not_ge hyk⟩
            · exact ⟨(hy1 l hlk).1.le, (hy1 l hlk).2.le⟩
        exact hx_not_intE (mem_interior.mpr ⟨U_nb, hU_sub_E, hU_open, hx_in_U⟩)
      dsimp only [IsRemCell] at hnot_rem_g'; push Not at hnot_rem_g'
      obtain ⟨i, hi⟩ := hnot_rem_g'
      have hsub_g'_open : (gridBrick B₀ P g').openSet ⊆ (P i).openSet :=
        (gridBrick_openSet_dichotomy B₀ P g' i).resolve_right hi
      have hsub_g'_toSet : (gridBrick B₀ P g').toSet ⊆ (P i).toSet := by
        rw [← (gridBrick B₀ P g').closure_openSet_eq_toSet, ← (P i).closure_openSet_eq_toSet]
        exact closure_mono hsub_g'_open
      have hxi_toSet : x ∈ (P i).toSet := hsub_g'_toSet hx_in_g'
      have hxi_fr : x ∈ frontier (P i).toSet := by
        rw [Brick.frontier_toSet_eq_iUnion]
        refine Set.mem_iUnion.mpr ⟨k₀, hxi_toSet, Or.inl (le_antisymm ?_ (hxi_toSet k₀).1)⟩
        by_contra hlt
        push Not at hlt
        have hx_open_i : x ∈ (P i).openSet := by
          intro l
          by_cases hlk : l = k₀
          · subst hlk
            have hmem_up :
                WithLp.toLp 2 (gridBrick B₀ P g').upper ∈ (gridBrick B₀ P g').toSet :=
              fun m ↦ ⟨(gridBrick B₀ P g').lower_le_upper m, le_rfl⟩
            have hhi_lt : x l < (P i).upper l := by
              have h1 := (hsub_g'_toSet hmem_up l).2
              have h2 := (gridBrick B₀ P g').lower_lt_upper l
              linarith [hg'_k₀_lower]
            exact ⟨hlt, hhi_lt⟩
          · exact ⟨lt_of_le_of_ne (hxi_toSet l).1
                (fun h ↦ hxl_not_cut l hlk (h ▸ by simp [cutSet])),
              lt_of_le_of_ne (hxi_toSet l).2
                (fun h ↦ hxl_not_cut l hlk (h ▸ by simp [cutSet]))⟩
        have hx_cl : x ∈ closure (R j₀).openSet := by
          rw [(R j₀).closure_openSet_eq_toSet]; exact hj₀
        obtain ⟨y, hyi, hyR⟩ :=
          mem_closure_iff.mp hx_cl (P i).openSet (P i).isOpen_openSet hx_open_i
        exact Set.disjoint_left.mp ((e j₀).2 i) hyR hyi
      refine Set.mem_iUnion.mpr ⟨i, hxi_fr, ?_⟩
      rw [Set.mem_union, Set.mem_iUnion]
      rintro (hBfr | ⟨l, hl⟩)
      · exact hx_not_B₀_fr hBfr
      · obtain ⟨hli, hxl_fr⟩ := Set.mem_iUnion.mp hl
        obtain ⟨hxl_toSet, hxl_k₀⟩ := hfr_coord l hxl_fr
        rcases hxl_k₀ with hlo_l | hhi_l
        · have hsub_g' := gridBrick_openSet_subset_of_eq_lower B₀ P g' hx_in_g' hxl_toSet
            hxl_not_cut (hlo_l.symm.trans hg'_k₀_lower.symm)
          have hdisj_li : Disjoint (P l).openSet (P i).openSet := by
            simpa only [Brick.interior_toSet_eq_openSet] using hP_pack.1 hli
          obtain ⟨y, hy⟩ := (gridBrick B₀ P g').openSet_nonempty
          exact Set.disjoint_left.mp hdisj_li (hsub_g' hy) (hsub_g'_open hy)
        · exact hnot_sub_open (e j₀).1 (e j₀).2 l
            (gridBrick_openSet_subset_of_eq_upper B₀ P (e j₀).1 hj₀ hxl_toSet hxl_not_cut
              (hhi_l.symm.trans hhi_eq))

private theorem volume_openBox_subIdx {d : ℕ} (k : Fin d) (B : Brick d) :
    MeasureTheory.volume
      {y : EuclideanSpace ℝ {l : Fin d // l ≠ k} |
        ∀ l' : {l : Fin d // l ≠ k}, B.lower l'.1 < y l' ∧ y l' < B.upper l'.1} =
      ENNReal.ofReal (∏ l ∈ Finset.univ.erase k, B.sideLen l) := by
  let SubIdx := {l : Fin d // l ≠ k}
  let BoxOpen : Set (EuclideanSpace ℝ SubIdx) :=
    {y | ∀ l' : SubIdx, B.lower l'.1 < y l' ∧ y l' < B.upper l'.1}
  let BoxClosed : Set (EuclideanSpace ℝ SubIdx) :=
    {y | ∀ l' : SubIdx, B.lower l'.1 ≤ y l' ∧ y l' ≤ B.upper l'.1}
  have hvol_closed : MeasureTheory.volume BoxClosed =
      ENNReal.ofReal (∏ l ∈ Finset.univ.erase k, B.sideLen l) := by
    have hpre : BoxClosed = (@WithLp.ofLp 2 (SubIdx → ℝ)) ⁻¹'
        Set.Icc (fun l' : SubIdx ↦ B.lower l'.1) (fun l' : SubIdx ↦ B.upper l'.1) := by
      ext y; simp [BoxClosed, Set.mem_Icc, Pi.le_def, forall_and]
    rw [hpre, (PiLp.volume_preserving_ofLp SubIdx).measure_preimage
        measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
    simp_rw [← Brick.sideLen_def]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun (l' : SubIdx) _ ↦ B.sideLen_nonneg l'.1)]
    congr 1
    have hsum : (∏ l' : SubIdx, B.sideLen l'.1) =
        ∏ l' : ↥(Finset.univ.erase k), B.sideLen l'.1 :=
      Fintype.prod_equiv (Equiv.subtypeEquivRight fun l' ↦ by simp) _ _ (fun _ ↦ rfl)
    rw [hsum, Finset.prod_coe_sort (Finset.univ.erase k) B.sideLen]
  have hsub_open : BoxOpen ⊆ BoxClosed := fun y hy l' ↦ ⟨(hy l').1.le, (hy l').2.le⟩
  have hmeas_open : MeasurableSet BoxOpen := by
    have hpre : BoxOpen = (@WithLp.ofLp 2 (SubIdx → ℝ)) ⁻¹'
        Set.univ.pi (fun l' : SubIdx ↦ Set.Ioo (B.lower l'.1) (B.upper l'.1)) := by
      ext y; simp [BoxOpen]
    rw [hpre]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage
      (PiLp.homeomorph 2 (fun _ : SubIdx ↦ ℝ)).continuous.measurable
  have hdiff_null : MeasureTheory.volume (BoxClosed \ BoxOpen) = 0 := by
    let Slice (l₀ : SubIdx) (c : ℝ) : Set (EuclideanSpace ℝ SubIdx) :=
      (@WithLp.ofLp 2 (SubIdx → ℝ)) ⁻¹'
        Set.Icc (fun l' : SubIdx ↦ if l' = l₀ then c else B.lower l'.1)
          (fun l' : SubIdx ↦ if l' = l₀ then c else B.upper l'.1)
    have hslice_null (l₀ : SubIdx) (c : ℝ) : MeasureTheory.volume (Slice l₀ c) = 0 := by
      dsimp only [Slice]
      rw [(PiLp.volume_preserving_ofLp SubIdx).measure_preimage
        measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp)
    have hcov : BoxClosed \ BoxOpen ⊆
        ⋃ l₀ : SubIdx, Slice l₀ (B.lower l₀.1) ∪ Slice l₀ (B.upper l₀.1) := by
      intro y ⟨hyc, hyo⟩
      simp only [BoxOpen, Set.mem_ofPred_eq, not_forall, not_and_or, not_lt] at hyo
      obtain ⟨l₀, hl₀⟩ := hyo
      refine Set.mem_iUnion.mpr ⟨l₀, ?_⟩
      rcases hl₀ with hle | hge
      · left
        dsimp only [Slice, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
        refine ⟨fun l' ↦ ?_, fun l' ↦ ?_⟩
        · by_cases h : l' = l₀
          · subst h; simp [le_antisymm hle (hyc l').1]
          · simp [h, (hyc l').1]
        · by_cases h : l' = l₀
          · subst h; simp [le_antisymm hle (hyc l').1]
          · simp [h, (hyc l').2]
      · right
        dsimp only [Slice, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
        refine ⟨fun l' ↦ ?_, fun l' ↦ ?_⟩
        · by_cases h : l' = l₀
          · subst h; simp [le_antisymm (hyc l').2 hge]
          · simp [h, (hyc l').1]
        · by_cases h : l' = l₀
          · subst h; simp [le_antisymm (hyc l').2 hge]
          · simp [h, (hyc l').2]
    exact measure_mono_null hcov
      (measure_iUnion_null fun l₀ ↦ measure_union_null (hslice_null l₀ _) (hslice_null l₀ _))
  have hadd := measure_inter_add_sdiff BoxClosed hmeas_open (μ := MeasureTheory.volume)
  rw [Set.inter_eq_right.mpr hsub_open, hdiff_null, add_zero] at hadd
  exact hadd.trans hvol_closed

/-- If a finite nonempty brick family `P` is `ε`-snug in a brick `B₀` (`d > 1`), then `B₀`
together with `P` admits a finite brick remainder partition `R` whose `δ`-weighted surface area is
bounded by `C_{d, |ι|} * ε ^ (d - 1 + δ) * (brickMaxWidth P) ^ (d - 1 + δ)`. -/
theorem exists_remainderPartition_of_isSnugPacking {d : ℕ} (hd : 1 < d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : ι → Brick d} {B₀ : Brick d} {ε : ℝ}
    (hsnug : IsSnugPacking ε P B₀.toSet) :
    ∃ (m : ℕ) (R : Fin m → Brick d),
      IsBrickRemainderPartition B₀.toSet P R ∧
      brickFamilyWeightedSurf δ R ≤
        (2 * (d : ℝ) * (((2 * Fintype.card ι + 1 : ℕ) : ℝ) ^ d) *
          ((Fintype.card ι + 1 : ℕ) : ℝ)) ^
            ((1 : ℝ) + δ / ((d - 1 : ℕ) : ℝ)) *
          ε ^ ((d : ℝ) - 1 + δ) * (brickMaxWidth P) ^ ((d : ℝ) - 1 + δ) := by
  classical
  have hd0 : 0 < d := by omega
  have hP_sub : ∀ i, (P i).toSet ⊆ B₀.toSet := hsnug.isBrickPackingIn.subset
  let RemIdx := {g : GridIdx B₀ P // IsRemCell B₀ P g}
  let m := Fintype.card RemIdx
  let e : Fin m ≃ RemIdx := (Fintype.equivFin RemIdx).symm
  let R : Fin m → Brick d := fun j ↦ gridBrick B₀ P (e j).1
  have hm_le : m ≤ (2 * Fintype.card ι + 1) ^ d := by
    calc
      m ≤ Fintype.card (GridIdx B₀ P) := Fintype.card_subtype_le _
      _ = ∏ k : Fin d, ((cutSet B₀ P k).card - 1) := by
          simp only [GridIdx, Fintype.card_pi, Fintype.card_fin]
      _ ≤ ∏ _ : Fin d, (2 * Fintype.card ι + 1) :=
          Finset.prod_le_prod fun k _ ↦ by have := cutSet_card_le B₀ P k; omega
      _ = (2 * Fintype.card ι + 1) ^ d := by simp
  refine ⟨m, R, remCell_isBrickRemainderPartition hsnug.isBrickPackingIn e, ?_⟩
  let E : Set (EuclideanSpace ℝ (Fin d)) := ⋃ j : Fin m, (R j).toSet
  have hE_sub : E ⊆ B₀.toSet := Set.iUnion_subset fun j ↦ gridBrick_toSet_subset hP_sub (e j).1
  let U_B : Set (EuclideanSpace ℝ (Fin d)) := frontier B₀.toSet \ ⋃ i : ι, frontier (P i).toSet
  let U_P : ι → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦
    frontier (P i).toSet \ (frontier B₀.toSet ∪ ⋃ (l : ι) (_ : l ≠ i), frontier (P l).toSet)
  let Ridges : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ (k₁ : Fin d) (k₂ : Fin d) (_ : k₁ ≠ k₂) (c₁ ∈ cutSet B₀ P k₁) (c₂ ∈ cutSet B₀ P k₂),
      {y : EuclideanSpace ℝ (Fin d) | y k₁ = c₁ ∧ y k₂ = c₂}
  have hRidges_null : μHE[d - 1] Ridges = 0 := by
    refine measure_iUnion_null fun k₁ ↦ measure_iUnion_null fun k₂ ↦
      measure_iUnion_null fun hk ↦ ?_
    refine (measure_biUnion_null_iff (cutSet B₀ P k₁).countable_toSet).mpr fun c₁ _ ↦ ?_
    refine (measure_biUnion_null_iff (cutSet B₀ P k₂).countable_toSet).mpr fun c₂ _ ↦ ?_
    exact euclideanHausdorffMeasure_coordRidge_eq_zero hd hk c₁ c₂
  have hfr_meas : μHE[d - 1] (frontier E) ≤
      ENNReal.ofReal (((Fintype.card ι + 1 : ℕ) : ℝ) * (brickMaxWidth P * ε) ^ (d - 1)) := by
    let M₀ := ENNReal.ofReal ((brickMaxWidth P * ε) ^ (d - 1))
    calc
      μHE[d - 1] (frontier E)
          ≤ μHE[d - 1] (U_B ∪ (⋃ i : ι, U_P i) ∪ Ridges) :=
            measure_mono (frontier_iUnion_remCell_subset hsnug.isBrickPackingIn e)
      _ ≤ μHE[d - 1] (U_B ∪ (⋃ i : ι, U_P i)) + μHE[d - 1] Ridges := measure_union_le _ _
      _ ≤ μHE[d - 1] U_B + μHE[d - 1] (⋃ i : ι, U_P i) + 0 := by
          rw [hRidges_null]; gcongr; exact measure_union_le _ _
      _ ≤ M₀ + (∑ i : ι, μHE[d - 1] (U_P i)) + 0 := by
          gcongr
          · exact hsnug.solid_boundary_le
          · exact measure_iUnion_fintype_le μHE[d - 1] U_P
      _ ≤ M₀ + (∑ _ : ι, M₀) + 0 := by
          gcongr with i
          exact hsnug.brick_boundary_le i
      _ = ((Fintype.card ι + 1 : ℕ) : ℝ≥0∞) * M₀ := by
          simp [Finset.sum_const, add_mul, add_comm]
      _ = ENNReal.ofReal (((Fintype.card ι + 1 : ℕ) : ℝ) * (brickMaxWidth P * ε) ^ (d - 1)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hfacet_le (j : Fin m) (k : Fin d) :
      ∏ l ∈ Finset.univ.erase k, (R j).sideLen l ≤
        ((Fintype.card ι + 1 : ℕ) : ℝ) * (brickMaxWidth P * ε) ^ (d - 1) := by
    let c := (R j).lower k
    let SubIdx := {l : Fin d // l ≠ k}
    let BoxOpen : Set (EuclideanSpace ℝ SubIdx) :=
      {y | ∀ l' : SubIdx, (R j).lower l'.1 < y l' ∧ y l' < (R j).upper l'.1}
    have hbox_sub : BoxOpen ⊆ projCoord k '' frontier E := by
      intro y hy
      have hmem_lo : WithLp.toLp 2 (R j).lower ∈ (gridBrick B₀ P (e j).1).toSet :=
        fun l' ↦ ⟨le_rfl, (R j).lower_le_upper l'⟩
      have hmem_up : WithLp.toLp 2 (R j).upper ∈ (gridBrick B₀ P (e j).1).toSet :=
        fun l' ↦ ⟨(R j).lower_le_upper l', le_rfl⟩
      let x_lo := insertCoord k (B₀.lower k) y
      have hx_lo_B₀ : x_lo ∈ B₀.toSet := by
        intro l
        by_cases hlk : l = k
        · subst hlk; simp [x_lo, B₀.lower_le_upper l]
        · simp only [x_lo, insertCoord_apply_ne _ _ _ hlk]
          have hsub_l := gridBrick_toSet_subset hP_sub (e j).1 hmem_lo l
          have hsub_u := gridBrick_toSet_subset hP_sub (e j).1 hmem_up l
          exact ⟨hsub_l.1.trans (hy ⟨l, hlk⟩).1.le, (hy ⟨l, hlk⟩).2.le.trans hsub_u.2⟩
      by_cases hx_lo_E : x_lo ∈ E
      · refine ⟨x_lo, ⟨subset_closure hx_lo_E, fun hint ↦ ?_⟩, projCoord_insertCoord k _ y⟩
        have hopen : x_lo ∈ B₀.openSet := by
          simpa [Brick.interior_toSet_eq_openSet] using interior_mono hE_sub hint
        simpa [x_lo] using (hopen k).1
      · let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ insertCoord k t y
        have hγ_cont : Continuous γ := by
          refine (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.continuous.comp
            (continuous_pi fun l ↦ ?_)
          by_cases hlk : l = k
          · subst hlk
            simpa only [γ, insertCoord_apply_same, ↓reduceDIte] using continuous_id'
          · simpa only [γ, insertCoord_apply_ne _ _ _ hlk, hlk, ↓reduceDIte] using continuous_const
        have hc_ge : B₀.lower k ≤ c := (gridBrick_toSet_subset hP_sub (e j).1 hmem_lo k).1
        have hconn : IsConnected (γ '' Set.Icc (B₀.lower k) c) :=
          (isConnected_Icc hc_ge).image γ hγ_cont.continuousOn
        have h1 : ((γ '' Set.Icc (B₀.lower k) c) ∩ E).Nonempty := by
          refine ⟨γ c, ⟨c, ⟨hc_ge, le_rfl⟩, rfl⟩, Set.mem_iUnion.mpr ⟨j, fun l ↦ ?_⟩⟩
          by_cases hlk : l = k
          · subst hlk; simp [γ, c, (R j).lower_le_upper l]
          · simp only [γ, insertCoord_apply_ne _ _ _ hlk]
            exact ⟨(hy ⟨l, hlk⟩).1.le, (hy ⟨l, hlk⟩).2.le⟩
        have h2 : ((γ '' Set.Icc (B₀.lower k) c) \ E).Nonempty :=
          ⟨x_lo, ⟨B₀.lower k, ⟨le_rfl, hc_ge⟩, rfl⟩, hx_lo_E⟩
        obtain ⟨x₀, ⟨⟨t₀, _, rfl⟩, hx₀_fr⟩⟩ :=
          connected_inter_frontier_of_inter_of_sdiff hconn h1 h2
        exact ⟨γ t₀, hx₀_fr, projCoord_insertCoord k t₀ y⟩
    have hle_enn : ENNReal.ofReal (∏ l ∈ Finset.univ.erase k, (R j).sideLen l) ≤
        ENNReal.ofReal (((Fintype.card ι + 1 : ℕ) : ℝ) * (brickMaxWidth P * ε) ^ (d - 1)) := by
      calc
        ENNReal.ofReal (∏ l ∈ Finset.univ.erase k, (R j).sideLen l)
            = MeasureTheory.volume BoxOpen := (volume_openBox_subIdx k (R j)).symm
        _ ≤ MeasureTheory.volume (projCoord k '' frontier E) := measure_mono hbox_sub
        _ ≤ μHE[d - 1] (frontier E) :=
            volume_image_projCoord_le_euclideanHausdorffMeasure (by omega) k (frontier E)
        _ ≤ ENNReal.ofReal (((Fintype.card ι + 1 : ℕ) : ℝ) * (brickMaxWidth P * ε) ^ (d - 1)) :=
            hfr_meas
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (mul_nonneg (brickMaxWidth_nonneg P) hsnug.pos.le) _))).mp hle_enn
  have hsurf_j (j : Fin m) : (R j).surf ≤
      2 * (d : ℝ) * ((Fintype.card ι + 1 : ℕ) : ℝ) * (brickMaxWidth P * ε) ^ (d - 1) := by
    rw [(R j).surf_eq_two_mul_sum_erase_sideLen (by omega)]
    calc
      2 * ∑ k : Fin d, ∏ l ∈ Finset.univ.erase k, (R j).sideLen l
          ≤ 2 * ∑ _ : Fin d,
              (((Fintype.card ι + 1 : ℕ) : ℝ) * (brickMaxWidth P * ε) ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hfacet_le j k) zero_le_two
      _ = 2 * (d : ℝ) * ((Fintype.card ι + 1 : ℕ) : ℝ) * (brickMaxWidth P * ε) ^ (d - 1) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hsurf_R : brickFamilySurf R ≤
      (2 * (d : ℝ) * (((2 * Fintype.card ι + 1 : ℕ) : ℝ) ^ d) *
        ((Fintype.card ι + 1 : ℕ) : ℝ)) * (brickMaxWidth P * ε) ^ (d - 1) := by
    calc
      brickFamilySurf R = ∑ j : Fin m, (R j).surf := rfl
      _ ≤ ∑ _ : Fin m,
            (2 * (d : ℝ) * ((Fintype.card ι + 1 : ℕ) : ℝ) * (brickMaxWidth P * ε) ^ (d - 1)) :=
          Finset.sum_le_sum fun j _ ↦ hsurf_j j
      _ = (m : ℝ) * (2 * (d : ℝ) * ((Fintype.card ι + 1 : ℕ) : ℝ) *
            (brickMaxWidth P * ε) ^ (d - 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((2 * Fintype.card ι + 1 : ℕ) : ℝ) ^ d) *
            (2 * (d : ℝ) * ((Fintype.card ι + 1 : ℕ) : ℝ) * (brickMaxWidth P * ε) ^ (d - 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg
            (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
            (pow_nonneg (mul_nonneg (brickMaxWidth_nonneg P) hsnug.pos.le) _))
          exact_mod_cast hm_le
      _ = (2 * (d : ℝ) * (((2 * Fintype.card ι + 1 : ℕ) : ℝ) ^ d) *
            ((Fintype.card ι + 1 : ℕ) : ℝ)) * (brickMaxWidth P * ε) ^ (d - 1) := by ring
  have hm_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let p : ℝ := 1 + δ / ((d - 1 : ℕ) : ℝ)
  have hp_nonneg : 0 ≤ p := by linarith [div_nonneg hδ0 hm_pos.le]
  have hwε_nonneg : 0 ≤ brickMaxWidth P * ε :=
    mul_nonneg (brickMaxWidth_nonneg P) hsnug.pos.le
  let C : ℝ := 2 * (d : ℝ) * (((2 * Fintype.card ι + 1 : ℕ) : ℝ) ^ d) *
    ((Fintype.card ι + 1 : ℕ) : ℝ)
  have hC_nonneg : 0 ≤ C := by positivity
  calc
    brickFamilyWeightedSurf δ R ≤ (brickFamilySurf R) ^ p :=
      brickFamilyWeightedSurf_le_surf_rpow hd hδ0 hδ1 R
    _ ≤ (C * (brickMaxWidth P * ε) ^ (d - 1)) ^ p :=
      Real.rpow_le_rpow (brickFamilySurf_nonneg R) hsurf_R hp_nonneg
    _ = C ^ p * ((brickMaxWidth P * ε) ^ (d - 1)) ^ p :=
      Real.mul_rpow hC_nonneg (pow_nonneg hwε_nonneg _)
    _ = C ^ p * (brickMaxWidth P * ε) ^ ((d : ℝ) - 1 + δ) := by
      congr 1
      rw [← Real.rpow_natCast (brickMaxWidth P * ε) (d - 1), ← Real.rpow_mul hwε_nonneg]
      congr 1
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ d)]
      calc
        ((d - 1 : ℕ) : ℝ) * p =
            ((d - 1 : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ) * (δ / ((d - 1 : ℕ) : ℝ)) := by
          simp only [p]; ring
        _ = (d : ℝ) - 1 + δ := by rw [mul_div_cancel₀ δ hm_pos.ne', hcast]
    _ = C ^ p * ε ^ ((d : ℝ) - 1 + δ) * (brickMaxWidth P) ^ ((d : ℝ) - 1 + δ) := by
      rw [Real.mul_rpow (brickMaxWidth_nonneg P) hsnug.pos.le]
      ring

/-- Unconditional non-vacuity witness in dimension `d = 2`: subdividing the unit square
`[0, 1] × [0, 1]` into the two non-cube rectangles `[0, 1/2] × [0, 1]` and `[1/2, 1] × [0, 1]`
yields an `ε`-snug packing for every `ε > 0` and therefore a brick remainder partition satisfying
`exists_remainderPartition_of_isSnugPacking`. -/
theorem exists_snug_remainderPartition_witness :
    ∃ (B₀ : Brick 2) (P : Fin 2 → Brick 2),
      (∀ i : Fin 2, ¬ (P i).IsCube) ∧
      (∀ ε : ℝ, 0 < ε → IsSnugPacking ε P B₀.toSet) ∧
      ∀ {δ ε : ℝ}, 0 ≤ δ → δ < 1 → 0 < ε →
        ∃ (m : ℕ) (R : Fin m → Brick 2),
          IsBrickRemainderPartition B₀.toSet P R ∧
          brickFamilyWeightedSurf δ R ≤
            (2 * (2 : ℝ) * (((2 * Fintype.card (Fin 2) + 1 : ℕ) : ℝ) ^ (2 : ℕ)) *
              ((Fintype.card (Fin 2) + 1 : ℕ) : ℝ)) ^
                ((1 : ℝ) + δ / ((2 - 1 : ℕ) : ℝ)) *
              ε ^ ((2 : ℝ) - 1 + δ) * (brickMaxWidth P) ^ ((2 : ℝ) - 1 + δ) := by
  let B₀ : Brick 2 := Brick.originCube 2 1 zero_lt_one
  let P₀ : Brick 2 := ⟨![0, 0], ![1 / 2, 1], by intro k; fin_cases k <;> norm_num⟩
  let P₁ : Brick 2 := ⟨![1 / 2, 0], ![1, 1], by intro k; fin_cases k <;> norm_num⟩
  let P : Fin 2 → Brick 2 := ![P₀, P₁]
  have hP0_toSet {x : EuclideanSpace ℝ (Fin 2)} :
      x ∈ P₀.toSet ↔ (0 ≤ x 0 ∧ x 0 ≤ 1 / 2) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) := by
    simp only [Brick.mem_toSet, Fin.forall_fin_two, P₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hP1_toSet {x : EuclideanSpace ℝ (Fin 2)} :
      x ∈ P₁.toSet ↔ (1 / 2 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) := by
    simp only [Brick.mem_toSet, Fin.forall_fin_two, P₁, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hB0_toSet {x : EuclideanSpace ℝ (Fin 2)} :
      x ∈ B₀.toSet ↔ (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) := by
    simp only [Brick.mem_toSet, Fin.forall_fin_two, B₀, Brick.lower_originCube,
      Brick.upper_originCube]
  have hnoncube : ∀ i : Fin 2, ¬ (P i).IsCube := by
    intro i hcube
    rw [Brick.isCube_iff_sideLen_eq] at hcube
    have h01 := hcube 0 1
    fin_cases i <;>
      simp only [P, P₀, P₁, Brick.sideLen_def] at h01 <;>
      norm_num at h01
  have hpack : IsBrickPackingIn P B₀.toSet := by
    refine ⟨fun i j hij ↦ ?_, fun i x hx ↦ ?_⟩
    · dsimp only
      rw [Brick.disjoint_interior_iff_exists_coord_sep]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact ⟨0, Or.inl (by simp [P, P₀, P₁])⟩
      · exact ⟨0, Or.inr (by simp [P, P₀, P₁])⟩
      · exact absurd rfl hij
    · fin_cases i
      · obtain ⟨⟨hx0a, hx0b⟩, hx1⟩ := hP0_toSet.mp hx
        exact hB0_toSet.mpr ⟨⟨hx0a, by linarith⟩, hx1⟩
      · obtain ⟨⟨hx0a, hx0b⟩, hx1⟩ := hP1_toSet.mp hx
        exact hB0_toSet.mpr ⟨⟨by linarith, hx0b⟩, hx1⟩
  have hfr_Pi : ∀ i : Fin 2,
      frontier (P i).toSet \
        (frontier B₀.toSet ∪ ⋃ (j : Fin 2) (_ : j ≠ i), frontier (P j).toSet) = ∅ := by
    intro i
    ext x
    simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro hxfr
    rw [Brick.frontier_toSet_eq_iUnion] at hxfr
    obtain ⟨k, hxk_mem, hxk_eq⟩ := Set.mem_iUnion.mp hxfr
    fin_cases i
    · obtain ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩ := hP0_toSet.mp hxk_mem
      have hxB0 : x ∈ B₀.toSet := hB0_toSet.mpr ⟨⟨hx0a, by linarith⟩, ⟨hx1a, hx1b⟩⟩
      fin_cases k
      · simp only [Set.mem_union, Set.mem_ofPred_eq] at hxk_eq
        rcases hxk_eq with hx0 | hx0
        · left
          rw [Brick.frontier_toSet_eq_iUnion]
          exact Set.mem_iUnion.mpr ⟨0, hxB0, Or.inl (by simpa [B₀, P, P₀] using hx0)⟩
        · right
          have hx0' : x 0 = 1 / 2 := hx0
          refine Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨by decide, ?_⟩⟩
          rw [Brick.frontier_toSet_eq_iUnion]
          refine Set.mem_iUnion.mpr ⟨0, hP1_toSet.mpr ⟨⟨by linarith [hx0'], by linarith [hx0']⟩,
            ⟨hx1a, hx1b⟩⟩, Or.inl ?_⟩
          simpa [P, P₀, P₁] using hx0
      · left
        rw [Brick.frontier_toSet_eq_iUnion]
        simp only [Set.mem_union, Set.mem_ofPred_eq, P, P₀] at hxk_eq
        exact Set.mem_iUnion.mpr ⟨1, hxB0, by simpa [B₀] using hxk_eq⟩
    · obtain ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩ := hP1_toSet.mp hxk_mem
      have hxB0 : x ∈ B₀.toSet := hB0_toSet.mpr ⟨⟨by linarith, hx0b⟩, ⟨hx1a, hx1b⟩⟩
      fin_cases k
      · simp only [Set.mem_union, Set.mem_ofPred_eq] at hxk_eq
        rcases hxk_eq with hx0 | hx0
        · right
          have hx0' : x 0 = 1 / 2 := hx0
          refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨by decide, ?_⟩⟩
          rw [Brick.frontier_toSet_eq_iUnion]
          refine Set.mem_iUnion.mpr ⟨0, hP0_toSet.mpr ⟨⟨by linarith [hx0'], by linarith [hx0']⟩,
            ⟨hx1a, hx1b⟩⟩, Or.inr ?_⟩
          simpa [P, P₀, P₁] using hx0
        · left
          rw [Brick.frontier_toSet_eq_iUnion]
          exact Set.mem_iUnion.mpr ⟨0, hxB0, Or.inr (by simpa [B₀, P, P₁] using hx0)⟩
      · left
        rw [Brick.frontier_toSet_eq_iUnion]
        simp only [Set.mem_union, Set.mem_ofPred_eq, P, P₁] at hxk_eq
        exact Set.mem_iUnion.mpr ⟨1, hxB0, by simpa [B₀] using hxk_eq⟩
  have hfr_B0 : frontier B₀.toSet \ ⋃ i : Fin 2, frontier (P i).toSet = ∅ := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro hxfr
    rw [Brick.frontier_toSet_eq_iUnion] at hxfr
    obtain ⟨k, hxk_mem, hxk_eq⟩ := Set.mem_iUnion.mp hxfr
    obtain ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩ := hB0_toSet.mp hxk_mem
    fin_cases k
    · simp only [Set.mem_union, Set.mem_ofPred_eq, B₀, Brick.lower_originCube,
        Brick.upper_originCube] at hxk_eq
      rcases hxk_eq with hx0 | hx0
      · have hx0' : x 0 = 0 := hx0
        refine Set.mem_iUnion.mpr ⟨0, ?_⟩
        rw [Brick.frontier_toSet_eq_iUnion]
        refine Set.mem_iUnion.mpr ⟨0, hP0_toSet.mpr ⟨⟨hx0a, by linarith [hx0']⟩, ⟨hx1a, hx1b⟩⟩,
          Or.inl ?_⟩
        simpa [P, P₀] using hx0
      · have hx0' : x 0 = 1 := hx0
        refine Set.mem_iUnion.mpr ⟨1, ?_⟩
        rw [Brick.frontier_toSet_eq_iUnion]
        refine Set.mem_iUnion.mpr ⟨0, hP1_toSet.mpr ⟨⟨by linarith [hx0'], hx0b⟩, ⟨hx1a, hx1b⟩⟩,
          Or.inr ?_⟩
        simpa [P, P₁] using hx0
    · simp only [Set.mem_union, Set.mem_ofPred_eq, B₀, Brick.lower_originCube,
        Brick.upper_originCube] at hxk_eq
      by_cases hx0_half : x 0 ≤ 1 / 2
      · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
        rw [Brick.frontier_toSet_eq_iUnion]
        refine Set.mem_iUnion.mpr ⟨1, hP0_toSet.mpr ⟨⟨hx0a, hx0_half⟩, ⟨hx1a, hx1b⟩⟩, ?_⟩
        simpa [P, P₀] using hxk_eq
      · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
        rw [Brick.frontier_toSet_eq_iUnion]
        refine Set.mem_iUnion.mpr ⟨1, hP1_toSet.mpr ⟨⟨by linarith, hx0b⟩, ⟨hx1a, hx1b⟩⟩, ?_⟩
        simpa [P, P₁] using hxk_eq
  have hsnug : ∀ ε : ℝ, 0 < ε → IsSnugPacking ε P B₀.toSet := by
    intro ε hε
    refine ⟨hε, B₀.isSimpleSolid_toSet, hpack, fun i ↦ ?_, ?_⟩
    · rw [hfr_Pi i, measure_empty]; exact zero_le
    · rw [hfr_B0, measure_empty]; exact zero_le
  refine ⟨B₀, P, hnoncube, hsnug, fun hδ0 hδ1 hε ↦ ?_⟩
  exact exists_remainderPartition_of_isSnugPacking (by decide : 1 < 2) hδ0 hδ1 (hsnug _ hε)

end SnugRemainder

end Papers.arxiv_2204_06038
