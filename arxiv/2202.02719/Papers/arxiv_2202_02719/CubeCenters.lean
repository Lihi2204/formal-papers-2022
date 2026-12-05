module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otfried Cheong, Xavier Goaoc, Andreas F.
   Holmsen, "No weak epsilon nets for lines and convex sets in space", arXiv:2202.02719 (v12),
   https://arxiv.org/abs/2202.02719, DOI: https://doi.org/10.1007/s00454-023-00573-2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2202_02719.LineSpace

import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Red–Blue Convex Separation Setup and Equilateral Cube Centers

Formalization of the affine-line translation API, the red–blue convex-set separation question and
small-cardinality observations, and the equilateral triangle of cube centers with its perturbed
thirteenth red normal line from Section 6 of Cheong–Goaoc–Holmsen (`arXiv:2202.02719v12`).

## Main declarations

- `Papers.arxiv_2202_02719.AffineLine.translate`, `AffineLine.dist_translate_le`: translation of
  affine lines by a vector `c` and its `(1 + ‖c‖)`-Lipschitz bound in the footpoint–projection
  metric.
- `Papers.arxiv_2202_02719.HasSeparatingConvexSet`,
  `Papers.arxiv_2202_02719.coplanarParallelLine`,
  `Papers.arxiv_2202_02719.not_hasSeparatingConvexSet_parallel_between`,
  `Papers.arxiv_2202_02719.hasSeparatingConvexSet_of_red_card_le_two`,
  `Papers.arxiv_2202_02719.hasSeparatingConvexSet_of_blue_card_le_three`: the red–blue convex
  separation predicate, the coplanar parallel negative example (`|B| = 2`, `|R| = 1`), and the
  general-position positive theorems for `R.card ≤ 2` and `B.card ≤ 3`.
- `Papers.arxiv_2202_02719.equilateralCenter`,
  `Papers.arxiv_2202_02719.barycenterNormalDir`,
  `Papers.arxiv_2202_02719.barycenterNormalLine`,
  `Papers.arxiv_2202_02719.exists_eta_barycenterNormalLine_intersects_convexHull`,
  `Papers.arxiv_2202_02719.exists_eta_barycenterNormalLine_intersects_convexHull_twoCube`: the
  three equilateral cube centers in `{z = 0}` of radius `100` and barycenter `0`, the vertical
  thirteenth red line, and stability of its intersection with the triangle spanned by perturbed
  points.

## Source correspondence

- `v12_arxiv.tex` (§6, lines 339–359 & 436–452,
   and ): red–blue separation question, parallel-line
  obstruction, general-position `b ≤ 3` and `r ≤ 2` positive cases, and equilateral cube-center
  barycenter transversal.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_02719

open scoped Pointwise RealInnerProductSpace

section AffineLineTranslate

namespace AffineLine

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Translate an affine line `ℓ` by a vector `c : E`, sending `x ∈ ℓ` to `x + c`. -/
noncomputable def translate (c : E) (ℓ : AffineLine E) : AffineLine E where
  toAffineSubspace := AffineSubspace.mk' (ℓ.nonempty.some + c) ℓ.toAffineSubspace.direction
  finrank_direction := by rw [AffineSubspace.direction_mk', ℓ.finrank_direction]

/-- Definitional formula for `AffineLine.translate`. -/
theorem translate_def (c : E) (ℓ : AffineLine E) :
    (ℓ.translate c).toAffineSubspace =
      AffineSubspace.mk' (ℓ.nonempty.some + c) ℓ.toAffineSubspace.direction := by
  rfl

/-- Translation preserves the direction submodule of an affine line. -/
@[simp] theorem direction_translate (c : E) (ℓ : AffineLine E) :
    (ℓ.translate c).toAffineSubspace.direction = ℓ.toAffineSubspace.direction := by
  rw [translate_def, AffineSubspace.direction_mk']

/-- A point `x` lies on `ℓ.translate c` if and only if `x - c` lies on `ℓ`. -/
@[simp, grind =] theorem mem_translate_iff {c x : E} {ℓ : AffineLine E} :
    x ∈ ℓ.translate c ↔ x - c ∈ ℓ := by
  change x ∈ (ℓ.translate c).toAffineSubspace ↔ x - c ∈ ℓ
  rw [translate_def, AffineSubspace.mem_mk', vsub_eq_sub,
    mem_iff_sub_mem_direction ℓ.nonempty.some_mem,
    show x - (ℓ.nonempty.some + c) = (x - c) - ℓ.nonempty.some by abel]

/-- A translated point `x + c` lies on `ℓ.translate c` if and only if `x` lies on `ℓ`. -/
theorem add_mem_translate_iff {c x : E} {ℓ : AffineLine E} :
    x + c ∈ ℓ.translate c ↔ x ∈ ℓ := by
  rw [mem_translate_iff, add_sub_cancel_right]

/-- Translating an affine line by `0` is the identity. -/
@[simp] theorem translate_zero (ℓ : AffineLine E) : ℓ.translate 0 = ℓ :=
  ext_set (Set.ext fun x ↦ by simp)

/-- Sequential translation by `c₁` and then `c₂` equals translation by `c₁ + c₂`. -/
theorem translate_add (c₁ c₂ : E) (ℓ : AffineLine E) :
    (ℓ.translate c₁).translate c₂ = ℓ.translate (c₁ + c₂) :=
  ext_set (Set.ext fun x ↦ by simp [sub_sub, add_comm c₂ c₁])

/-- Translation commutes with `AffineLine.mkLine` by shifting the basepoint. -/
@[simp] theorem translate_mkLine (c p u : E) (hu : u ≠ 0) :
    (mkLine p u hu).translate c = mkLine (p + c) u hu :=
  eq_mkLine_of_mem_of_direction_eq
    (add_mem_translate_iff.mpr (self_mem_mkLine p u hu)) hu
    (by rw [direction_translate, direction_mkLine])

/-- Translation by `c` is injective on `AffineLine E`. -/
theorem translate_injective (c : E) :
    Function.Injective (translate c : AffineLine E → AffineLine E) := fun ℓ₁ ℓ₂ h ↦ by
  have h' := congrArg (translate (-c)) h
  simpa [translate_add] using h'

end Module

section MetricTopology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Translation preserves the orthogonal projection onto the line's direction. -/
@[simp] theorem dirProj_translate (c : E) (ℓ : AffineLine E) :
    (ℓ.translate c).dirProj = ℓ.dirProj := by
  rw [dirProj_def, direction_translate, ← dirProj_def]

/-- Formula for the footpoint of a translated line `ℓ.translate c`. -/
theorem footpoint_translate (c : E) (ℓ : AffineLine E) :
    (ℓ.translate c).footpoint = ℓ.footpoint + (c - ℓ.dirProj c) := by
  have hmem : ℓ.footpoint + c ∈ ℓ.translate c := add_mem_translate_iff.mpr ℓ.footpoint_mem
  rw [footpoint_eq_sub_starProjection hmem, direction_translate, ← dirProj_apply, map_add,
    dirProj_footpoint, zero_add]
  abel

/-- Translating two lines by `c` stretches their footpoint–projection distance by at most
`1 + ‖c‖`. -/
theorem dist_translate_le (c : E) (ℓ₁ ℓ₂ : AffineLine E) :
    dist (ℓ₁.translate c) (ℓ₂.translate c) ≤ (1 + ‖c‖) * dist ℓ₁ ℓ₂ := by
  rw [dist_def, dist_def, toFootProj_def, toFootProj_def, Prod.dist_eq, Prod.dist_eq]
  have hd_nonneg : 0 ≤ dist (ℓ₁.footpoint, ℓ₁.dirProj) (ℓ₂.footpoint, ℓ₂.dirProj) := dist_nonneg
  rw [Prod.dist_eq] at hd_nonneg
  set d := max (dist ℓ₁.footpoint ℓ₂.footpoint) (dist ℓ₁.dirProj ℓ₂.dirProj)
  have hf_le : dist ℓ₁.footpoint ℓ₂.footpoint ≤ d := le_max_left _ _
  have hp_le : dist ℓ₁.dirProj ℓ₂.dirProj ≤ d := le_max_right _ _
  refine max_le ?_ ?_
  · rw [footpoint_translate, footpoint_translate, dist_eq_norm,
      show (ℓ₁.footpoint + (c - ℓ₁.dirProj c)) - (ℓ₂.footpoint + (c - ℓ₂.dirProj c)) =
        (ℓ₁.footpoint - ℓ₂.footpoint) - (ℓ₁.dirProj - ℓ₂.dirProj) c by
        simp only [sub_apply]; abel]
    calc ‖(ℓ₁.footpoint - ℓ₂.footpoint) - (ℓ₁.dirProj - ℓ₂.dirProj) c‖
        ≤ ‖ℓ₁.footpoint - ℓ₂.footpoint‖ + ‖(ℓ₁.dirProj - ℓ₂.dirProj) c‖ := norm_sub_le _ _
      _ ≤ dist ℓ₁.footpoint ℓ₂.footpoint + dist ℓ₁.dirProj ℓ₂.dirProj * ‖c‖ := by
          rw [← dist_eq_norm ℓ₁.footpoint ℓ₂.footpoint, dist_eq_norm ℓ₁.dirProj ℓ₂.dirProj]
          exact add_le_add_right ((ℓ₁.dirProj - ℓ₂.dirProj).le_opNorm c) _
      _ ≤ d + d * ‖c‖ := add_le_add hf_le (mul_le_mul_of_nonneg_right hp_le (norm_nonneg c))
      _ = (1 + ‖c‖) * d := by ring
  · rw [dirProj_translate, dirProj_translate]
    calc dist ℓ₁.dirProj ℓ₂.dirProj ≤ 1 * d := by linarith
      _ ≤ (1 + ‖c‖) * d :=
        mul_le_mul_of_nonneg_right (by linarith [norm_nonneg c]) hd_nonneg

end MetricTopology

end AffineLine

end AffineLineTranslate

section RedBlueSeparation

/-- A finite family `B` of blue lines and `R` of red lines in `EuclideanSpace ℝ (Fin 3)` admits a
separating convex set if there is a convex set `K ⊆ ℝ³` intersecting every line in `B` and
disjoint from every line in `R`. -/
def HasSeparatingConvexSet
    (B R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))) : Prop :=
  ∃ K : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ K ∧
    (∀ b ∈ B, (K ∩ (b : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) ∧
    (∀ r ∈ R, Disjoint K (r : Set (EuclideanSpace ℝ (Fin 3))))

/-- Definitional formula for `HasSeparatingConvexSet`. -/
theorem hasSeparatingConvexSet_def
    (B R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))) :
    HasSeparatingConvexSet B R ↔
      ∃ K : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ K ∧
        (∀ b ∈ B, (K ∩ (b : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) ∧
        (∀ r ∈ R, Disjoint K (r : Set (EuclideanSpace ℝ (Fin 3)))) := by
  rfl

/-- Characterization of `HasSeparatingConvexSet`. -/
@[simp, grind =] theorem hasSeparatingConvexSet_iff
    {B R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))} :
    HasSeparatingConvexSet B R ↔
      ∃ K : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ K ∧
        (∀ b ∈ B, (K ∩ (b : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) ∧
        (∀ r ∈ R, Disjoint K (r : Set (EuclideanSpace ℝ (Fin 3)))) :=
  hasSeparatingConvexSet_def B R

/-- The line `{(t, y, 0) | t ∈ ℝ}` in `{z = 0}` parallel to the `x`-axis at height `y`. -/
def coplanarParallelLine (y : ℝ) : AffineLine (EuclideanSpace ℝ (Fin 3)) :=
  AffineLine.mkLine (WithLp.toLp 2 ![0, y, 0]) (WithLp.toLp 2 ![1, 0, 0])
    (fun h ↦ by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; simp at h0)

/-- Definitional formula for `coplanarParallelLine`. -/
theorem coplanarParallelLine_def (y : ℝ) :
    coplanarParallelLine y =
      AffineLine.mkLine (WithLp.toLp 2 ![0, y, 0]) (WithLp.toLp 2 ![1, 0, 0])
        (fun h ↦ by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; simp at h0) :=
  by rfl

/-- Coordinate characterization of membership in `coplanarParallelLine y`. -/
@[simp, grind =] theorem mem_coplanarParallelLine_iff
    {p : EuclideanSpace ℝ (Fin 3)} {y : ℝ} :
    p ∈ coplanarParallelLine y ↔ p 1 = y ∧ p 2 = 0 := by
  rw [coplanarParallelLine_def, AffineLine.mem_mkLine_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ by subst ht; simp, fun ⟨h1, h2⟩ ↦ ⟨p 0, ?_⟩⟩
  ext i
  fin_cases i <;> simp [h1, h2]

/-- Distinct `y`-heights give distinct parallel lines `coplanarParallelLine y`. -/
theorem coplanarParallelLine_injective : Function.Injective coplanarParallelLine := by
  intro y₁ y₂ h
  have hmem : WithLp.toLp 2 ![0, y₁, 0] ∈ coplanarParallelLine y₂ := by
    rw [← h, mem_coplanarParallelLine_iff]
    simp
  simpa using (mem_coplanarParallelLine_iff.mp hmem).1

/-- Three coplanar parallel lines—one red line `y = 0` between two blue lines `y = -1` and
`y = 1`—admit no separating convex set, showing that some general-position hypothesis is
necessary. -/
theorem not_hasSeparatingConvexSet_parallel_between :
    ∃ (B R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))),
      (∀ b, b ∈ B ↔ b = coplanarParallelLine (-1) ∨ b = coplanarParallelLine 1) ∧
      R = {coplanarParallelLine 0} ∧
      B.card = 2 ∧ R.card = 1 ∧ Disjoint B R ∧ ¬ HasSeparatingConvexSet B R := by
  classical
  have hne_1 : coplanarParallelLine (-1) ≠ coplanarParallelLine 1 :=
    fun h ↦ by linarith [coplanarParallelLine_injective h]
  have hne_m0 : coplanarParallelLine (-1) ≠ coplanarParallelLine 0 :=
    fun h ↦ by linarith [coplanarParallelLine_injective h]
  have hne_p0 : coplanarParallelLine 1 ≠ coplanarParallelLine 0 :=
    fun h ↦ by linarith [coplanarParallelLine_injective h]
  refine ⟨{coplanarParallelLine (-1), coplanarParallelLine 1}, {coplanarParallelLine 0},
    by simp, rfl, Finset.card_pair hne_1, Finset.card_singleton _, ?_, ?_⟩
  · rw [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨hne_m0.symm, hne_p0.symm⟩
  · rintro ⟨K, hKconv, hB, hR⟩
    obtain ⟨p₁, hp₁K, hp₁L⟩ := hB (coplanarParallelLine (-1)) (by simp)
    obtain ⟨p₂, hp₂K, hp₂L⟩ := hB (coplanarParallelLine 1) (by simp)
    rw [SetLike.mem_coe, mem_coplanarParallelLine_iff] at hp₁L hp₂L
    have hmidK : midpoint ℝ p₁ p₂ ∈ K := hKconv.midpoint_mem hp₁K hp₂K
    have hmidR : midpoint ℝ p₁ p₂ ∈ (coplanarParallelLine 0 : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [SetLike.mem_coe, mem_coplanarParallelLine_iff, midpoint_eq_smul_add]
      constructor <;> simp [hp₁L.1, hp₂L.1, hp₁L.2, hp₂L.2]
    exact Set.disjoint_left.mp (hR (coplanarParallelLine 0) (by simp)) hmidK hmidR

private lemma exists_notMem_biUnion_proper_submodule {V : Type*} [AddCommGroup V]
    [Module ℝ V] {α : Type*} (t : Finset α) (W : α → Submodule ℝ V) (ht : ∀ i ∈ t, W i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ t, v ∉ W i := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a₀ t _ ih =>
    obtain ⟨v, hv⟩ := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
    by_cases hva : v ∈ W a₀
    · obtain ⟨u, hu⟩ : ∃ u : V, u ∉ W a₀ := by
        by_contra! hall
        exact ht a₀ (Finset.mem_insert_self a₀ t) (top_unique fun x _ ↦ hall x)
      let badC : Finset ℝ := insert 0 (t.biUnion fun i ↦
        if h : ∃ c : ℝ, v + c • u ∈ W i then {h.choose} else ∅)
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset badC
      have hc0 : c ≠ 0 := fun h0 ↦ hc (h0 ▸ Finset.mem_insert_self 0 _)
      refine ⟨v + c • u, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with hi_eq | hit
      · subst hi_eq
        intro hmem
        have hcu : c • u ∈ W i := by
          have := (W i).sub_mem hmem hva
          rwa [add_sub_cancel_left] at this
        have hu_mem := (W i).smul_mem c⁻¹ hcu
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hu_mem
        exact hu hu_mem
      · intro hmem
        have hex_i : ∃ c' : ℝ, v + c' • u ∈ W i := ⟨c, hmem⟩
        let c₀ := hex_i.choose
        have hc₀_mem : v + c₀ • u ∈ W i := hex_i.choose_spec
        have hc_ne_c₀ : c ≠ c₀ := fun heq ↦ hc <| Finset.mem_insert_of_mem <|
          Finset.mem_biUnion.mpr ⟨i, hit, by simp [hex_i, c₀, heq]⟩
        have hdiff : (c - c₀) • u ∈ W i := by
          have := (W i).sub_mem hmem hc₀_mem
          rwa [show (v + c • u) - (v + c₀ • u) = (c - c₀) • u by
            rw [sub_smul]; abel] at this
        have hu_i : u ∈ W i := by
          have := (W i).smul_mem (c - c₀)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hc_ne_c₀), one_smul] at this
        have hv_i : v ∈ W i := by
          have := (W i).sub_mem hmem ((W i).smul_mem c hu_i)
          rwa [add_sub_cancel_right] at this
        exact hv i hit hv_i
    · exact ⟨v, fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact hva
        · exact hv i hit⟩

private lemma exists_ne_zero_notMem_biUnion_proper_submodule {V : Type*} [AddCommGroup V]
    [Module ℝ V] [Nontrivial V] {ι : Type*} (s : Finset ι)
    (W : ι → Submodule ℝ V) (hW : ∀ i ∈ s, W i ≠ ⊤) :
    ∃ v : V, v ≠ 0 ∧ ∀ i ∈ s, v ∉ W i := by
  classical
  let s' : Finset (Option ι) := insert none (s.image some)
  let W' : Option ι → Submodule ℝ V
    | none => ⊥
    | some i => W i
  have hW' : ∀ o ∈ s', W' o ≠ ⊤ := by
    intro o ho
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · exact bot_ne_top
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho'
      exact hW i hi
  obtain ⟨v, hv⟩ := exists_notMem_biUnion_proper_submodule s' W' hW'
  refine ⟨v, ?_, fun i hi ↦ hv (some i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))⟩
  have hv0 := hv none (Finset.mem_insert_self none _)
  simpa [W'] using hv0

private lemma openHalfSpace_separates
    {B R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))}
    (n : EuclideanSpace ℝ (Fin 3)) (α : ℝ)
    (hB : ∀ b ∈ B, ∃ u ∈ b.toAffineSubspace.direction, ⟪n, u⟫ ≠ 0)
    (hR : ∀ r ∈ R, (∀ u ∈ r.toAffineSubspace.direction, ⟪n, u⟫ = 0) ∧ ⟪n, r.footpoint⟫ ≤ α) :
    HasSeparatingConvexSet B R := by
  refine ⟨{x | α < ⟪n, x⟫}, convex_halfSpace_gt
    ⟨fun x y ↦ inner_add_right n x y, fun c x ↦ inner_smul_right n x c⟩ α,
    fun b hb ↦ ?_, fun r hr ↦ ?_⟩
  · obtain ⟨u, hu_dir, hnu⟩ := hB b hb
    let t : ℝ := (α + 1 - ⟪n, b.footpoint⟫) / ⟪n, u⟫
    refine ⟨b.footpoint + t • u, ?_,
      b.add_mem_of_mem_direction b.footpoint_mem (b.toAffineSubspace.direction.smul_mem t hu_dir)⟩
    change α < ⟪n, b.footpoint + t • u⟫
    rw [inner_add_right, inner_smul_right, div_mul_cancel₀ _ hnu]
    linarith
  · rw [Set.disjoint_left]
    intro x hxK hxr
    change α < ⟪n, x⟫ at hxK
    obtain ⟨hr_orth, hr_le⟩ := hR r hr
    have hsub : x - r.footpoint ∈ r.toAffineSubspace.direction :=
      r.sub_mem_direction hxr r.footpoint_mem
    have hzero : ⟪n, x - r.footpoint⟫ = 0 := hr_orth _ hsub
    rw [inner_sub_right, sub_eq_zero] at hzero
    linarith

private lemma dir_eq_span_of_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ℓ : AffineLine E) {v : E} (hv_ne : v ≠ 0) (hv_mem : v ∈ ℓ.toAffineSubspace.direction) :
    ℓ.toAffineSubspace.direction = ℝ ∙ v :=
  eq_span_singleton_of_mem_of_finrank_eq_one ℓ.finrank_direction hv_mem hv_ne

/-- If `B` and `R` are disjoint finite families of lines in `ℝ³` whose union is in general
position and `R.card ≤ 2`, then there exists a convex set intersecting every blue line in `B`
and disjoint from every red line in `R`. -/
theorem hasSeparatingConvexSet_of_red_card_le_two
    {B R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))}
    (hBR : Disjoint B R)
    (hgp : LinesInGeneralPosition (d := 3) (by classical exact B ∪ R)) (hR : R.card ≤ 2) :
    HasSeparatingConvexSet B R := by
  classical
  let E := EuclideanSpace ℝ (Fin 3)
  have hfin3 : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have hdir_choice : ∀ ℓ : AffineLine E, ∃ v : E, v ≠ 0 ∧ v ∈ ℓ.toAffineSubspace.direction :=
    fun ℓ ↦ let ⟨v, hn, hd⟩ := ℓ.exists_unit_dir
      ⟨v, norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero),
        hd ▸ Submodule.mem_span_singleton_self v⟩
  choose dirOf hdirOf_ne hdirOf_mem using hdir_choice
  interval_cases hRcard : R.card
  · rw [Finset.card_eq_zero.mp hRcard]
    exact ⟨Set.univ, convex_univ, fun b _ ↦ by simpa using b.nonempty, by simp⟩
  · obtain ⟨m₁, rfl⟩ := Finset.card_eq_one.mp hRcard
    let V : Submodule ℝ E := m₁.toAffineSubspace.directionᗮ
    have hfinV : Module.finrank ℝ V = 2 := by
      have hsum := m₁.toAffineSubspace.direction.finrank_add_finrank_orthogonal
      change Module.finrank ℝ m₁.toAffineSubspace.direction + Module.finrank ℝ V =
        Module.finrank ℝ E at hsum
      rw [m₁.finrank_direction, hfin3] at hsum
      omega
    have hV_nt : Nontrivial V :=
      Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
    let Wb : AffineLine E → Submodule ℝ V := fun b ↦
      (LinearMap.ker ((innerSL ℝ (dirOf b)).toLinearMap)).comap V.subtype
    have hWb_proper : ∀ b ∈ B, Wb b ≠ ⊤ := by
      intro b hb htop
      have hbm₁ : b ≠ m₁ := fun heq ↦ Finset.disjoint_singleton_right.mp hBR (heq ▸ hb)
      let S : Finset (AffineLine E) := {b, m₁}
      have hSsub : S ⊆ B ∪ {m₁} := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_union_left _ hb
        · exact Finset.mem_union_right _ hx'
      have hScard : S.card ≤ 3 := (Finset.card_pair hbm₁).trans_le (by decide)
      have hli := hgp.linearIndependent_of_card_le hSsub hScard
        (u := fun s : S ↦ dirOf s.1) (fun s ↦ ⟨hdirOf_ne s.1, hdirOf_mem s.1⟩)
      have hmem_orth : dirOf b ∈ Vᗮ := by
        rw [Submodule.mem_orthogonal]
        intro v hv
        have hv_top : (⟨v, hv⟩ : V) ∈ Wb b := htop ▸ Submodule.mem_top
        have hz : ⟪dirOf b, v⟫ = 0 := hv_top
        rwa [real_inner_comm] at hz
      rw [Submodule.orthogonal_orthogonal,
        dir_eq_span_of_mem m₁ (hdirOf_ne m₁) (hdirOf_mem m₁)] at hmem_orth
      let sb : S := ⟨b, by simp [S]⟩
      let sm : S := ⟨m₁, by simp [S]⟩
      have hsne : sb ≠ sm := fun h ↦ hbm₁ (congrArg Subtype.val h)
      have hnot := hli.notMem_span_image (s := ({sm} : Set S)) (x := sb) (by simp [hsne])
      exact hnot (by simpa [sb, sm] using hmem_orth)
    obtain ⟨⟨n, hnV⟩, _, hn_not⟩ :=
      exists_ne_zero_notMem_biUnion_proper_submodule B Wb hWb_proper
    refine openHalfSpace_separates n ⟪n, m₁.footpoint⟫ (fun b hb ↦ ?_) (fun r hr ↦ ?_)
    · refine ⟨dirOf b, hdirOf_mem b, fun h0 ↦ hn_not b hb ?_⟩
      change ⟪dirOf b, n⟫ = 0
      rwa [real_inner_comm]
    · rw [Finset.mem_singleton.mp hr]
      refine ⟨fun u hu ↦ ?_, le_rfl⟩
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal m₁.toAffineSubspace.direction n).mp hnV u hu
  · obtain ⟨m₁, m₂, hm₁₂, rfl⟩ := Finset.card_eq_two.mp hRcard
    let W : Submodule ℝ E := m₁.toAffineSubspace.direction ⊔ m₂.toAffineSubspace.direction
    have hm_sub : ({m₁, m₂} : Finset (AffineLine E)) ⊆ B ∪ {m₁, m₂} := Finset.subset_union_right
    have hm_li := hgp.linearIndependent_of_card_le hm_sub
      ((Finset.card_pair hm₁₂).trans_le (by decide))
      (u := fun s : ({m₁, m₂} : Finset (AffineLine E)) ↦ dirOf s.1)
      (fun s ↦ ⟨hdirOf_ne s.1, hdirOf_mem s.1⟩)
    have hdir2_not_dir1 : dirOf m₂ ∉ m₁.toAffineSubspace.direction := by
      rw [dir_eq_span_of_mem m₁ (hdirOf_ne m₁) (hdirOf_mem m₁)]
      let s₁ : ({m₁, m₂} : Finset (AffineLine E)) := ⟨m₁, by simp⟩
      let s₂ : ({m₁, m₂} : Finset (AffineLine E)) := ⟨m₂, by simp⟩
      have hsne : s₂ ≠ s₁ := fun h ↦ hm₁₂.symm (congrArg Subtype.val h)
      have hnot := hm_li.notMem_span_image (s := ({s₁} : Set ({m₁, m₂} : Finset (AffineLine E))))
        (x := s₂) (by simp [hsne])
      simpa [s₁, s₂] using hnot
    have hW_eq : W = m₁.toAffineSubspace.direction ⊔ (ℝ ∙ dirOf m₂) := by
      dsimp [W]
      rw [dir_eq_span_of_mem m₂ (hdirOf_ne m₂) (hdirOf_mem m₂)]
    have hfinW : Module.finrank ℝ W = 2 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        m₁.toAffineSubspace.direction (ℝ ∙ dirOf m₂)
      rw [disjoint_iff.mp ((Submodule.disjoint_span_singleton' (hdirOf_ne m₂)).mpr hdir2_not_dir1),
        finrank_bot, add_zero, m₁.finrank_direction,
        finrank_span_singleton (hdirOf_ne m₂), ← hW_eq] at hsup
      exact hsup
    have hfinWorth : Module.finrank ℝ (Wᗮ : Submodule ℝ E) = 1 := by
      have hsum := W.finrank_add_finrank_orthogonal
      rw [hfinW, hfin3] at hsum
      omega
    have hWorth_ne : (Wᗮ : Submodule ℝ E) ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hfinWorth
      omega
    obtain ⟨n, hnW, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWorth_ne
    have hWorth_span : (Wᗮ : Submodule ℝ E) = ℝ ∙ n :=
      eq_span_singleton_of_mem_of_finrank_eq_one hfinWorth hnW hn0
    refine openHalfSpace_separates n (max ⟪n, m₁.footpoint⟫ ⟪n, m₂.footpoint⟫)
      (fun b hb ↦ ?_) (fun r hr ↦ ?_)
    · refine ⟨dirOf b, hdirOf_mem b, fun h0 ↦ ?_⟩
      have hbW : dirOf b ∈ W := by
        have horth : dirOf b ∈ (ℝ ∙ n)ᗮ :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h0
        rwa [← hWorth_span, Submodule.orthogonal_orthogonal] at horth
      have hbm₁ : b ≠ m₁ := fun heq ↦ Finset.disjoint_left.mp hBR hb (by simp [heq])
      have hbm₂ : b ≠ m₂ := fun heq ↦ Finset.disjoint_left.mp hBR hb (by simp [heq])
      let S : Finset (AffineLine E) := {b, m₁, m₂}
      have hSsub : S ⊆ B ∪ {m₁, m₂} := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact Finset.mem_union_left _ hb
        · exact Finset.mem_union_right _ hx1
      have hScard : S.card ≤ 3 := by
        refine (Finset.card_insert_le b {m₁, m₂}).trans ?_
        have := Finset.card_le_two (a := m₁) (b := m₂)
        omega
      have hli3 := hgp.linearIndependent_of_card_le hSsub hScard
        (u := fun s : S ↦ dirOf s.1) (fun s ↦ ⟨hdirOf_ne s.1, hdirOf_mem s.1⟩)
      let sb : S := ⟨b, by simp [S]⟩
      let s₁ : S := ⟨m₁, by simp [S]⟩
      let s₂ : S := ⟨m₂, by simp [S]⟩
      have hsb1 : sb ≠ s₁ := fun h ↦ hbm₁ (congrArg Subtype.val h)
      have hsb2 : sb ≠ s₂ := fun h ↦ hbm₂ (congrArg Subtype.val h)
      have hnot := hli3.notMem_span_image (s := ({s₁, s₂} : Set S)) (x := sb)
        (by simp [hsb1, hsb2])
      apply hnot
      rw [Set.image_pair, Submodule.span_insert,
        ← dir_eq_span_of_mem m₁ (hdirOf_ne m₁) (hdirOf_mem m₁), ← hW_eq]
      exact hbW
    · rcases Finset.mem_insert.mp hr with rfl | hr₂
      · refine ⟨fun u hu ↦ ?_, le_max_left _ _⟩
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal W n).mp hnW u (Submodule.mem_sup_left hu)
      · rw [Finset.mem_singleton.mp hr₂]
        refine ⟨fun u hu ↦ ?_, le_max_right _ _⟩
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal W n).mp hnW u (Submodule.mem_sup_right hu)

private lemma fin3_ext {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma inter_plane_subsingleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ℓ : AffineLine E) (P : AffineSubspace ℝ E) (hnot : ¬ ((ℓ : Set E) ⊆ (P : Set E))) :
    ((ℓ : Set E) ∩ (P : Set E)).Subsingleton := by
  intro q₁ hq₁ q₂ hq₂
  by_contra hne
  have hℓ_eq := AffineLine.eq_mkLine_of_mem_of_mem hq₁.1 hq₂.1 hne
  apply hnot
  intro x hx
  rw [SetLike.mem_coe, hℓ_eq, AffineLine.mem_mkLine_iff] at hx
  obtain ⟨t, rfl⟩ := hx
  have hdir : q₂ - q₁ ∈ P.direction := P.vsub_mem_direction hq₂.2 hq₁.2
  rw [SetLike.mem_coe, add_comm]
  exact P.vadd_mem_of_mem_direction (P.direction.smul_mem t hdir) hq₁.2

private lemma blue_card_two_separates
    [DecidableEq (AffineLine (EuclideanSpace ℝ (Fin 3)))]
    {b₁ b₂ : AffineLine (EuclideanSpace ℝ (Fin 3))}
    {R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))}
    (hb₁₂ : b₁ ≠ b₂) (hBR : Disjoint ({b₁, b₂} : Finset _) R)
    (hgp : LinesInGeneralPosition ({b₁, b₂} ∪ R)) :
    HasSeparatingConvexSet {b₁, b₂} R := by
  let p₁ := b₁.footpoint
  have hp₁ : p₁ ∈ b₁ := b₁.footpoint_mem
  let p₂₀ := b₂.footpoint
  have hp₂₀ : p₂₀ ∈ b₂ := b₂.footpoint_mem
  obtain ⟨u₂, hu₂_norm, hu₂_dir⟩ := b₂.exists_unit_dir
  have hu₂_ne : u₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₂_norm]; exact one_ne_zero)
  have hb₂_eq : b₂ = AffineLine.mkLine p₂₀ u₂ hu₂_ne :=
    AffineLine.eq_mkLine_of_mem_of_direction_eq hp₂₀ hu₂_ne hu₂_dir
  have hb₁₂_disj : Disjoint (b₁ : Set (EuclideanSpace ℝ (Fin 3)))
      (b₂ : Set (EuclideanSpace ℝ (Fin 3))) :=
    hgp.disjoint_of_ne (by simp) (by simp) hb₁₂
  have hv_not_u₂ : p₂₀ - p₁ ∉ ℝ ∙ u₂ := fun hmem ↦ by
    have hneg : p₁ - p₂₀ ∈ b₂.toAffineSubspace.direction := by
      rw [hu₂_dir, show p₁ - p₂₀ = -(p₂₀ - p₁) by abel]
      exact Submodule.neg_mem _ hmem
    exact Set.disjoint_left.mp hb₁₂_disj hp₁ ((AffineLine.mem_iff_sub_mem_direction hp₂₀).mpr hneg)
  have hv_ne : p₂₀ - p₁ ≠ 0 := fun h0 ↦ hv_not_u₂ (h0 ▸ Submodule.zero_mem _)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (ℝ ∙ (p₂₀ - p₁)) ⊔ (ℝ ∙ u₂)
  let P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := AffineSubspace.mk' p₁ W
  have hfinW : Module.finrank ℝ W ≤ 2 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ (p₂₀ - p₁)) (ℝ ∙ u₂)
    change Module.finrank ℝ W + _ = _ at hsup
    rw [finrank_span_singleton hv_ne, finrank_span_singleton hu₂_ne] at hsup
    omega
  have hp₁P : p₁ ∈ (P : Set (EuclideanSpace ℝ (Fin 3))) := AffineSubspace.self_mem_mk' p₁ W
  have hb₂P : (b₂ : Set (EuclideanSpace ℝ (Fin 3))) ⊆ (P : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun x hx ↦ by
      rw [SetLike.mem_coe, hb₂_eq, AffineLine.mem_mkLine_iff] at hx
      obtain ⟨t, rfl⟩ := hx
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        show (p₂₀ + t • u₂) - p₁ = (p₂₀ - p₁) + t • u₂ by abel]
      exact W.add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_right (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)))
  have hbad_sub : ∀ r ∈ R,
      {t : ℝ | (segment ℝ p₁ (p₂₀ + t • u₂) ∩
        (r : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty}.Subsingleton := by
    intro r hr
    have hb₁r_ne : b₁ ≠ r := fun h ↦ Finset.disjoint_left.mp hBR (by simp) (h ▸ hr)
    have hb₂r_ne : b₂ ≠ r := fun h ↦ Finset.disjoint_left.mp hBR (by simp) (h ▸ hr)
    have hr_notP : ¬ ((r : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        (P : Set (EuclideanSpace ℝ (Fin 3)))) := fun hrP ↦ by
      let S : Finset (AffineLine (EuclideanSpace ℝ (Fin 3))) := {b₂, r}
      have hSsub : S ⊆ {b₁, b₂} ∪ R := fun ℓ hℓ ↦ by
        rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mp hℓ' ▸ hr)
      have hSrank := hgp.finrank_vectorSpan hSsub ⟨b₂, by simp [S]⟩
      rw [Finset.card_pair hb₂r_ne] at hSrank
      have hU_sub : (⋃ ℓ ∈ S, (ℓ : Set (EuclideanSpace ℝ (Fin 3)))) ⊆
          (P : Set (EuclideanSpace ℝ (Fin 3))) := by
        intro z hz
        obtain ⟨ℓ, hℓ, hzℓ⟩ := Set.mem_iUnion₂.mp hz
        rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
        · exact hb₂P hzℓ
        · exact hrP (Finset.mem_singleton.mp hℓ' ▸ hzℓ)
      have hVS_le : vectorSpan ℝ (⋃ ℓ ∈ S, (ℓ : Set (EuclideanSpace ℝ (Fin 3)))) ≤ W :=
        (vectorSpan_mono ℝ hU_sub).trans_eq
          (P.direction_eq_vectorSpan.symm.trans (AffineSubspace.direction_mk' p₁ W))
      have hle := Submodule.finrank_mono hVS_le
      omega
    have hsub_inter := inter_plane_subsingleton r P hr_notP
    intro t₁ ⟨q₁, hq₁seg, hq₁r⟩ t₂ ⟨q₂, hq₂seg, hq₂r⟩
    have hpt₂_mem : ∀ t : ℝ, p₂₀ + t • u₂ ∈ (P : Set (EuclideanSpace ℝ (Fin 3))) := fun t ↦
      hb₂P (by rw [SetLike.mem_coe, hb₂_eq, AffineLine.mem_mkLine_iff]; exact ⟨t, rfl⟩)
    have hq₁P : q₁ ∈ (P : Set (EuclideanSpace ℝ (Fin 3))) :=
      P.convex.segment_subset hp₁P (hpt₂_mem t₁) hq₁seg
    have hq₂P : q₂ ∈ (P : Set (EuclideanSpace ℝ (Fin 3))) :=
      P.convex.segment_subset hp₁P (hpt₂_mem t₂) hq₂seg
    have hq_eq : q₁ = q₂ := hsub_inter ⟨hq₁r, hq₁P⟩ ⟨hq₂r, hq₂P⟩
    rw [← hq_eq] at hq₂seg
    rw [segment_eq_image] at hq₁seg hq₂seg
    obtain ⟨s₁, _, hs₁_eq⟩ := hq₁seg
    obtain ⟨s₂, _, hs₂_eq⟩ := hq₂seg
    dsimp only at hs₁_eq hs₂_eq
    have hs₁_ne : s₁ ≠ 0 := fun hs0 ↦ by
      rw [hs0, sub_zero, one_smul, zero_smul, add_zero] at hs₁_eq
      exact Set.disjoint_left.mp
        (hgp.disjoint_of_ne (by simp) (Finset.mem_union_right _ hr) hb₁r_ne)
        hp₁ (hs₁_eq ▸ hq₁r)
    have hcomb : (s₁ - s₂) • (p₂₀ - p₁) = (s₂ * t₂ - s₁ * t₁) • u₂ := by
      have hdiff : ((1 - s₁) • p₁ + s₁ • (p₂₀ + t₁ • u₂)) -
          ((1 - s₂) • p₁ + s₂ • (p₂₀ + t₂ • u₂)) = 0 := by rw [hs₁_eq, hs₂_eq, sub_self]
      calc (s₁ - s₂) • (p₂₀ - p₁)
          = (((1 - s₁) • p₁ + s₁ • (p₂₀ + t₁ • u₂)) -
              ((1 - s₂) • p₁ + s₂ • (p₂₀ + t₂ • u₂))) + (s₂ * t₂ - s₁ * t₁) • u₂ := by module
        _ = (s₂ * t₂ - s₁ * t₁) • u₂ := by rw [hdiff, zero_add]
    have hs_eq : s₁ = s₂ := by
      by_contra hs_ne
      apply hv_not_u₂
      rw [Submodule.mem_span_singleton]
      refine ⟨(s₁ - s₂)⁻¹ * (s₂ * t₂ - s₁ * t₁), ?_⟩
      rw [mul_smul, ← hcomb, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hs_ne), one_smul]
    subst hs_eq
    rw [sub_self, zero_smul, eq_comm, smul_eq_zero] at hcomb
    have hmul0 : s₁ * (t₂ - t₁) = 0 := by
      linarith [hcomb.resolve_right hu₂_ne]
    linarith [(mul_eq_zero.mp hmul0).resolve_left hs₁_ne]
  have hbad_fin : (⋃ r ∈ R, {t : ℝ |
      (segment ℝ p₁ (p₂₀ + t • u₂) ∩ (r : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty}).Finite :=
    R.finite_toSet.biUnion fun r hr ↦ (hbad_sub r hr).finite
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  have ht_not : ∀ r ∈ R,
      ¬ (segment ℝ p₁ (p₂₀ + t • u₂) ∩ (r : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty :=
    fun r hr hne ↦ ht.2 (Set.mem_iUnion₂.mpr ⟨r, hr, hne⟩)
  refine ⟨segment ℝ p₁ (p₂₀ + t • u₂), convex_segment _ _, fun b hb ↦ ?_, fun r hr ↦ ?_⟩
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact ⟨p₁, left_mem_segment ℝ _ _, hp₁⟩
    · rw [Finset.mem_singleton.mp hb']
      exact ⟨p₂₀ + t • u₂, right_mem_segment ℝ _ _,
        by rw [SetLike.mem_coe, hb₂_eq, AffineLine.mem_mkLine_iff]; exact ⟨t, rfl⟩⟩
  · exact Set.not_nonempty_iff_eq_empty.mp (ht_not r hr) |> Set.disjoint_iff_inter_eq_empty.mpr

private def stdBlueLine : Fin 3 → AffineLine (EuclideanSpace ℝ (Fin 3))
  | 0 => AffineLine.mkLine (WithLp.toLp 2 ![0, 1, -1]) (WithLp.toLp 2 ![1, 0, 0])
      (fun h ↦ by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; simp at h0)
  | 1 => AffineLine.mkLine (WithLp.toLp 2 ![-1, 0, 1]) (WithLp.toLp 2 ![0, 1, 0])
      (fun h ↦ by have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h; simp at h1)
  | 2 => AffineLine.mkLine (WithLp.toLp 2 ![1, -1, 0]) (WithLp.toLp 2 ![0, 0, 1])
      (fun h ↦ by have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h; simp at h2)

private lemma mem_stdBlueLine_zero_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ stdBlueLine 0 ↔ p 1 = 1 ∧ p 2 = -1 := by
  dsimp [stdBlueLine]
  rw [AffineLine.mem_mkLine_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ by subst ht; simp, fun ⟨h1, h2⟩ ↦ ⟨p 0, ?_⟩⟩
  exact fin3_ext (by simp) (by simp [h1]) (by simp [h2])

private lemma mem_stdBlueLine_one_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ stdBlueLine 1 ↔ p 0 = -1 ∧ p 2 = 1 := by
  dsimp [stdBlueLine]
  rw [AffineLine.mem_mkLine_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ by subst ht; simp, fun ⟨h0, h2⟩ ↦ ⟨p 1, ?_⟩⟩
  exact fin3_ext (by simp [h0]) (by simp) (by simp [h2])

private lemma mem_stdBlueLine_two_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ stdBlueLine 2 ↔ p 0 = 1 ∧ p 1 = -1 := by
  dsimp [stdBlueLine]
  rw [AffineLine.mem_mkLine_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ by subst ht; simp, fun ⟨h0, h1⟩ ↦ ⟨p 2, ?_⟩⟩
  exact fin3_ext (by simp [h0]) (by simp [h1]) (by simp)

private noncomputable def mapAffineEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Ψ : E ≃ᵃ[ℝ] E) (ℓ : AffineLine E) : AffineLine E where
  toAffineSubspace := ℓ.toAffineSubspace.map Ψ.toAffineMap
  finrank_direction := by
    rw [AffineSubspace.map_direction]
    exact (Ψ.linear.finrank_map_eq _).trans ℓ.finrank_direction

private lemma mem_mapAffineEquiv_symm_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Φ : E ≃ᵃ[ℝ] E) (ℓ : AffineLine E) (x : E) :
    x ∈ mapAffineEquiv Φ.symm ℓ ↔ Φ x ∈ ℓ := by
  change x ∈ (ℓ.toAffineSubspace.map Φ.symm.toAffineMap : Set E) ↔ Φ x ∈ ℓ
  rw [AffineSubspace.coe_map]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨Φ x, hx, Φ.symm_apply_apply x⟩⟩
  have hΦ : Φ x = y := by
    rw [← hyx]
    exact Φ.apply_symm_apply y
  rwa [hΦ]

private def blueQuadForm (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  p 0 * p 1 + p 1 * p 2 + p 2 * p 0 + 1

private noncomputable def blueRuling (lam : ℝ) : AffineLine (EuclideanSpace ℝ (Fin 3)) :=
  AffineLine.mkLine (WithLp.toLp 2 ![(lam + 1) / (lam - 1), 1, -1])
    (WithLp.toLp 2 ![2 * lam / (1 - lam), -(2 * lam), 2])
    (fun h ↦ by have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h; simp at h2)

private lemma blueRuling_subset_quadric {lam : ℝ} (hlam : 1 < lam)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ blueRuling lam) :
    blueQuadForm x = 0 := by
  dsimp [blueRuling] at hx
  rw [AffineLine.mem_mkLine_iff] at hx
  obtain ⟨s, rfl⟩ := hx
  have h1 : lam - 1 ≠ 0 := by linarith
  have h2 : 1 - lam ≠ 0 := by linarith
  dsimp [blueQuadForm]
  field_simp
  ring

private lemma disjoint_blueRuling_of_ne {lam₁ lam₂ : ℝ} (h₁ : 1 < lam₁) (h₂ : 1 < lam₂)
    (hne : lam₁ ≠ lam₂) :
    Disjoint (blueRuling lam₁ : Set (EuclideanSpace ℝ (Fin 3)))
      (blueRuling lam₂ : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [SetLike.mem_coe] at hx₁ hx₂
  dsimp [blueRuling] at hx₁ hx₂
  rw [AffineLine.mem_mkLine_iff] at hx₁ hx₂
  obtain ⟨s₁, hs₁⟩ := hx₁
  obtain ⟨s₂, hs₂⟩ := hx₂
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (hs₁.symm.trans hs₂)
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (hs₁.symm.trans hs₂)
  have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) (hs₁.symm.trans hs₂)
  dsimp at hc0 hc1 hc2
  have hs_eq : s₁ = s₂ := by linarith
  subst hs_eq
  have hmul0 : (lam₁ - lam₂) * s₁ = 0 := by linarith
  have hs0 : s₁ = 0 := (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne)
  rw [hs0, zero_mul, add_zero, zero_mul, add_zero] at hc0
  have hd1 : lam₁ - 1 ≠ 0 := by linarith
  have hd2 : lam₂ - 1 ≠ 0 := by linarith
  rw [div_eq_div_iff hd1 hd2] at hc0
  exact hne (by linarith)

private lemma quad_three_roots_aux {a b c t₁ t₂ t₃ : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (h1 : a * t₁ ^ 2 + b * t₁ + c = 0) (h2 : a * t₂ ^ 2 + b * t₂ + c = 0)
    (h3 : a * t₃ ^ 2 + b * t₃ + c = 0) : t₁ = t₂ ∨ t₁ = t₃ ∨ t₂ = t₃ := by
  by_contra hne; push Not at hne; rcases hne with ⟨h12, h13, h23⟩
  by_cases ha : a = 0
  · rw [ha, zero_mul, zero_add] at h1 h2 h3
    have hb : b ≠ 0 := fun hb0 ↦ by
      rw [hb0, zero_mul, zero_add] at h1
      exact ((h.resolve_left (not_not.mpr ha)).resolve_left (not_not.mpr hb0)) h1
    have hsub : b * (t₁ - t₂) = 0 := by linear_combination h1 - h2
    exact h12 (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hb))
  · have hsub12 : (t₁ - t₂) * (a * (t₁ + t₂) + b) = 0 := by linear_combination h1 - h2
    have hsub13 : (t₁ - t₃) * (a * (t₁ + t₃) + b) = 0 := by linear_combination h1 - h3
    have heq12 : a * (t₁ + t₂) + b = 0 :=
      (mul_eq_zero.mp hsub12).resolve_left (sub_ne_zero.mpr h12)
    have heq13 : a * (t₁ + t₃) + b = 0 :=
      (mul_eq_zero.mp hsub13).resolve_left (sub_ne_zero.mpr h13)
    have h23' : a * (t₂ - t₃) = 0 := by linear_combination heq12 - heq13
    exact h23 (sub_eq_zero.mp ((mul_eq_zero.mp h23').resolve_left ha))

private lemma exists_pair_subset_quad_zero_aux {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ t₁ t₂ : ℝ, ∀ t : ℝ, a * t ^ 2 + b * t + c = 0 → t = t₁ ∨ t = t₂ := by
  by_cases h1 : ∃ t₁ : ℝ, a * t₁ ^ 2 + b * t₁ + c = 0
  · obtain ⟨t₁, ht₁⟩ := h1
    by_cases h2 : ∃ t₂ : ℝ, a * t₂ ^ 2 + b * t₂ + c = 0 ∧ t₂ ≠ t₁
    · obtain ⟨t₂, ht₂, _⟩ := h2
      refine ⟨t₁, t₂, fun t ht ↦ ?_⟩
      rcases quad_three_roots_aux h ht₁ ht₂ ht with rfl | rfl | rfl <;> tauto
    · push Not at h2; exact ⟨t₁, t₁, fun t ht ↦ Or.inl (h2 t ht)⟩
  · push Not at h1; exact ⟨0, 0, fun t ht ↦ absurd ht (h1 t)⟩

private lemma finite_ruling_hits_of_not_subset_quadric
    (r' : AffineLine (EuclideanSpace ℝ (Fin 3)))
    (hnot : ¬ ∀ x ∈ r', blueQuadForm x = 0) :
    {lam : ℝ | 1 < lam ∧
      ((blueRuling lam : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (r' : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty}.Finite := by
  push Not at hnot
  obtain ⟨x₀, hx₀r, hx₀_ne⟩ := hnot
  obtain ⟨d, hd_norm, hd_dir⟩ := r'.exists_unit_dir
  have hd_ne : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd_norm]; exact one_ne_zero)
  have hr'_eq : r' = AffineLine.mkLine x₀ d hd_ne :=
    AffineLine.eq_mkLine_of_mem_of_direction_eq hx₀r hd_ne hd_dir
  let a : ℝ := d 0 * d 1 + d 1 * d 2 + d 2 * d 0
  let b : ℝ := x₀ 0 * d 1 + d 0 * x₀ 1 + x₀ 1 * d 2 + d 1 * x₀ 2 + x₀ 2 * d 0 + d 2 * x₀ 0
  let c : ℝ := blueQuadForm x₀
  have hpoly : ∀ t : ℝ, blueQuadForm (x₀ + t • d) = a * t ^ 2 + b * t + c := fun t ↦ by
    dsimp [blueQuadForm, a, b, c]
    ring
  have hne_abc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := Or.inr (Or.inr hx₀_ne)
  obtain ⟨t₁, t₂, hroots⟩ := exists_pair_subset_quad_zero_aux hne_abc
  have hpt_sub : ∀ z : EuclideanSpace ℝ (Fin 3),
      {lam : ℝ | 1 < lam ∧ z ∈ blueRuling lam}.Subsingleton :=
    fun z lam₁ ⟨h₁, hz₁⟩ lam₂ ⟨h₂, hz₂⟩ ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_blueRuling_of_ne h₁ h₂ hne) hz₁ hz₂
  refine (((hpt_sub (x₀ + t₁ • d)).finite).union ((hpt_sub (x₀ + t₂ • d)).finite)).subset ?_
  rintro lam ⟨hlam, z, hzm, hzr⟩
  have hzQ : blueQuadForm z = 0 := blueRuling_subset_quadric hlam hzm
  rw [SetLike.mem_coe, hr'_eq, AffineLine.mem_mkLine_iff] at hzr
  obtain ⟨t, rfl⟩ := hzr
  rw [hpoly t] at hzQ
  rcases hroots t hzQ with rfl | rfl
  · exact Or.inl ⟨hlam, hzm⟩
  · exact Or.inr ⟨hlam, hzm⟩

private lemma convexHull_three_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q₁ q₂ q₃ : E) :
    convexHull ℝ ({q₁, q₂, q₃} : Set E) ⊆
      {x : E | ∃ w₁ w₂ w₃ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
        x = w₁ • q₁ + w₂ • q₂ + w₃ • q₃} := by
  refine convexHull_min ?_ ?_
  · intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · rintro _ ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hw, rfl⟩ _ ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, hu, rfl⟩
      a b ha hb hab
    refine ⟨a * w₁ + b * u₁, a * w₂ + b * u₂, a * w₃ + b * u₃,
      by positivity, by positivity, by positivity,
      by linear_combination a * hw + b * hu + hab, ?_⟩
    module

private lemma stdBlue_separates {ι : Type*} (s : Finset ι)
    (r' : ι → AffineLine (EuclideanSpace ℝ (Fin 3)))
    (hdisj : ∀ i ∈ s, ∀ k : Fin 3,
      Disjoint (stdBlueLine k : Set (EuclideanSpace ℝ (Fin 3)))
        (r' i : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ T : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ T ∧
      (∀ k : Fin 3, (T ∩ (stdBlueLine k : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) ∧
      (∀ i ∈ s, Disjoint T (r' i : Set (EuclideanSpace ℝ (Fin 3)))) := by
  classical
  let sNonQ : Finset ι := s.filter fun i ↦ ¬ ∀ x ∈ r' i, blueQuadForm x = 0
  have hbad_fin : (⋃ i ∈ sNonQ, {lam : ℝ | 1 < lam ∧
      ((blueRuling lam : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (r' i : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty}).Finite :=
    sNonQ.finite_toSet.biUnion fun i hi ↦
      finite_ruling_hits_of_not_subset_quadric (r' i) (Finset.mem_filter.mp hi).2
  have hIoi_inf : (Set.Ioi (1 : ℝ)).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (n : ℝ) + 2)
      (fun m n h ↦ by dsimp at h; exact_mod_cast add_right_cancel h) (fun n ↦ ?_)
    change (1 : ℝ) < (n : ℝ) + 2
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨lam, hlam_gt, hlam_not⟩ := (hIoi_inf.sdiff hbad_fin).nonempty
  change 1 < lam at hlam_gt
  have hm_disj : ∀ i ∈ sNonQ,
      Disjoint (blueRuling lam : Set (EuclideanSpace ℝ (Fin 3)))
        (r' i : Set (EuclideanSpace ℝ (Fin 3))) := fun i hi ↦ by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    exact fun hne ↦ hlam_not (Set.mem_iUnion₂.mpr ⟨i, hi, hlam_gt, hne⟩)
  have hex_delta : ∀ i : sNonQ, ∃ δ > 0,
      ∀ p ∈ (blueRuling lam : Set (EuclideanSpace ℝ (Fin 3))),
        ∀ y ∈ (r' i.1 : Set (EuclideanSpace ℝ (Fin 3))), δ ≤ dist p y :=
    fun i ↦ exists_pos_dist_of_disjoint (blueRuling lam) (r' i.1) (hm_disj i.1 i.2)
  choose deltaOf hdelta_pos hdelta_le using hex_delta
  let delta : ℝ :=
    if hne : sNonQ.attach.Nonempty then sNonQ.attach.inf' hne deltaOf else 1
  have hdelta : 0 < delta := by
    dsimp [delta]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hdelta_pos i
    · norm_num
  let eps : ℝ := min 1 (delta / 2)
  have heps_pos : 0 < eps := lt_min zero_lt_one (half_pos hdelta)
  have heps_le_one : eps ≤ 1 := min_le_left _ _
  have heps_lt_delta : eps < delta := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hdelta)
  let q₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(lam + 1) / (lam - 1) - eps, 1, -1]
  let q₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 1 - 2 * lam + eps, 1]
  let q₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 2 / lam - 1]
  have hq₁_blue : q₁ ∈ stdBlueLine 0 := by rw [mem_stdBlueLine_zero_iff]; simp [q₁]
  have hq₂_blue : q₂ ∈ stdBlueLine 1 := by rw [mem_stdBlueLine_one_iff]; simp [q₂]
  have hq₃_blue : q₃ ∈ stdBlueLine 2 := by rw [mem_stdBlueLine_two_iff]; simp [q₃]
  let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(lam + 1) / (lam - 1), 1, -1]
  let p₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 1 - 2 * lam, 1]
  have hlam_ne1 : lam - 1 ≠ 0 := by linarith
  have h1lam_ne : 1 - lam ≠ 0 := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hlam_ne0 : lam ≠ 0 := hlam_pos.ne'
  have hp₁_rul : p₁ ∈ blueRuling lam := by
    dsimp [blueRuling]; rw [AffineLine.mem_mkLine_iff]; exact ⟨0, by simp [p₁]⟩
  have hp₂_rul : p₂ ∈ blueRuling lam := by
    dsimp [blueRuling]; rw [AffineLine.mem_mkLine_iff]
    refine ⟨1, fin3_ext ?_ ?_ ?_⟩ <;> (dsimp [p₂]; field_simp; ring)
  have hq₃_rul : q₃ ∈ blueRuling lam := by
    dsimp [blueRuling]; rw [AffineLine.mem_mkLine_iff]
    refine ⟨1 / lam, fin3_ext ?_ ?_ ?_⟩ <;> (dsimp [q₃]; field_simp; ring)
  have hq₁_nbhd : q₁ ∈ (blueRuling lam : Set (EuclideanSpace ℝ (Fin 3))) +
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) eps := by
    refine ⟨p₁, hp₁_rul, WithLp.toLp 2 ![-eps, 0, 0], ?_,
      fin3_ext (by simp [p₁, q₁]; ring) (by simp [p₁, q₁]) (by simp [p₁, q₁])⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖(WithLp.toLp 2 ![-eps, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = eps ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-eps, 0, 0] : EuclideanSpace ℝ (Fin 3))]
  have hq₂_nbhd : q₂ ∈ (blueRuling lam : Set (EuclideanSpace ℝ (Fin 3))) +
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) eps := by
    refine ⟨p₂, hp₂_rul, WithLp.toLp 2 ![0, eps, 0], ?_,
      fin3_ext (by simp [p₂, q₂]) (by simp [p₂, q₂]) (by simp [p₂, q₂])⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖(WithLp.toLp 2 ![0, eps, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = eps ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, eps, 0] : EuclideanSpace ℝ (Fin 3))]
  have hq₃_nbhd : q₃ ∈ (blueRuling lam : Set (EuclideanSpace ℝ (Fin 3))) +
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) eps :=
    ⟨q₃, hq₃_rul, 0, Metric.mem_closedBall_self heps_pos.le, by simp⟩
  let T : Set (EuclideanSpace ℝ (Fin 3)) :=
    convexHull ℝ ({q₁, q₂, q₃} : Set (EuclideanSpace ℝ (Fin 3)))
  have hT_nbhd : T ⊆ (blueRuling lam : Set (EuclideanSpace ℝ (Fin 3))) +
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) eps := by
    refine convexHull_min ?_
      ((blueRuling lam).toAffineSubspace.convex.add (convex_closedBall 0 eps))
    rintro x (rfl | rfl | rfl)
    exacts [hq₁_nbhd, hq₂_nbhd, hq₃_nbhd]
  refine ⟨T, convex_convexHull ℝ _, fun k ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases k
    · exact ⟨q₁, subset_convexHull ℝ _ (by simp), hq₁_blue⟩
    · exact ⟨q₂, subset_convexHull ℝ _ (by simp), hq₂_blue⟩
    · exact ⟨q₃, subset_convexHull ℝ _ (by simp), hq₃_blue⟩
  · by_cases hQi : ∀ x ∈ r' i, blueQuadForm x = 0
    · rw [Set.disjoint_left]
      intro x hxT hxr
      obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hw, hx_eq⟩ := convexHull_three_subset q₁ q₂ q₃ hxT
      let B₁₂ : ℝ := eps * (2 * (lam - 2) ^ 2 + (4 - eps) * (lam - 1)) / (lam - 1)
      let B₂₃ : ℝ := eps * (2 / lam)
      let B₃₁ : ℝ := eps * (2 * (lam - 1) / lam)
      have hlam_sub_pos : 0 < lam - 1 := by linarith
      have h4eps : 0 < 4 - eps := by linarith
      have hB₁₂_pos : 0 < B₁₂ := by dsimp [B₁₂]; positivity
      have hB₂₃_pos : 0 < B₂₃ := by dsimp [B₂₃]; positivity
      have hB₃₁_pos : 0 < B₃₁ := by dsimp [B₃₁]; positivity
      have hQ_eq : blueQuadForm x = w₁ * w₂ * B₁₂ + w₂ * w₃ * B₂₃ + w₃ * w₁ * B₃₁ := by
        subst hx_eq
        dsimp [blueQuadForm, q₁, q₂, q₃, B₁₂, B₂₃, B₃₁]
        have hw1 : (1 : ℝ) = (w₁ + w₂ + w₃) ^ 2 := by rw [hw]; ring
        calc ((w₁ * ((lam + 1) / (lam - 1) - eps) + w₂ * -1 + w₃ * 1) *
              (w₁ * 1 + w₂ * (1 - 2 * lam + eps) + w₃ * -1) +
            (w₁ * 1 + w₂ * (1 - 2 * lam + eps) + w₃ * -1) *
              (w₁ * -1 + w₂ * 1 + w₃ * (2 / lam - 1)) +
            (w₁ * -1 + w₂ * 1 + w₃ * (2 / lam - 1)) *
              (w₁ * ((lam + 1) / (lam - 1) - eps) + w₂ * -1 + w₃ * 1) + 1)
            = ((w₁ * ((lam + 1) / (lam - 1) - eps) + w₂ * -1 + w₃ * 1) *
              (w₁ * 1 + w₂ * (1 - 2 * lam + eps) + w₃ * -1) +
            (w₁ * 1 + w₂ * (1 - 2 * lam + eps) + w₃ * -1) *
              (w₁ * -1 + w₂ * 1 + w₃ * (2 / lam - 1)) +
            (w₁ * -1 + w₂ * 1 + w₃ * (2 / lam - 1)) *
              (w₁ * ((lam + 1) / (lam - 1) - eps) + w₂ * -1 + w₃ * 1) +
              (w₁ + w₂ + w₃) ^ 2) := by rw [← hw1]
          _ = w₁ * w₂ * (eps * (2 * (lam - 2) ^ 2 + (4 - eps) * (lam - 1)) / (lam - 1)) +
              w₂ * w₃ * (eps * (2 / lam)) +
              w₃ * w₁ * (eps * (2 * (lam - 1) / lam)) := by
            field_simp
            ring
      have hQx0 : blueQuadForm x = 0 := hQi x hxr
      rw [hQ_eq] at hQx0
      have ht12_nn : 0 ≤ w₁ * w₂ * B₁₂ := by positivity
      have ht23_nn : 0 ≤ w₂ * w₃ * B₂₃ := by positivity
      have ht31_nn : 0 ≤ w₃ * w₁ * B₃₁ := by positivity
      have hw12 : w₁ * w₂ = 0 := by nlinarith
      have hw23 : w₂ * w₃ = 0 := by nlinarith
      have hw31 : w₃ * w₁ = 0 := by nlinarith
      rcases mul_eq_zero.mp hw12 with rfl | rfl
      · rcases mul_eq_zero.mp hw23 with rfl | rfl
        · obtain rfl : w₃ = 1 := by linarith
          exact Set.disjoint_left.mp (hdisj i hi 2) (by simpa [hx_eq] using hq₃_blue) hxr
        · obtain rfl : w₂ = 1 := by linarith
          exact Set.disjoint_left.mp (hdisj i hi 1) (by simpa [hx_eq] using hq₂_blue) hxr
      · rcases mul_eq_zero.mp hw31 with rfl | rfl
        · obtain rfl : w₁ = 1 := by linarith
          exact Set.disjoint_left.mp (hdisj i hi 0) (by simpa [hx_eq] using hq₁_blue) hxr
        · obtain rfl : w₃ = 1 := by linarith
          exact Set.disjoint_left.mp (hdisj i hi 2) (by simpa [hx_eq] using hq₃_blue) hxr
    · have hi_nonQ : i ∈ sNonQ := Finset.mem_filter.mpr ⟨hi, hQi⟩
      have hne_att : sNonQ.attach.Nonempty := ⟨⟨i, hi_nonQ⟩, Finset.mem_attach _ _⟩
      have hdelta_le_i : delta ≤ deltaOf ⟨i, hi_nonQ⟩ := by
        dsimp [delta]
        split_ifs
        exact Finset.inf'_le deltaOf (Finset.mem_attach _ _)
      rw [Set.disjoint_left]
      intro x hxT hxr
      obtain ⟨p, hp, b, hb, rfl⟩ := hT_nbhd hxT
      have hb_norm : ‖b‖ ≤ eps := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
      have hdist_pb : dist p (p + b) = ‖b‖ := by rw [dist_eq_norm]; simp
      have hge := hdelta_le ⟨i, hi_nonQ⟩ p hp (p + b) hxr
      linarith

private lemma exists_stdBlue_affineEquiv
    {b₀ b₁ b₂ : AffineLine (EuclideanSpace ℝ (Fin 3))}
    (hd01 : Disjoint (b₀ : Set (EuclideanSpace ℝ (Fin 3))) (b₁ : Set (EuclideanSpace ℝ (Fin 3))))
    (hd02 : Disjoint (b₀ : Set (EuclideanSpace ℝ (Fin 3))) (b₂ : Set (EuclideanSpace ℝ (Fin 3))))
    (hd12 : Disjoint (b₁ : Set (EuclideanSpace ℝ (Fin 3))) (b₂ : Set (EuclideanSpace ℝ (Fin 3))))
    {v : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hv_ne : ∀ k : Fin 3, v k ≠ 0)
    (hv_dir : ∀ k : Fin 3, v k ∈ (![b₀, b₁, b₂] k).toAffineSubspace.direction)
    (hli : LinearIndependent ℝ v) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
        x ∈ stdBlueLine k ↔ Φ x ∈ ![b₀, b₁, b₂] k := by
  let Bbas : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basisOfLinearIndependentOfCardEqFinrank hli
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  have hBbas : ∀ k : Fin 3, Bbas k = v k := fun k ↦ by simp [Bbas]
  let M : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv.trans Bbas.equivFun.symm
  have hM_apply : ∀ u : EuclideanSpace ℝ (Fin 3), M u = u 0 • v 0 + u 1 • v 1 + u 2 • v 2 :=
    fun u ↦ by
      change Bbas.equivFun.symm (EuclideanSpace.equiv (Fin 3) ℝ u) = _
      rw [Bbas.equivFun_symm_apply, Fin.sum_univ_three]
      simp [hBbas, add_assoc]
  let b : Fin 3 → AffineLine (EuclideanSpace ℝ (Fin 3)) := ![b₀, b₁, b₂]
  have hb_eq : ∀ k : Fin 3, b k = AffineLine.mkLine (b k).footpoint (v k) (hv_ne k) :=
    fun k ↦ AffineLine.eq_mkLine_of_mem_of_mem_direction (b k).footpoint_mem (hv_ne k) (hv_dir k)
  let a : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k ↦ M.symm (b k).footpoint
  have hMa : ∀ k : Fin 3, M (a k) = (b k).footpoint := fun k ↦ M.apply_symm_apply _
  have hz_ne : a 1 2 ≠ a 0 2 := fun heq ↦ by
    let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a 1 0, a 0 1, a 0 2]
    have hw0 : M w ∈ b₀ := by
      change M w ∈ b 0; rw [hb_eq 0, AffineLine.mem_mkLine_iff]
      refine ⟨a 1 0 - a 0 0, ?_⟩
      rw [← hMa 0, hM_apply, hM_apply]; simp [w]; module
    have hw1 : M w ∈ b₁ := by
      change M w ∈ b 1; rw [hb_eq 1, AffineLine.mem_mkLine_iff]
      refine ⟨a 0 1 - a 1 1, ?_⟩
      rw [← hMa 1, hM_apply, hM_apply]; simp [w, ← heq]; module
    exact Set.disjoint_left.mp hd01 hw0 hw1
  have hy_ne : a 0 1 ≠ a 2 1 := fun heq ↦ by
    let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a 2 0, a 0 1, a 0 2]
    have hw0 : M w ∈ b₀ := by
      change M w ∈ b 0; rw [hb_eq 0, AffineLine.mem_mkLine_iff]
      refine ⟨a 2 0 - a 0 0, ?_⟩
      rw [← hMa 0, hM_apply, hM_apply]; simp [w]; module
    have hw2 : M w ∈ b₂ := by
      change M w ∈ b 2; rw [hb_eq 2, AffineLine.mem_mkLine_iff]
      refine ⟨a 0 2 - a 2 2, ?_⟩
      rw [← hMa 2, hM_apply, hM_apply]; simp [w, heq]; module
    exact Set.disjoint_left.mp hd02 hw0 hw2
  have hx_ne : a 2 0 ≠ a 1 0 := fun heq ↦ by
    let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a 1 0, a 2 1, a 1 2]
    have hw1 : M w ∈ b₁ := by
      change M w ∈ b 1; rw [hb_eq 1, AffineLine.mem_mkLine_iff]
      refine ⟨a 2 1 - a 1 1, ?_⟩
      rw [← hMa 1, hM_apply, hM_apply]; simp [w]; module
    have hw2 : M w ∈ b₂ := by
      change M w ∈ b 2; rw [hb_eq 2, AffineLine.mem_mkLine_iff]
      refine ⟨a 1 2 - a 2 2, ?_⟩
      rw [← hMa 2, hM_apply, hM_apply]; simp [w, heq]; module
    exact Set.disjoint_left.mp hd12 hw1 hw2
  let d : Fin 3 → ℝ := ![(a 2 0 - a 1 0) / 2, (a 0 1 - a 2 1) / 2, (a 1 2 - a 0 2) / 2]
  have hd_ne : ∀ i : Fin 3, d i ≠ 0 := fun i ↦ by
    fin_cases i <;> dsimp [d]
    · exact div_ne_zero (sub_ne_zero.mpr hx_ne) two_ne_zero
    · exact div_ne_zero (sub_ne_zero.mpr hy_ne) two_ne_zero
    · exact div_ne_zero (sub_ne_zero.mpr hz_ne) two_ne_zero
  let Dlin : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ d i * u i
      map_add' := fun x y ↦ by ext i; dsimp; ring
      map_smul' := fun r x ↦ by ext i; dsimp; ring
      invFun := fun u ↦ WithLp.toLp 2 fun i ↦ (d i)⁻¹ * u i
      left_inv := fun x ↦ by ext i; dsimp; rw [← mul_assoc, inv_mul_cancel₀ (hd_ne i), one_mul]
      right_inv := fun x ↦ by ext i; dsimp; rw [← mul_assoc, mul_inv_cancel₀ (hd_ne i), one_mul] }
  let c : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![(a 1 0 + a 2 0) / 2, (a 2 1 + a 0 1) / 2, (a 0 2 + a 1 2) / 2]
  let Φ : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Dlin.trans M).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (M c))
  have hΦ_apply : ∀ u : EuclideanSpace ℝ (Fin 3), Φ u = M (Dlin u + c) := fun u ↦ by
    change M c +ᵥ M (Dlin u) = M (Dlin u + c)
    rw [vadd_eq_add, add_comm, map_add]
  have hmem_b0 : ∀ w : EuclideanSpace ℝ (Fin 3), M w ∈ b 0 ↔ w 1 = a 0 1 ∧ w 2 = a 0 2 := by
    intro w; rw [hb_eq 0, AffineLine.mem_mkLine_iff, ← hMa 0]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨w 0 - a 0 0, ?_⟩⟩
    · have hlin : M (a 0 + t • WithLp.toLp 2 ![1, 0, 0]) = M (a 0) + t • v 0 := by
        rw [map_add, map_smul, hM_apply (WithLp.toLp 2 ![1, 0, 0])]; simp
      rw [M.injective (ht.trans hlin.symm)]; dsimp; exact ⟨by ring, by ring⟩
    · rw [hM_apply, hM_apply, h1, h2]; module
  have hmem_b1 : ∀ w : EuclideanSpace ℝ (Fin 3), M w ∈ b 1 ↔ w 0 = a 1 0 ∧ w 2 = a 1 2 := by
    intro w; rw [hb_eq 1, AffineLine.mem_mkLine_iff, ← hMa 1]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨h0, h2⟩ ↦ ⟨w 1 - a 1 1, ?_⟩⟩
    · have hlin : M (a 1 + t • WithLp.toLp 2 ![0, 1, 0]) = M (a 1) + t • v 1 := by
        rw [map_add, map_smul, hM_apply (WithLp.toLp 2 ![0, 1, 0])]; simp
      rw [M.injective (ht.trans hlin.symm)]; dsimp; exact ⟨by ring, by ring⟩
    · rw [hM_apply, hM_apply, h0, h2]; module
  have hmem_b2 : ∀ w : EuclideanSpace ℝ (Fin 3), M w ∈ b 2 ↔ w 0 = a 2 0 ∧ w 1 = a 2 1 := by
    intro w; rw [hb_eq 2, AffineLine.mem_mkLine_iff, ← hMa 2]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ⟨w 2 - a 2 2, ?_⟩⟩
    · have hlin : M (a 2 + t • WithLp.toLp 2 ![0, 0, 1]) = M (a 2) + t • v 2 := by
        rw [map_add, map_smul, hM_apply (WithLp.toLp 2 ![0, 0, 1])]; simp
      rw [M.injective (ht.trans hlin.symm)]; dsimp; exact ⟨by ring, by ring⟩
    · rw [hM_apply, hM_apply, h0, h1]; module
  have hlin_one : ∀ {p q u : ℝ}, p ≠ q → (p - q) / 2 * u + (q + p) / 2 = p → u = 1 :=
    fun {p q u} hpq heq ↦ by
      have hm : (p - q) * (u - 1) = 0 := by linarith
      linarith [(mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hpq)]
  have hlin_neg : ∀ {p q u : ℝ}, p ≠ q → (p - q) / 2 * u + (q + p) / 2 = q → u = -1 :=
    fun {p q u} hpq heq ↦ by
      have hm : (p - q) * (u + 1) = 0 := by linarith
      linarith [(mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hpq)]
  refine ⟨Φ, fun k x ↦ ?_⟩
  fin_cases k
  · change x ∈ stdBlueLine 0 ↔ Φ x ∈ b 0
    rw [mem_stdBlueLine_zero_iff, hΦ_apply, hmem_b0]; dsimp [Dlin, d, c]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [h1]; ring, by rw [h2]; ring⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hlin_one hy_ne h1, hlin_neg hz_ne h2⟩⟩
  · change x ∈ stdBlueLine 1 ↔ Φ x ∈ b 1
    rw [mem_stdBlueLine_one_iff, hΦ_apply, hmem_b1]; dsimp [Dlin, d, c]
    exact ⟨fun ⟨h0, h2⟩ ↦ ⟨by rw [h0]; ring, by rw [h2]; ring⟩,
      fun ⟨h0, h2⟩ ↦ ⟨hlin_neg hx_ne h0, hlin_one hz_ne h2⟩⟩
  · change x ∈ stdBlueLine 2 ↔ Φ x ∈ b 2
    rw [mem_stdBlueLine_two_iff, hΦ_apply, hmem_b2]; dsimp [Dlin, d, c]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by rw [h0]; ring, by rw [h1]; ring⟩,
      fun ⟨h0, h1⟩ ↦ ⟨hlin_one hx_ne h0, hlin_neg hy_ne h1⟩⟩

/-- If `B` and `R` are disjoint finite families of lines in `ℝ³` whose union is in general
position and `B.card ≤ 3`, then there exists a convex set intersecting every blue line in `B`
and disjoint from every red line in `R`. -/
theorem hasSeparatingConvexSet_of_blue_card_le_three
    {B R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))}
    (hBR : Disjoint B R)
    (hgp : LinesInGeneralPosition (d := 3) (by classical exact B ∪ R)) (hB : B.card ≤ 3) :
    HasSeparatingConvexSet B R := by
  classical
  interval_cases hBcard : B.card
  · rw [Finset.card_eq_zero.mp hBcard]
    exact ⟨∅, convex_empty, by simp, by simp⟩
  · obtain ⟨b₁, rfl⟩ := Finset.card_eq_one.mp hBcard
    refine ⟨{b₁.footpoint}, convex_singleton _, fun b hb ↦ ?_, fun r hr ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hb]
      exact ⟨b₁.footpoint, rfl, b₁.footpoint_mem⟩
    · have hne : b₁ ≠ r := fun h ↦ Finset.disjoint_singleton_left.mp hBR (h ▸ hr)
      have hdisj := hgp.disjoint_of_ne (by simp) (Finset.mem_union_right _ hr) hne
      rw [Set.disjoint_singleton_left]
      exact fun hmem ↦ Set.disjoint_left.mp hdisj b₁.footpoint_mem hmem
  · obtain ⟨b₁, b₂, hb₁₂, rfl⟩ := Finset.card_eq_two.mp hBcard
    exact blue_card_two_separates hb₁₂ hBR hgp
  · obtain ⟨b₀, b₁, b₂, hb₀₁, hb₀₂, hb₁₂, rfl⟩ := Finset.card_eq_three.mp hBcard
    have hdir_choice : ∀ ℓ : AffineLine (EuclideanSpace ℝ (Fin 3)),
        ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ v ∈ ℓ.toAffineSubspace.direction :=
      fun ℓ ↦ let ⟨v, hn, hd⟩ := ℓ.exists_unit_dir
        ⟨v, norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero),
          hd ▸ Submodule.mem_span_singleton_self v⟩
    choose dirOf hdirOf_ne hdirOf_mem using hdir_choice
    let bVec : Fin 3 → AffineLine (EuclideanSpace ℝ (Fin 3)) := ![b₀, b₁, b₂]
    have hbVec_inj : Function.Injective bVec := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [bVec] at hij
      exacts [rfl, absurd hij hb₀₁, absurd hij hb₀₂, absurd hij.symm hb₀₁, rfl,
        absurd hij hb₁₂, absurd hij.symm hb₀₂, absurd hij.symm hb₁₂, rfl]
    let Bset : Finset (AffineLine (EuclideanSpace ℝ (Fin 3))) := {b₀, b₁, b₂}
    have hbVec_mem : ∀ k : Fin 3, bVec k ∈ Bset := fun k ↦ by fin_cases k <;> simp [bVec, Bset]
    have hliB := hgp.linearIndependent_of_card_le (S := Bset) Finset.subset_union_left
      (by rw [hBcard]) (u := fun s : Bset ↦ dirOf s.1)
      (fun s ↦ ⟨hdirOf_ne s.1, hdirOf_mem s.1⟩)
    have hli : LinearIndependent ℝ (fun k : Fin 3 ↦ dirOf (bVec k)) :=
      hliB.comp (fun k ↦ ⟨bVec k, hbVec_mem k⟩) fun i j h ↦ hbVec_inj (congrArg Subtype.val h)
    obtain ⟨Φ, hΦ_blue⟩ := exists_stdBlue_affineEquiv
      (hgp.disjoint_of_ne (by simp) (by simp) hb₀₁)
      (hgp.disjoint_of_ne (by simp) (by simp) hb₀₂)
      (hgp.disjoint_of_ne (by simp) (by simp) hb₁₂)
      (fun k ↦ hdirOf_ne (bVec k)) (fun k ↦ hdirOf_mem (bVec k)) hli
    obtain ⟨T, hTconv, hTblue, hTred⟩ := stdBlue_separates R
      (fun r ↦ mapAffineEquiv Φ.symm r) fun r hr k ↦ by
        rw [Set.disjoint_left]
        intro x hx_std hx_r
        rw [SetLike.mem_coe, hΦ_blue k x] at hx_std
        rw [SetLike.mem_coe, mem_mapAffineEquiv_symm_iff] at hx_r
        have hbk_ne_r : bVec k ≠ r :=
          fun h ↦ Finset.disjoint_left.mp hBR (hbVec_mem k) (h ▸ hr)
        exact Set.disjoint_left.mp
          (hgp.disjoint_of_ne (Finset.mem_union_left _ (hbVec_mem k))
            (Finset.mem_union_right _ hr) hbk_ne_r) hx_std hx_r
    refine ⟨Φ.toAffineMap '' T, hTconv.affine_image Φ.toAffineMap, fun b hb ↦ ?_, fun r hr ↦ ?_⟩
    · have hk : ∃ k : Fin 3, b = bVec k := by
        rcases Finset.mem_insert.mp hb with rfl | hb1
        · exact ⟨0, rfl⟩
        · rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · exact ⟨1, rfl⟩
          · exact ⟨2, Finset.mem_singleton.mp hb2⟩
      obtain ⟨k, rfl⟩ := hk
      obtain ⟨x, hxT, hx_std⟩ := hTblue k
      exact ⟨Φ x, ⟨x, hxT, rfl⟩, (hΦ_blue k x).mp hx_std⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨x, hxT, rfl⟩ hxr
      have hx_map : x ∈ mapAffineEquiv Φ.symm r :=
        (mem_mapAffineEquiv_symm_iff Φ r x).mpr hxr
      exact Set.disjoint_left.mp (hTred r hr) hxT hx_map

end RedBlueSeparation

section EquilateralCenters

/-- Centers of the three congruent cubes in `{z = 0}` forming an equilateral triangle of
circumradius `100` with barycenter at the origin. -/
noncomputable def equilateralCenter : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![100, 0, 0]
  | 1 => WithLp.toLp 2 ![-50, 50 * Real.sqrt 3, 0]
  | 2 => WithLp.toLp 2 ![-50, -(50 * Real.sqrt 3), 0]

/-- Definitional formula for `equilateralCenter`. -/
theorem equilateralCenter_def :
    equilateralCenter = fun a : Fin 3 ↦
      match a with
      | 0 => WithLp.toLp 2 ![100, 0, 0]
      | 1 => WithLp.toLp 2 ![-50, 50 * Real.sqrt 3, 0]
      | 2 => WithLp.toLp 2 ![-50, -(50 * Real.sqrt 3), 0] := by
  rfl

/-- First equilateral cube center `(100, 0, 0)`. -/
@[simp] theorem equilateralCenter_zero :
    equilateralCenter 0 = WithLp.toLp 2 ![100, 0, 0] := by rfl

/-- Second equilateral cube center `(-50, 50 √3, 0)`. -/
@[simp] theorem equilateralCenter_one :
    equilateralCenter 1 = WithLp.toLp 2 ![-50, 50 * Real.sqrt 3, 0] := by rfl

/-- Third equilateral cube center `(-50, -50 √3, 0)`. -/
@[simp] theorem equilateralCenter_two :
    equilateralCenter 2 = WithLp.toLp 2 ![-50, -(50 * Real.sqrt 3), 0] := by rfl

/-- The `z`-coordinate of every `equilateralCenter a` is `0`. -/
@[simp] theorem equilateralCenter_z_eq_zero (a : Fin 3) :
    equilateralCenter a 2 = 0 := by
  fin_cases a <;> rfl

/-- The three cube centers sum to the origin (their barycenter is `0`). -/
theorem equilateralCenter_sum_eq_zero :
    ∑ a : Fin 3, equilateralCenter a = 0 := by
  rw [Fin.sum_univ_three]
  exact fin3_ext (by dsimp [equilateralCenter]; ring)
    (by dsimp [equilateralCenter]; ring) (by dsimp [equilateralCenter]; ring)

/-- Every `equilateralCenter a` has Euclidean norm `100`. -/
@[simp] theorem norm_equilateralCenter (a : Fin 3) :
    ‖equilateralCenter a‖ = 100 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ‖equilateralCenter a‖ ^ 2 = 100 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases a <;> dsimp [equilateralCenter] <;> simp only [sq_abs] <;> nlinarith [hsq3]
  nlinarith [norm_nonneg (equilateralCenter a)]

/-- Any two distinct cube centers lie at Euclidean distance `100 * Real.sqrt 3`. -/
theorem dist_equilateralCenter_eq {a b : Fin 3} (hab : a ≠ b) :
    dist (equilateralCenter a) (equilateralCenter b) = 100 * Real.sqrt 3 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : dist (equilateralCenter a) (equilateralCenter b) ^ 2 = (100 * Real.sqrt 3) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab
            | (dsimp [equilateralCenter]; simp only [sq_abs]; nlinarith [hsq3])
  have hpos : 0 ≤ 100 * Real.sqrt 3 := by positivity
  nlinarith [dist_nonneg (x := equilateralCenter a) (y := equilateralCenter b)]

/-- Unit normal vector `(0, 0, 1)` orthogonal to the plane `{z = 0}` of the cube centers. -/
def barycenterNormalDir : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]

/-- Definitional formula for `barycenterNormalDir`. -/
theorem barycenterNormalDir_def :
    barycenterNormalDir = WithLp.toLp 2 ![0, 0, 1] := by rfl

/-- `barycenterNormalDir` has Euclidean norm `1`. -/
@[simp] theorem norm_barycenterNormalDir : ‖barycenterNormalDir‖ = 1 := by
  have hsq : ‖barycenterNormalDir‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [barycenterNormalDir]
  nlinarith [norm_nonneg barycenterNormalDir]

/-- `barycenterNormalDir` is nonzero. -/
theorem barycenterNormalDir_ne_zero : barycenterNormalDir ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_barycenterNormalDir]; exact one_ne_zero)

/-- The thirteenth red line passing through the barycenter `0` of the cube centers and orthogonal
to `{z = 0}`. -/
noncomputable def barycenterNormalLine : AffineLine (EuclideanSpace ℝ (Fin 3)) :=
  AffineLine.mkLine 0 barycenterNormalDir barycenterNormalDir_ne_zero

/-- Definitional formula for `barycenterNormalLine`. -/
theorem barycenterNormalLine_def :
    barycenterNormalLine =
      AffineLine.mkLine 0 barycenterNormalDir barycenterNormalDir_ne_zero := by rfl

/-- Coordinate characterization of membership in `barycenterNormalLine`. -/
@[simp, grind =] theorem mem_barycenterNormalLine_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ barycenterNormalLine ↔ p 0 = 0 ∧ p 1 = 0 := by
  rw [barycenterNormalLine_def, AffineLine.mem_mkLine_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ by subst ht; simp [barycenterNormalDir], fun ⟨h0, h1⟩ ↦ ⟨p 2, ?_⟩⟩
  exact fin3_ext (by simp [h0, barycenterNormalDir]) (by simp [h1, barycenterNormalDir])
    (by simp [barycenterNormalDir])

private lemma abs_div_mul_lt {z u v B : ℝ} (hz : |z| ≤ B) (hu : 99 / 100 < u)
    (hv : |v| < 1 / 100) (hB : 0 < B) : |(z / u) * v| < B / 50 := by
  have hu_pos : 0 < u := by linarith
  rw [abs_mul, abs_div, abs_of_pos hu_pos, div_mul_eq_mul_div, div_lt_iff₀ hu_pos]
  nlinarith [abs_nonneg z, abs_nonneg v]

private lemma exists_cramer_weights {X Y : Fin 3 → ℝ} {Px Py : ℝ}
    (hX0 : 95 < X 0 ∧ X 0 < 105) (hY0 : -5 < Y 0 ∧ Y 0 < 5)
    (hX1 : -55 < X 1 ∧ X 1 < -45) (hY1 : 80 < Y 1 ∧ Y 1 < 95)
    (hX2 : -55 < X 2 ∧ X 2 < -45) (hY2 : -95 < Y 2 ∧ Y 2 < -80)
    (hPx : -1 < Px ∧ Px < 1) (hPy : -1 < Py ∧ Py < 1) :
    ∃ w : Fin 3 → ℝ, (∀ a : Fin 3, 0 ≤ w a) ∧ ∑ a : Fin 3, w a = 1 ∧
      w 0 * X 0 + w 1 * X 1 + w 2 * X 2 = Px ∧
      w 0 * Y 0 + w 1 * Y 1 + w 2 * Y 2 = Py := by
  let D₀ : ℝ := (X 1 - Px) * (Y 2 - Py) - (X 2 - Px) * (Y 1 - Py)
  let D₁ : ℝ := (X 2 - Px) * (Y 0 - Py) - (X 0 - Px) * (Y 2 - Py)
  let D₂ : ℝ := (X 0 - Px) * (Y 1 - Py) - (X 1 - Px) * (Y 0 - Py)
  have hD₀ : 0 < D₀ := by dsimp [D₀]; nlinarith
  have hD₁ : 0 < D₁ := by dsimp [D₁]; nlinarith
  have hD₂ : 0 < D₂ := by dsimp [D₂]; nlinarith
  let D : ℝ := D₀ + D₁ + D₂
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hD_ne : D ≠ 0 := hD_pos.ne'
  refine ⟨![D₀ / D, D₁ / D, D₂ / D], fun a ↦ by fin_cases a <;> dsimp <;> positivity, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_three]; dsimp
    rw [← add_div, ← add_div]; exact div_self hD_ne
  · dsimp
    apply mul_right_cancel₀ hD_ne
    calc (D₀ / D * X 0 + D₁ / D * X 1 + D₂ / D * X 2) * D
        = (D₀ / D * D) * X 0 + (D₁ / D * D) * X 1 + (D₂ / D * D) * X 2 := by ring
      _ = D₀ * X 0 + D₁ * X 1 + D₂ * X 2 := by
          rw [div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne]
      _ = Px * D := by dsimp [D, D₀, D₁, D₂]; ring
  · dsimp
    apply mul_right_cancel₀ hD_ne
    calc (D₀ / D * Y 0 + D₁ / D * Y 1 + D₂ / D * Y 2) * D
        = (D₀ / D * D) * Y 0 + (D₁ / D * D) * Y 1 + (D₂ / D * D) * Y 2 := by ring
      _ = D₀ * Y 0 + D₁ * Y 1 + D₂ * Y 2 := by
          rw [div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne]
      _ = Py * D := by dsimp [D, D₀, D₁, D₂]; ring

private lemma lift_z_point_eq (w : Fin 3 → ℝ) (q : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (p' u' : EuclideanSpace ℝ (Fin 3)) (hu : u' 2 ≠ 0)
    (hx_comb : w 0 * (q 0 0 - (q 0 2 / u' 2) * u' 0) +
      w 1 * (q 1 0 - (q 1 2 / u' 2) * u' 0) +
      w 2 * (q 2 0 - (q 2 2 / u' 2) * u' 0) = p' 0 - (p' 2 / u' 2) * u' 0)
    (hy_comb : w 0 * (q 0 1 - (q 0 2 / u' 2) * u' 1) +
      w 1 * (q 1 1 - (q 1 2 / u' 2) * u' 1) +
      w 2 * (q 2 1 - (q 2 2 / u' 2) * u' 1) = p' 1 - (p' 2 / u' 2) * u' 1) :
    ∑ a : Fin 3, w a • q a =
      p' + ((w 0 * q 0 2 + w 1 * q 1 2 + w 2 * q 2 2 - p' 2) / u' 2) • u' := by
  rw [Fin.sum_univ_three]
  refine fin3_ext ?_ ?_ ?_
  · dsimp; linear_combination hx_comb
  · dsimp; linear_combination hy_comb
  · dsimp
    calc w 0 * q 0 2 + w 1 * q 1 2 + w 2 * q 2 2
        = p' 2 + ((w 0 * q 0 2 + w 1 * q 1 2 + w 2 * q 2 2 - p' 2) / u' 2 * u' 2) := by
          rw [div_mul_cancel₀ _ hu]; ring
      _ = p' 2 + (w 0 * q 0 2 + w 1 * q 1 2 + w 2 * q 2 2 - p' 2) / u' 2 * u' 2 := rfl

/-- Stability of the thirteenth red line: any line `m'` within `η` of `barycenterNormalLine`
intersects the triangle `convexHull ℝ (Set.range q)` whenever each vertex `q a` lies within
Euclidean distance `4` of `equilateralCenter a`. -/
theorem exists_eta_barycenterNormalLine_intersects_convexHull :
    ∃ η > 0, ∀ m' : AffineLine (EuclideanSpace ℝ (Fin 3)),
      dist m' barycenterNormalLine < η →
      ∀ q : Fin 3 → EuclideanSpace ℝ (Fin 3),
        (∀ a : Fin 3, ‖q a - equilateralCenter a‖ ≤ 4) →
        ((m' : Set (EuclideanSpace ℝ (Fin 3))) ∩
          convexHull ℝ (Set.range q)).Nonempty := by
  refine ⟨1 / 100, by norm_num, fun m' hm' q hq ↦ ?_⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ barycenterNormalLine := by simp
  have hfoot0 : barycenterNormalLine.footpoint = 0 :=
    norm_le_zero_iff.mp (by simpa using barycenterNormalLine.norm_footpoint_le h0_mem)
  have hproj_dir : barycenterNormalLine.dirProj barycenterNormalDir = barycenterNormalDir := by
    rw [barycenterNormalLine_def, AffineLine.dirProj_mkLine, Submodule.starProjection_eq_self_iff]
    exact Submodule.mem_span_singleton_self _
  rw [AffineLine.dist_def, AffineLine.toFootProj_def, AffineLine.toFootProj_def,
    Prod.dist_eq, max_lt_iff] at hm'
  obtain ⟨hfp, hdp⟩ := hm'
  rw [hfoot0, dist_zero_right] at hfp
  let p' := m'.footpoint
  have hp'_coord : ∀ i : Fin 3, |p' i| < 1 / 100 := fun i ↦ by
    have hle := PiLp.norm_apply_le p' i
    rw [Real.norm_eq_abs] at hle
    exact lt_of_le_of_lt hle hfp
  let u' := m'.dirProj barycenterNormalDir
  have hu'_dir : u' ∈ m'.toAffineSubspace.direction := Submodule.starProjection_apply_mem _ _
  have hu'_diff : ‖u' - barycenterNormalDir‖ < 1 / 100 := by
    calc ‖u' - barycenterNormalDir‖
        = ‖(m'.dirProj - barycenterNormalLine.dirProj) barycenterNormalDir‖ := by
          rw [sub_apply, hproj_dir]
      _ ≤ ‖m'.dirProj - barycenterNormalLine.dirProj‖ * ‖barycenterNormalDir‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = dist m'.dirProj barycenterNormalLine.dirProj := by
          rw [norm_barycenterNormalDir, mul_one, dist_eq_norm]
      _ < 1 / 100 := hdp
  have hu'_coord : ∀ i : Fin 3, |(u' - barycenterNormalDir) i| < 1 / 100 := fun i ↦ by
    have hle := PiLp.norm_apply_le (u' - barycenterNormalDir) i
    rw [Real.norm_eq_abs] at hle
    exact lt_of_le_of_lt hle hu'_diff
  have hu'0 : |u' 0| < 1 / 100 := by
    have h := hu'_coord 0; dsimp [barycenterNormalDir] at h; simpa using h
  have hu'1 : |u' 1| < 1 / 100 := by
    have h := hu'_coord 1; dsimp [barycenterNormalDir] at h; simpa using h
  have hu'2_gt : 99 / 100 < u' 2 := by
    have h := hu'_coord 2; dsimp [barycenterNormalDir] at h; linarith [(abs_lt.mp h).1]
  have hu'2_ne : u' 2 ≠ 0 := by linarith
  have hq_coord : ∀ (a : Fin 3) (i : Fin 3), |(q a - equilateralCenter a) i| ≤ 4 := fun a i ↦ by
    have hle := PiLp.norm_apply_le (q a - equilateralCenter a) i
    rw [Real.norm_eq_abs] at hle
    exact hle.trans (hq a)
  have hsqrt3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hsqrt3_lt : Real.sqrt 3 < (18 / 10 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  let X : Fin 3 → ℝ := fun a ↦ q a 0 - (q a 2 / u' 2) * u' 0
  let Y : Fin 3 → ℝ := fun a ↦ q a 1 - (q a 2 / u' 2) * u' 1
  let Px : ℝ := p' 0 - (p' 2 / u' 2) * u' 0
  let Py : ℝ := p' 1 - (p' 2 / u' 2) * u' 1
  have hPx : |Px| < 1 := by
    have hsh := abs_div_mul_lt (z := p' 2) (B := 1)
      (by linarith [hp'_coord 2]) hu'2_gt hu'0 (by norm_num)
    linarith [abs_sub (p' 0) ((p' 2 / u' 2) * u' 0), hp'_coord 0]
  have hPy : |Py| < 1 := by
    have hsh := abs_div_mul_lt (z := p' 2) (B := 1)
      (by linarith [hp'_coord 2]) hu'2_gt hu'1 (by norm_num)
    linarith [abs_sub (p' 1) ((p' 2 / u' 2) * u' 1), hp'_coord 1]
  have hXY_diff : ∀ a : Fin 3,
      |X a - equilateralCenter a 0| < 5 ∧ |Y a - equilateralCenter a 1| < 5 := fun a ↦ by
    have hqz : |q a 2| ≤ 4 := by
      have h := hq_coord a 2; simpa [equilateralCenter_z_eq_zero a] using h
    have hsh0 := abs_div_mul_lt (z := q a 2) (B := 4) hqz hu'2_gt hu'0 (by norm_num)
    have hsh1 := abs_div_mul_lt (z := q a 2) (B := 4) hqz hu'2_gt hu'1 (by norm_num)
    have hx_sub : X a - equilateralCenter a 0 =
        (q a - equilateralCenter a) 0 - (q a 2 / u' 2) * u' 0 := by dsimp [X]; ring
    have hy_sub : Y a - equilateralCenter a 1 =
        (q a - equilateralCenter a) 1 - (q a 2 / u' 2) * u' 1 := by dsimp [Y]; ring
    refine ⟨?_, ?_⟩
    · rw [hx_sub]
      linarith [abs_sub ((q a - equilateralCenter a) 0) ((q a 2 / u' 2) * u' 0), hq_coord a 0]
    · rw [hy_sub]
      linarith [abs_sub ((q a - equilateralCenter a) 1) ((q a 2 / u' 2) * u' 1), hq_coord a 1]
  have hX0 := abs_lt.mp (hXY_diff 0).1; dsimp [equilateralCenter] at hX0
  have hY0 := abs_lt.mp (hXY_diff 0).2; dsimp [equilateralCenter] at hY0
  have hX1 := abs_lt.mp (hXY_diff 1).1; dsimp [equilateralCenter] at hX1
  have hY1 := abs_lt.mp (hXY_diff 1).2; dsimp [equilateralCenter] at hY1
  have hX2 := abs_lt.mp (hXY_diff 2).1; dsimp [equilateralCenter] at hX2
  have hY2 := abs_lt.mp (hXY_diff 2).2; dsimp [equilateralCenter] at hY2
  obtain ⟨w, hw_nonneg, hw_sum, hX_comb, hY_comb⟩ :=
    exists_cramer_weights (X := X) (Y := Y) (Px := Px) (Py := Py)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by nlinarith, by nlinarith⟩
      ⟨by linarith, by linarith⟩ ⟨by nlinarith, by nlinarith⟩
      (abs_lt.mp hPx) (abs_lt.mp hPy)
  have hx_hull : (∑ a : Fin 3, w a • q a) ∈ convexHull ℝ (Set.range q) := by
    rw [← Finset.centerMass_eq_of_sum_1 Finset.univ q hw_sum]
    exact Finset.univ.centerMass_mem_convexHull (fun a _ ↦ hw_nonneg a)
      (by rw [hw_sum]; exact zero_lt_one) (fun a _ ↦ Set.mem_range_self a)
  have hx_m' : (∑ a : Fin 3, w a • q a) ∈ m' := by
    rw [lift_z_point_eq w q p' u' hu'2_ne hX_comb hY_comb]
    exact m'.add_mem_of_mem_direction m'.footpoint_mem
      (m'.toAffineSubspace.direction.smul_mem _ hu'_dir)
  exact ⟨∑ a : Fin 3, w a • q a, hx_m', hx_hull⟩

/-- Cube-neighborhood corollary of `exists_eta_barycenterNormalLine_intersects_convexHull`:
any line `m'` within `η` of `barycenterNormalLine` intersects `convexHull ℝ (Set.range q)`
whenever each `q a` lies in the `[-2, 2]³` cube centered at `equilateralCenter a`. -/
theorem exists_eta_barycenterNormalLine_intersects_convexHull_twoCube :
    ∃ η > 0, ∀ m' : AffineLine (EuclideanSpace ℝ (Fin 3)),
      dist m' barycenterNormalLine < η →
      ∀ q : Fin 3 → EuclideanSpace ℝ (Fin 3),
        (∀ (a : Fin 3) (i : Fin 3), |(q a - equilateralCenter a) i| ≤ 2) →
        ((m' : Set (EuclideanSpace ℝ (Fin 3))) ∩
          convexHull ℝ (Set.range q)).Nonempty := by
  obtain ⟨η, hη, hmain⟩ := exists_eta_barycenterNormalLine_intersects_convexHull
  refine ⟨η, hη, fun m' hm' q hq ↦ hmain m' hm' q fun a ↦ ?_⟩
  have hsq : ‖q a - equilateralCenter a‖ ^ 2 ≤ 4 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 := hq a 0; have h1 := hq a 1; have h2 := hq a 2
    dsimp at h0 h1 h2 ⊢
    nlinarith [abs_nonneg (q a 0 - equilateralCenter a 0),
      abs_nonneg (q a 1 - equilateralCenter a 1),
      abs_nonneg (q a 2 - equilateralCenter a 2)]
  nlinarith [norm_nonneg (q a - equilateralCenter a)]

end EquilateralCenters

end Papers.arxiv_2202_02719
