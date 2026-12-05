module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Singularities
   of Fitzpatrick and convex functions", arXiv:2212.09954, https://arxiv.org/abs/2212.09954.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_09954.Defs
public import Papers.arxiv_2212_09954.FitzpatrickDefs

import PaperLib.Analysis.Convex.ClusterSubdiff
import Papers.arxiv_2212_09954.ConvexSingularities
import Papers.arxiv_2212_09954.Parametrization
import Papers.arxiv_2212_09954.PseudoEuclideanForms
import Papers.arxiv_2212_09954.SaddleAndEnvelope
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Singular Points of Fitzpatrick Projections in Pseudo-Euclidean Spaces

Formalization of Section 4 (part 1) of Kramkov and Sîrbu, *Singularities of Fitzpatrick and
convex functions* (`arXiv:2212.09954`):

1. Convexity, lower semicontinuity, Fenchel duality, gradient range, and
   projection-subdifferential characterization of the pseudo-Euclidean Fitzpatrick function
   (`lem:6`).
2. Congruence between `S`-normals and Euclidean normals on `S`-images, and `S`-normal
   characterization of `c-c` surfaces (`lem:7`).
3. Repaired `c-c` surface coverings of coordinate singular sets of `\overline{∂}^S ψ_G`, `P_G`,
   `posCoordSingSet`, and `barZeroCoordSingSet` (`th:3`, `th:4`, `th:5`).
4. Explicit Case-1 counterexamples refuting the literal statements of `th:3`–`th:5` when the
   covering difference sets are not constrained to have two distinct `j`-th coordinates on `G`.

## Main declarations

* `fitzpatrickS_convex_lsc_ne_bot`, `fitzpatrickS_eq_on_monotone`,
  `fenchelConjugate_fitzpatrickS_eq_on_monotone`, `fitzpatrickS_eq_envelopeFun`,
  `rangeGrad_fitzpatrickS_subset`, `sProj_eq_sSubdiff_inter`, `lemma_6`: Fitzpatrick duality and
  projection-subdifferential identity (`lem:6`).
* `isSRegularNormal_iff_isRegularNormal_image`, `isSNormal_iff_isNormal_image`,
  `ccSurfaceFamily_iff_forall_isSNormal`: `S`-normal characterization (`lem:7`).
* `sSubdiff_fitzpatrickS_eq_subdifferential`,
  `sClarkeSubdiff_fitzpatrickS_eq_clarkeConvexSubdiff`, `sProj_eq_subdifferential_inter`,
  `sClarkeSubdiff_coordSingSet_subset_sProj`, `theorem_3_empty_of_const_coord`,
  `theorem_3_repaired`: repaired `th:3`.
* `theorem_4_empty_of_no_pos_pair`, `theorem_4_repaired_unconditional`, `theorem_4_repaired`,
  `theorem_5_empty_of_no_iso_pair`, `theorem_5_repaired_unconditional`, `theorem_5_repaired`:
  repaired `th:4` and `th:5`.
* `canonLine_witness_valid`, `literal_th3_false`, `literal_th4_false`, `literal_th5_false`:
  non-vacuous Case-1 counterexamples to literal `th:3`–`th:5`.

## Source correspondence

Corresponds to `lem:6`, `lem:7`, `th:3`, `th:4`, and `th:5` (`main.tex` lines 1109–1402) of
`arXiv:2212.09954`.

## Formalization Notes

The literal statements of `th:3`, `th:4`, and `th:5` omit the hypothesis that `G` takes at least
two distinct values in the `j`-th coordinate (`∃ y ∈ G, ∃ z ∈ G, y j ≠ z j` in `th:3`, with
positive/isotropic pair conditions in `th:4` and `th:5`), without which `C_n ⊆ G - G` with
`y^j > 0` forces `C_n = ∅` and `ℋ^j_{θ^j(C_n)} = ∅`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2212_09954

open Filter MeasureTheory Metric Set TauCeti Topology
open scoped InnerProductSpace Pointwise

public section

/-! ### Private linear-algebra and symmetry helpers -/

private lemma toEuclideanLin_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (A * B) x =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_inv_apply {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hDet : IsUnit S.det) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ x) = x := by
  rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv S hDet, toEuclideanLin_one_apply]

private lemma inv_toEuclideanLin_apply {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hDet : IsUnit S.det) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S x) = x := by
  rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul S hDet, toEuclideanLin_one_apply]

private lemma isSymm_inv_of_isSymm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : S.IsSymm) : S⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSymm.eq]

private lemma inner_toEuclideanLin_symm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : S.IsSymm) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin S u, v⟫_ℝ = ⟪u, Matrix.toEuclideanLin S v⟫_ℝ :=
  calc ⟪Matrix.toEuclideanLin S u, v⟫_ℝ
      = ⟪v, Matrix.toEuclideanLin S u⟫_ℝ := real_inner_comm _ _
    _ = sProd S v u := (sProd_def S v u).symm
    _ = sProd S u v := sProd_comm hSymm v u
    _ = ⟪u, Matrix.toEuclideanLin S v⟫_ℝ := sProd_def S u v

private lemma sProd_inv_right {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hDet : IsUnit S.det) (x y : EuclideanSpace ℝ (Fin d)) :
    sProd S x (Matrix.toEuclideanLin S⁻¹ y) = ⟪x, y⟫_ℝ := by
  rw [sProd_def, toEuclideanLin_inv_apply hDet]

private lemma sProd_inv_left {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : S.IsSymm) (hDet : IsUnit S.det) (x y : EuclideanSpace ℝ (Fin d)) :
    sProd S (Matrix.toEuclideanLin S⁻¹ x) y = ⟪x, y⟫_ℝ := by
  rw [sProd_comm hSymm, sProd_inv_right hDet, real_inner_comm]

private noncomputable def sLinearEquiv {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hDet : IsUnit S.det) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := Matrix.toEuclideanLin S
  invFun := Matrix.toEuclideanLin S⁻¹
  left_inv := inv_toEuclideanLin_apply hDet
  right_inv := toEuclideanLin_inv_apply hDet
  map_add' := map_add (Matrix.toEuclideanLin S)
  map_smul' := map_smul (Matrix.toEuclideanLin S)
  continuous_toFun := LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin S)
  continuous_invFun := LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin S⁻¹)

/-! ### Fitzpatrick duality and projection characterization (`lem:6`) -/

/-- For any matrix `S` and nonempty set `G`, the pseudo-Euclidean Fitzpatrick function
`fitzpatrickS S G` has a convex epigraph, is lower semicontinuous, and never attains `⊥`. -/
theorem fitzpatrickS_convex_lsc_ne_bot {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : G.Nonempty) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | fitzpatrickS S G p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous (fitzpatrickS S G) ∧ ∀ x, fitzpatrickS S G x ≠ ⊥ := by
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ |
      fitzpatrickS S G p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb hab
    change fitzpatrickS S G (a • p.1 + b • q.1) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
    rw [fitzpatrickS_def]
    refine iSup₂_le fun y hy ↦ ?_
    have hp_val : fitzpatrickS S G p.1 ≤ (p.2 : EReal) := hp
    have hq_val : fitzpatrickS S G q.1 ≤ (q.2 : EReal) := hq
    rw [fitzpatrickS_def] at hp_val hq_val
    have hp_y : ((sProd S p.1 y - (1 / 2 : ℝ) * sProd S y y : ℝ) : EReal) ≤ (p.2 : EReal) :=
      (le_iSup₂ (f := fun z _ ↦ ((sProd S p.1 z - (1 / 2 : ℝ) * sProd S z z : ℝ) : EReal))
        y hy).trans hp_val
    have hq_y : ((sProd S q.1 y - (1 / 2 : ℝ) * sProd S y y : ℝ) : EReal) ≤ (q.2 : EReal) :=
      (le_iSup₂ (f := fun z _ ↦ ((sProd S q.1 z - (1 / 2 : ℝ) * sProd S z z : ℝ) : EReal))
        y hy).trans hq_val
    rw [EReal.coe_le_coe_iff] at hp_y hq_y ⊢
    rw [sProd_add_left, sProd_smul_left, sProd_smul_left]
    have hsplit : (1 / 2 : ℝ) * sProd S y y =
        a * ((1 / 2 : ℝ) * sProd S y y) + b * ((1 / 2 : ℝ) * sProd S y y) := by
      rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hp_y ha, mul_le_mul_of_nonneg_left hq_y hb]
  have hlsc : LowerSemicontinuous (fitzpatrickS S G) := by
    have heq : fitzpatrickS S G = fun x ↦ ⨆ y : G,
        ((sProd S x y.1 - (1 / 2 : ℝ) * sProd S y.1 y.1 : ℝ) : EReal) := by
      ext x
      rw [fitzpatrickS_def, iSup_subtype']
    rw [heq]
    refine lowerSemicontinuous_iSup fun y ↦ ?_
    refine (EReal.continuous_coe_iff.mpr ?_).lowerSemicontinuous
    simp_rw [sProd_def]
    exact (continuous_id.inner continuous_const).sub continuous_const
  have hbot : ∀ x, fitzpatrickS S G x ≠ ⊥ := fun x ↦ by
    obtain ⟨y₀, hy₀⟩ := hG
    have hle : ((sProd S x y₀ - (1 / 2 : ℝ) * sProd S y₀ y₀ : ℝ) : EReal) ≤
        fitzpatrickS S G x := by
      rw [fitzpatrickS_def]
      exact le_iSup₂ (f := fun z _ ↦
        ((sProd S x z - (1 / 2 : ℝ) * sProd S z z : ℝ) : EReal)) y₀ hy₀
    exact ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hle)
  exact ⟨hconv, hlsc, hbot⟩

/-- On an `S`-monotone set `G` with `S` symmetric, `fitzpatrickS S G x = (1 / 2) * S(x, x)`
for all `x ∈ G`. -/
theorem fitzpatrickS_eq_on_monotone {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : S.IsSymm) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hMono : ∀ x ∈ G, ∀ y ∈ G, 0 ≤ sProd S (x - y) (x - y))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    fitzpatrickS S G x = (((1 / 2 : ℝ) * sProd S x x : ℝ) : EReal) := by
  rw [fitzpatrickS_def]
  refine le_antisymm (iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
  · have hid := sProd_sub_self_eq hSymm x y
    linarith [hMono x hx y hy]
  · refine le_trans ?_ (le_iSup₂ (f := fun y _ ↦
      ((sProd S x y - (1 / 2 : ℝ) * sProd S y y : ℝ) : EReal)) x hx)
    rw [EReal.coe_le_coe_iff]
    linarith

/-- On an `S`-monotone set `G` with `S` symmetric and invertible, the Fenchel conjugate of
`fitzpatrickS S G` satisfies `(fitzpatrickS S G)^*(S x) = (1 / 2) * S(x, x)` for all `x ∈ G`. -/
theorem fenchelConjugate_fitzpatrickS_eq_on_monotone {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : S.IsSymm) (hDet : IsUnit S.det) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hMono : ∀ x ∈ G, ∀ y ∈ G, 0 ≤ sProd S (x - y) (x - y))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    fenchelConjugate (innerₗ _) (fitzpatrickS S G) (Matrix.toEuclideanLin S x) =
      (((1 / 2 : ℝ) * sProd S x x : ℝ) : EReal) := by
  classical
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin S
  let Tinv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin S⁻¹
  let g : EuclideanSpace ℝ (Fin d) → EReal := fun z ↦
    if z ∈ T '' G then (((1 / 2 : ℝ) * sProd S (Tinv z) (Tinv z) : ℝ) : EReal) else ⊤
  have hfitz_eq : fitzpatrickS S G = fenchelConjugate (innerₗ _) g := by
    ext u
    rw [fitzpatrickS_def, fenchelConjugate_apply]
    refine le_antisymm (iSup₂_le fun y hy ↦ ?_) (iSup_le fun z ↦ ?_)
    · have hz_mem : T y ∈ T '' G := Set.mem_image_of_mem T hy
      have hle := le_iSup (fun w ↦ (innerₗ _ w u : EReal) - g w) (T y)
      have hg_val : g (T y) = (((1 / 2 : ℝ) * sProd S y y : ℝ) : EReal) := by
        simp only [g, hz_mem, ↓reduceIte, Tinv, T, inv_toEuclideanLin_apply hDet]
      have hinn : innerₗ _ (T y) u = sProd S u y := by
        rw [innerₗ_apply_apply, real_inner_comm, sProd_def]
      rwa [hg_val, hinn, ← EReal.coe_sub] at hle
    · by_cases hz : z ∈ T '' G
      · obtain ⟨y, hy, rfl⟩ := hz
        have hle := le_iSup₂ (f := fun w _ ↦
          ((sProd S u w - (1 / 2 : ℝ) * sProd S w w : ℝ) : EReal)) y hy
        have hg_val : g (T y) = (((1 / 2 : ℝ) * sProd S y y : ℝ) : EReal) := by
          simp only [g, Set.mem_image_of_mem T hy, ↓reduceIte, Tinv, T,
            inv_toEuclideanLin_apply hDet]
        have hinn : innerₗ _ (T y) u = sProd S u y := by
          rw [innerₗ_apply_apply, real_inner_comm, sProd_def]
        rwa [hg_val, hinn, ← EReal.coe_sub]
      · dsimp only [g]
        simp only [hz, ↓reduceIte, EReal.sub_top]
        exact bot_le
  have hupp : fenchelConjugate (innerₗ _) (fitzpatrickS S G) (T x) ≤
      (((1 / 2 : ℝ) * sProd S x x : ℝ) : EReal) := by
    have hflip : (innerₗ (EuclideanSpace ℝ (Fin d))).flip = innerₗ _ := by
      ext a b
      simp [innerₗ_apply_apply]
    have hbiconj :=
      fenchelConjugate_flip_fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (Fin d))) g
    rw [hflip, ← hfitz_eq] at hbiconj
    have hx_le := hbiconj (T x)
    have hg_x : g (T x) = (((1 / 2 : ℝ) * sProd S x x : ℝ) : EReal) := by
      dsimp only [g]
      simp only [Set.mem_image_of_mem T hx, ↓reduceIte, Tinv, T, inv_toEuclideanLin_apply hDet]
    exact hx_le.trans_eq hg_x
  have hlow : (((1 / 2 : ℝ) * sProd S x x : ℝ) : EReal) ≤
      fenchelConjugate (innerₗ _) (fitzpatrickS S G) (T x) := by
    have hsub := sub_le_fenchelConjugate (innerₗ _) (fitzpatrickS S G) x (T x)
    rw [innerₗ_apply_apply, fitzpatrickS_eq_on_monotone hSymm hMono hx, ← sProd_def,
      ← EReal.coe_sub] at hsub
    have hhalf : sProd S x x - (1 / 2 : ℝ) * sProd S x x = (1 / 2 : ℝ) * sProd S x x := by ring
    rwa [hhalf] at hsub
  exact le_antisymm hupp hlow

/-- The Fitzpatrick function `fitzpatrickS S G` coincides everywhere with the compact/closed
envelope `envelopeFun (fitzpatrickS S G) (Matrix.toEuclideanLin S '' G)`. -/
theorem fitzpatrickS_eq_envelopeFun {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : S.IsSymm) (hDet : IsUnit S.det) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hMono : ∀ x ∈ G, ∀ y ∈ G, 0 ≤ sProd S (x - y) (x - y))
    (x : EuclideanSpace ℝ (Fin d)) :
    fitzpatrickS S G x = envelopeFun (fitzpatrickS S G) (Matrix.toEuclideanLin S '' G) x := by
  rw [fitzpatrickS_def, envelopeFun_apply]
  refine le_antisymm (iSup₂_le fun y hy ↦ ?_) (iSup₂_le fun z hz ↦ ?_)
  · have hle := le_iSup₂ (f := fun w _ ↦
      ((⟪x, w⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ _) (fitzpatrickS S G) w)
      (Matrix.toEuclideanLin S y) (Set.mem_image_of_mem _ hy)
    rw [fenchelConjugate_fitzpatrickS_eq_on_monotone hSymm hDet hMono hy, ← sProd_def,
      ← EReal.coe_sub] at hle
    exact hle
  · obtain ⟨y, hy, rfl⟩ := hz
    have hle := le_iSup₂ (f := fun w _ ↦
      ((sProd S x w - (1 / 2 : ℝ) * sProd S w w : ℝ) : EReal)) y hy
    rw [fenchelConjugate_fitzpatrickS_eq_on_monotone hSymm hDet hMono hy, ← sProd_def,
      ← EReal.coe_sub]
    exact hle

/-- Range-of-gradient inclusion for `fitzpatrickS S G` when `interior (dom ψ_G)` is nonempty:
`rangeGrad (fitzpatrickS S G) ⊆ S '' G` and `S⁻¹ '' rangeGrad (fitzpatrickS S G) ⊆ G`. -/
theorem rangeGrad_fitzpatrickS_subset {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix d m S) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsSMonotoneSet S G) (hne : (interior {x | fitzpatrickS S G x ≠ ⊤}).Nonempty) :
    (fun x ↦ Matrix.toEuclideanLin S⁻¹ (gradient (fun z ↦ (fitzpatrickS S G z).toReal) x)) ''
        domGrad (fitzpatrickS S G) ⊆ G ∧
      rangeGrad (fitzpatrickS S G) ⊆ Matrix.toEuclideanLin S '' G := by
  obtain ⟨hSymm, hDet, _⟩ := (isPseudoEuclideanMatrix_def d m S).mp hS
  obtain ⟨hG_closed, hG_ne, hG_mono⟩ := (isSMonotoneSet_def S G).mp hG
  obtain ⟨hconv, hlsc, hbot⟩ := fitzpatrickS_convex_lsc_ne_bot S hG_ne
  have himg_closed : IsClosed (Matrix.toEuclideanLin S '' G) :=
    (sLinearEquiv hDet).toHomeomorph.isClosed_image.mpr hG_closed
  have henv : ∀ x ∈ closure {z | fitzpatrickS S G z ≠ ⊤},
      envelopeFun (fitzpatrickS S G) (Matrix.toEuclideanLin S '' G) x = fitzpatrickS S G x :=
    fun x _ ↦ (fitzpatrickS_eq_envelopeFun hSymm hDet hG_mono x).symm
  have hrange : rangeGrad (fitzpatrickS S G) ⊆ Matrix.toEuclideanLin S '' G :=
    (envelopeFun_eq_on_closure_iff_rangeGrad_subset hconv hlsc hbot hne himg_closed).mp henv
  refine ⟨?_, hrange⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hy_eq⟩ := hrange (mem_rangeGrad_iff.mpr ⟨x, hx, rfl⟩)
  dsimp only
  rw [← hy_eq, inv_toEuclideanLin_apply hDet]
  exact hy

/-- Projection-subdifferential identity `P_G(x) = ∂^S ψ_G(x) ∩ G` for all `x : ℝ^d`, holding
even without assuming `interior (dom ψ_G)` is nonempty. -/
theorem sProj_eq_sSubdiff_inter {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : S.IsSymm) (hDet : IsUnit S.det) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hMono : ∀ x ∈ G, ∀ y ∈ G, 0 ≤ sProd S (x - y) (x - y))
    (x : EuclideanSpace ℝ (Fin d)) :
    sProj S G x = sSubdiff S (fitzpatrickS S G) x ∩ G := by
  ext y
  rw [mem_sProj_iff, Set.mem_inter_iff, mem_sSubdiff_iff, and_comm (a := y ∈ G)]
  refine and_congr_left fun hy ↦ ?_
  have hconj := fenchelConjugate_fitzpatrickS_eq_on_monotone hSymm hDet hMono hy
  have hbot : fitzpatrickS S G x ≠ ⊥ := by
    have hG_ne : G.Nonempty := ⟨y, hy⟩
    exact (fitzpatrickS_convex_lsc_ne_bot S hG_ne).2.2 x
  have hle_y : ((sProd S x y - (1 / 2 : ℝ) * sProd S y y : ℝ) : EReal) ≤ fitzpatrickS S G x := by
    rw [fitzpatrickS_def]
    exact le_iSup₂ (f := fun z _ ↦
      ((sProd S x z - (1 / 2 : ℝ) * sProd S z z : ℝ) : EReal)) y hy
  constructor
  · intro hmin
    have hupp : fitzpatrickS S G x ≤ ((sProd S x y - (1 / 2 : ℝ) * sProd S y y : ℝ) : EReal) := by
      rw [fitzpatrickS_def]
      refine iSup₂_le fun z hz ↦ EReal.coe_le_coe_iff.mpr ?_
      have h1 := sProd_sub_self_eq hSymm x y
      have h2 := sProd_sub_self_eq hSymm x z
      have hmz := hmin z hz
      linarith
    have hval : fitzpatrickS S G x = ((sProd S x y - (1 / 2 : ℝ) * sProd S y y : ℝ) : EReal) :=
      le_antisymm hupp hle_y
    rw [mem_subdifferential_iff_add_fenchelConjugate_eq, hval, hconj, ← EReal.coe_add,
      innerₗ_apply_apply, ← sProd_def, EReal.coe_eq_coe_iff]
    ring
  · intro hsub z hz
    rw [mem_subdifferential_iff_add_fenchelConjugate_eq, hconj, innerₗ_apply_apply, ← sProd_def]
      at hsub
    have htop : fitzpatrickS S G x ≠ ⊤ := by
      intro hxt
      rw [hxt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hsub
      exact EReal.coe_ne_top _ hsub.symm
    have hreal : (fitzpatrickS S G x).toReal + (1 / 2 : ℝ) * sProd S y y = sProd S x y := by
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hsub
      exact hsub
    have hz_le :
        ((sProd S x z - (1 / 2 : ℝ) * sProd S z z : ℝ) : EReal) ≤ fitzpatrickS S G x := by
      rw [fitzpatrickS_def]
      exact le_iSup₂ (f := fun w _ ↦
        ((sProd S x w - (1 / 2 : ℝ) * sProd S w w : ℝ) : EReal)) z hz
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hz_le
    have h1 := sProd_sub_self_eq hSymm x y
    have h2 := sProd_sub_self_eq hSymm x z
    linarith

/-- Bundled properties of the pseudo-Euclidean Fitzpatrick function `fitzpatrickS S G` when
`interior (dom ψ_G)` is nonempty: gradient range in `S '' G`, coinciding effective domains of
`P_G`, `∂^S ψ_G`, and `\overline{∂}^S ψ_G`, Fenchel self-duality on `G`, and
`P_G(x) = ∂^S ψ_G(x) ∩ G`. -/
theorem lemma_6 {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix d m S) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsSMonotoneSet S G)
    (hne : (interior {x | fitzpatrickS S G x ≠ ⊤}).Nonempty) :
    ((fun x ↦ Matrix.toEuclideanLin S⁻¹ (gradient (fun z ↦ (fitzpatrickS S G z).toReal) x)) ''
        domGrad (fitzpatrickS S G) ⊆ G ∧
      rangeGrad (fitzpatrickS S G) ⊆ Matrix.toEuclideanLin S '' G) ∧
    (multivaluedDom (sProj S G) = multivaluedDom (sSubdiff S (fitzpatrickS S G)) ∧
      multivaluedDom (sSubdiff S (fitzpatrickS S G)) =
        multivaluedDom (sClarkeSubdiff S (fitzpatrickS S G))) ∧
    (∀ x ∈ G, fitzpatrickS S G x =
        fenchelConjugate (innerₗ _) (fitzpatrickS S G) (Matrix.toEuclideanLin S x) ∧
      fenchelConjugate (innerₗ _) (fitzpatrickS S G) (Matrix.toEuclideanLin S x) =
        (((1 / 2 : ℝ) * sProd S x x : ℝ) : EReal)) ∧
    (∀ x, sProj S G x = sSubdiff S (fitzpatrickS S G) x ∩ G) := by
  obtain ⟨hSymm, hDet, _⟩ := (isPseudoEuclideanMatrix_def d m S).mp hS
  obtain ⟨hG_closed, hG_ne, hG_mono⟩ := (isSMonotoneSet_def S G).mp hG
  obtain ⟨hconv, hlsc, hbot⟩ := fitzpatrickS_convex_lsc_ne_bot S hG_ne
  have hrange := rangeGrad_fitzpatrickS_subset hS hG hne
  have hproj_eq := sProj_eq_sSubdiff_inter hSymm hDet hG_mono
  have hdom_sub_clarke :
      multivaluedDom (sSubdiff S (fitzpatrickS S G)) =
        multivaluedDom (sClarkeSubdiff S (fitzpatrickS S G)) := by
    have hdom_eq := multivaluedDom_clarkeConvexSubdiff_eq hconv hlsc hbot hne
    ext x
    simp only [mem_multivaluedDom_iff, Set.Nonempty, mem_sSubdiff_iff, mem_sClarkeSubdiff_iff]
    constructor
    · rintro ⟨y, hy⟩
      have hne_c : (clarkeConvexSubdiff (fitzpatrickS S G) x).Nonempty := by
        have h : x ∈ multivaluedDom (subdifferential (innerₗ _) (fitzpatrickS S G)) :=
          mem_multivaluedDom_iff.mpr ⟨Matrix.toEuclideanLin S y, hy⟩
        rw [← hdom_eq] at h
        exact mem_multivaluedDom_iff.mp h
      obtain ⟨w, hw⟩ := hne_c
      exact ⟨Matrix.toEuclideanLin S⁻¹ w, by rwa [toEuclideanLin_inv_apply hDet]⟩
    · rintro ⟨y, hy⟩
      have hne_s : (subdifferential (innerₗ _) (fitzpatrickS S G) x).Nonempty := by
        have h : x ∈ multivaluedDom (clarkeConvexSubdiff (fitzpatrickS S G)) :=
          mem_multivaluedDom_iff.mpr ⟨Matrix.toEuclideanLin S y, hy⟩
        rw [hdom_eq] at h
        exact mem_multivaluedDom_iff.mp h
      obtain ⟨w, hw⟩ := hne_s
      exact ⟨Matrix.toEuclideanLin S⁻¹ w, by rwa [toEuclideanLin_inv_apply hDet]⟩
  have hdom_proj_sub :
      multivaluedDom (sProj S G) = multivaluedDom (sSubdiff S (fitzpatrickS S G)) := by
    have himg_closed : IsClosed (Matrix.toEuclideanLin S '' G) :=
      (sLinearEquiv hDet).toHomeomorph.isClosed_image.mpr hG_closed
    ext x
    simp only [mem_multivaluedDom_iff]
    constructor
    · intro hne_p
      rw [hproj_eq x] at hne_p
      exact hne_p.mono Set.inter_subset_left
    · rintro ⟨y, hy⟩
      have hsub_ne : (subdifferential (innerₗ _) (fitzpatrickS S G) x).Nonempty :=
        ⟨Matrix.toEuclideanLin S y, (mem_sSubdiff_iff).mp hy⟩
      have hgrad_ne :=
        ConvexAnalysis.nonempty_gradClusterSet_of_nonempty_subdifferential hconv hbot hne hsub_ne
      have hinter_ne : (subdifferential (innerₗ _) (fitzpatrickS S G) x ∩
          (Matrix.toEuclideanLin S '' G)).Nonempty :=
        hgrad_ne.mono
          (gradClusterSet_subset_subdifferential_inter hconv hlsc hbot himg_closed hrange.2 x)
      obtain ⟨w, hw_sub, z, hzG, rfl⟩ := hinter_ne
      refine ⟨z, ?_⟩
      rw [hproj_eq x]
      exact ⟨(mem_sSubdiff_iff).mpr hw_sub, hzG⟩
  refine ⟨hrange, ⟨hdom_proj_sub, hdom_sub_clarke⟩, fun x hx ↦ ?_, hproj_eq⟩
  have h1 := fitzpatrickS_eq_on_monotone hSymm hG_mono hx
  have h2 := fenchelConjugate_fitzpatrickS_eq_on_monotone hSymm hDet hG_mono hx
  exact ⟨h1.trans h2.symm, h2⟩

/-! ### `S`-normal characterization of `c-c` surfaces (`lem:7`) -/

/-- For a symmetric invertible matrix `S`, `w` is an `S`-regular normal to `H` at `z` if and
only if `w` is a Euclidean regular normal to `S '' H` at `S z`. -/
theorem isSRegularNormal_iff_isRegularNormal_image {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : S.IsSymm) (hDet : IsUnit S.det) (H : Set (EuclideanSpace ℝ (Fin d)))
    (z w : EuclideanSpace ℝ (Fin d)) :
    IsSRegularNormal S H z w ↔
      IsRegularNormal (Matrix.toEuclideanLin S '' H) (Matrix.toEuclideanLin S z) w := by
  let e := sLinearEquiv hDet
  have he_app : ∀ u, e u = Matrix.toEuclideanLin S u := fun _ ↦ rfl
  have he_symm_app : ∀ u, e.symm u = Matrix.toEuclideanLin S⁻¹ u := fun _ ↦ rfl
  rw [isSRegularNormal_def, isRegularNormal_iff, isRegularNormal_iff]
  have hmem : z ∈ H ↔ Matrix.toEuclideanLin S z ∈ Matrix.toEuclideanLin S '' H :=
    ⟨Set.mem_image_of_mem _, fun ⟨y, hy, hyz⟩ ↦ (e.injective hyz) ▸ hy⟩
  refine and_congr hmem ?_
  have htend_fwd : Tendsto e (𝓝[H] z)
      (𝓝[Matrix.toEuclideanLin S '' H] (Matrix.toEuclideanLin S z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(e.continuous.tendsto z).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun y hy ↦ Set.mem_image_of_mem _ hy⟩
  have htend_bwd : Tendsto e.symm
      (𝓝[Matrix.toEuclideanLin S '' H] (Matrix.toEuclideanLin S z)) (𝓝[H] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Tendsto e.symm (𝓝 (Matrix.toEuclideanLin S z)) (𝓝 z) := by
        simpa [← he_app z] using e.symm.continuous.tendsto (e z)
      exact hcont.mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall ?_
      rintro _ ⟨y, hy, rfl⟩
      simpa [he_symm_app, inv_toEuclideanLin_apply hDet] using hy
  have hinner : ∀ y, ⟪Matrix.toEuclideanLin S w, y - z⟫_ℝ =
      ⟪w, Matrix.toEuclideanLin S y - Matrix.toEuclideanLin S z⟫_ℝ := fun y ↦ by
    rw [inner_toEuclideanLin_symm hSymm, map_sub]
  constructor
  · intro h ε hε
    let c : ℝ := ‖e.symm.toContinuousLinearMap‖ + 1
    have hc : 0 < c := by positivity
    filter_upwards [htend_bwd.eventually (h (ε / c) (div_pos hε hc)),
      self_mem_nhdsWithin (s := Matrix.toEuclideanLin S '' H)] with y' hy' hy'_img
    obtain ⟨y, hyH, rfl⟩ := hy'_img
    have hnorm : ‖y - z‖ ≤ c * ‖Matrix.toEuclideanLin S y - Matrix.toEuclideanLin S z‖ := by
      have hsub : y - z = e.symm (Matrix.toEuclideanLin S y - Matrix.toEuclideanLin S z) := by
        rw [he_symm_app, map_sub, inv_toEuclideanLin_apply hDet, inv_toEuclideanLin_apply hDet]
      calc ‖y - z‖
          = ‖e.symm (Matrix.toEuclideanLin S y - Matrix.toEuclideanLin S z)‖ := by rw [hsub]
        _ ≤ ‖e.symm.toContinuousLinearMap‖ *
              ‖Matrix.toEuclideanLin S y - Matrix.toEuclideanLin S z‖ :=
            e.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ c * ‖Matrix.toEuclideanLin S y - Matrix.toEuclideanLin S z‖ := by
            gcongr; exact le_add_of_le_of_nonneg le_rfl zero_le_one
    have hy'' : ⟪Matrix.toEuclideanLin S w, y - z⟫_ℝ ≤ (ε / c) * ‖y - z‖ := by
      simpa [he_symm_app, inv_toEuclideanLin_apply hDet] using hy'
    rw [hinner y] at hy''
    calc ⟪w, Matrix.toEuclideanLin S y - Matrix.toEuclideanLin S z⟫_ℝ
        ≤ (ε / c) * ‖y - z‖ := hy''
      _ ≤ (ε / c) * (c * ‖Matrix.toEuclideanLin S y - Matrix.toEuclideanLin S z‖) :=
          mul_le_mul_of_nonneg_left hnorm (div_pos hε hc).le
      _ = ε * ‖Matrix.toEuclideanLin S y - Matrix.toEuclideanLin S z‖ := by
          field_simp [hc.ne']
  · intro h ε hε
    let c : ℝ := ‖e.toContinuousLinearMap‖ + 1
    have hc : 0 < c := by positivity
    filter_upwards [htend_fwd.eventually (h (ε / c) (div_pos hε hc))] with y hy
    have hnorm : ‖Matrix.toEuclideanLin S y - Matrix.toEuclideanLin S z‖ ≤ c * ‖y - z‖ := by
      have hsub : Matrix.toEuclideanLin S y - Matrix.toEuclideanLin S z = e (y - z) := by
        rw [he_app, map_sub]
      calc ‖Matrix.toEuclideanLin S y - Matrix.toEuclideanLin S z‖
          = ‖e (y - z)‖ := by rw [hsub]
        _ ≤ ‖e.toContinuousLinearMap‖ * ‖y - z‖ := e.toContinuousLinearMap.le_opNorm _
        _ ≤ c * ‖y - z‖ := by gcongr; exact le_add_of_le_of_nonneg le_rfl zero_le_one
    have hy' : ⟪w, Matrix.toEuclideanLin S y - Matrix.toEuclideanLin S z⟫_ℝ ≤
        (ε / c) * ‖Matrix.toEuclideanLin S y - Matrix.toEuclideanLin S z‖ := by
      simpa [he_app] using hy
    rw [hinner y]
    calc ⟪w, Matrix.toEuclideanLin S y - Matrix.toEuclideanLin S z⟫_ℝ
        ≤ (ε / c) * ‖Matrix.toEuclideanLin S y - Matrix.toEuclideanLin S z‖ := hy'
      _ ≤ (ε / c) * (c * ‖y - z‖) := mul_le_mul_of_nonneg_left hnorm (div_pos hε hc).le
      _ = ε * ‖y - z‖ := by field_simp [hc.ne']

/-- For a symmetric invertible matrix `S`, `w` is an `S`-normal to `H` at `z` if and only if
`w` is a Euclidean limiting normal to `S '' H` at `S z`. -/
theorem isSNormal_iff_isNormal_image {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : S.IsSymm) (hDet : IsUnit S.det) (H : Set (EuclideanSpace ℝ (Fin d)))
    (z w : EuclideanSpace ℝ (Fin d)) :
    IsSNormal S H z w ↔
      IsNormal (Matrix.toEuclideanLin S '' H) (Matrix.toEuclideanLin S z) w := by
  let e := sLinearEquiv hDet
  have he_app : ∀ u, e u = Matrix.toEuclideanLin S u := fun _ ↦ rfl
  have he_symm_app : ∀ u, e.symm u = Matrix.toEuclideanLin S⁻¹ u := fun _ ↦ rfl
  rw [isSNormal_def, isNormal_iff, isNormal_iff]
  constructor
  · rintro ⟨u, wSeq, hreg, hu, hw⟩
    refine ⟨fun k ↦ e (u k), fun k ↦ e.symm (wSeq k), fun k ↦ ?_, ?_, ?_⟩
    · have hk : IsSRegularNormal S H (u k) (e.symm (wSeq k)) := by
        rw [isSRegularNormal_def, he_symm_app, toEuclideanLin_inv_apply hDet]
        exact hreg k
      exact (isSRegularNormal_iff_isRegularNormal_image hSymm hDet H (u k) _).mp hk
    · exact (e.continuous.tendsto z).comp hu
    · have hw' : Tendsto e.symm (𝓝 (Matrix.toEuclideanLin S w)) (𝓝 w) := by
        simpa [← he_app w] using e.symm.continuous.tendsto (e w)
      exact hw'.comp hw
  · rintro ⟨u', wSeq', hreg, hu', hw'⟩
    refine ⟨fun k ↦ e.symm (u' k), fun k ↦ e (wSeq' k), fun k ↦ ?_, ?_, ?_⟩
    · have hk : IsSRegularNormal S H (e.symm (u' k)) (wSeq' k) :=
        (isSRegularNormal_iff_isRegularNormal_image hSymm hDet H
          (e.symm (u' k)) (wSeq' k)).mpr (by
            simpa [he_symm_app, toEuclideanLin_inv_apply hDet] using hreg k)
      exact (isSRegularNormal_def _ _ _ _).mp hk
    · have hu : Tendsto e.symm (𝓝 (Matrix.toEuclideanLin S z)) (𝓝 z) := by
        simpa [← he_app z] using e.symm.continuous.tendsto (e z)
      exact hu.comp hu'
    · exact (e.continuous.tendsto w).comp hw'

/-- For a pseudo-Euclidean matrix `S` and `C ∈ normalizedCompactClass j`, a difference-of-convex
function `h` belongs to `ccSurfaceFamily j C` if and only if every point of `{x | h (S x) = 0}`
admits an `S`-normal vector `w ∈ C`. -/
theorem ccSurfaceFamily_iff_forall_isSNormal {n m : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : IsPseudoEuclideanMatrix (n + 1) m S)
    (j : Fin (n + 1)) {C : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hC : C ∈ normalizedCompactClass j)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : ConvexOn ℝ Set.univ g₁) (hlin₁ : HasLinearGrowth g₁)
    (hg₂ : ConvexOn ℝ Set.univ g₂) (hlin₂ : HasLinearGrowth g₂)
    (hh : ∀ x, h x = x j + g₁ (dropCoord j x) - g₂ (dropCoord j x)) :
    h ∈ ccSurfaceFamily j C ↔
      ∀ x ∈ {x | h (Matrix.toEuclideanLin S x) = 0},
        ∃ w ∈ C, IsSNormal S {x | h (Matrix.toEuclideanLin S x) = 0} x w := by
  obtain ⟨hSymm, hDet, _⟩ := (isPseudoEuclideanMatrix_def (n + 1) m S).mp hS
  let H : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | h (Matrix.toEuclideanLin S x) = 0}
  have himg : Matrix.toEuclideanLin S '' H = {z | h z = 0} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hz
      refine ⟨Matrix.toEuclideanLin S⁻¹ z, ?_, toEuclideanLin_inv_apply hDet z⟩
      change h (Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ z)) = 0
      rwa [toEuclideanLin_inv_apply hDet z]
  rw [ccSurfaceFamily_iff_forall_isNormal j hC hg₁ hlin₁ hg₂ hlin₂ hh, ← himg]
  refine ⟨fun hnorm x hx ↦ ?_, fun hnorm z hz ↦ ?_⟩
  · obtain ⟨w, hwC, hw⟩ := hnorm (Matrix.toEuclideanLin S x) (Set.mem_image_of_mem _ hx)
    exact ⟨w, hwC, (isSNormal_iff_isNormal_image hSymm hDet H x w).mpr hw⟩
  · obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨w, hwC, hw⟩ := hnorm x hx
    exact ⟨w, hwC, (isSNormal_iff_isNormal_image hSymm hDet H x w).mp hw⟩

/-! ### Repaired `th:3`: Singularities of `\overline{∂}^S ψ_G` and `P_G` -/

private lemma comp_inv_convex_lsc_ne_bot {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hDet : IsUnit S.det) {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ |
        f (Matrix.toEuclideanLin S⁻¹ p.1) ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous (fun z ↦ f (Matrix.toEuclideanLin S⁻¹ z)) ∧
      (∀ z, f (Matrix.toEuclideanLin S⁻¹ z) ≠ ⊥) := by
  let e := sLinearEquiv hDet
  refine ⟨fun p hp q hq a b ha hb hab ↦ ?_,
    hlsc.comp e.symm.continuous, fun z ↦ hbot _⟩
  change f (Matrix.toEuclideanLin S⁻¹ (a • p.1 + b • q.1)) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
  rw [map_add, map_smul, map_smul]
  exact hconv (x := (Matrix.toEuclideanLin S⁻¹ p.1, p.2)) hp
    (y := (Matrix.toEuclideanLin S⁻¹ q.1, q.2)) hq ha hb hab

private lemma interior_comp_inv_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hDet : IsUnit S.det) (f : EuclideanSpace ℝ (Fin d) → EReal) :
    interior {z | f (Matrix.toEuclideanLin S⁻¹ z) ≠ ⊤} =
      Matrix.toEuclideanLin S '' interior {x | f x ≠ ⊤} := by
  let eh := (sLinearEquiv hDet).toHomeomorph
  have heh_symm : ∀ u, eh.symm u = Matrix.toEuclideanLin S⁻¹ u := fun _ ↦ rfl
  have hpre : {z | f (Matrix.toEuclideanLin S⁻¹ z) ≠ ⊤} =
      eh.symm ⁻¹' {x | f x ≠ ⊤} := rfl
  rw [hpre, ← eh.symm.preimage_interior]
  ext z
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · intro hz
    exact ⟨Matrix.toEuclideanLin S⁻¹ z, hz, toEuclideanLin_inv_apply hDet z⟩
  · rintro ⟨x, hx, rfl⟩
    simpa [heh_symm, inv_toEuclideanLin_apply hDet] using hx

private lemma differentiableAt_and_gradient_comp_inv {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : S.IsSymm) (hDet : IsUnit S.det)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    (DifferentiableAt ℝ (fun w ↦ u (Matrix.toEuclideanLin S⁻¹ w)) z ↔
        DifferentiableAt ℝ u (Matrix.toEuclideanLin S⁻¹ z)) ∧
      (DifferentiableAt ℝ u (Matrix.toEuclideanLin S⁻¹ z) →
        gradient (fun w ↦ u (Matrix.toEuclideanLin S⁻¹ w)) z =
          Matrix.toEuclideanLin S⁻¹ (gradient u (Matrix.toEuclideanLin S⁻¹ z))) := by
  let e := sLinearEquiv hDet
  have he_fun : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      Matrix.toEuclideanLin S := rfl
  have he_symm_fun : (e.symm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      Matrix.toEuclideanLin S⁻¹ := rfl
  have hdiff : DifferentiableAt ℝ (fun w ↦ u (Matrix.toEuclideanLin S⁻¹ w)) z ↔
      DifferentiableAt ℝ u (Matrix.toEuclideanLin S⁻¹ z) := by
    constructor
    · intro hd
      have hd' : DifferentiableAt ℝ (fun w ↦ u (Matrix.toEuclideanLin S⁻¹ w))
          (e (Matrix.toEuclideanLin S⁻¹ z)) := by
        simpa [he_fun, toEuclideanLin_inv_apply hDet] using hd
      have hcomp := hd'.comp (Matrix.toEuclideanLin S⁻¹ z)
        (e.differentiableAt (x := Matrix.toEuclideanLin S⁻¹ z))
      have heq : (fun x ↦ u (Matrix.toEuclideanLin S⁻¹ (e x))) = u := by
        ext x; simp [he_fun, inv_toEuclideanLin_apply hDet]
      simpa [Function.comp_def, heq] using hcomp
    · intro hd
      rw [← he_symm_fun]
      exact hd.comp z (e.symm.differentiableAt (x := z))
  refine ⟨hdiff, fun hd ↦ ?_⟩
  have hsym_inv := isSymm_inv_of_isSymm hSymm
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (gradient u (Matrix.toEuclideanLin S⁻¹ z))).comp e.symm.toContinuousLinearMap =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (Matrix.toEuclideanLin S⁻¹ (gradient u (Matrix.toEuclideanLin S⁻¹ z))) := by
    ext h
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      InnerProductSpace.toDual_apply_apply]
    change ⟪gradient u (Matrix.toEuclideanLin S⁻¹ z), Matrix.toEuclideanLin S⁻¹ h⟫_ℝ = _
    rw [← inner_toEuclideanLin_symm hsym_inv]
  have hfderiv := (hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt).comp z
    e.symm.hasFDerivAt
  rw [hdual, ← hasGradientAt_iff_hasFDerivAt] at hfderiv
  exact hfderiv.gradient

/-- `S`-subdifferential expressed as ordinary subdifferential of `z ↦ fitzpatrickS S G (S⁻¹ z)`
evaluated at `S x`. -/
theorem sSubdiff_fitzpatrickS_eq_subdifferential {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : S.IsSymm) (hDet : IsUnit S.det)
    (G : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    sSubdiff S (fitzpatrickS S G) x =
      subdifferential (innerₗ _) (fun z ↦ fitzpatrickS S G (Matrix.toEuclideanLin S⁻¹ z))
        (Matrix.toEuclideanLin S x) := by
  ext y
  rw [mem_sSubdiff_iff, mem_subdifferential_iff, mem_subdifferential_iff,
    inv_toEuclideanLin_apply hDet]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h z'
    have hx' := h (Matrix.toEuclideanLin S⁻¹ z')
    have hinn : innerₗ _ (z' - Matrix.toEuclideanLin S x) y =
        innerₗ _ (Matrix.toEuclideanLin S⁻¹ z' - x) (Matrix.toEuclideanLin S y) := by
      simp only [innerₗ_apply_apply]
      rw [← toEuclideanLin_inv_apply hDet z', ← map_sub, inner_toEuclideanLin_symm hSymm,
        inv_toEuclideanLin_apply hDet]
    rwa [hinn]
  · intro h x'
    have hz' := h (Matrix.toEuclideanLin S x')
    have hinn : innerₗ _ (x' - x) (Matrix.toEuclideanLin S y) =
        innerₗ _ (Matrix.toEuclideanLin S x' - Matrix.toEuclideanLin S x) y := by
      simp only [innerₗ_apply_apply]
      rw [← map_sub, ← inner_toEuclideanLin_symm hSymm]
    rwa [inv_toEuclideanLin_apply hDet, ← hinn] at hz'

/-- `S`-Clarke subdifferential expressed as `clarkeConvexSubdiff` of
`z ↦ fitzpatrickS S G (S⁻¹ z)` evaluated at `S x`. -/
theorem sClarkeSubdiff_fitzpatrickS_eq_clarkeConvexSubdiff {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hSymm : S.IsSymm) (hDet : IsUnit S.det)
    (G : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    sClarkeSubdiff S (fitzpatrickS S G) x =
      clarkeConvexSubdiff (fun z ↦ fitzpatrickS S G (Matrix.toEuclideanLin S⁻¹ z))
        (Matrix.toEuclideanLin S x) := by
  let f := fitzpatrickS S G
  let g : EuclideanSpace ℝ (Fin d) → EReal := fun z ↦ f (Matrix.toEuclideanLin S⁻¹ z)
  let e := sLinearEquiv hDet
  have he_app : e x = Matrix.toEuclideanLin S x := rfl
  have hgrad_cl :
      ConvexAnalysis.gradClusterSet g (Matrix.toEuclideanLin S x) =
        Matrix.toEuclideanLin S⁻¹ '' ConvexAnalysis.gradClusterSet f x := by
    ext y
    rw [ConvexAnalysis.mem_gradClusterSet_iff]
    constructor
    · rintro ⟨v, hv_lim, hv_diff, hg_lim⟩
      refine ⟨Matrix.toEuclideanLin S y, ?_, inv_toEuclideanLin_apply hDet y⟩
      rw [ConvexAnalysis.mem_gradClusterSet_iff]
      refine ⟨fun k ↦ Matrix.toEuclideanLin S⁻¹ (v k), ?_, fun k ↦ ?_, ?_⟩
      · have hcont : Tendsto e.symm (𝓝 (Matrix.toEuclideanLin S x)) (𝓝 x) := by
          simpa [← he_app] using e.symm.continuous.tendsto (e x)
        exact hcont.comp hv_lim
      · have hint : Matrix.toEuclideanLin S⁻¹ (v k) ∈ interior {w | f w ≠ ⊤} := by
          have hk := (hv_diff k).1
          rw [interior_comp_inv_eq hDet f] at hk
          obtain ⟨w, hw, hw_eq⟩ := hk
          rwa [← hw_eq, inv_toEuclideanLin_apply hDet]
        have hda := (differentiableAt_and_gradient_comp_inv hSymm hDet
          (fun w ↦ (f w).toReal) (v k)).1.mp (hv_diff k).2
        exact ⟨hint, hda⟩
      · have heq_grad : ∀ k, gradient (fun w ↦ (f w).toReal)
            (Matrix.toEuclideanLin S⁻¹ (v k)) =
            Matrix.toEuclideanLin S (gradient (fun w ↦ (g w).toReal) (v k)) := fun k ↦ by
          have hda := (differentiableAt_and_gradient_comp_inv hSymm hDet
            (fun w ↦ (f w).toReal) (v k)).1.mp (hv_diff k).2
          have hg_eq := (differentiableAt_and_gradient_comp_inv hSymm hDet
            (fun w ↦ (f w).toReal) (v k)).2 hda
          change gradient (fun w ↦ (g w).toReal) (v k) = _ at hg_eq
          rw [hg_eq, toEuclideanLin_inv_apply hDet]
        simp_rw [heq_grad]
        exact (e.continuous.tendsto y).comp hg_lim
    · rintro ⟨w, hw, rfl⟩
      rw [ConvexAnalysis.mem_gradClusterSet_iff] at hw
      obtain ⟨u, hu_lim, hu_diff, hg_lim⟩ := hw
      refine ⟨fun k ↦ Matrix.toEuclideanLin S (u k), (e.continuous.tendsto x).comp hu_lim,
        fun k ↦ ?_, ?_⟩
      · have hint : Matrix.toEuclideanLin S (u k) ∈ interior {z | g z ≠ ⊤} := by
          rw [interior_comp_inv_eq hDet f]
          exact Set.mem_image_of_mem _ (hu_diff k).1
        have hda : DifferentiableAt ℝ (fun z ↦ (g z).toReal) (Matrix.toEuclideanLin S (u k)) :=
          (differentiableAt_and_gradient_comp_inv hSymm hDet (fun z ↦ (f z).toReal)
            (Matrix.toEuclideanLin S (u k))).1.mpr (by
              simpa [inv_toEuclideanLin_apply hDet] using (hu_diff k).2)
        exact ⟨hint, hda⟩
      · have heq_grad : ∀ k, gradient (fun z ↦ (g z).toReal) (Matrix.toEuclideanLin S (u k)) =
            Matrix.toEuclideanLin S⁻¹ (gradient (fun z ↦ (f z).toReal) (u k)) := fun k ↦ by
          have hda : DifferentiableAt ℝ (fun z ↦ (f z).toReal)
              (Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S (u k))) := by
            simpa [inv_toEuclideanLin_apply hDet] using (hu_diff k).2
          have hg_eq := (differentiableAt_and_gradient_comp_inv hSymm hDet
            (fun z ↦ (f z).toReal) (Matrix.toEuclideanLin S (u k))).2 hda
          simpa [g, inv_toEuclideanLin_apply hDet] using hg_eq
        simp_rw [heq_grad]
        have hcont : Tendsto e.symm (𝓝 w) (𝓝 (Matrix.toEuclideanLin S⁻¹ w)) :=
          e.symm.continuous.tendsto w
        exact hcont.comp hg_lim
  have hclarke_eq :
      clarkeConvexSubdiff g (Matrix.toEuclideanLin S x) =
        Matrix.toEuclideanLin S⁻¹ '' clarkeConvexSubdiff f x := by
    rw [clarkeConvexSubdiff_def, clarkeConvexSubdiff_def, hgrad_cl]
    have himg_hull : e.symm.toLinearMap '' convexHull ℝ (ConvexAnalysis.gradClusterSet f x) =
        convexHull ℝ (e.symm.toLinearMap '' ConvexAnalysis.gradClusterSet f x) :=
      LinearMap.image_convexHull e.symm.toLinearMap _
    have himg_cl :
        e.symm.toHomeomorph '' closure (convexHull ℝ (ConvexAnalysis.gradClusterSet f x)) =
        closure (e.symm.toHomeomorph '' convexHull ℝ (ConvexAnalysis.gradClusterSet f x)) :=
      e.symm.toHomeomorph.image_closure _
    change closure (convexHull ℝ (e.symm.toLinearMap '' ConvexAnalysis.gradClusterSet f x)) =
      e.symm.toHomeomorph '' closure (convexHull ℝ (ConvexAnalysis.gradClusterSet f x))
    rw [← himg_hull]
    exact himg_cl.symm
  ext y
  rw [mem_sClarkeSubdiff_iff, hclarke_eq]
  constructor
  · intro hy
    exact ⟨Matrix.toEuclideanLin S y, hy, inv_toEuclideanLin_apply hDet y⟩
  · rintro ⟨w, hw, rfl⟩
    rwa [toEuclideanLin_inv_apply hDet]

/-- `P_G(x) = ∂g(S x) ∩ G` for `g z := fitzpatrickS S G (S⁻¹ z)`, without requiring nonempty
interior of `dom ψ_G`. -/
theorem sProj_eq_subdifferential_inter {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : S.IsSymm) (hDet : IsUnit S.det) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hMono : ∀ x ∈ G, ∀ y ∈ G, 0 ≤ sProd S (x - y) (x - y))
    (x : EuclideanSpace ℝ (Fin d)) :
    sProj S G x =
      subdifferential (innerₗ _) (fun z ↦ fitzpatrickS S G (Matrix.toEuclideanLin S⁻¹ z))
        (Matrix.toEuclideanLin S x) ∩ G := by
  rw [sProj_eq_sSubdiff_inter hSymm hDet hMono x,
    sSubdiff_fitzpatrickS_eq_subdifferential hSymm hDet]

private lemma rangeGrad_comp_inv_subset {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix d m S) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsSMonotoneSet S G) (hne : (interior {x | fitzpatrickS S G x ≠ ⊤}).Nonempty) :
    rangeGrad (fun z ↦ fitzpatrickS S G (Matrix.toEuclideanLin S⁻¹ z)) ⊆ G := by
  obtain ⟨hSymm, hDet, _⟩ := (isPseudoEuclideanMatrix_def d m S).mp hS
  rintro y hy
  obtain ⟨z, hz_dom, rfl⟩ := mem_rangeGrad_iff.mp hy
  obtain ⟨hz_int, hz_diff⟩ := mem_domGrad_iff.mp hz_dom
  have hx_int : Matrix.toEuclideanLin S⁻¹ z ∈ interior {x | fitzpatrickS S G x ≠ ⊤} := by
    rw [interior_comp_inv_eq hDet (fitzpatrickS S G)] at hz_int
    obtain ⟨w, hw, hw_eq⟩ := hz_int
    rwa [← hw_eq, inv_toEuclideanLin_apply hDet]
  have hx_diff : DifferentiableAt ℝ (fun x ↦ (fitzpatrickS S G x).toReal)
      (Matrix.toEuclideanLin S⁻¹ z) :=
    (differentiableAt_and_gradient_comp_inv hSymm hDet
      (fun x ↦ (fitzpatrickS S G x).toReal) z).1.mp hz_diff
  have hgrad := (differentiableAt_and_gradient_comp_inv hSymm hDet
    (fun x ↦ (fitzpatrickS S G x).toReal) z).2 hx_diff
  change gradient (fun w ↦ (fitzpatrickS S G (Matrix.toEuclideanLin S⁻¹ w)).toReal) z = _ at hgrad
  rw [hgrad]
  exact (rangeGrad_fitzpatrickS_subset hS hG hne).1
    ⟨Matrix.toEuclideanLin S⁻¹ z, mem_domGrad_iff.mpr ⟨hx_int, hx_diff⟩, rfl⟩

/-- Coordinate singular set of `\overline{∂}^S ψ_G` is contained in that of `P_G`. -/
theorem sClarkeSubdiff_coordSingSet_subset_sProj {n m : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : IsPseudoEuclideanMatrix (n + 1) m S)
    {G : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hG : IsSMonotoneSet S G)
    (hne : (interior {x | fitzpatrickS S G x ≠ ⊤}).Nonempty) (j : Fin (n + 1)) :
    coordSingSet j Set.univ (sClarkeSubdiff S (fitzpatrickS S G)) ⊆
      coordSingSet j Set.univ (sProj S G) := by
  obtain ⟨hSymm, hDet, _⟩ := (isPseudoEuclideanMatrix_def (n + 1) m S).mp hS
  obtain ⟨hG_closed, hG_ne, hG_mono⟩ := (isSMonotoneSet_def S G).mp hG
  obtain ⟨hconv, hlsc, hbot⟩ := fitzpatrickS_convex_lsc_ne_bot S hG_ne
  obtain ⟨hg_conv, hg_lsc, hg_bot⟩ := comp_inv_convex_lsc_ne_bot hDet hconv hlsc hbot
  have hg_ne : (interior {z | fitzpatrickS S G (Matrix.toEuclideanLin S⁻¹ z) ≠ ⊤}).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨Matrix.toEuclideanLin S x₀, ?_⟩
    rw [interior_comp_inv_eq hDet]
    exact Set.mem_image_of_mem _ hx₀
  have hcoord := convex_coordSingSet_eq_and_subset hg_conv hg_lsc hg_bot hg_ne j hG_closed
    (rangeGrad_comp_inv_subset hS hG hne)
  intro x hx
  rw [mem_coordSingSet_iff] at hx ⊢
  obtain ⟨hx_dom, y₁, ⟨hy₁, _⟩, y₂, ⟨hy₂, _⟩, hy_ne⟩ := hx
  rw [sClarkeSubdiff_fitzpatrickS_eq_clarkeConvexSubdiff hSymm hDet] at hx_dom hy₁ hy₂
  have hSx : Matrix.toEuclideanLin S x ∈ coordSingSet j Set.univ
      (clarkeConvexSubdiff (fun z ↦ fitzpatrickS S G (Matrix.toEuclideanLin S⁻¹ z))) :=
    mem_coordSingSet_iff.mpr ⟨hx_dom, y₁, ⟨hy₁, trivial⟩, y₂, ⟨hy₂, trivial⟩, hy_ne⟩
  have hSG := hcoord.2.2 hSx
  rw [mem_coordSingSet_iff] at hSG
  obtain ⟨_, w₁, ⟨hw₁_sub, hw₁_G⟩, w₂, ⟨hw₂_sub, hw₂_G⟩, hw_ne⟩ := hSG
  have hw₁_p : w₁ ∈ sProj S G x := by
    rw [sProj_eq_subdifferential_inter hSymm hDet hG_mono]; exact ⟨hw₁_sub, hw₁_G⟩
  have hw₂_p : w₂ ∈ sProj S G x := by
    rw [sProj_eq_subdifferential_inter hSymm hDet hG_mono]; exact ⟨hw₂_sub, hw₂_G⟩
  exact ⟨⟨w₁, hw₁_p⟩, w₁, ⟨hw₁_p, trivial⟩, w₂, ⟨hw₂_p, trivial⟩, hw_ne⟩

/-- Empty case for coordinate singular sets: if the `j`-th coordinate is constant on `G`, both
`coordSingSet j Set.univ (sProj S G)` and `coordSingSet j Set.univ (sClarkeSubdiff S ψ_G)` are
empty. -/
theorem theorem_3_empty_of_const_coord {n m : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : IsPseudoEuclideanMatrix (n + 1) m S)
    {G : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hG : IsSMonotoneSet S G)
    (hne : (interior {x | fitzpatrickS S G x ≠ ⊤}).Nonempty) (j : Fin (n + 1))
    (hconst : ∀ y ∈ G, ∀ z ∈ G, y j = z j) :
    coordSingSet j Set.univ (sProj S G) = ∅ ∧
      coordSingSet j Set.univ (sClarkeSubdiff S (fitzpatrickS S G)) = ∅ := by
  have hp : coordSingSet j Set.univ (sProj S G) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨_, y₁, ⟨hy₁, _⟩, y₂, ⟨hy₂, _⟩, hy_ne⟩ := mem_coordSingSet_iff.mp hx
    exact hy_ne (hconst y₁ (mem_sProj_iff.mp hy₁).1 y₂ (mem_sProj_iff.mp hy₂).1)
  have hc : coordSingSet j Set.univ (sClarkeSubdiff S (fitzpatrickS S G)) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hpx := sClarkeSubdiff_coordSingSet_subset_sProj hS hG hne j hx
      rw [hp] at hpx
      exact hpx
  exact ⟨hp, hc⟩

/-- Repaired covering theorem for `Σ^j(\overline{∂}^S ψ_G)` and `Σ^j(P_G)`: when `G` takes at
least two distinct `j`-th coordinates, `coordSingSet j Set.univ (sProj S G)` (and hence
`coordSingSet j Set.univ (sClarkeSubdiff S ψ_G)`) is covered by countably many `S`-pulled-back
`c-c` surfaces `h k ∈ ℋ^j_{θ^j(C k)}` with compact nonempty `C k ⊆ G - G` and `0 < y j` on
`C k`. -/
theorem theorem_3_repaired {n m : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : IsPseudoEuclideanMatrix (n + 1) m S)
    {G : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hG : IsSMonotoneSet S G)
    (hne : (interior {x | fitzpatrickS S G x ≠ ⊤}).Nonempty) (j : Fin (n + 1))
    (hne_diff : ∃ y ∈ G, ∃ z ∈ G, y j ≠ z j) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))))
      (h : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      (∀ k, IsCompact (C k) ∧ (C k).Nonempty ∧ C k ⊆ G - G ∧ (∀ y ∈ C k, 0 < y j) ∧
        Metric.diam (rescaleSet j (C k)) < ε ∧ h k ∈ ccSurfaceFamily j (rescaleSet j (C k))) ∧
      coordSingSet j Set.univ (sClarkeSubdiff S (fitzpatrickS S G)) ⊆
        coordSingSet j Set.univ (sProj S G) ∧
      coordSingSet j Set.univ (sProj S G) ⊆
        ⋃ k, {x | h k (Matrix.toEuclideanLin S x) = 0} := by
  obtain ⟨hSymm, hDet, _⟩ := (isPseudoEuclideanMatrix_def (n + 1) m S).mp hS
  obtain ⟨hG_closed, hG_ne, hG_mono⟩ := (isSMonotoneSet_def S G).mp hG
  obtain ⟨hconv, hlsc, hbot⟩ := fitzpatrickS_convex_lsc_ne_bot S hG_ne
  obtain ⟨hg_conv, hg_lsc, hg_bot⟩ := comp_inv_convex_lsc_ne_bot hDet hconv hlsc hbot
  obtain ⟨C, h, hC_props, hcov⟩ :=
    exists_ccSurfaceFamily_coordSingSet hg_conv hg_lsc hg_bot j hG_closed hne_diff hε
  refine ⟨C, h, hC_props, sClarkeSubdiff_coordSingSet_subset_sProj hS hG hne j, fun x hx ↦ ?_⟩
  rw [mem_coordSingSet_iff] at hx
  obtain ⟨_, y₁, ⟨hy₁, _⟩, y₂, ⟨hy₂, _⟩, hy_ne⟩ := hx
  rw [sProj_eq_subdifferential_inter hSymm hDet hG_mono] at hy₁ hy₂
  have hSx : Matrix.toEuclideanLin S x ∈
      coordSingSet j G
        (subdifferential (innerₗ _) (fun z ↦ fitzpatrickS S G (Matrix.toEuclideanLin S⁻¹ z))) :=
    mem_coordSingSet_iff.mpr ⟨⟨y₁, hy₁.1⟩, y₁, hy₁, y₂, hy₂, hy_ne⟩
  simpa using hcov hSx

/-! ### Repaired `th:4` and `th:5`: Covering of positive and isotropic singular sets -/

private lemma exists_rat_ball_pair_of_diff_mem_open {n : ℕ} (j : Fin (n + 1))
    {G s U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hG_cl : G ⊆ closure s)
    (hU_open : IsOpen U) (hU_pos : ∀ y ∈ U, 0 < y j)
    {y₁ y₂ : EuclideanSpace ℝ (Fin (n + 1))} (hy₁ : y₁ ∈ G) (hy₂ : y₂ ∈ G)
    (hy_U : y₂ - y₁ ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ p₁ ∈ s, ∃ p₂ ∈ s, ∃ r₁ : ℚ, ∃ r₂ : ℚ, 0 < r₁ ∧ 0 < r₂ ∧
      y₁ ∈ G ∩ Metric.closedBall p₁ (r₁ : ℝ) ∧
      y₂ ∈ G ∩ Metric.closedBall p₂ (r₂ : ℝ) ∧
      ((G ∩ Metric.closedBall p₂ (r₂ : ℝ)) - (G ∩ Metric.closedBall p₁ (r₁ : ℝ)) ⊆ U) ∧
      Metric.diam (rescaleSet j
        ((G ∩ Metric.closedBall p₂ (r₂ : ℝ)) - (G ∩ Metric.closedBall p₁ (r₁ : ℝ)))) < ε := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let Φ : E × E → E := fun p ↦ ((p.2 - p.1) j)⁻¹ • (p.2 - p.1)
  have hsub_cont : ContinuousAt (fun p : E × E ↦ p.2 - p.1) (y₁, y₂) :=
    continuousAt_snd.sub continuousAt_fst
  have hj_cont : Continuous (fun z : E ↦ z j) :=
    PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j
  have hΦ_cont : ContinuousAt Φ (y₁, y₂) :=
    ((hj_cont.continuousAt.comp hsub_cont).inv₀ (hU_pos _ hy_U).ne').smul hsub_cont
  obtain ⟨δ₀, hδ₀, hδ₀_map⟩ := Metric.continuousAt_iff.mp hΦ_cont (ε / 4) (by positivity)
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ :=
    Metric.mem_nhds_iff.mp (hsub_cont.preimage_mem_nhds (hU_open.mem_nhds hy_U))
  set δ : ℝ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  obtain ⟨p₁, hp₁_s, hp₁_dist⟩ := Metric.mem_closure_iff.mp (hG_cl hy₁) (δ / 3) (by positivity)
  obtain ⟨p₂, hp₂_s, hp₂_dist⟩ := Metric.mem_closure_iff.mp (hG_cl hy₂) (δ / 3) (by positivity)
  obtain ⟨r₁, hr₁_low, hr₁_high⟩ := exists_rat_btwn (show dist y₁ p₁ < δ / 2 by linarith)
  obtain ⟨r₂, hr₂_low, hr₂_high⟩ := exists_rat_btwn (show dist y₂ p₂ < δ / 2 by linarith)
  have hr₁_pos : (0 : ℚ) < r₁ := by
    exact_mod_cast (dist_nonneg (x := y₁) (y := p₁)).trans_lt hr₁_low
  have hr₂_pos : (0 : ℚ) < r₂ := by
    exact_mod_cast (dist_nonneg (x := y₂) (y := p₂)).trans_lt hr₂_low
  set B₁ : Set E := G ∩ Metric.closedBall p₁ (r₁ : ℝ)
  set B₂ : Set E := G ∩ Metric.closedBall p₂ (r₂ : ℝ)
  have hB₁_ball : B₁ ⊆ Metric.ball y₁ δ := fun u₁ hu₁ ↦ by
    have h1 : dist u₁ p₁ ≤ (r₁ : ℝ) := Metric.mem_closedBall.mp hu₁.2
    have h2 : dist p₁ y₁ < δ / 3 := by rwa [dist_comm]
    rw [Metric.mem_ball]
    exact (dist_triangle u₁ p₁ y₁).trans_lt (by linarith)
  have hB₂_ball : B₂ ⊆ Metric.ball y₂ δ := fun u₂ hu₂ ↦ by
    have h1 : dist u₂ p₂ ≤ (r₂ : ℝ) := Metric.mem_closedBall.mp hu₂.2
    have h2 : dist p₂ y₂ < δ / 3 := by rwa [dist_comm]
    rw [Metric.mem_ball]
    exact (dist_triangle u₂ p₂ y₂).trans_lt (by linarith)
  have hsub_U : B₂ - B₁ ⊆ U := by
    rintro y hy
    obtain ⟨u₂, hu₂, u₁, hu₁, rfl⟩ := Set.mem_sub.mp hy
    exact @hδ₁_sub (u₁, u₂) (by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.mp (hB₁_ball hu₁)).trans_le (min_le_right _ _))
        ((Metric.mem_ball.mp (hB₂_ball hu₂)).trans_le (min_le_right _ _)))
  have hdiam : Metric.diam (rescaleSet j (B₂ - B₁)) < ε := by
    have hdist_Φ : ∀ z ∈ rescaleSet j (B₂ - B₁), dist z (Φ (y₁, y₂)) ≤ ε / 4 := by
      intro z hz
      obtain ⟨y, hy_sub, rfl⟩ := mem_rescaleSet_iff.mp hz
      obtain ⟨u₂, hu₂, u₁, hu₁, rfl⟩ := Set.mem_sub.mp hy_sub
      have hprod_dist : dist (u₁, u₂) (y₁, y₂) < δ₀ := by
        rw [Prod.dist_eq]
        exact max_lt ((Metric.mem_ball.mp (hB₁_ball hu₁)).trans_le (min_le_left _ _))
          ((Metric.mem_ball.mp (hB₂_ball hu₂)).trans_le (min_le_left _ _))
      exact (hδ₀_map hprod_dist).le
    have hdiam_le : Metric.diam (rescaleSet j (B₂ - B₁)) ≤ ε / 2 :=
      Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb ↦
        (dist_triangle a (Φ (y₁, y₂)) b).trans (by
          have ha' := hdist_Φ a ha
          have hb' : dist (Φ (y₁, y₂)) b ≤ ε / 4 := by rw [dist_comm]; exact hdist_Φ b hb
          linarith)
    linarith
  exact ⟨p₁, hp₁_s, p₂, hp₂_s, r₁, r₂, hr₁_pos, hr₂_pos,
    ⟨hy₁, Metric.mem_closedBall.mpr hr₁_low.le⟩,
    ⟨hy₂, Metric.mem_closedBall.mpr hr₂_low.le⟩, hsub_U, hdiam⟩

private lemma exists_ccSurfaceFamily_diff_mem_open {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSymm : S.IsSymm) (hDet : IsUnit S.det)
    {G : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hG_closed : IsClosed G) (hG_ne : G.Nonempty)
    (hMono : ∀ x ∈ G, ∀ y ∈ G, 0 ≤ sProd S (x - y) (x - y))
    (j : Fin (n + 1)) {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : IsOpen U) (hU_pos : ∀ y ∈ U, 0 < y j)
    (hne_U : ∃ y₁ ∈ G, ∃ y₂ ∈ G, y₂ - y₁ ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))))
      (h : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      (∀ k, IsCompact (C k) ∧ (C k).Nonempty ∧ C k ⊆ G - G ∧ C k ⊆ U ∧
        Metric.diam (rescaleSet j (C k)) < ε ∧ h k ∈ ccSurfaceFamily j (rescaleSet j (C k))) ∧
      {x | ∃ y₁ ∈ sProj S G x, ∃ y₂ ∈ sProj S G x, y₂ - y₁ ∈ U} ⊆
        ⋃ k, {x | h k (Matrix.toEuclideanLin S x) = 0} := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  obtain ⟨hconv, hlsc, hbot⟩ := fitzpatrickS_convex_lsc_ne_bot S hG_ne
  obtain ⟨hg_conv, hg_lsc, hg_bot⟩ := comp_inv_convex_lsc_ne_bot hDet hconv hlsc hbot
  obtain ⟨s₀, hs₀_count, hs₀_dense⟩ := TopologicalSpace.exists_countable_dense (↥G)
  set s : Set E := Subtype.val '' s₀
  have hs_count : s.Countable := hs₀_count.image Subtype.val
  have hG_cl : G ⊆ closure s := fun y hy ↦ by
    rw [Metric.mem_closure_iff]
    intro r hr
    have hy_cl : (⟨y, hy⟩ : ↥G) ∈ closure s₀ := hs₀_dense.closure_eq ▸ Set.mem_univ _
    obtain ⟨⟨x, hxG⟩, hxs₀, hx_dist⟩ := Metric.mem_closure_iff.mp hy_cl r hr
    exact ⟨x, ⟨⟨x, hxG⟩, hxs₀, rfl⟩, hx_dist⟩
  let B₁Of : ↥s × ↥s × {q : ℚ // 0 < q} × {q : ℚ // 0 < q} → Set E :=
    fun p ↦ G ∩ Metric.closedBall p.1.1 (p.2.2.1.1 : ℝ)
  let B₂Of : ↥s × ↥s × {q : ℚ // 0 < q} × {q : ℚ // 0 < q} → Set E :=
    fun p ↦ G ∩ Metric.closedBall p.2.1.1 (p.2.2.2.1 : ℝ)
  let Idx := {p : ↥s × ↥s × {q : ℚ // 0 < q} × {q : ℚ // 0 < q} //
    (B₁Of p).Nonempty ∧ (B₂Of p).Nonempty ∧ (B₂Of p - B₁Of p ⊆ U) ∧
      Metric.diam (rescaleSet j (B₂Of p - B₁Of p)) < ε}
  have : Countable ↥s := hs_count.to_subtype
  have h_good : ∀ {y₁ y₂ : E}, y₁ ∈ G → y₂ ∈ G → y₂ - y₁ ∈ U →
      ∃ idx : Idx, y₁ ∈ B₁Of idx.1 ∧ y₂ ∈ B₂Of idx.1 := fun {y₁ y₂} hy₁ hy₂ hyU ↦ by
    obtain ⟨p₁, hp₁, p₂, hp₂, r₁, r₂, hr₁, hr₂, hy₁_B, hy₂_B, hsub_U, hdiam⟩ :=
      exists_rat_ball_pair_of_diff_mem_open j hG_cl hU_open hU_pos hy₁ hy₂ hyU hε
    exact ⟨⟨(⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩),
      ⟨y₁, hy₁_B⟩, ⟨y₂, hy₂_B⟩, hsub_U, hdiam⟩, hy₁_B, hy₂_B⟩
  have hIdx_ne : Nonempty Idx := by
    obtain ⟨y₁, hy₁, y₂, hy₂, hyU⟩ := hne_U
    exact ⟨(h_good hy₁ hy₂ hyU).choose⟩
  obtain ⟨α, hα_surj⟩ := exists_surjective_nat Idx
  have hsurf : ∀ idx : Idx,
      ∃ h_fn ∈ ccSurfaceFamily j (rescaleSet j (B₂Of idx.1 - B₁Of idx.1)),
        pairSingSet (subdifferential (innerₗ _)
          (fun z ↦ fitzpatrickS S G (Matrix.toEuclideanLin S⁻¹ z)))
          (B₁Of idx.1) (B₂Of idx.1) ⊆ {z | h_fn z = 0} := fun idx ↦ by
    have hB₁_comp : IsCompact (B₁Of idx.1) := (isCompact_closedBall _ _).inter_left hG_closed
    have hB₂_comp : IsCompact (B₂Of idx.1) := (isCompact_closedBall _ _).inter_left hG_closed
    exact exists_ccSurfaceFamily_pairSingSet hg_conv hg_lsc hg_bot j hB₁_comp idx.2.1
      hB₂_comp idx.2.2.1 fun y hy ↦ hU_pos y (idx.2.2.2.1 hy)
  choose h_idx h_idx_mem h_idx_cov using hsurf
  refine ⟨fun k ↦ B₂Of (α k).1 - B₁Of (α k).1, fun k ↦ h_idx (α k), fun k ↦ ?_, ?_⟩
  · have hB₁_comp : IsCompact (B₁Of (α k).1) := (isCompact_closedBall _ _).inter_left hG_closed
    have hB₂_comp : IsCompact (B₂Of (α k).1) := (isCompact_closedBall _ _).inter_left hG_closed
    have hC_comp : IsCompact (B₂Of (α k).1 - B₁Of (α k).1) := by
      have heq_img : B₂Of (α k).1 - B₁Of (α k).1 =
          (fun p : E × E ↦ p.1 - p.2) '' (B₂Of (α k).1 ×ˢ B₁Of (α k).1) := by
        ext w; simp [Set.mem_sub]
      rw [heq_img]
      exact (hB₂_comp.prod hB₁_comp).image continuous_sub
    exact ⟨hC_comp, (α k).2.2.1.sub (α k).2.1,
      Set.sub_subset_sub Set.inter_subset_left Set.inter_subset_left,
      (α k).2.2.2.1, (α k).2.2.2.2, h_idx_mem (α k)⟩
  · rintro x ⟨y₁, hy₁_p, y₂, hy₂_p, hyU⟩
    rw [sProj_eq_subdifferential_inter hSymm hDet hMono] at hy₁_p hy₂_p
    obtain ⟨idx, h1, h2⟩ := h_good hy₁_p.2 hy₂_p.2 hyU
    obtain ⟨k, rfl⟩ := hα_surj idx
    refine Set.mem_iUnion.mpr ⟨k, h_idx_cov (α k) ?_⟩
    exact mem_pairSingSet_iff.mpr ⟨⟨y₁, hy₁_p.1, h1⟩, ⟨y₂, hy₂_p.1, h2⟩⟩

/-- Empty case for strictly `S`-positive coordinate singular sets: if every pair in `G` with
distinct `j`-th coordinates is `S`-isotropic, then `posCoordSingSet j S G = ∅`. -/
theorem theorem_4_empty_of_no_pos_pair {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin (n + 1)))) (j : Fin (n + 1))
    (hno : ∀ y₁ ∈ G, ∀ y₂ ∈ G, sProd S (y₁ - y₂) (y₁ - y₂) = 0 ∨ y₁ j = y₂ j) :
    posCoordSingSet j S G = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨_, y₁, hy₁, y₂, hy₂, hpos, hne_j⟩ := mem_posCoordSingSet_iff.mp hx
  rcases hno y₁ (mem_sProj_iff.mp hy₁).1 y₂ (mem_sProj_iff.mp hy₂).1 with hz | heq
  · linarith
  · exact hne_j heq

/-- Unconditional covering of `posCoordSingSet j S G` without assuming nonempty interior of
`dom ψ_G`. -/
theorem theorem_4_repaired_unconditional {n m : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : IsPseudoEuclideanMatrix (n + 1) m S)
    {G : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hG : IsSMonotoneSet S G) (j : Fin (n + 1))
    (hne_pos : ∃ y₁ ∈ G, ∃ y₂ ∈ G, 0 < sProd S (y₁ - y₂) (y₁ - y₂) ∧ y₁ j ≠ y₂ j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))))
      (h : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      (∀ k, IsCompact (C k) ∧ (C k).Nonempty ∧ C k ⊆ G - G ∧
        (∀ y ∈ C k, 0 < y j ∧ 0 < sProd S y y) ∧
        Metric.diam (rescaleSet j (C k)) < ε ∧ h k ∈ ccSurfaceFamily j (rescaleSet j (C k))) ∧
      posCoordSingSet j S G ⊆ ⋃ k, {x | h k (Matrix.toEuclideanLin S x) = 0} := by
  obtain ⟨hSymm, hDet, _⟩ := (isPseudoEuclideanMatrix_def (n + 1) m S).mp hS
  obtain ⟨hG_closed, hG_ne, hG_mono⟩ := (isSMonotoneSet_def S G).mp hG
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) := {y | 0 < y j ∧ 0 < sProd S y y}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 < y j} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j)
    have hcont_s : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ sProd S y y) := by
      simp_rw [sProd_def]
      exact continuous_id.inner
        (LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin S))
    exact h1.inter (isOpen_lt continuous_const hcont_s)
  have hs_neg : ∀ u v : EuclideanSpace ℝ (Fin (n + 1)),
      sProd S (u - v) (u - v) = sProd S (v - u) (v - u) := fun u v ↦ by
    have hsub : u - v = -(v - u) := by abel
    rw [hsub, sProd_def, map_neg, inner_neg_left, inner_neg_right, neg_neg, ← sProd_def]
  have hpair_U : ∀ {y₁ y₂ : EuclideanSpace ℝ (Fin (n + 1))},
      0 < sProd S (y₁ - y₂) (y₁ - y₂) → y₁ j ≠ y₂ j →
      y₂ - y₁ ∈ U ∨ y₁ - y₂ ∈ U := fun {y₁ y₂} hpos hj ↦ by
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact Or.inl ⟨sub_pos.mpr hlt, hs_neg y₁ y₂ ▸ hpos⟩
    · exact Or.inr ⟨sub_pos.mpr hgt, hpos⟩
  have hne_U : ∃ y₁ ∈ G, ∃ y₂ ∈ G, y₂ - y₁ ∈ U := by
    obtain ⟨y₁, hy₁, y₂, hy₂, hpos, hj⟩ := hne_pos
    rcases hpair_U hpos hj with h | h
    · exact ⟨y₁, hy₁, y₂, hy₂, h⟩
    · exact ⟨y₂, hy₂, y₁, hy₁, h⟩
  obtain ⟨C, h, hC_props, hcov⟩ := exists_ccSurfaceFamily_diff_mem_open hSymm hDet hG_closed hG_ne
    hG_mono j hU_open (fun _ hy ↦ hy.1) hne_U hε
  refine ⟨C, h, hC_props, fun x hx ↦ hcov ?_⟩
  obtain ⟨_, y₁, hy₁, y₂, hy₂, hpos, hj⟩ := mem_posCoordSingSet_iff.mp hx
  rcases hpair_U hpos hj with h12 | h21
  · exact ⟨y₁, hy₁, y₂, hy₂, h12⟩
  · exact ⟨y₂, hy₂, y₁, hy₁, h21⟩

/-- Repaired covering theorem for `Σ^j_1(P_G)`: when `G` admits a pair of points with distinct
`j`-th coordinates and `S(y₁ - y₂, y₁ - y₂) > 0`, `posCoordSingSet j S G` is covered by countably
many `S`-pulled-back `c-c` surfaces `h k ∈ ℋ^j_{θ^j(C k)}` with `0 < y j` and
`0 < S(y, y)` on `C k`. -/
theorem theorem_4_repaired {n m : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : IsPseudoEuclideanMatrix (n + 1) m S)
    {G : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hG : IsSMonotoneSet S G)
    (_hne : (interior {x | fitzpatrickS S G x ≠ ⊤}).Nonempty) (j : Fin (n + 1))
    (hne_pos : ∃ y₁ ∈ G, ∃ y₂ ∈ G, 0 < sProd S (y₁ - y₂) (y₁ - y₂) ∧ y₁ j ≠ y₂ j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))))
      (h : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      (∀ k, IsCompact (C k) ∧ (C k).Nonempty ∧ C k ⊆ G - G ∧
        (∀ y ∈ C k, 0 < y j ∧ 0 < sProd S y y) ∧
        Metric.diam (rescaleSet j (C k)) < ε ∧ h k ∈ ccSurfaceFamily j (rescaleSet j (C k))) ∧
      posCoordSingSet j S G ⊆ ⋃ k, {x | h k (Matrix.toEuclideanLin S x) = 0} :=
  theorem_4_repaired_unconditional hS hG j hne_pos hε

/-- Empty case for `S`-isotropic coordinate singular sets: if every `S`-isotropic pair in `G` has
equal `j`-th coordinates, then `barZeroCoordSingSet j S G = ∅`. -/
theorem theorem_5_empty_of_no_iso_pair {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin (n + 1)))) (j : Fin (n + 1))
    (hno : ∀ y₁ ∈ G, ∀ y₂ ∈ G, sProd S (y₁ - y₂) (y₁ - y₂) = 0 → y₁ j = y₂ j) :
    barZeroCoordSingSet j S G = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨_, y₁, hy₁, y₂, hy₂, hiso, hne_j⟩ := mem_barZeroCoordSingSet_iff.mp hx
  exact hne_j (hno y₁ (mem_sProj_iff.mp hy₁).1 y₂ (mem_sProj_iff.mp hy₂).1 hiso)

/-- Unconditional covering of `barZeroCoordSingSet j S G` without assuming nonempty interior of
`dom ψ_G`. -/
theorem theorem_5_repaired_unconditional {n m : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : IsPseudoEuclideanMatrix (n + 1) m S)
    {G : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hG : IsSMonotoneSet S G) (j : Fin (n + 1))
    (hne_iso : ∃ y₁ ∈ G, ∃ y₂ ∈ G, sProd S (y₁ - y₂) (y₁ - y₂) = 0 ∧ y₁ j ≠ y₂ j)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (C : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))))
      (h : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      (∀ k, IsCompact (C k) ∧ (C k).Nonempty ∧ C k ⊆ G - G ∧ (∀ y ∈ C k, 0 < y j) ∧
        (∀ y ∈ rescaleSet j (C k), 0 ≤ sProd S y y ∧ sProd S y y ≤ δ) ∧
        Metric.diam (rescaleSet j (C k)) < ε ∧ h k ∈ ccSurfaceFamily j (rescaleSet j (C k))) ∧
      barZeroCoordSingSet j S G ⊆ ⋃ k, {x | h k (Matrix.toEuclideanLin S x) = 0} := by
  obtain ⟨hSymm, hDet, _⟩ := (isPseudoEuclideanMatrix_def (n + 1) m S).mp hS
  obtain ⟨hG_closed, hG_ne, hG_mono⟩ := (isSMonotoneSet_def S G).mp hG
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {y | 0 < y j ∧ sProd S ((y j)⁻¹ • y) ((y j)⁻¹ • y) < δ}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hj_cont : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z j) :=
      PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j
    have hs_cont : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ sProd S z z) := by
      simp_rw [sProd_def]
      exact continuous_id.inner
        (LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin S))
    have h1 : ∀ᶠ z in 𝓝 y, 0 < z j := (isOpen_lt continuous_const hj_cont).mem_nhds hy.1
    have hresc : ContinuousAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (z j)⁻¹ • z) y :=
      (hj_cont.continuousAt.inv₀ hy.1.ne').smul continuousAt_id
    have h2 : ∀ᶠ z in 𝓝 y, sProd S ((z j)⁻¹ • z) ((z j)⁻¹ • z) < δ :=
      (hs_cont.continuousAt.comp hresc).preimage_mem_nhds (isOpen_Iio.mem_nhds hy.2)
    exact h1.and h2
  have hs_neg : ∀ u v : EuclideanSpace ℝ (Fin (n + 1)),
      sProd S (u - v) (u - v) = sProd S (v - u) (v - u) := fun u v ↦ by
    have hsub : u - v = -(v - u) := by abel
    rw [hsub, sProd_def, map_neg, inner_neg_left, inner_neg_right, neg_neg, ← sProd_def]
  have hpair_U : ∀ {y₁ y₂ : EuclideanSpace ℝ (Fin (n + 1))},
      sProd S (y₁ - y₂) (y₁ - y₂) = 0 → y₁ j ≠ y₂ j → y₂ - y₁ ∈ U ∨ y₁ - y₂ ∈ U := by
    intro y₁ y₂ hiso hj
    have hz_scale : ∀ {w : EuclideanSpace ℝ (Fin (n + 1))},
        sProd S w w = 0 → sProd S ((w j)⁻¹ • w) ((w j)⁻¹ • w) < δ := fun hw ↦ by
      rw [sProd_smul_left, sProd_smul_right, hw, mul_zero, mul_zero]; exact hδ
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact Or.inl ⟨sub_pos.mpr hlt, hz_scale (hs_neg y₁ y₂ ▸ hiso)⟩
    · exact Or.inr ⟨sub_pos.mpr hgt, hz_scale hiso⟩
  have hne_U : ∃ y₁ ∈ G, ∃ y₂ ∈ G, y₂ - y₁ ∈ U := by
    obtain ⟨y₁, hy₁, y₂, hy₂, hiso, hj⟩ := hne_iso
    rcases hpair_U hiso hj with h | h
    · exact ⟨y₁, hy₁, y₂, hy₂, h⟩
    · exact ⟨y₂, hy₂, y₁, hy₁, h⟩
  obtain ⟨C, h, hC_props, hcov⟩ := exists_ccSurfaceFamily_diff_mem_open hSymm hDet hG_closed hG_ne
    hG_mono j hU_open (fun _ hy ↦ hy.1) hne_U hε
  refine ⟨C, h, fun k ↦ ?_, fun x hx ↦ hcov ?_⟩
  · obtain ⟨hk_comp, hk_ne, hk_sub, hk_U, hk_diam, hk_mem⟩ := hC_props k
    refine ⟨hk_comp, hk_ne, hk_sub, fun y hy ↦ (hk_U hy).1, ?_, hk_diam, hk_mem⟩
    rintro w hw
    obtain ⟨y, hyC, rfl⟩ := mem_rescaleSet_iff.mp hw
    obtain ⟨u₂, hu₂, u₁, hu₁, hy_eq⟩ := Set.mem_sub.mp (hk_sub hyC)
    have hnn : 0 ≤ sProd S ((y j)⁻¹ • y) ((y j)⁻¹ • y) := by
      rw [sProd_smul_left, sProd_smul_right]
      have hy_nn : 0 ≤ sProd S y y := by rw [← hy_eq]; exact hG_mono u₂ hu₂ u₁ hu₁
      exact mul_nonneg (inv_nonneg.mpr (hk_U hyC).1.le)
        (mul_nonneg (inv_nonneg.mpr (hk_U hyC).1.le) hy_nn)
    exact ⟨hnn, (hk_U hyC).2.le⟩
  · obtain ⟨_, y₁, hy₁, y₂, hy₂, hiso, hj⟩ := mem_barZeroCoordSingSet_iff.mp hx
    rcases hpair_U hiso hj with h12 | h21
    · exact ⟨y₁, hy₁, y₂, hy₂, h12⟩
    · exact ⟨y₂, hy₂, y₁, hy₁, h21⟩

/-- Repaired covering theorem for `\overline{Σ}^j_0(P_G)`: when `G` admits an `S`-isotropic
pair with distinct `j`-th coordinates, for any `δ, ε > 0`, `barZeroCoordSingSet j S G` is covered
by countably many `S`-pulled-back `c-c` surfaces `h k ∈ ℋ^j_{θ^j(C k)}` with `0 < y j` on `C k`
and `0 ≤ S(y, y) ≤ δ` on `θ^j(C k)`. -/
theorem theorem_5_repaired {n m : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : IsPseudoEuclideanMatrix (n + 1) m S)
    {G : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hG : IsSMonotoneSet S G)
    (_hne : (interior {x | fitzpatrickS S G x ≠ ⊤}).Nonempty) (j : Fin (n + 1))
    (hne_iso : ∃ y₁ ∈ G, ∃ y₂ ∈ G, sProd S (y₁ - y₂) (y₁ - y₂) = 0 ∧ y₁ j ≠ y₂ j)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (C : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))))
      (h : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      (∀ k, IsCompact (C k) ∧ (C k).Nonempty ∧ C k ⊆ G - G ∧ (∀ y ∈ C k, 0 < y j) ∧
        (∀ y ∈ rescaleSet j (C k), 0 ≤ sProd S y y ∧ sProd S y y ≤ δ) ∧
        Metric.diam (rescaleSet j (C k)) < ε ∧ h k ∈ ccSurfaceFamily j (rescaleSet j (C k))) ∧
      barZeroCoordSingSet j S G ⊆ ⋃ k, {x | h k (Matrix.toEuclideanLin S x) = 0} :=
  theorem_5_repaired_unconditional hS hG j hne_iso hδ hε

/-! ### Case-1 Counterexamples for literal `th:3`, `th:4`, and `th:5` -/

/-- Non-vacuity witness on `ℝ²` (`d = 2, m = 1`) for the canonical Lorentzian form
`S = canonDiagMatrix 2 1` and the flat `S`-monotone line `G = {x | x 1 = 0}`: `S` is
pseudo-Euclidean of index `1`, `G` is `S`-monotone, and `fitzpatrickS S G` is finite everywhere
so `interior (dom ψ_G)` is nonempty. -/
theorem canonLine_witness_valid :
    IsPseudoEuclideanMatrix 2 1 (canonDiagMatrix 2 1) ∧
      IsSMonotoneSet (canonDiagMatrix 2 1) {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} ∧
      (interior {x : EuclideanSpace ℝ (Fin 2) |
        fitzpatrickS (canonDiagMatrix 2 1) {y | y 1 = 0} x ≠ ⊤}).Nonempty := by
  let S := canonDiagMatrix 2 1
  let G : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
  have hS : IsPseudoEuclideanMatrix 2 1 S := canonDiagMatrix_isPseudoEuclidean (by decide : 1 ≤ 2)
  have hs_eval : ∀ x y : EuclideanSpace ℝ (Fin 2), sProd S x y = x 0 * y 0 - x 1 * y 1 := by
    intro x y
    rw [canonDiagMatrix_sProd (by decide : 1 ≤ 2)]
    simp
  have hG_closed : IsClosed G :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const
  have hG_ne : G.Nonempty := ⟨0, by simp [G]⟩
  have hG_mono : ∀ x ∈ G, ∀ y ∈ G, 0 ≤ sProd S (x - y) (x - y) := fun x hx y hy ↦ by
    rw [hs_eval]
    have hx1 : x 1 = 0 := hx
    have hy1 : y 1 = 0 := hy
    change 0 ≤ (x - y) 0 * (x - y) 0 - (x - y) 1 * (x - y) 1
    simp only [PiLp.sub_apply, hx1, hy1, sub_zero, mul_zero]
    exact mul_self_nonneg (x 0 - y 0)
  have hG : IsSMonotoneSet S G := (isSMonotoneSet_def S G).mpr ⟨hG_closed, hG_ne, hG_mono⟩
  have hfitz : ∀ x : EuclideanSpace ℝ (Fin 2),
      fitzpatrickS S G x = (((1 / 2 : ℝ) * x 0 ^ 2 : ℝ) : EReal) := fun x ↦ by
    rw [fitzpatrickS_def]
    refine le_antisymm (iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
    · have hy1 : y 1 = 0 := hy
      rw [hs_eval x y, hs_eval y y, hy1]
      nlinarith [sq_nonneg (y 0 - x 0)]
    · let y₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (x 0)
      have hy₀_mem : y₀ ∈ G := by simp [y₀, G]
      refine le_trans ?_ (le_iSup₂ (f := fun y _ ↦
        ((sProd S x y - (1 / 2 : ℝ) * sProd S y y : ℝ) : EReal)) y₀ hy₀_mem)
      rw [hs_eval x y₀, hs_eval y₀ y₀, EReal.coe_le_coe_iff]
      simp only [y₀, PiLp.single_apply, ↓reduceIte]
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [hne, ↓reduceIte, mul_zero, sub_zero]
      linarith
  have hdom : {x : EuclideanSpace ℝ (Fin 2) | fitzpatrickS S G x ≠ ⊤} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ by
      change fitzpatrickS S G x ≠ ⊤
      rw [hfitz x]
      exact EReal.coe_ne_top _
  refine ⟨hS, hG, ?_⟩
  rw [hdom, interior_univ]
  exact Set.univ_nonempty

private lemma ccSurfaceFamily_empty_eq_empty {n : ℕ} (j : Fin (n + 1)) :
    ccSurfaceFamily j (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun h hh ↦ ?_
  obtain ⟨g₁, g₂, hdecomp⟩ := mem_ccSurfaceFamily_iff.mp hh
  rw [hasCCDecompWith_def] at hdecomp
  rcases hdecomp with ⟨hg₁, hlin₁, hg₂, hlin₂, _, hgrad⟩
  obtain ⟨u, _, hu⟩ := Metric.dense_iff.mp
    (dense_domGradReal_inter hg₁ hlin₁ hg₂ hlin₂) 0 1 zero_lt_one
  exact hgrad (insertCoord j 0 u) (by simpa using hu)

private lemma canonLine_rescale_empty {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : C ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} -
      {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0})
    (hpos : ∀ y ∈ C, 0 < y 1) :
    rescaleSet 1 C = ∅ := by
  have hC_emp : C = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_sub.mp (hsub hy)
    have hu1 : u 1 = 0 := hu
    have hv1 : v 1 = 0 := hv
    have hy_pos := hpos (u - v) hy
    change 0 < u 1 - v 1 at hy_pos
    linarith
  rw [hC_emp, rescaleSet_def, Set.image_empty]

/-- Counterexample refuting the literal universal formulation without a coordinate
nonconstancy assumption on `G`: on `ℝ²` with `S = canonDiagMatrix 2 1`,
`G = {x | x 1 = 0}`, and `j = 1`, `C k ⊆ G - G` with `0 < y 1` on `C k` forces `C k = ∅`,
making `ccSurfaceFamily 1 (rescaleSet 1 (C k)) = ∅`. -/
theorem literal_th3_false :
    ¬ ∀ (n m : ℕ) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (G : Set (EuclideanSpace ℝ (Fin (n + 1)))) (j : Fin (n + 1)),
      IsPseudoEuclideanMatrix (n + 1) m S → IsSMonotoneSet S G →
      (interior {x | fitzpatrickS S G x ≠ ⊤}).Nonempty →
      ∃ (C : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))))
        (h : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ k, IsCompact (C k) ∧ C k ⊆ G - G ∧ (∀ y ∈ C k, 0 < y j) ∧
          h k ∈ ccSurfaceFamily j (rescaleSet j (C k))) ∧
        coordSingSet j Set.univ (sClarkeSubdiff S (fitzpatrickS S G)) ⊆
          coordSingSet j Set.univ (sProj S G) ∧
        coordSingSet j Set.univ (sProj S G) ⊆
          ⋃ k, {x | h k (Matrix.toEuclideanLin S x) = 0} := by
  intro H
  obtain ⟨hS, hG, hne⟩ := canonLine_witness_valid
  obtain ⟨C, h, hC, _⟩ := H 1 1 (canonDiagMatrix 2 1)
    {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} 1 hS hG hne
  obtain ⟨_, hsub, hpos, hmem⟩ := hC 0
  rw [canonLine_rescale_empty hsub hpos, ccSurfaceFamily_empty_eq_empty] at hmem
  exact hmem

/-- Counterexample refuting the literal universal formulation of the positive-pair
covering theorem without assuming `G` admits a non-isotropic pair with distinct `j`-th
coordinates. -/
theorem literal_th4_false :
    ¬ ∀ (n m : ℕ) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (G : Set (EuclideanSpace ℝ (Fin (n + 1)))) (j : Fin (n + 1)),
      IsPseudoEuclideanMatrix (n + 1) m S → IsSMonotoneSet S G →
      (interior {x | fitzpatrickS S G x ≠ ⊤}).Nonempty →
      ∃ (C : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))))
        (h : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ k, IsCompact (C k) ∧ C k ⊆ G - G ∧ (∀ y ∈ C k, 0 < y j ∧ 0 < sProd S y y) ∧
          h k ∈ ccSurfaceFamily j (rescaleSet j (C k))) ∧
        posCoordSingSet j S G ⊆ ⋃ k, {x | h k (Matrix.toEuclideanLin S x) = 0} := by
  intro H
  obtain ⟨hS, hG, hne⟩ := canonLine_witness_valid
  obtain ⟨C, h, hC, _⟩ := H 1 1 (canonDiagMatrix 2 1)
    {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} 1 hS hG hne
  obtain ⟨_, hsub, hpos, hmem⟩ := hC 0
  rw [canonLine_rescale_empty hsub (fun y hy ↦ (hpos y hy).1),
    ccSurfaceFamily_empty_eq_empty] at hmem
  exact hmem

/-- Counterexample refuting the literal universal formulation of the isotropic-pair
covering theorem without assuming `G` admits an `S`-isotropic pair with distinct `j`-th
coordinates. -/
theorem literal_th5_false :
    ¬ ∀ (n m : ℕ) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (G : Set (EuclideanSpace ℝ (Fin (n + 1)))) (j : Fin (n + 1)),
      IsPseudoEuclideanMatrix (n + 1) m S → IsSMonotoneSet S G →
      (interior {x | fitzpatrickS S G x ≠ ⊤}).Nonempty →
      ∀ δ > (0 : ℝ), ∃ (C : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))))
        (h : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ k, IsCompact (C k) ∧ C k ⊆ G - G ∧ (∀ y ∈ C k, 0 < y j) ∧
          (∀ y ∈ rescaleSet j (C k), 0 ≤ sProd S y y ∧ sProd S y y ≤ δ) ∧
          h k ∈ ccSurfaceFamily j (rescaleSet j (C k))) ∧
        barZeroCoordSingSet j S G ⊆ ⋃ k, {x | h k (Matrix.toEuclideanLin S x) = 0} := by
  intro H
  obtain ⟨hS, hG, hne⟩ := canonLine_witness_valid
  obtain ⟨C, h, hC, _⟩ := H 1 1 (canonDiagMatrix 2 1)
    {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} 1 hS hG hne 1 zero_lt_one
  obtain ⟨_, hsub, hpos, _, hmem⟩ := hC 0
  rw [canonLine_rescale_empty hsub hpos, ccSurfaceFamily_empty_eq_empty] at hmem
  exact hmem

end

end Papers.arxiv_2212_09954
