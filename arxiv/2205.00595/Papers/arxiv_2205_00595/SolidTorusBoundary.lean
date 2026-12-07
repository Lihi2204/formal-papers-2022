module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Evan Schwartz, "Trisecting the 9-vertex complex projective plane", arXiv:2205.00595 (v4),
https://arxiv.org/abs/2205.00595v4. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2205_00595.SolidTorus

import Mathlib.Analysis.Complex.Basic

/-!
# Boundary Identification of the Solid Torus $B_{14}$

This module proves that the solid torus homeomorphism `SolidTorus.solidTorusHomeomorphB14` maps
the boundary torus $\partial(S^1 \times D^2)$ onto $B_{147} = B_1 \cap B_4 \cap B_7 = \partial
B_{14}$, completing the boundary statement of Lemma 5.2 in Section 5 of Richard Evan Schwartz's
*Trisecting the $9$-vertex complex projective plane* (`arXiv:2205.00595v4`).

## Main declarations

* `SolidTorus.octSideTriangles`, `SolidTorus.l14SideTriangles`: the $6$ lateral triangles of
  $B_{14}'$ and $8$ lateral triangles of $L_{14}$ that partition the $14$ triangles of $B_{147}$.
* `SolidTorus.solidTorusHomeomorphB14_boundary`: the image of
  `Set.range TauCeti.SolidTorus.boundaryInclusion` under `solidTorusHomeomorphB14` equals `B147Set`.

## Source correspondence

* `CP2paper.tex` (`arXiv:2205.00595v4`), Section 5, Lemma 5.2
  (`\label{lem}`, lines 515–541).

## Formalization Notes

None for Section 5 Lemma 5.2.
-/

public section

namespace Papers.arxiv_2205_00595.SolidTorus

open Finset Metric Set Topology
open Papers.arxiv_2205_00595.CP2Nine
open TauCeti

/-- The $6$ lateral boundary triangles of the prism realization of $B_{14}'$. -/
def octSideTriangles : Finset (Finset (Fin 6)) :=
  { {0, 3, 1}, {4, 3, 1}, {2, 5, 1}, {5, 4, 1}, {0, 2, 3}, {2, 5, 3} }

/-- The $8$ lateral boundary triangles of the prism realization of $L_{14}$. -/
def l14SideTriangles : Finset (Finset (Fin 7)) :=
  { {0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 5, 6}, {0, 6, 1}, {1, 5, 2}, {2, 5, 4} }

lemma octSide_mem_B14Prime {y : AbstractSimplicialComplex.Realization cp2NineSubdiv}
    {t : Finset (Fin 6)} (ht : t ∈ octSideTriangles)
    (hs : y.1.support ⊆ t.image octVertexEmbed) : y ∈ B14PrimeSet := by
  rw [mem_B14PrimeSet_iff, b14Prime_eq, mem_ofFacetsFinset_iff]
  refine ⟨cp2NineSubdiv.isRelLowerSet_faces.prop_of_mem
    (AbstractSimplicialComplex.support_mem _ y), ?_⟩
  simp only [octSideTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact ⟨{.orig 4, .orig 1, .orig 7, .orig 8}, by simp [b14PrimeFacetsLocal_def],
        hs.trans (by decide)⟩
    | exact ⟨{.orig 1, .orig 2, .orig 7, .orig 8}, by simp [b14PrimeFacetsLocal_def],
        hs.trans (by decide)⟩
    | exact ⟨{.orig 2, .orig 5, .orig 7, .orig 8}, by simp [b14PrimeFacetsLocal_def],
        hs.trans (by decide)⟩

lemma l14Side_mem_B14DoublePrime {y : AbstractSimplicialComplex.Realization cp2NineSubdiv}
    {t : Finset (Fin 7)} (ht : t ∈ l14SideTriangles)
    (hs : y.1.support ⊆ t.image l14VertexEmbed) : y ∈ B14DoublePrimeSet := by
  rw [mem_B14DoublePrimeSet_iff, B14DoublePrime_def, mem_ofFacetsFinset_iff]
  refine ⟨cp2NineSubdiv.isRelLowerSet_faces.prop_of_mem (AbstractSimplicialComplex.support_mem _ y),
    insert .mid14 (t.image l14VertexEmbed), ?_, hs.trans (Finset.subset_insert _ _)⟩
  simp only [l14SideTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma b147Triangles_eq_union :
    B147Triangles = octSideTriangles.image (Finset.image octVertexEmbed) ∪
      l14SideTriangles.image (Finset.image l14VertexEmbed) := by decide

private lemma mem_B147Set_iff_exists_triangle
    (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    x ∈ B147Set ↔ ∃ t ∈ B147Triangles, x.1.support ⊆ t := by
  change x.1.support ∈ B147 ↔ _; rw [B147_eq_ofFacets, mem_ofFacetsFinset_iff]
  exact ⟨fun ⟨_, t, ht, hs⟩ => ⟨t, ht, hs⟩, fun ⟨t, ht, hs⟩ =>
    ⟨cp2NineSubdiv.isRelLowerSet_faces.prop_of_mem
      (AbstractSimplicialComplex.support_mem _ x), t, ht, hs⟩⟩

private lemma prismToB14Prime_lateral_mem_B147 (q : prismSet)
    (hlat : q.1.1 = 0 ∨ q.1.2.1 = 0 ∨ q.1.1 + q.1.2.1 = 1) :
    (prismToB14Prime q).1 ∈ B147Set := by
  rw [mem_B147Set_iff_exists_triangle, b147Triangles_eq_union]
  have hsub_of (t : Finset (Fin 6)) (ht : t ∈ octSideTriangles)
      (hz : ∀ i : Fin 6, i ∉ t → prismToB14PrimeWeights q.1 i = 0) :
      ∃ τ ∈ octSideTriangles.image (Finset.image octVertexEmbed) ∪
        l14SideTriangles.image (Finset.image l14VertexEmbed),
        (prismToB14Prime q).1.1.support ⊆ τ := by
    refine ⟨t.image octVertexEmbed, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht),
      fun v hv => ?_⟩
    rw [Finsupp.mem_support_iff] at hv
    obtain ⟨i, rfl⟩ : ∃ i, octVertexEmbed i = v := by
      by_contra hno
      exact hv (b14Prime_apply_eq_zero_of_notMem_range (prismToB14Prime q) (by simpa using hno))
    rw [prismToB14Prime_apply_oct] at hv
    exact Finset.mem_image_of_mem _ (by by_contra hit; exact hv (hz i hit))
  have hfin (t : Finset (Fin 6)) (ht : t ∈ octSideTriangles)
      (hz : ∀ i : Fin 6, i ∉ t →
        (if q.1.1 + q.1.2.1 ≤ (q.1.2.2 + 1) / 2 then
          ![(q.1.2.2 + 1) / 2 - q.1.1 - q.1.2.1, q.1.1, q.1.2.1, 1 - (q.1.2.2 + 1) / 2, 0, 0]
         else if q.1.1 ≤ (q.1.2.2 + 1) / 2 then
          ![0, q.1.1, (q.1.2.2 + 1) / 2 - q.1.1, 1 - q.1.1 - q.1.2.1, 0,
            q.1.1 + q.1.2.1 - (q.1.2.2 + 1) / 2]
         else ![0, (q.1.2.2 + 1) / 2, 0, 1 - q.1.1 - q.1.2.1,
            q.1.1 - (q.1.2.2 + 1) / 2, q.1.2.1]) i = 0) :=
    hsub_of t ht fun i hi => by rw [prismToB14PrimeWeights_def]; exact hz i hi
  rcases hlat with hu | hv | huv
  · by_cases c1 : q.1.1 + q.1.2.1 ≤ (q.1.2.2 + 1) / 2
    · exact hfin {0, 2, 3} (by decide) (fun i hi => by
        fin_cases i <;> simp at hi <;> split_ifs <;> simp;
          linarith [q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2])
    · exact hfin {2, 5, 3} (by decide) (fun i hi => by
        fin_cases i <;> simp at hi <;> split_ifs <;> simp <;>
          linarith [q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2])
  · by_cases c1 : q.1.1 + q.1.2.1 ≤ (q.1.2.2 + 1) / 2
    · exact hfin {0, 3, 1} (by decide) (fun i hi => by
        fin_cases i <;> simp at hi <;> split_ifs <;> simp;
          linarith [q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2])
    · by_cases c2 : q.1.1 ≤ (q.1.2.2 + 1) / 2
      · exact hfin {0, 3, 1} (by decide) (fun i hi => by
          fin_cases i <;> simp at hi <;> split_ifs <;> simp <;>
            linarith [q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2])
      · exact hfin {4, 3, 1} (by decide) (fun i hi => by
          fin_cases i <;> simp at hi <;> split_ifs <;> simp;
            linarith [q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2])
  · by_cases c1 : q.1.1 + q.1.2.1 ≤ (q.1.2.2 + 1) / 2
    · exact hfin {2, 5, 1} (by decide) (fun i hi => by
        fin_cases i <;> simp at hi <;> split_ifs <;> simp <;>
          linarith [q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2])
    · by_cases c2 : q.1.1 ≤ (q.1.2.2 + 1) / 2
      · exact hfin {2, 5, 1} (by decide) (fun i hi => by
          fin_cases i <;> simp at hi <;> split_ifs <;> simp;
            linarith [q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2])
      · exact hfin {5, 4, 1} (by decide) (fun i hi => by
          fin_cases i <;> simp at hi <;> split_ifs <;> simp;
            linarith [q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2])

private lemma prismToB14DoublePrime_lateral_mem_B147 (q : prismSet)
    (hlat : q.1.1 = 0 ∨ q.1.2.1 = 0 ∨ q.1.1 + q.1.2.1 = 1) :
    (prismToB14DoublePrime q).1 ∈ B147Set := by
  rw [mem_B147Set_iff_exists_triangle, b147Triangles_eq_union]
  have hbnd : q.1 ∈ frontier prismSet := by
    rw [frontier_prismSet]; refine ⟨q.2, ?_⟩
    rcases hlat with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  let x := l14ToPrismBdry.symm ⟨q.1, hbnd⟩
  have hmem_p : l14ToPrismRaw x ∈ prismSet :=
    isCompact_prismSet.isClosed.closure_eq ▸
      frontier_subset_closure (l14ToPrismRaw_mem_frontier x)
  have hq_eq : q = ⟨l14ToPrismRaw x, hmem_p⟩ :=
    Subtype.ext (congrArg Subtype.val (l14ToPrismBdry.apply_symm_apply ⟨q.1, hbnd⟩)).symm
  have hval : (prismToB14DoublePrime q).1.1 = Finsupp.mapDomain l14VertexEmbed x.1 := by
    rw [hq_eq]; exact prismToB14DoublePrime_bdry x
  have hsub_of (t : Finset (Fin 7)) (ht : t ∈ l14SideTriangles)
      (hz : ∀ i : Fin 7, i ∉ t → prismToL14Weights q.1 i = 0) :
      ∃ τ ∈ octSideTriangles.image (Finset.image octVertexEmbed) ∪
        l14SideTriangles.image (Finset.image l14VertexEmbed),
        (prismToB14DoublePrime q).1.1.support ⊆ τ := by
    refine ⟨t.image l14VertexEmbed, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht),
      fun v hv => ?_⟩
    rw [hval, Finsupp.mem_support_iff] at hv
    obtain ⟨i, rfl⟩ : ∃ i, l14VertexEmbed i = v := by
      by_contra hno
      exact hv (Finsupp.mapDomain_of_notMem_range
        (f := l14VertexEmbed) (a := v) x.1 (fun ⟨i, hi⟩ => hno ⟨i, hi⟩))
    have hsub := congrArg Subtype.val (l14ToPrismBdry.apply_symm_apply ⟨q.1, hbnd⟩)
    change l14ToPrismRaw x = q.1 at hsub
    rw [Finsupp.mapDomain_apply_of_injective l14VertexEmbed.injective x.1 i,
      ← prismToL14Weights_left_inv x i, hsub] at hv
    exact Finset.mem_image_of_mem _ (by by_contra hit; exact hv (hz i hit))
  by_cases htop : q.1.2.2 = 1
  · rcases hlat with hu | hv | huv
    · exact hsub_of {1, 5, 2} (by decide)
        (fun i hi => by fin_cases i <;> simp at hi <;> simp [prismToL14Weights_def, htop, hu])
    · exact hsub_of {0, 5, 6} (by decide)
        (fun i hi => by fin_cases i <;> simp at hi <;> simp [prismToL14Weights_def, htop, hv])
    · have hw0 : 1 - q.1.1 - q.1.2.1 = 0 := by linarith
      exact hsub_of {0, 6, 1} (by decide)
        (fun i hi => by fin_cases i <;> simp at hi <;> simp [prismToL14Weights_def, htop, hw0])
  · by_cases hbot : q.1.2.2 = -1
    · have hn1 : (-1 : ℝ) ≠ 1 := by norm_num
      rcases hlat with hu | hv | huv
      · exact hsub_of {2, 5, 4} (by decide)
          (fun i hi => by
            fin_cases i <;> simp at hi <;> simp [prismToL14Weights_def, hbot, hn1, hu])
      · exact hsub_of {0, 3, 4} (by decide)
          (fun i hi => by
            fin_cases i <;> simp at hi <;> simp [prismToL14Weights_def, hbot, hn1, hv])
      · have hw0 : 1 - q.1.1 - q.1.2.1 = 0 := by linarith
        exact hsub_of {0, 2, 3} (by decide)
          (fun i hi => by
            fin_cases i <;> simp at hi <;> simp [prismToL14Weights_def, hbot, hn1, hw0])
    · by_cases hv : q.1.2.1 = 0
      · by_cases hd1 : 2 ≤ 2 * ((q.1.2.2 + 1) / 2) + q.1.1
        · exact hsub_of {0, 5, 6} (by decide) (fun i hi => by
            fin_cases i <;> simp at hi <;> simp [prismToL14Weights_def, htop, hbot, hv, hd1])
        · by_cases hd2 : 2 * ((q.1.2.2 + 1) / 2) ≤ q.1.1
          · exact hsub_of {0, 3, 4} (by decide) (fun i hi => by
              fin_cases i <;> simp at hi <;> simp [prismToL14Weights_def, htop, hbot, hv, hd1, hd2])
          · exact hsub_of {0, 4, 5} (by decide) (fun i hi => by
              fin_cases i <;> simp at hi <;> simp [prismToL14Weights_def, htop, hbot, hv, hd1, hd2])
      · by_cases hw0 : 1 - q.1.1 - q.1.2.1 = 0
        · by_cases hd3 : 1 + q.1.2.1 ≤ 2 * ((q.1.2.2 + 1) / 2)
          · exact hsub_of {0, 6, 1} (by decide) (fun i hi => by
              fin_cases i <;> simp at hi <;> simp [prismToL14Weights_def, htop, hbot, hv, hw0, hd3])
          · by_cases hd4 : 2 * ((q.1.2.2 + 1) / 2) ≤ 1 - q.1.2.1
            · exact hsub_of {0, 2, 3} (by decide) (fun i hi => by
                fin_cases i <;> simp at hi <;>
                  simp [prismToL14Weights_def, htop, hbot, hv, hw0, hd3, hd4])
            · exact hsub_of {0, 1, 2} (by decide) (fun i hi => by
                fin_cases i <;> simp at hi <;>
                  simp [prismToL14Weights_def, htop, hbot, hv, hw0, hd3, hd4])
        · have hu : q.1.1 = 0 := by
            rcases hlat with h | h | h
            · exact h
            · exact absurd h hv
            · exfalso; apply hw0; linarith
          by_cases hd5 : 1 - q.1.1 - q.1.2.1 ≤ (q.1.2.2 + 1) / 2
          · exact hsub_of {1, 5, 2} (by decide) (fun i hi => by
              fin_cases i <;> simp at hi <;> simp [prismToL14Weights_def, htop, hbot, hv, hw0, hd5])
          · exact hsub_of {2, 5, 4} (by decide) (fun i hi => by
              fin_cases i <;> simp at hi <;> simp [prismToL14Weights_def, htop, hbot, hv, hw0, hd5])

/-- Under `solidTorusHomeomorphB14`, the boundary torus $\partial(S^1 \times D^2)$ maps
homeomorphically onto $B_{147} = B_1 \cap B_4 \cap B_7 = \partial B_{14}$. -/
theorem solidTorusHomeomorphB14_boundary :
    solidTorusHomeomorphB14 '' Set.range TauCeti.SolidTorus.boundaryInclusion = B147Set := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨_, ⟨q, rfl⟩, rfl⟩, rfl⟩
    let p := TauCeti.SolidTorus.boundaryInclusion q
    have hp : (p.1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp [p]
    rw [diskToDelta2_sphere_iff] at hp
    by_cases hpu : 0 ≤ (p.2 : ℂ).im
    · rw [solidTorusHomeomorphB14_apply_upper ⟨p, hpu⟩, fUpper_val]
      exact prismToB14Prime_lateral_mem_B147 (upperToPrism ⟨p, hpu⟩) hp
    · have hpl : p ∈ lowerSolidTorus := le_of_not_ge hpu
      rw [solidTorusHomeomorphB14_apply_lower ⟨p, hpl⟩, fLower_val]
      apply prismToB14DoublePrime_lateral_mem_B147 (lowerToPrism ⟨p, hpl⟩)
      have hre := Complex.abs_re_le_norm (p.2 : ℂ); rw [Circle.norm_coe] at hre
      have htw := norm_twistArc (abs_le.mp hre).1 (abs_le.mp hre).2
      have hsp : (twistBall p).1 ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, twistBall_val, norm_mul, htw, one_mul]
        exact mem_sphere_zero_iff_norm.mp ((diskToDelta2_sphere_iff p.1).mpr hp)
      exact (diskToDelta2_sphere_iff (twistBall p)).mp hsp
  · intro y hy
    rw [mem_B147Set_iff_exists_triangle, b147Triangles_eq_union] at hy
    obtain ⟨_, ht, hs⟩ := hy
    rcases Finset.mem_union.mp ht with hto | htl
    · obtain ⟨t, ht_mem, rfl⟩ := Finset.mem_image.mp hto
      have hy1 : y ∈ B14PrimeSet := octSide_mem_B14Prime ht_mem hs
      let q := prismToB14Prime.symm ⟨y, hy1⟩; let p := upperToPrism.symm q
      have h0 {i : Fin 6} (hi : i ∉ t) : y.1 (octVertexEmbed i) = 0 := by
        by_contra hne
        obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp (hs (Finsupp.mem_support_iff.mpr hne))
        exact hi (octVertexEmbed.injective hij ▸ hj)
      have hlat : q.1.1 = 0 ∨ q.1.2.1 = 0 ∨ q.1.1 + q.1.2.1 = 1 := by
        obtain ⟨_, _, hs6⟩ := b14Prime_support_oct ⟨y, hy1⟩
        rw [Fin.sum_univ_six] at hs6
        have hqval : q.1 = b14PrimeToPrismRaw ⟨y, hy1⟩ := rfl
        rw [hqval]
        simp only [b14PrimeToPrismRaw_def, Fin.sum_univ_six, cOct_def, octVertexEmbed_apply,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Fin.isValue,
          Matrix.cons_val] at hs6 ⊢
        simp only [octSideTriangles, Finset.mem_insert, Finset.mem_singleton] at ht_mem
        rcases ht_mem with rfl | rfl | rfl | rfl | rfl | rfl
        · have hz2 := h0 (by decide : (2 : Fin 6) ∉ _); have hz5 := h0 (by decide : (5 : Fin 6) ∉ _)
          simp only [octVertexEmbed_apply, Fin.isValue, Matrix.cons_val] at hz2 hz5
          right; left; linarith
        · have hz2 := h0 (by decide : (2 : Fin 6) ∉ _); have hz5 := h0 (by decide : (5 : Fin 6) ∉ _)
          simp only [octVertexEmbed_apply, Fin.isValue, Matrix.cons_val] at hz2 hz5
          right; left; linarith
        · have hz0 := h0 (by decide : (0 : Fin 6) ∉ _); have hz3 := h0 (by decide : (3 : Fin 6) ∉ _)
          simp only [octVertexEmbed_apply, Fin.isValue, Matrix.cons_val] at hz0 hz3
          right; right; linarith
        · have hz0 := h0 (by decide : (0 : Fin 6) ∉ _); have hz3 := h0 (by decide : (3 : Fin 6) ∉ _)
          simp only [octVertexEmbed_apply, Fin.isValue, Matrix.cons_val] at hz0 hz3
          right; right; linarith
        · have hz1 := h0 (by decide : (1 : Fin 6) ∉ _); have hz4 := h0 (by decide : (4 : Fin 6) ∉ _)
          simp only [octVertexEmbed_apply, Fin.isValue, Matrix.cons_val] at hz1 hz4
          left; linarith
        · have hz1 := h0 (by decide : (1 : Fin 6) ∉ _); have hz4 := h0 (by decide : (4 : Fin 6) ∉ _)
          simp only [octVertexEmbed_apply, Fin.isValue, Matrix.cons_val] at hz1 hz4
          left; linarith
      refine ⟨solidTorusHomeomorphB14 p.1, ⟨p.1, ?_, rfl⟩, ?_⟩
      · rw [TauCeti.SolidTorus.range_boundaryInclusion, Set.mem_ofPred_eq,
          ← mem_sphere_zero_iff_norm, diskToDelta2_sphere_iff]
        have huq : (upperToPrism p).1 = q.1 :=
          congrArg Subtype.val (upperToPrism.apply_symm_apply q)
        rw [upperToPrism_val] at huq
        rw [← congrArg Prod.fst huq, ← congrArg (fun r : R3 => r.2.1) huq] at hlat
        exact hlat
      · apply Subtype.ext
        rw [solidTorusHomeomorphB14_apply_upper p, fUpper_val]
        change (prismToB14Prime (upperToPrism (upperToPrism.symm q))).1.1 = y.1
        rw [upperToPrism.apply_symm_apply, prismToB14Prime.apply_symm_apply]
    · obtain ⟨t, ht_mem, rfl⟩ := Finset.mem_image.mp htl
      have hy2 : y ∈ B14DoublePrimeSet := l14Side_mem_B14DoublePrime ht_mem hs
      let q := prismToB14DoublePrime.symm ⟨y, hy2⟩; let p := lowerToPrism.symm q
      have hy0 (v : CP2SubdivVertex) (hv : v ∉ Set.range l14VertexEmbed) : y.1 v = 0 := by
        by_contra hne
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hs (Finsupp.mem_support_iff.mpr hne))
        exact hv ⟨i, rfl⟩
      have h0 {i : Fin 7} (hi : i ∉ t) : y.1 (l14VertexEmbed i) = 0 := by
        by_contra hne
        obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp (hs (Finsupp.mem_support_iff.mpr hne))
        exact hi (l14VertexEmbed.injective hij ▸ hj)
      have hs7 : ∑ i : Fin 7, y.1 (l14VertexEmbed i) = 1 := by
        have hsum := AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv y
        rw [← Finset.sum_image (fun a _ b _ h => l14VertexEmbed.injective h)]
        refine (Finset.sum_subset (fun v hv => ?_)
          (fun _ _ hv => Finsupp.notMem_support_iff.mp hv)).symm.trans hsum
        by_contra hnot
        exact Finsupp.mem_support_iff.mp hv (hy0 v fun ⟨i, hi⟩ =>
          hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))
      obtain ⟨x0, hx0_coord, _⟩ := mkRealization_l14 (fun i => y.1 (l14VertexEmbed i)) t
        ((by decide : l14SideTriangles ⊆ l14Triangles7) ht_mem)
        (fun i => AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv y _)
        hs7 (fun _ hi => h0 hi)
      have hval : Finsupp.mapDomain l14VertexEmbed x0.1 = y.1 := by
        ext v; by_cases hv : v ∈ Set.range l14VertexEmbed
        · obtain ⟨i, rfl⟩ := hv
          rw [Finsupp.mapDomain_apply_of_injective l14VertexEmbed.injective, hx0_coord]
        · rw [Finsupp.mapDomain_of_notMem_range
            (f := l14VertexEmbed) (a := v) x0.1 hv, hy0 v hv]
      have hmem_p : l14ToPrismRaw x0 ∈ prismSet :=
        isCompact_prismSet.isClosed.closure_eq ▸
          frontier_subset_closure (l14ToPrismRaw_mem_frontier x0)
      have hq_eq : q = ⟨l14ToPrismRaw x0, hmem_p⟩ := by
        apply prismToB14DoublePrime.injective; rw [prismToB14DoublePrime.apply_symm_apply]
        apply Subtype.ext; apply Subtype.ext; rw [prismToB14DoublePrime_bdry]; exact hval.symm
      have hlat : q.1.1 = 0 ∨ q.1.2.1 = 0 ∨ q.1.1 + q.1.2.1 = 1 := by
        have hqval : q.1 = l14ToPrismRaw x0 := congrArg Subtype.val hq_eq
        rw [Fin.sum_univ_seven] at hs7; rw [hqval, l14ToPrismRaw_def]
        simp only [Fin.sum_univ_seven, cL14_def, l14VertexEmbed_apply, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Fin.isValue, Matrix.cons_val, hx0_coord]
          at hs7 ⊢
        simp only [l14SideTriangles, Finset.mem_insert, Finset.mem_singleton] at ht_mem
        rcases ht_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hz3 := h0 (by decide : (3 : Fin 7) ∉ _); have hz4 := h0 (by decide : (4 : Fin 7) ∉ _)
          have hz5 := h0 (by decide : (5 : Fin 7) ∉ _); have hz6 := h0 (by decide : (6 : Fin 7) ∉ _)
          simp only [l14VertexEmbed_apply, Fin.isValue, Matrix.cons_val] at hz3 hz4 hz5 hz6
          right; right; linarith
        · have hz1 := h0 (by decide : (1 : Fin 7) ∉ _); have hz4 := h0 (by decide : (4 : Fin 7) ∉ _)
          have hz5 := h0 (by decide : (5 : Fin 7) ∉ _); have hz6 := h0 (by decide : (6 : Fin 7) ∉ _)
          simp only [l14VertexEmbed_apply, Fin.isValue, Matrix.cons_val] at hz1 hz4 hz5 hz6
          right; right; linarith
        · have hz1 := h0 (by decide : (1 : Fin 7) ∉ _); have hz2 := h0 (by decide : (2 : Fin 7) ∉ _)
          simp only [l14VertexEmbed_apply, Fin.isValue, Matrix.cons_val] at hz1 hz2
          right; left; linarith
        · have hz1 := h0 (by decide : (1 : Fin 7) ∉ _); have hz2 := h0 (by decide : (2 : Fin 7) ∉ _)
          simp only [l14VertexEmbed_apply, Fin.isValue, Matrix.cons_val] at hz1 hz2
          right; left; linarith
        · have hz1 := h0 (by decide : (1 : Fin 7) ∉ _); have hz2 := h0 (by decide : (2 : Fin 7) ∉ _)
          simp only [l14VertexEmbed_apply, Fin.isValue, Matrix.cons_val] at hz1 hz2
          right; left; linarith
        · have hz2 := h0 (by decide : (2 : Fin 7) ∉ _); have hz3 := h0 (by decide : (3 : Fin 7) ∉ _)
          have hz4 := h0 (by decide : (4 : Fin 7) ∉ _); have hz5 := h0 (by decide : (5 : Fin 7) ∉ _)
          simp only [l14VertexEmbed_apply, Fin.isValue, Matrix.cons_val] at hz2 hz3 hz4 hz5
          right; right; linarith
        · have hz0 := h0 (by decide : (0 : Fin 7) ∉ _); have hz3 := h0 (by decide : (3 : Fin 7) ∉ _)
          have hz6 := h0 (by decide : (6 : Fin 7) ∉ _)
          simp only [l14VertexEmbed_apply, Fin.isValue, Matrix.cons_val] at hz0 hz3 hz6
          left; linarith
        · have hz0 := h0 (by decide : (0 : Fin 7) ∉ _); have hz3 := h0 (by decide : (3 : Fin 7) ∉ _)
          have hz6 := h0 (by decide : (6 : Fin 7) ∉ _)
          simp only [l14VertexEmbed_apply, Fin.isValue, Matrix.cons_val] at hz0 hz3 hz6
          left; linarith
      refine ⟨solidTorusHomeomorphB14 p.1, ⟨p.1, ?_, rfl⟩, ?_⟩
      · rw [TauCeti.SolidTorus.range_boundaryInclusion, Set.mem_ofPred_eq,
          ← mem_sphere_zero_iff_norm, diskToDelta2_sphere_iff]
        have hlq : (lowerToPrism p).1 = q.1 :=
          congrArg Subtype.val (lowerToPrism.apply_symm_apply q)
        rw [lowerToPrism_val] at hlq
        have hlq1 : (diskToDelta2 (twistBall p.1)).1.1 = q.1.1 := congrArg Prod.fst hlq
        have hlq2 : (diskToDelta2 (twistBall p.1)).1.2 = q.1.2.1 :=
          congrArg (fun r : R3 => r.2.1) hlq
        have hre := Complex.abs_re_le_norm (p.1.2 : ℂ); rw [Circle.norm_coe] at hre
        have htw := norm_twistArc (abs_le.mp hre).1 (abs_le.mp hre).2
        have hsp : (diskToDelta2 (twistBall p.1)).1.1 = 0 ∨
          (diskToDelta2 (twistBall p.1)).1.2 = 0 ∨
          (diskToDelta2 (twistBall p.1)).1.1 + (diskToDelta2 (twistBall p.1)).1.2 = 1 := by
          rw [hlq1, hlq2]; exact hlat
        have hnorm1 := mem_sphere_zero_iff_norm.mp ((diskToDelta2_sphere_iff _).mpr hsp)
        rw [twistBall_val, norm_mul, htw, one_mul] at hnorm1
        exact (diskToDelta2_sphere_iff p.1.1).mp (mem_sphere_zero_iff_norm.mpr hnorm1)
      · apply Subtype.ext
        rw [solidTorusHomeomorphB14_apply_lower p, fLower_val]
        change (prismToB14DoublePrime (lowerToPrism (lowerToPrism.symm q))).1.1 = y.1
        rw [lowerToPrism.apply_symm_apply, prismToB14DoublePrime.apply_symm_apply]

end Papers.arxiv_2205_00595.SolidTorus
