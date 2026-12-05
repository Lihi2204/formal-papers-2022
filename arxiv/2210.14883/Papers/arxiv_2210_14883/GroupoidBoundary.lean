module

/- Source paper attribution (adapted work):
   Adapted from: Slava Naprienko, "Integrability of the Six-Vertex Model and the Yang-Baxter
   Groupoid", arXiv:2210.14883 (v1), https://arxiv.org/abs/2210.14883.
   Copyright (c) 2022 Slava Naprienko, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import «Papers».arxiv_2210_14883.YangBaxterGroupoid

/-!
# Zariski-Open Boundary Witnesses and Refutations for the Yang-Baxter Groupoid

This module constructs explicit $\mathbb{C}$-valued six-vertex matrices in $S_{\mathrm{nff}}$
demonstrating that the non-free-fermionic locus is not closed under Yang-Baxter composition along
matching $\Delta$-fibers, and derives formal refutations of total associativity for the partial
groupoid structures of `arXiv:2210.14883v1` (Section 4.2 and Appendix B):

1. **Boundary witnesses**: `SixVertex.nffBoundaryU`, `SixVertex.nffBoundaryVDiag`,
   `SixVertex.nffBoundaryVSing`, and `SixVertex.nffBoundaryV2` in $S_{\mathrm{nff}}(\mathbb{C})$.
   The pairs $(u, v_{\mathrm{diag}})$ and $(u, v_{\mathrm{sing}})$ satisfy the $\Delta$-matching
   composability condition $\Delta(u) = \Delta(v^{-1})$, yet $u * v_{\mathrm{diag}}$ exits
   $S^\times$ onto the diagonal locus ($b_1 = b_2 = 0$) and $u * v_{\mathrm{sing}}$ exits
   $\mathrm{GL}_4(\mathbb{C})$ ($\det = 0$). Meanwhile, $(u * u) * v_2$ exits $S_{\mathrm{nff}}$
   onto the diagonal locus despite both $u * u$ and $u * v_2$ lying in $S_{\mathrm{nff}}$.
2. **Groupoid refutations (`NffGroupoidElem ℂ`)**: `SixVertex.nffBoundaryElemU`,
   `SixVertex.nffBoundaryElemVDiag`, `SixVertex.nffBoundaryElemVSing`, and
   `SixVertex.nffBoundaryElemV2` satisfy $\mathrm{dom}([u]) = \mathrm{ran}([v_{\mathrm{diag}}])$
   and $\mathrm{dom}([u]) = \mathrm{ran}([v_{\mathrm{sing}}])$ while having undefined `nffMul?`
   products (refuting literal $\Delta$-fiber closure in `ybgroupoid.tex` lines 614 and 626), and
   $([u], [u], [v_2])$ refutes associativity
   (`SixVertex.not_isAssociative_nffInvertibleMagmoid_complex`) and the existence of an
   `AlgebraicGroupoid` structure on `NffGroupoidElem ℂ` with `nffMul?`
   (`SixVertex.not_exists_algebraicGroupoid_nffGroupoidElem_complex`), refuting Lemma 4.4 and
   Corollary 4.5 (`ybgroupoid.tex` lines 620 and 658).
3. **Projective and conjecture refutations**: the same triple refutes associativity of
   `projSixVertexNffInvertibleMagmoid` and `projSixVertexSTimesInvertibleMagmoid` (Appendix B,
   `ybgroupoid.tex` line 774), and refutes the partial reading
   `YangBaxter.PartialYBAssociativityConjecture ℂ (Fin 2 → ℂ)` of Conjecture B.2
   (`ybgroupoid.tex` lines 783–786) via the `IsYBUniqueSet` image of `SixVertexNff ℂ` in
   $\mathrm{End}_{\mathbb{C}}(\mathbb{C}^2 \otimes \mathbb{C}^2)$.

## Main declarations

* `SixVertex.nffBoundaryU`, `SixVertex.nffBoundaryVDiag`, `SixVertex.nffBoundaryVSing`,
  `SixVertex.nffBoundaryV2`, `SixVertex.nffBoundaryVDiag_composable`,
  `SixVertex.nffBoundaryVDiag_compose_eq`, `SixVertex.nffBoundaryVSing_composable`,
  `SixVertex.nffBoundaryVSing_compose_det_eq_zero`, `SixVertex.nffBoundaryV2_triple_exits_nff`.
* `SixVertex.nffBoundaryElemU`, `SixVertex.nffBoundaryElemVDiag`,
  `SixVertex.nffBoundaryElemVSing`, `SixVertex.nffBoundaryElemV2`,
  `SixVertex.nffBoundaryElemU_dom_eq_vDiag_ran`, `SixVertex.nffBoundaryElemU_mul_vDiag_eq_none`,
  `SixVertex.nffBoundaryElemU_dom_eq_vSing_ran`, `SixVertex.nffBoundaryElemU_mul_vSing_eq_none`,
  `SixVertex.nffBoundaryElemU_mul_self_isSome`, `SixVertex.nffBoundaryElemU_mul_v2_isSome`,
  `SixVertex.nffBoundaryElem_left_assoc_eq_none`, `SixVertex.nffBoundaryElem_right_assoc_eq_none`.
* `SixVertex.not_isAssociative_nffInvertibleMagmoid_complex`,
  `SixVertex.not_exists_algebraicGroupoid_nffGroupoidElem_complex`,
  `SixVertex.not_isAssociative_projSixVertexNffInvertibleMagmoid_complex`,
  `SixVertex.not_isAssociative_projSixVertexSTimesInvertibleMagmoid_complex`,
  `SixVertex.not_partialYBAssociativityConjecture_complex`.
-/

open scoped MatrixGroups TensorProduct

@[expose] public section

namespace Papers.arxiv_2210_14883.SixVertex

open Papers.arxiv_2210_14883.YangBaxter

/-! ### 1. Boundary Witnesses in $S_{\mathrm{nff}}(\mathbb{C})$ -/

section BoundaryWitnesses

/-- Witness $u = \mathrm{ofWeights}(2, 2, 1, 1, 3, 3) \in S_{\mathrm{nff}}(\mathbb{C})$. -/
noncomputable def nffBoundaryU : GL (Fin 4) ℂ :=
  glOfWeights 2 2 1 1 3 3 (by norm_num) (by norm_num) (by norm_num)

/-- Witness $v_{\mathrm{diag}} = \mathrm{ofWeights}(-4, -4, 1, 1, 3, 3)
\in S_{\mathrm{nff}}(\mathbb{C})$. -/
noncomputable def nffBoundaryVDiag : GL (Fin 4) ℂ :=
  glOfWeights (-4) (-4) 1 1 3 3 (by norm_num) (by norm_num) (by norm_num)

/-- Witness $v_{\mathrm{sing}} = \mathrm{ofWeights}(1, 1, 2, 2, 3, 3)
\in S_{\mathrm{nff}}(\mathbb{C})$. -/
noncomputable def nffBoundaryVSing : GL (Fin 4) ℂ :=
  glOfWeights 1 1 2 2 3 3 (by norm_num) (by norm_num) (by norm_num)

/-- Witness $v_2 = \mathrm{ofWeights}(-15, -15, 6, 6, 9, 9) \in S_{\mathrm{nff}}(\mathbb{C})$. -/
noncomputable def nffBoundaryV2 : GL (Fin 4) ℂ :=
  glOfWeights (-15) (-15) 6 6 9 9 (by norm_num) (by norm_num) (by norm_num)

theorem nffBoundaryU_mem_sixVertexNff : nffBoundaryU ∈ SixVertexNff ℂ := by
  refine ⟨⟨⟨glOfWeights_mem_sixVertexSubgroup .., by simp [nffBoundaryU],
    by simp [nffBoundaryU]⟩, by simp [nffBoundaryU], by simp [nffBoundaryU]⟩, ?_⟩
  rw [isNonFreeFermionic_iff_quadric_ne (by simp [nffBoundaryU]) (by simp [nffBoundaryU])]
  simp [nffBoundaryU]; norm_num

theorem nffBoundaryVDiag_mem_sixVertexNff : nffBoundaryVDiag ∈ SixVertexNff ℂ := by
  refine ⟨⟨⟨glOfWeights_mem_sixVertexSubgroup .., by simp [nffBoundaryVDiag],
    by simp [nffBoundaryVDiag]⟩, by simp [nffBoundaryVDiag], by simp [nffBoundaryVDiag]⟩, ?_⟩
  rw [isNonFreeFermionic_iff_quadric_ne (by simp [nffBoundaryVDiag]) (by simp [nffBoundaryVDiag])]
  simp [nffBoundaryVDiag]; norm_num

theorem nffBoundaryVSing_mem_sixVertexNff : nffBoundaryVSing ∈ SixVertexNff ℂ := by
  refine ⟨⟨⟨glOfWeights_mem_sixVertexSubgroup .., by simp [nffBoundaryVSing],
    by simp [nffBoundaryVSing]⟩, by simp [nffBoundaryVSing], by simp [nffBoundaryVSing]⟩, ?_⟩
  rw [isNonFreeFermionic_iff_quadric_ne (by simp [nffBoundaryVSing]) (by simp [nffBoundaryVSing])]
  simp [nffBoundaryVSing]; norm_num

theorem nffBoundaryV2_mem_sixVertexNff : nffBoundaryV2 ∈ SixVertexNff ℂ := by
  refine ⟨⟨⟨glOfWeights_mem_sixVertexSubgroup .., by simp [nffBoundaryV2],
    by simp [nffBoundaryV2]⟩, by simp [nffBoundaryV2], by simp [nffBoundaryV2]⟩, ?_⟩
  rw [isNonFreeFermionic_iff_quadric_ne (by simp [nffBoundaryV2]) (by simp [nffBoundaryV2])]
  simp [nffBoundaryV2]; norm_num

theorem nffBoundaryVDiag_composable :
    IsYBComposableWeights nffBoundaryU.1 nffBoundaryVDiag.1 := by
  rw [isYBComposableWeights_iff_deltaPair_inv nffBoundaryU_mem_sixVertexNff.1
    nffBoundaryVDiag_mem_sixVertexNff.1, deltaPair_def, deltaPair_def,
    delta1_inv nffBoundaryVDiag_mem_sixVertexNff.1,
    delta2_inv nffBoundaryVDiag_mem_sixVertexNff.1, Prod.mk.injEq]
  simp [nffBoundaryU, nffBoundaryVDiag, delta1_def, delta2_def]
  norm_num

theorem nffBoundaryVDiag_compose_eq :
    ybComposeMat nffBoundaryU.1 nffBoundaryVDiag.1 = ofWeights (-9) (-9) 0 0 9 9 := by
  apply (isSixVertexMat_ybComposeMat _ _).ext (isSixVertexMat_ofWeights ..) <;>
    simp [nffBoundaryU, nffBoundaryVDiag, wA1_dualMat] <;> norm_num

theorem nffBoundaryVSing_composable :
    IsYBComposableWeights nffBoundaryU.1 nffBoundaryVSing.1 := by
  rw [isYBComposableWeights_iff_deltaPair_inv nffBoundaryU_mem_sixVertexNff.1
    nffBoundaryVSing_mem_sixVertexNff.1, deltaPair_def, deltaPair_def,
    delta1_inv nffBoundaryVSing_mem_sixVertexNff.1,
    delta2_inv nffBoundaryVSing_mem_sixVertexNff.1, Prod.mk.injEq]
  simp [nffBoundaryU, nffBoundaryVSing, delta1_def, delta2_def]
  norm_num

theorem nffBoundaryVSing_compose_det_eq_zero :
    (ybComposeMat nffBoundaryU.1 nffBoundaryVSing.1).det = 0 := by
  have heq : ybComposeMat nffBoundaryU.1 nffBoundaryVSing.1 = ofWeights 0 0 9 9 9 9 := by
    apply (isSixVertexMat_ybComposeMat _ _).ext (isSixVertexMat_ofWeights ..) <;>
      simp [nffBoundaryU, nffBoundaryVSing, wA1_dualMat] <;> norm_num
  rw [heq, det_ofWeights]; norm_num

theorem nffBoundaryV2_triple_exits_nff :
    ybComposeMat nffBoundaryU.1 nffBoundaryU.1 = ofWeights 3 3 6 6 9 9 ∧
    ybComposeMat nffBoundaryU.1 nffBoundaryV2.1 = ofWeights (-36) (-36) 9 9 27 27 ∧
    ybComposeMat (ybComposeMat nffBoundaryU.1 nffBoundaryU.1) nffBoundaryV2.1 =
      ofWeights (-81) (-81) 0 0 81 81 := by
  refine ⟨?_, ?_, ?_⟩
  · apply (isSixVertexMat_ybComposeMat _ _).ext (isSixVertexMat_ofWeights ..) <;>
      simp [nffBoundaryU, wA1_dualMat] <;> norm_num
  · apply (isSixVertexMat_ybComposeMat _ _).ext (isSixVertexMat_ofWeights ..) <;>
      simp [nffBoundaryU, nffBoundaryV2, wA1_dualMat] <;> norm_num
  · apply (isSixVertexMat_ybComposeMat _ _).ext (isSixVertexMat_ofWeights ..) <;>
      simp [nffBoundaryU, nffBoundaryV2, wA1_dualMat] <;> norm_num

private noncomputable def nffBoundaryU2 : GL (Fin 4) ℂ :=
  glOfWeights 3 3 6 6 9 9 (by norm_num) (by norm_num) (by norm_num)

private lemma nffBoundaryU2_mem_sixVertexNff : nffBoundaryU2 ∈ SixVertexNff ℂ := by
  refine ⟨⟨⟨glOfWeights_mem_sixVertexSubgroup .., by simp [nffBoundaryU2],
    by simp [nffBoundaryU2]⟩, by simp [nffBoundaryU2], by simp [nffBoundaryU2]⟩, ?_⟩
  rw [isNonFreeFermionic_iff_quadric_ne (by simp [nffBoundaryU2]) (by simp [nffBoundaryU2])]
  simp [nffBoundaryU2]; norm_num

private noncomputable def nffBoundaryUV2 : GL (Fin 4) ℂ :=
  glOfWeights (-36) (-36) 9 9 27 27 (by norm_num) (by norm_num) (by norm_num)

private lemma nffBoundaryUV2_mem_sixVertexNff : nffBoundaryUV2 ∈ SixVertexNff ℂ := by
  refine ⟨⟨⟨glOfWeights_mem_sixVertexSubgroup .., by simp [nffBoundaryUV2],
    by simp [nffBoundaryUV2]⟩, by simp [nffBoundaryUV2], by simp [nffBoundaryUV2]⟩, ?_⟩
  rw [isNonFreeFermionic_iff_quadric_ne (by simp [nffBoundaryUV2]) (by simp [nffBoundaryUV2])]
  simp [nffBoundaryUV2]; norm_num

/-! ### 2. Groupoid Elements and Undefined $\Delta$-Matched Products -/

/-- Projective groupoid element $[u] \in G_{\mathrm{nff}}(\mathbb{C})$ for `nffBoundaryU`. -/
noncomputable def nffBoundaryElemU : NffGroupoidElem ℂ :=
  .nff ⟨Matrix.ProjGenLinGroup.mk nffBoundaryU,
    ⟨nffBoundaryU, nffBoundaryU_mem_sixVertexNff, rfl⟩⟩

/-- Projective groupoid element $[v_{\mathrm{diag}}] \in G_{\mathrm{nff}}(\mathbb{C})$ for
`nffBoundaryVDiag`. -/
noncomputable def nffBoundaryElemVDiag : NffGroupoidElem ℂ :=
  .nff ⟨Matrix.ProjGenLinGroup.mk nffBoundaryVDiag,
    ⟨nffBoundaryVDiag, nffBoundaryVDiag_mem_sixVertexNff, rfl⟩⟩

/-- Projective groupoid element $[v_{\mathrm{sing}}] \in G_{\mathrm{nff}}(\mathbb{C})$ for
`nffBoundaryVSing`. -/
noncomputable def nffBoundaryElemVSing : NffGroupoidElem ℂ :=
  .nff ⟨Matrix.ProjGenLinGroup.mk nffBoundaryVSing,
    ⟨nffBoundaryVSing, nffBoundaryVSing_mem_sixVertexNff, rfl⟩⟩

/-- Projective groupoid element $[v_2] \in G_{\mathrm{nff}}(\mathbb{C})$ for `nffBoundaryV2`. -/
noncomputable def nffBoundaryElemV2 : NffGroupoidElem ℂ :=
  .nff ⟨Matrix.ProjGenLinGroup.mk nffBoundaryV2,
    ⟨nffBoundaryV2, nffBoundaryV2_mem_sixVertexNff, rfl⟩⟩

private lemma coe_mul_scalar_complex (u : GL (Fin 4) ℂ) (c : ℂˣ) :
    (u * Matrix.GeneralLinearGroup.scalar (Fin 4) c).1 = c.1 • u.1 := by
  ext i j; simp [mul_comm]

private lemma mk_out_eq (p : PGL(4, ℂ)) :
    Matrix.ProjGenLinGroup.mk (Quotient.out p) = p :=
  Quotient.out_eq p

private lemma exists_unit_smul_dualMat_of_mk_eq_inv {u v : GL (Fin 4) ℂ}
    (hu : u ∈ sixVertexSubgroup ℂ)
    (h : Matrix.ProjGenLinGroup.mk v = (Matrix.ProjGenLinGroup.mk u)⁻¹) :
    ∃ c : ℂˣ, c.1 • v.1 = dualMat u.1 := by
  rw [← mk_dualGL hu, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  have hc_mat := congrArg Units.val hc
  rw [coe_mul_scalar_complex] at hc_mat
  exact hc_mat

private lemma nffBoundary_dom_eq_ran_of_composable {u v : GL (Fin 4) ℂ}
    (hu : u ∈ SixVertexNff ℂ) (hv : v ∈ SixVertexNff ℂ)
    (hcomp : IsYBComposableWeights u.1 v.1) :
    nffDom (.nff ⟨Matrix.ProjGenLinGroup.mk u, ⟨u, hu, rfl⟩⟩) =
      nffRan (.nff ⟨Matrix.ProjGenLinGroup.mk v, ⟨v, hv, rfl⟩⟩) := by
  have hdp := (isYBComposableWeights_iff_deltaPair_inv hu.1 hv.1).mp hcomp
  ext <;> simp only [nffDom, nffRan, Units.val_mk0, ← map_inv, projDelta1_mk, projDelta2_mk]
  · exact congrArg Prod.fst hdp
  · exact congrArg Prod.snd hdp

/-- Matching $\Delta$-objects for `nffBoundaryElemU` and `nffBoundaryElemVDiag`. -/
theorem nffBoundaryElemU_dom_eq_vDiag_ran :
    nffDom nffBoundaryElemU = nffRan nffBoundaryElemVDiag :=
  nffBoundary_dom_eq_ran_of_composable nffBoundaryU_mem_sixVertexNff
    nffBoundaryVDiag_mem_sixVertexNff nffBoundaryVDiag_composable

/-- Despite matching $\Delta$-objects, $[u] * [v_{\mathrm{diag}}] = \mathrm{none}$ in
$G_{\mathrm{nff}}(\mathbb{C})$ because $u * v_{\mathrm{diag}}$ exits $S_{\mathrm{nff}}$ onto the
diagonal locus ($b_1 = b_2 = 0$), refuting literal $\Delta$-fiber closure in `ybgroupoid.tex`
lines 614 and 626. -/
theorem nffBoundaryElemU_mul_vDiag_eq_none :
    nffMul? nffBoundaryElemU nffBoundaryElemVDiag = none := by
  have hne : Matrix.ProjGenLinGroup.mk nffBoundaryVDiag ≠
      (Matrix.ProjGenLinGroup.mk nffBoundaryU)⁻¹ := by
    intro h
    obtain ⟨c, hc⟩ := exists_unit_smul_dualMat_of_mk_eq_inv nffBoundaryU_mem_sixVertexNff.1.1.1 h
    have ha1 : -(c.1 * 4) = (3 * 3 - 1) / 2 := by
      simpa [wA1_smul, wA1_dualMat, nffBoundaryU, nffBoundaryVDiag] using congrArg wA1 hc
    have hc1 : c.1 * 3 = 3 := by
      simpa [wC1_smul, wC1_dualMat, nffBoundaryU, nffBoundaryVDiag] using congrArg wC1 hc
    have h0 : (0 : ℂ) = 8 := by linear_combination ha1 + 4 * hc1 / 3
    norm_num at h0
  rw [nffBoundaryElemU, nffBoundaryElemVDiag, nffMul?_nff_nff_of_ne hne]
  cases hcomp : projYbComposeNff?
      ⟨Matrix.ProjGenLinGroup.mk nffBoundaryU, ⟨nffBoundaryU, nffBoundaryU_mem_sixVertexNff, rfl⟩⟩
      ⟨Matrix.ProjGenLinGroup.mk nffBoundaryVDiag,
        ⟨nffBoundaryVDiag, nffBoundaryVDiag_mem_sixVertexNff, rfl⟩⟩ with
  | none => rfl
  | some r =>
    exfalso
    rw [projYbComposeNff?_eq_some_iff] at hcomp
    have hsol : IsProjSixVertexSolution (Matrix.ProjGenLinGroup.mk nffBoundaryU)
        (Matrix.ProjGenLinGroup.mk (Quotient.out r.1))
        (Matrix.ProjGenLinGroup.mk nffBoundaryVDiag) := by
      rw [mk_out_eq]; exact hcomp
    rw [isProjSixVertexSolution_mk_iff] at hsol
    have hout_mem := out_mem_sixVertexNff r.2
    obtain ⟨_, c, hc⟩ := (isSolution_sixVertexS_iff_compose nffBoundaryU_mem_sixVertexNff.1.1
      hout_mem.1.1 nffBoundaryVDiag_mem_sixVertexNff.1.1).mp hsol
    have hb1 := congrArg wB1 hc
    rw [nffBoundaryVDiag_compose_eq, wB1_smul, wB1_ofWeights, smul_eq_mul, mul_zero] at hb1
    exact hout_mem.1.2.1 hb1

/-- Matching $\Delta$-objects for `nffBoundaryElemU` and `nffBoundaryElemVSing`. -/
theorem nffBoundaryElemU_dom_eq_vSing_ran :
    nffDom nffBoundaryElemU = nffRan nffBoundaryElemVSing :=
  nffBoundary_dom_eq_ran_of_composable nffBoundaryU_mem_sixVertexNff
    nffBoundaryVSing_mem_sixVertexNff nffBoundaryVSing_composable

/-- Despite matching $\Delta$-objects, $[u] * [v_{\mathrm{sing}}] = \mathrm{none}$ in
$G_{\mathrm{nff}}(\mathbb{C})$ because $u * v_{\mathrm{sing}}$ is singular ($\det = 0$). -/
theorem nffBoundaryElemU_mul_vSing_eq_none :
    nffMul? nffBoundaryElemU nffBoundaryElemVSing = none := by
  have hne : Matrix.ProjGenLinGroup.mk nffBoundaryVSing ≠
      (Matrix.ProjGenLinGroup.mk nffBoundaryU)⁻¹ := by
    intro h
    obtain ⟨c, hc⟩ := exists_unit_smul_dualMat_of_mk_eq_inv nffBoundaryU_mem_sixVertexNff.1.1.1 h
    have ha1 : c.1 * 1 = (3 * 3 - 1) / 2 := by
      simpa [wA1_smul, wA1_dualMat, nffBoundaryU, nffBoundaryVSing] using congrArg wA1 hc
    have hb1 : c.1 * 2 = -1 := by
      simpa [wB1_smul, wB1_dualMat, nffBoundaryU, nffBoundaryVSing] using congrArg wB1 hc
    have h0 : (0 : ℂ) = 9 := by linear_combination 2 * ha1 - hb1
    norm_num at h0
  rw [nffBoundaryElemU, nffBoundaryElemVSing, nffMul?_nff_nff_of_ne hne]
  cases hcomp : projYbComposeNff?
      ⟨Matrix.ProjGenLinGroup.mk nffBoundaryU, ⟨nffBoundaryU, nffBoundaryU_mem_sixVertexNff, rfl⟩⟩
      ⟨Matrix.ProjGenLinGroup.mk nffBoundaryVSing,
        ⟨nffBoundaryVSing, nffBoundaryVSing_mem_sixVertexNff, rfl⟩⟩ with
  | none => rfl
  | some r =>
    exfalso
    rw [projYbComposeNff?_eq_some_iff] at hcomp
    have hsol : IsProjSixVertexSolution (Matrix.ProjGenLinGroup.mk nffBoundaryU)
        (Matrix.ProjGenLinGroup.mk (Quotient.out r.1))
        (Matrix.ProjGenLinGroup.mk nffBoundaryVSing) := by
      rw [mk_out_eq]; exact hcomp
    rw [isProjSixVertexSolution_mk_iff] at hsol
    have hout_mem := out_mem_sixVertexNff r.2
    obtain ⟨_, c, hc⟩ := (isSolution_sixVertexS_iff_compose nffBoundaryU_mem_sixVertexNff.1.1
      hout_mem.1.1 nffBoundaryVSing_mem_sixVertexNff.1.1).mp hsol
    have hdet := congrArg Matrix.det hc
    rw [Matrix.det_smul, nffBoundaryVSing_compose_det_eq_zero, mul_zero] at hdet
    exact Matrix.GeneralLinearGroup.det_ne_zero (Quotient.out r.1) hdet

private lemma isProjSixVertexSolution_u_u_u2 :
    IsProjSixVertexSolution (Matrix.ProjGenLinGroup.mk nffBoundaryU)
      (Matrix.ProjGenLinGroup.mk nffBoundaryU2) (Matrix.ProjGenLinGroup.mk nffBoundaryU) := by
  rw [isProjSixVertexSolution_mk_iff,
    isSolution_sixVertexS_iff_compose nffBoundaryU_mem_sixVertexNff.1.1
      nffBoundaryU2_mem_sixVertexNff.1.1 nffBoundaryU_mem_sixVertexNff.1.1]
  refine ⟨?_, 1, ?_⟩
  · rw [isYBComposableWeights_iff_deltaPair_inv nffBoundaryU_mem_sixVertexNff.1
      nffBoundaryU_mem_sixVertexNff.1, deltaPair_def, deltaPair_def,
      delta1_inv nffBoundaryU_mem_sixVertexNff.1,
      delta2_inv nffBoundaryU_mem_sixVertexNff.1, Prod.mk.injEq]
    simp [nffBoundaryU, delta1_def, delta2_def]
  · rw [Units.val_one, one_smul, nffBoundaryV2_triple_exits_nff.1]; simp [nffBoundaryU2]

private lemma isProjSixVertexSolution_u_uv2_v2 :
    IsProjSixVertexSolution (Matrix.ProjGenLinGroup.mk nffBoundaryU)
      (Matrix.ProjGenLinGroup.mk nffBoundaryUV2) (Matrix.ProjGenLinGroup.mk nffBoundaryV2) := by
  rw [isProjSixVertexSolution_mk_iff,
    isSolution_sixVertexS_iff_compose nffBoundaryU_mem_sixVertexNff.1.1
      nffBoundaryUV2_mem_sixVertexNff.1.1 nffBoundaryV2_mem_sixVertexNff.1.1]
  refine ⟨?_, 1, ?_⟩
  · rw [isYBComposableWeights_iff_deltaPair_inv nffBoundaryU_mem_sixVertexNff.1
      nffBoundaryV2_mem_sixVertexNff.1, deltaPair_def, deltaPair_def,
      delta1_inv nffBoundaryV2_mem_sixVertexNff.1,
      delta2_inv nffBoundaryV2_mem_sixVertexNff.1, Prod.mk.injEq]
    simp [nffBoundaryU, nffBoundaryV2, delta1_def, delta2_def]; norm_num
  · rw [Units.val_one, one_smul, nffBoundaryV2_triple_exits_nff.2.1]; simp [nffBoundaryUV2]

private lemma not_isProjSixVertexSolution_u2_v2 {r : GL (Fin 4) ℂ} (hr : r ∈ SixVertexSTimes ℂ) :
    ¬ IsProjSixVertexSolution (Matrix.ProjGenLinGroup.mk nffBoundaryU2)
      (Matrix.ProjGenLinGroup.mk r) (Matrix.ProjGenLinGroup.mk nffBoundaryV2) := by
  intro hsol
  rw [isProjSixVertexSolution_mk_iff] at hsol
  obtain ⟨_, c, hc⟩ := (isSolution_sixVertexS_iff_compose nffBoundaryU2_mem_sixVertexNff.1.1
    hr.1 nffBoundaryV2_mem_sixVertexNff.1.1).mp hsol
  have hmat :
      ybComposeMat nffBoundaryU2.1 nffBoundaryV2.1 = ofWeights (-81) (-81) 0 0 81 81 := by
    have hu2_eq : nffBoundaryU2.1 = ybComposeMat nffBoundaryU.1 nffBoundaryU.1 := by
      rw [nffBoundaryV2_triple_exits_nff.1]; simp [nffBoundaryU2]
    rw [hu2_eq, nffBoundaryV2_triple_exits_nff.2.2]
  have hb1 := congrArg wB1 hc
  rw [hmat, wB1_smul, wB1_ofWeights, smul_eq_mul, mul_zero] at hb1
  exact hr.2.1 hb1

private lemma nffBoundaryElemU_mul_self_eq :
    nffMul? nffBoundaryElemU nffBoundaryElemU =
      some (.nff ⟨Matrix.ProjGenLinGroup.mk nffBoundaryU2,
        ⟨nffBoundaryU2, nffBoundaryU2_mem_sixVertexNff, rfl⟩⟩) := by
  have hne :
      Matrix.ProjGenLinGroup.mk nffBoundaryU ≠ (Matrix.ProjGenLinGroup.mk nffBoundaryU)⁻¹ := by
    intro h
    obtain ⟨c, hc⟩ := exists_unit_smul_dualMat_of_mk_eq_inv nffBoundaryU_mem_sixVertexNff.1.1.1 h
    have ha1 : c.1 * 2 = (3 * 3 - 1) / 2 := by
      simpa [wA1_smul, wA1_dualMat, nffBoundaryU] using congrArg wA1 hc
    have hb1 : c.1 = -1 := by
      simpa [wB1_smul, wB1_dualMat, nffBoundaryU] using congrArg wB1 hc
    simp [hb1] at ha1; norm_num at ha1
  rw [nffBoundaryElemU, nffMul?_nff_nff_of_ne hne]
  have hcomp : projYbComposeNff?
      ⟨Matrix.ProjGenLinGroup.mk nffBoundaryU, ⟨nffBoundaryU, nffBoundaryU_mem_sixVertexNff, rfl⟩⟩
      ⟨Matrix.ProjGenLinGroup.mk nffBoundaryU, ⟨nffBoundaryU, nffBoundaryU_mem_sixVertexNff, rfl⟩⟩ =
      some ⟨Matrix.ProjGenLinGroup.mk nffBoundaryU2,
        ⟨nffBoundaryU2, nffBoundaryU2_mem_sixVertexNff, rfl⟩⟩ :=
    projYbComposeNff?_eq_some_iff.mpr isProjSixVertexSolution_u_u_u2
  rw [hcomp, Option.map_some]

private lemma nffBoundaryElemU_mul_v2_eq :
    nffMul? nffBoundaryElemU nffBoundaryElemV2 =
      some (.nff ⟨Matrix.ProjGenLinGroup.mk nffBoundaryUV2,
        ⟨nffBoundaryUV2, nffBoundaryUV2_mem_sixVertexNff, rfl⟩⟩) := by
  have hne :
      Matrix.ProjGenLinGroup.mk nffBoundaryV2 ≠ (Matrix.ProjGenLinGroup.mk nffBoundaryU)⁻¹ := by
    intro h
    obtain ⟨c, hc⟩ := exists_unit_smul_dualMat_of_mk_eq_inv nffBoundaryU_mem_sixVertexNff.1.1.1 h
    have ha1 : -(c.1 * 15) = (3 * 3 - 1) / 2 := by
      simpa [wA1_smul, wA1_dualMat, nffBoundaryU, nffBoundaryV2] using congrArg wA1 hc
    have hb1 : c.1 * 6 = -1 := by
      simpa [wB1_smul, wB1_dualMat, nffBoundaryU, nffBoundaryV2] using congrArg wB1 hc
    have h0 : (0 : ℂ) = 3 := by linear_combination 2 * ha1 + 5 * hb1
    norm_num at h0
  rw [nffBoundaryElemU, nffBoundaryElemV2, nffMul?_nff_nff_of_ne hne]
  have hcomp : projYbComposeNff?
      ⟨Matrix.ProjGenLinGroup.mk nffBoundaryU, ⟨nffBoundaryU, nffBoundaryU_mem_sixVertexNff, rfl⟩⟩
      ⟨Matrix.ProjGenLinGroup.mk nffBoundaryV2,
        ⟨nffBoundaryV2, nffBoundaryV2_mem_sixVertexNff, rfl⟩⟩ =
      some ⟨Matrix.ProjGenLinGroup.mk nffBoundaryUV2,
        ⟨nffBoundaryUV2, nffBoundaryUV2_mem_sixVertexNff, rfl⟩⟩ :=
    projYbComposeNff?_eq_some_iff.mpr isProjSixVertexSolution_u_uv2_v2
  rw [hcomp, Option.map_some]

/-- In $G_{\mathrm{nff}}(\mathbb{C})$, $[u] * [u]$ is defined. -/
theorem nffBoundaryElemU_mul_self_isSome :
    (nffMul? nffBoundaryElemU nffBoundaryElemU).isSome = true := by
  simp [nffBoundaryElemU_mul_self_eq]

/-- In $G_{\mathrm{nff}}(\mathbb{C})$, $[u] * [v_2]$ is defined. -/
theorem nffBoundaryElemU_mul_v2_isSome :
    (nffMul? nffBoundaryElemU nffBoundaryElemV2).isSome = true := by
  simp [nffBoundaryElemU_mul_v2_eq]

/-- In $G_{\mathrm{nff}}(\mathbb{C})$, $([u] * [u]) * [v_2] = \mathrm{none}$ because the triple
composition exits the $b_1, b_2 \neq 0$ locus $S_{\mathrm{nff}}$. -/
theorem nffBoundaryElem_left_assoc_eq_none :
    (nffMul? nffBoundaryElemU nffBoundaryElemU).bind (nffMul? · nffBoundaryElemV2) = none := by
  rw [nffBoundaryElemU_mul_self_eq, Option.bind_some]
  have hne :
      Matrix.ProjGenLinGroup.mk nffBoundaryV2 ≠ (Matrix.ProjGenLinGroup.mk nffBoundaryU2)⁻¹ := by
    intro h
    obtain ⟨c, hc⟩ := exists_unit_smul_dualMat_of_mk_eq_inv nffBoundaryU2_mem_sixVertexNff.1.1.1 h
    have ha1 : -(c.1 * 15) = (9 * 9 - 6 * 6) / 3 := by
      simpa [wA1_smul, wA1_dualMat, nffBoundaryU2, nffBoundaryV2] using congrArg wA1 hc
    have hc1 : c.1 * 9 = 9 := by
      simpa [wC1_smul, wC1_dualMat, nffBoundaryU2, nffBoundaryV2] using congrArg wC1 hc
    have h0 : (0 : ℂ) = 30 := by linear_combination ha1 + 5 * hc1 / 3
    norm_num at h0
  rw [nffBoundaryElemV2, nffMul?_nff_nff_of_ne hne]
  cases hcomp : projYbComposeNff?
      ⟨Matrix.ProjGenLinGroup.mk nffBoundaryU2,
        ⟨nffBoundaryU2, nffBoundaryU2_mem_sixVertexNff, rfl⟩⟩
      ⟨Matrix.ProjGenLinGroup.mk nffBoundaryV2,
        ⟨nffBoundaryV2, nffBoundaryV2_mem_sixVertexNff, rfl⟩⟩ with
  | none => rfl
  | some r =>
    exfalso
    rw [projYbComposeNff?_eq_some_iff] at hcomp
    have hsol : IsProjSixVertexSolution (Matrix.ProjGenLinGroup.mk nffBoundaryU2)
        (Matrix.ProjGenLinGroup.mk (Quotient.out r.1))
        (Matrix.ProjGenLinGroup.mk nffBoundaryV2) := by
      rw [mk_out_eq]; exact hcomp
    exact not_isProjSixVertexSolution_u2_v2 (out_mem_sixVertexNff r.2).1 hsol

/-- In $G_{\mathrm{nff}}(\mathbb{C})$, $[u] * ([u] * [v_2]) = \mathrm{none}$ as well, matching
`isQuasiassociative_nffInvertibleMagmoid`. -/
theorem nffBoundaryElem_right_assoc_eq_none :
    (nffMul? nffBoundaryElemU nffBoundaryElemV2).bind (nffMul? nffBoundaryElemU ·) = none := by
  have hq := (YangBaxter.Magmoid.isQuasiassociative_iff_bind_eq _).mp
    (isQuasiassociative_nffInvertibleMagmoid (K := ℂ))
    nffBoundaryElemU nffBoundaryElemU nffBoundaryElemV2
    nffBoundaryElemU_mul_self_isSome nffBoundaryElemU_mul_v2_isSome
  exact hq.symm.trans nffBoundaryElem_left_assoc_eq_none

/-! ### 3. Refutations of Lemma 4.4, Corollary 4.5, Appendix B, and Conjecture B.2 -/

/-- Lemma 4.4 / Corollary 4.5 boundary counterexample: `nffInvertibleMagmoid (K := ℂ)` is not
`Magmoid.IsAssociative` because $S_{\mathrm{nff}}(\mathbb{C})$ is Zariski-open in its
$\Delta$-fiber. -/
theorem not_isAssociative_nffInvertibleMagmoid_complex :
    ¬ (nffInvertibleMagmoid (K := ℂ)).toMagmoid.IsAssociative := by
  intro hassoc
  have h1 := (hassoc nffBoundaryElemU nffBoundaryElemU nffBoundaryElemV2
    nffBoundaryElemU_mul_self_isSome nffBoundaryElemU_mul_v2_isSome).1
  dsimp [nffInvertibleMagmoid] at h1
  rw [nffBoundaryElem_left_assoc_eq_none] at h1
  simp at h1

/-- Corollary 4.5 boundary counterexample: `NffGroupoidElem ℂ` cannot carry a
`YangBaxter.AlgebraicGroupoid` structure with multiplication `nffMul?`. -/
theorem not_exists_algebraicGroupoid_nffGroupoidElem_complex :
    ¬ ∃ 𝒢 : YangBaxter.AlgebraicGroupoid (NffGroupoidElem ℂ), 𝒢.mul? = nffMul? := by
  rintro ⟨𝒢, hmul⟩
  apply not_isAssociative_nffInvertibleMagmoid_complex
  dsimp [nffInvertibleMagmoid]
  intro g h l hgh hhl
  have h1 := 𝒢.assoc_of_comp g h l (by simpa [hmul] using hgh) (by simpa [hmul] using hhl)
  simpa [hmul] using h1

/-- Projective boundary counterexample: `projSixVertexNffInvertibleMagmoid (K := ℂ)` is not
`Magmoid.IsAssociative`. -/
theorem not_isAssociative_projSixVertexNffInvertibleMagmoid_complex :
    ¬ (projSixVertexNffInvertibleMagmoid (K := ℂ)).toMagmoid.IsAssociative := by
  intro hassoc
  let pu : {p : PGL(4, ℂ) // p ∈ ProjSixVertexNff ℂ} :=
    ⟨Matrix.ProjGenLinGroup.mk nffBoundaryU, ⟨nffBoundaryU, nffBoundaryU_mem_sixVertexNff, rfl⟩⟩
  let pv2 : {p : PGL(4, ℂ) // p ∈ ProjSixVertexNff ℂ} :=
    ⟨Matrix.ProjGenLinGroup.mk nffBoundaryV2, ⟨nffBoundaryV2, nffBoundaryV2_mem_sixVertexNff, rfl⟩⟩
  let pu2 : {p : PGL(4, ℂ) // p ∈ ProjSixVertexNff ℂ} :=
    ⟨Matrix.ProjGenLinGroup.mk nffBoundaryU2, ⟨nffBoundaryU2, nffBoundaryU2_mem_sixVertexNff, rfl⟩⟩
  let puv2 : {p : PGL(4, ℂ) // p ∈ ProjSixVertexNff ℂ} :=
    ⟨Matrix.ProjGenLinGroup.mk nffBoundaryUV2,
      ⟨nffBoundaryUV2, nffBoundaryUV2_mem_sixVertexNff, rfl⟩⟩
  have h12 : projYbComposeNff? pu pu = some pu2 :=
    projYbComposeNff?_eq_some_iff.mpr isProjSixVertexSolution_u_u_u2
  have h23 : projYbComposeNff? pu pv2 = some puv2 :=
    projYbComposeNff?_eq_some_iff.mpr isProjSixVertexSolution_u_uv2_v2
  have hleft := (hassoc pu pu pv2 (by simp [projSixVertexNffInvertibleMagmoid, h12])
    (by simp [projSixVertexNffInvertibleMagmoid, h23])).1
  dsimp [projSixVertexNffInvertibleMagmoid] at hleft
  rw [h12, Option.bind_some] at hleft
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hleft
  rw [projYbComposeNff?_eq_some_iff] at hr
  have hsol : IsProjSixVertexSolution (Matrix.ProjGenLinGroup.mk nffBoundaryU2)
      (Matrix.ProjGenLinGroup.mk (Quotient.out r.1))
      (Matrix.ProjGenLinGroup.mk nffBoundaryV2) := by
    change IsProjSixVertexSolution pu2.1 (Matrix.ProjGenLinGroup.mk (Quotient.out r.1)) pv2.1
    rw [mk_out_eq]; exact hr
  exact not_isProjSixVertexSolution_u2_v2 (out_mem_sixVertexNff r.2).1 hsol

/-- Appendix B boundary counterexample (`ybgroupoid.tex` line 774):
`projSixVertexSTimesInvertibleMagmoid (K := ℂ)` is not `Magmoid.IsAssociative`. -/
theorem not_isAssociative_projSixVertexSTimesInvertibleMagmoid_complex :
    ¬ (projSixVertexSTimesInvertibleMagmoid (K := ℂ)).toMagmoid.IsAssociative := by
  intro hassoc
  let pu : {p : PGL(4, ℂ) // p ∈ ProjSixVertexSTimes ℂ} :=
    ⟨Matrix.ProjGenLinGroup.mk nffBoundaryU,
      ⟨nffBoundaryU, nffBoundaryU_mem_sixVertexNff.1, rfl⟩⟩
  let pv2 : {p : PGL(4, ℂ) // p ∈ ProjSixVertexSTimes ℂ} :=
    ⟨Matrix.ProjGenLinGroup.mk nffBoundaryV2,
      ⟨nffBoundaryV2, nffBoundaryV2_mem_sixVertexNff.1, rfl⟩⟩
  let pu2 : {p : PGL(4, ℂ) // p ∈ ProjSixVertexSTimes ℂ} :=
    ⟨Matrix.ProjGenLinGroup.mk nffBoundaryU2,
      ⟨nffBoundaryU2, nffBoundaryU2_mem_sixVertexNff.1, rfl⟩⟩
  let puv2 : {p : PGL(4, ℂ) // p ∈ ProjSixVertexSTimes ℂ} :=
    ⟨Matrix.ProjGenLinGroup.mk nffBoundaryUV2,
      ⟨nffBoundaryUV2, nffBoundaryUV2_mem_sixVertexNff.1, rfl⟩⟩
  have h12 : projYbComposeSTimes? pu pu = some pu2 :=
    projYbComposeSTimes?_eq_some_iff.mpr isProjSixVertexSolution_u_u_u2
  have h23 : projYbComposeSTimes? pu pv2 = some puv2 :=
    projYbComposeSTimes?_eq_some_iff.mpr isProjSixVertexSolution_u_uv2_v2
  have hleft := (hassoc pu pu pv2 (by simp [projSixVertexSTimesInvertibleMagmoid, h12])
    (by simp [projSixVertexSTimesInvertibleMagmoid, h23])).1
  dsimp [projSixVertexSTimesInvertibleMagmoid] at hleft
  rw [h12, Option.bind_some] at hleft
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hleft
  rw [projYbComposeSTimes?_eq_some_iff] at hr
  have hsol : IsProjSixVertexSolution (Matrix.ProjGenLinGroup.mk nffBoundaryU2)
      (Matrix.ProjGenLinGroup.mk (Quotient.out r.1))
      (Matrix.ProjGenLinGroup.mk nffBoundaryV2) := by
    change IsProjSixVertexSolution pu2.1 (Matrix.ProjGenLinGroup.mk (Quotient.out r.1)) pv2.1
    rw [mk_out_eq]; exact hr
  exact not_isProjSixVertexSolution_u2_v2 (out_mem_sixVertexSTimes r.2) hsol

private lemma isYBUniqueSet_sixVertexNff_complex :
    IsYBUniqueSet
      ({a : Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) |
        ∃ u ∈ SixVertexNff ℂ, matToEnd ℂ u.1 = a}) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a ⟨u, _, rfl⟩
    exact ⟨glToAut ℂ u, rfl⟩
  · rintro u ⟨g, hg, hgu⟩
    have hu : u = glToAut ℂ g := Units.ext hgu.symm
    refine ⟨g⁻¹, inv_mem_sixVertexNff hg, ?_⟩
    rw [hu, ← map_inv, coe_glToAut]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ h1 h2
    obtain ⟨c, hc⟩ := isSolution_sixVertexS_unique_middle hu.1.1 hw₁.1.1 hw₂.1.1 hv.1.1 h1 h2
    exact ⟨c, by rw [hc, _root_.map_smul]⟩

/-- Refutation of the partial reading `YangBaxter.PartialYBAssociativityConjecture ℂ (Fin 2 → ℂ)`
of Conjecture B.2 (`ybgroupoid.tex` lines 783–786), using the `IsYBUniqueSet` image of
`SixVertexNff ℂ` and the boundary triple `nffBoundaryU`, `nffBoundaryU`, `nffBoundaryV2`. -/
theorem not_partialYBAssociativityConjecture_complex :
    ¬ YangBaxter.PartialYBAssociativityConjecture ℂ (Fin 2 → ℂ) := by
  intro hconj
  let A : Set (Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ))) :=
    {a | ∃ u ∈ SixVertexNff ℂ, matToEnd ℂ u.1 = a}
  have hA : IsYBUniqueSet A := isYBUniqueSet_sixVertexNff_complex
  let qu : ProjYB A := ⟨Projectivization.mk ℂ (matToEnd ℂ nffBoundaryU.1)
    (matToEnd_coe_ne_zero nffBoundaryU),
    matToEnd ℂ nffBoundaryU.1, ⟨nffBoundaryU, nffBoundaryU_mem_sixVertexNff, rfl⟩,
    matToEnd_coe_ne_zero nffBoundaryU, rfl⟩
  let qv2 : ProjYB A := ⟨Projectivization.mk ℂ (matToEnd ℂ nffBoundaryV2.1)
    (matToEnd_coe_ne_zero nffBoundaryV2),
    matToEnd ℂ nffBoundaryV2.1, ⟨nffBoundaryV2, nffBoundaryV2_mem_sixVertexNff, rfl⟩,
    matToEnd_coe_ne_zero nffBoundaryV2, rfl⟩
  let qu2 : ProjYB A := ⟨Projectivization.mk ℂ (matToEnd ℂ nffBoundaryU2.1)
    (matToEnd_coe_ne_zero nffBoundaryU2),
    matToEnd ℂ nffBoundaryU2.1, ⟨nffBoundaryU2, nffBoundaryU2_mem_sixVertexNff, rfl⟩,
    matToEnd_coe_ne_zero nffBoundaryU2, rfl⟩
  let quv2 : ProjYB A := ⟨Projectivization.mk ℂ (matToEnd ℂ nffBoundaryUV2.1)
    (matToEnd_coe_ne_zero nffBoundaryUV2),
    matToEnd ℂ nffBoundaryUV2.1, ⟨nffBoundaryUV2, nffBoundaryUV2_mem_sixVertexNff, rfl⟩,
    matToEnd_coe_ne_zero nffBoundaryUV2, rfl⟩
  have hsol12 : IsSolution (matToEnd ℂ nffBoundaryU.1) (matToEnd ℂ nffBoundaryU2.1)
      (matToEnd ℂ nffBoundaryU.1) :=
    isProjSixVertexSolution_mk_iff.mp isProjSixVertexSolution_u_u_u2
  have hsol23 : IsSolution (matToEnd ℂ nffBoundaryU.1) (matToEnd ℂ nffBoundaryUV2.1)
      (matToEnd ℂ nffBoundaryV2.1) :=
    isProjSixVertexSolution_mk_iff.mp isProjSixVertexSolution_u_uv2_v2
  have h12 : projYBMul? qu qu = some qu2 := by
    rw [projYBMul?_eq_some_iff hA]; exact (isProjSolution_mk_iff ..).mpr hsol12
  have h23 : projYBMul? qu qv2 = some quv2 := by
    rw [projYBMul?_eq_some_iff hA]; exact (isProjSolution_mk_iff ..).mpr hsol23
  have hleft := (hconj A hA qu qu qv2
    (by simp [projYBInvertibleMagmoid, h12])
    (by simp [projYBInvertibleMagmoid, h23])).1
  dsimp [projYBInvertibleMagmoid] at hleft
  rw [h12, Option.bind_some] at hleft
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hleft
  rw [projYBMul?_eq_some_iff hA] at hr
  obtain ⟨_, ⟨wr, hwr, rfl⟩, hwr0, hmk⟩ := r.2
  rw [← hmk, isProjSolution_mk_iff] at hr
  exact not_isProjSixVertexSolution_u2_v2 hwr.1 (isProjSixVertexSolution_mk_iff.mpr hr)

end BoundaryWitnesses

end Papers.arxiv_2210_14883.SixVertex
