module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Beard, A. Stefan, R. Viator, A. Welters,
   "Effective operators and their variational principles for discrete electrical network
   problems", arXiv:2210.05761, https://arxiv.org/abs/2210.05761, DOI:
   https://doi.org/10.1063/5.0130429. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2210_05761.BlockSchurVariational

import PaperLib.Analysis.InnerProductSpace.BlockPositivity

/-!
# Generalized Banachiewicz Inversion and Abstract Hodge Decompositions

Formalization of the generalized Banachiewicz Moore–Penrose block inversion formula and its
hypothesis-sharpness counterexamples, finite-dimensional Loewner-order pseudoinverse monotonicity
(together with the counterexample to the printed kernel inclusion direction in
`\label{LemThomPrelim}`(d)), and abstract Hodge decompositions for Hilbert-space chain operators of
Beard, Stefan, Viator Jr., and Welters (2023), *"Effective operators and their variational
principles for discrete electrical network problems"* (`arXiv:2210.05761`), formalized under
standard Lean axioms.

## Main declarations

* **Section 4 (Generalized Banachiewicz Formula, Sharpness Examples & Loewner-Pseudoinverse
  Properties)**:
  `ker_pinv_eq_ker_of_isSelfAdjoint`,
  `pinv_eq_genBanachiewicz_iff`,
  `blockEntry11_pinv_eq_genSchurComp11_pinv`,
  `exists_genBanachiewicz_counterexample_ker_blockEntry22`,
  `exists_genBanachiewicz_counterexample_ker_genSchurComp11`,
  `pinv_restrict_range_eq`,
  `pinv_nonneg_of_nonneg`,
  `exists_nonneg_le_not_ker_le_ker`,
  `pinv_le_pinv_iff_ker_eq_of_nonneg_of_le`.
* **Section 5 (Abstract Hodge Decompositions)**:
  `isOrtho_ker_adjoint_range`, `sup_ker_adjoint_range_eq_top`,
  `isOrtho_range_adjoint_ker`, `sup_range_adjoint_ker_eq_top`,
  `comp_eq_zero_iff_adjoint_comp_eq_zero`,
  `ker_hodgeLaplacian`, `ker_eq_ker_hodgeLaplacian_sup_range`,
  `hodge_decomposition`, `range_hodgeLaplacian`,
  `starProjection_range_adjoint_eq_pinv_comp`,
  `starProjection_range_eq_comp_pinv`,
  `starProjection_ker_hodgeLaplacian`.

## Source correspondence

Cites `aipsamp.tex` (`arXiv:2210.05761`):
* `\label{LemGenBabaInvFormula}`: `pinv_eq_genBanachiewicz_iff`,
  `blockEntry11_pinv_eq_genSchurComp11_pinv`.
* `\label{Ex1NoWeakenHypGenBabachInvFormula}`, `\label{Ex2NoWeakenHypGenBabachInvFormula}`:
  `exists_genBanachiewicz_counterexample_ker_blockEntry22`,
  `exists_genBanachiewicz_counterexample_ker_genSchurComp11`.
* `\label{LemThomPrelim}`(a),(b),(c),(d),(f): `ker_pinv_eq_ker_of_isSelfAdjoint`,
  `pinv_restrict_range_eq`, `pinv_nonneg_of_nonneg`,
  `exists_nonneg_le_not_ker_le_ker` (disproving the printed direction in part (d), whose sharp
  repaired form `0 ≤ X ≤ Y → ker Y ≤ ker X` is `ker_le_ker_of_nonneg_of_le`),
  `pinv_le_pinv_iff_ker_eq_of_nonneg_of_le`.
* `\label{SectAbsHodgDecomp}` (`\label{LemHodgePre1}`, and the unlabelled projection corollary at
  `aipsamp.tex`, lines 3274--3284):
  `isOrtho_ker_adjoint_range`, `sup_ker_adjoint_range_eq_top`,
  `isOrtho_range_adjoint_ker`, `sup_range_adjoint_ker_eq_top`,
  `comp_eq_zero_iff_adjoint_comp_eq_zero`, `ker_hodgeLaplacian`,
  `ker_eq_ker_hodgeLaplacian_sup_range`, `hodge_decomposition`,
  `range_hodgeLaplacian`, `starProjection_range_adjoint_eq_pinv_comp`,
  `starProjection_range_eq_comp_pinv`, `starProjection_ker_hodgeLaplacian`.

## Formalization Notes

* `\label{LemThomPrelim}`(d) (`aipsamp.tex`, line 1594) prints `If 0 ≤ X ≤ Y, then ker X ⊆ ker Y`
  (and repeats `ker X ⊆ ker Y` in the proof of part (f) at line 1600), whereas Loewner positivity
  reverses kernel inclusion (`0 ≤ X ≤ Y → ker Y ≤ ker X`, proved in `ker_le_ker_of_nonneg_of_le`
  in `BlockSchurVariational.lean`). On `EuclideanSpace 𝕜 (Fin 2)`,
  `exists_nonneg_le_not_ker_le_ker` exhibits nonzero self-adjoint operators `0 ≤ X ≤ Y` with
  `¬ (ker X ≤ ker Y)`.
-/

public section
noncomputable section

open scoped ComplexOrder ContinuousLinearMap ENNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_2210_05761

open ContinuousLinearMap Submodule

/-! ### Section 4: Generalized Banachiewicz, Sharpness Examples & Loewner-Pseudoinverse -/

section GeneralizedBanachiewicz
variable {𝕜 H₀ H₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [FiniteDimensional 𝕜 H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [FiniteDimensional 𝕜 H₁]

/-- For a self-adjoint operator `T` on a finite-dimensional Hilbert space,
`ker (pinv T) = ker T`. -/
theorem ker_pinv_eq_ker_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H] [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : IsSelfAdjoint T) :
    LinearMap.ker (pinv T).toLinearMap = LinearMap.ker T.toLinearMap := by
  rw [ker_pinv, T.orthogonal_range, hT.adjoint_eq]

omit [FiniteDimensional 𝕜 H₀] in
private lemma ker_comp_pinv_comp_eq_ker {A : H₀ →L[𝕜] H₁} {B : H₁ →L[𝕜] H₁}
    (hrange : LinearMap.range A.toLinearMap ≤ LinearMap.range B.toLinearMap) :
    LinearMap.ker (pinv B ∘L A).toLinearMap = LinearMap.ker A.toLinearMap := by
  ext u
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  refine ⟨fun hu ↦ ?_, fun hu ↦ by rw [hu, map_zero]⟩
  have hmem : A u ∈ LinearMap.range B.toLinearMap := hrange ⟨u, rfl⟩
  have hproj : (LinearMap.range B.toLinearMap).starProjection (A u) = A u :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  have hcomp : (B ∘L pinv B) (A u) = A u := by
    rw [comp_pinv_eq_starProjection_range]
    exact hproj
  change B (pinv B (A u)) = A u at hcomp
  rw [hu, map_zero] at hcomp
  exact hcomp.symm

/-- Generalized Banachiewicz inverse formula: for self-adjoint `X` on finite-dimensional
`WithLp 2 (H₀ × H₁)`, `pinv X` equals `opSchurInv22 X₀₁ X₁₀ (pinv X₁₁) (pinv (X / X₁₁))`
if and only if `ker X₁₁ ≤ ker X₀₁` and `ker (X / X₁₁) ≤ ker X₁₀`. -/
theorem pinv_eq_genBanachiewicz_iff [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)} (hXsa : IsSelfAdjoint X) :
    pinv X = opSchurInv22 X.blockEntry12 X.blockEntry21 (pinv X.blockEntry22)
        (pinv (genSchurComp11 X)) ↔
      LinearMap.ker X.blockEntry22.toLinearMap ≤ LinearMap.ker X.blockEntry12.toLinearMap ∧
        LinearMap.ker (genSchurComp11 X).toLinearMap ≤
          LinearMap.ker X.blockEntry21.toLinearMap := by
  have hblk : IsSelfAdjoint (blockOp X.blockEntry11 X.blockEntry12 X.blockEntry21 X.blockEntry22) :=
    by rwa [blockOp_blockEntries]
  obtain ⟨_, h22, h01⟩ := isSelfAdjoint_blockOp_iff.mp hblk
  have hSsa := isSelfAdjoint_genSchurComp11 hXsa
  set A := pinv X.blockEntry22 ∘L X.blockEntry21
  set Z : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁) :=
    (upperBlockShear (A†)).toContinuousLinearMap ∘L
      blockOp (genSchurComp11 X) 0 0 X.blockEntry22 ∘L (lowerBlockShear A).toContinuousLinearMap
  set Y : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁) :=
    (lowerBlockShear (-A)).toContinuousLinearMap ∘L
      blockOp (pinv (genSchurComp11 X)) 0 0 (pinv X.blockEntry22) ∘L
      (upperBlockShear (-(A†))).toContinuousLinearMap
  have hAadj : A† = X.blockEntry12 ∘L pinv X.blockEntry22 := by
    rw [adjoint_comp, ← pinv_adjoint, h22.adjoint_eq, h01]
  have hY_eq : Y =
      opSchurInv22 X.blockEntry12 X.blockEntry21 (pinv X.blockEntry22)
        (pinv (genSchurComp11 X)) := by
    change (lowerBlockShear (-A)).toContinuousLinearMap ∘L
      blockOp (pinv (genSchurComp11 X)) 0 0 (pinv X.blockEntry22) ∘L
      (upperBlockShear (-(A†))).toContinuousLinearMap = _
    rw [toContinuousLinearMap_lowerBlockShear, toContinuousLinearMap_upperBlockShear, hAadj,
      blockOp_comp_blockOp, blockOp_comp_blockOp, opSchurInv22_def]
    simp only [zero_comp, comp_zero, add_zero, comp_id, id_comp, neg_comp, comp_neg]
    refine blockOp_eq_iff.mpr ⟨rfl, rfl, rfl, ?_⟩
    ext v
    simp [ContinuousLinearMap.comp_apply, A, add_comm]
  rw [← hY_eq]
  have hYsa : IsSelfAdjoint Y := by
    have hdiag : IsSelfAdjoint (blockOp (pinv (genSchurComp11 X)) 0 0 (pinv X.blockEntry22)) :=
      isSelfAdjoint_blockOp_iff.mpr ⟨isSelfAdjoint_pinv_of_isSelfAdjoint hSsa,
        isSelfAdjoint_pinv_of_isSelfAdjoint h22, by rw [map_zero]⟩
    have hadj_shear : (upperBlockShear (-(A†))).toContinuousLinearMap† =
        (lowerBlockShear (-A)).toContinuousLinearMap := by
      rw [adjoint_upperBlockShear, map_neg, adjoint_adjoint]
    rw [show Y = ((upperBlockShear (-(A†))).toContinuousLinearMap)† ∘L
        blockOp (pinv (genSchurComp11 X)) 0 0 (pinv X.blockEntry22) ∘L
        (upperBlockShear (-(A†))).toContinuousLinearMap by rw [hadj_shear]]
    exact hdiag.adjoint_conj _
  have hZsa : IsSelfAdjoint Z := by
    have hdiag : IsSelfAdjoint (blockOp (genSchurComp11 X) 0 0 X.blockEntry22) :=
      isSelfAdjoint_blockOp_iff.mpr ⟨hSsa, h22, by rw [map_zero]⟩
    rw [show Z = ((lowerBlockShear A).toContinuousLinearMap)† ∘L
        blockOp (genSchurComp11 X) 0 0 X.blockEntry22 ∘L
        (lowerBlockShear A).toContinuousLinearMap by rw [adjoint_lowerBlockShear]]
    exact hdiag.adjoint_conj _
  have h1_up : (upperBlockShear (-(A†))).toContinuousLinearMap ∘L
      (upperBlockShear (A†)).toContinuousLinearMap = 1 := by
    ext p; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  have h2_lo : (lowerBlockShear A).toContinuousLinearMap ∘L
      (lowerBlockShear (-A)).toContinuousLinearMap = 1 := by
    ext p; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  have hYZY : Y ∘L Z ∘L Y = Y := by
    have hdiag : blockOp (pinv (genSchurComp11 X)) 0 0 (pinv X.blockEntry22) ∘L
        blockOp (genSchurComp11 X) 0 0 X.blockEntry22 ∘L
        blockOp (pinv (genSchurComp11 X)) 0 0 (pinv X.blockEntry22) =
        blockOp (pinv (genSchurComp11 X)) 0 0 (pinv X.blockEntry22) := by
      rw [blockOp_comp_blockOp, blockOp_comp_blockOp]
      simp only [zero_comp, comp_zero, add_zero, zero_add]
      rw [pinv_comp_pinv (genSchurComp11 X), pinv_comp_pinv X.blockEntry22]
    calc Y ∘L Z ∘L Y
        = (lowerBlockShear (-A)).toContinuousLinearMap ∘L
            (blockOp (pinv (genSchurComp11 X)) 0 0 (pinv X.blockEntry22) ∘L
              (((upperBlockShear (-(A†))).toContinuousLinearMap ∘L
                (upperBlockShear (A†)).toContinuousLinearMap) ∘L
              (blockOp (genSchurComp11 X) 0 0 X.blockEntry22 ∘L
              (((lowerBlockShear A).toContinuousLinearMap ∘L
                (lowerBlockShear (-A)).toContinuousLinearMap) ∘L
              blockOp (pinv (genSchurComp11 X)) 0 0 (pinv X.blockEntry22))))) ∘L
            (upperBlockShear (-(A†))).toContinuousLinearMap := by
          simp only [Y, Z, comp_assoc]
      _ = Y := by
          rw [h1_up, h2_lo, ContinuousLinearMap.one_def, id_comp, id_comp, ← comp_assoc, hdiag]
          simp only [Y, comp_assoc]
  have hZYZ : Z ∘L Y ∘L Z = Z := by
    have hdiag : blockOp (genSchurComp11 X) 0 0 X.blockEntry22 ∘L
        blockOp (pinv (genSchurComp11 X)) 0 0 (pinv X.blockEntry22) ∘L
        blockOp (genSchurComp11 X) 0 0 X.blockEntry22 =
        blockOp (genSchurComp11 X) 0 0 X.blockEntry22 := by
      rw [blockOp_comp_blockOp, blockOp_comp_blockOp]
      simp only [zero_comp, comp_zero, add_zero, zero_add]
      rw [comp_pinv_comp (genSchurComp11 X), comp_pinv_comp X.blockEntry22]
    calc Z ∘L Y ∘L Z
        = (upperBlockShear (A†)).toContinuousLinearMap ∘L
            (blockOp (genSchurComp11 X) 0 0 X.blockEntry22 ∘L
              (((lowerBlockShear A).toContinuousLinearMap ∘L
                (lowerBlockShear (-A)).toContinuousLinearMap) ∘L
              (blockOp (pinv (genSchurComp11 X)) 0 0 (pinv X.blockEntry22) ∘L
              (((upperBlockShear (-(A†))).toContinuousLinearMap ∘L
                (upperBlockShear (A†)).toContinuousLinearMap) ∘L
              blockOp (genSchurComp11 X) 0 0 X.blockEntry22)))) ∘L
            (lowerBlockShear A).toContinuousLinearMap := by
          simp only [Y, Z, comp_assoc]
      _ = Z := by
          rw [h2_lo, h1_up, ContinuousLinearMap.one_def, id_comp, id_comp, ← comp_assoc, hdiag]
          simp only [Z, comp_assoc]
  have hZY_block : Z ∘L Y =
      blockOp (LinearMap.range (genSchurComp11 X).toLinearMap).starProjection
        ((LinearMap.ker (genSchurComp11 X).toLinearMap).starProjection ∘L A†)
        0 (LinearMap.range X.blockEntry22.toLinearMap).starProjection := by
    have hmid : blockOp (genSchurComp11 X) 0 0 X.blockEntry22 ∘L
        blockOp (pinv (genSchurComp11 X)) 0 0 (pinv X.blockEntry22) =
        blockOp (LinearMap.range (genSchurComp11 X).toLinearMap).starProjection 0 0
          (LinearMap.range X.blockEntry22.toLinearMap).starProjection := by
      rw [blockOp_comp_blockOp]
      simp only [zero_comp, comp_zero, add_zero, zero_add]
      rw [comp_pinv_eq_starProjection_range, comp_pinv_eq_starProjection_range]
    have hPA : (LinearMap.range X.blockEntry22.toLinearMap).starProjection ∘L A = A := by
      have hpr : X.blockEntry22 ∘L pinv X.blockEntry22 =
          (LinearMap.range X.blockEntry22.toLinearMap).starProjection :=
        comp_pinv_eq_starProjection_range _
      rw [← hpr, comp_assoc, show A = pinv X.blockEntry22 ∘L X.blockEntry21 from rfl]
      ext u
      simp only [ContinuousLinearMap.comp_apply]
      have h1 : pinv X.blockEntry22 (X.blockEntry22 (pinv X.blockEntry22 (X.blockEntry21 u))) =
          pinv X.blockEntry22 (X.blockEntry21 u) :=
        DFunLike.congr_fun (pinv_comp_pinv X.blockEntry22) (X.blockEntry21 u)
      have hcomm : X.blockEntry22 (pinv X.blockEntry22 (pinv X.blockEntry22 (X.blockEntry21 u))) =
          pinv X.blockEntry22 (X.blockEntry22 (pinv X.blockEntry22 (X.blockEntry21 u))) := by
        simpa only [ContinuousLinearMap.comp_apply] using
          DFunLike.congr_fun (pinv_comp_eq_comp_pinv_of_isSelfAdjoint h22).symm
            (pinv X.blockEntry22 (X.blockEntry21 u))
      rw [hcomm, h1]
    have hA_orth : A† ∘L (LinearMap.range X.blockEntry22.toLinearMap).starProjection = A† := by
      have hsp : IsSelfAdjoint (LinearMap.range X.blockEntry22.toLinearMap).starProjection :=
        isSelfAdjoint_starProjection _
      have hPA_adj : ((LinearMap.range X.blockEntry22.toLinearMap).starProjection ∘L A)† = A† :=
        congrArg adjoint hPA
      rwa [adjoint_comp, hsp.adjoint_eq] at hPA_adj
    calc Z ∘L Y
        = (upperBlockShear (A†)).toContinuousLinearMap ∘L
            (blockOp (genSchurComp11 X) 0 0 X.blockEntry22 ∘L
              (((lowerBlockShear A).toContinuousLinearMap ∘L
                (lowerBlockShear (-A)).toContinuousLinearMap) ∘L
              blockOp (pinv (genSchurComp11 X)) 0 0 (pinv X.blockEntry22))) ∘L
            (upperBlockShear (-(A†))).toContinuousLinearMap := by
          simp only [Z, Y, comp_assoc]
      _ = (upperBlockShear (A†)).toContinuousLinearMap ∘L
            blockOp (LinearMap.range (genSchurComp11 X).toLinearMap).starProjection 0 0
              (LinearMap.range X.blockEntry22.toLinearMap).starProjection ∘L
            (upperBlockShear (-(A†))).toContinuousLinearMap := by
          rw [h2_lo, ContinuousLinearMap.one_def, id_comp, ← comp_assoc, hmid]
          simp only [comp_assoc]
      _ = _ := by
          rw [toContinuousLinearMap_upperBlockShear, toContinuousLinearMap_upperBlockShear,
            blockOp_comp_blockOp, blockOp_comp_blockOp]
          simp only [zero_comp, comp_zero, add_zero, comp_id, id_comp, comp_neg]
          refine blockOp_eq_iff.mpr ⟨rfl, ?_, rfl, by rw [neg_zero, zero_add, zero_add]⟩
          rw [neg_zero, zero_add, hA_orth]
          have hker_proj : 1 - (LinearMap.range (genSchurComp11 X).toLinearMap).starProjection =
              (LinearMap.ker (genSchurComp11 X).toLinearMap).starProjection := by
            rw [← Submodule.starProjection_orthogonal']
            congr 1
            rw [(genSchurComp11 X).orthogonal_range, hSsa.adjoint_eq]
          rw [← hker_proj]
          ext v
          simp
          abel
  have hZ_pinv_iff : Y = pinv Z ↔
      LinearMap.ker (genSchurComp11 X).toLinearMap ≤ LinearMap.ker A.toLinearMap := by
    have hmp_iff : Y = pinv Z ↔ IsSelfAdjoint (Z ∘L Y) := by
      rw [← eq_pinv_iff_isMoorePenroseInverse Z Y]
      constructor
      · intro h
        rw [isSelfAdjoint_iff', ← star_eq_adjoint]
        have hsym : (Z ∘L Y : WithLp 2 (H₀ × H₁) →ₗ[𝕜] WithLp 2 (H₀ × H₁)).IsSymmetric :=
          h.isSymmetric_comp
        have hsym_clm : IsSelfAdjoint (Z ∘L Y) := isSelfAdjoint_iff_isSymmetric.mpr hsym
        exact hsym_clm.star_eq
      · intro hsa
        have hYZsa : IsSelfAdjoint (Y ∘L Z) := by
          rw [isSelfAdjoint_iff', adjoint_comp, hZsa.adjoint_eq, hYsa.adjoint_eq]
          rw [isSelfAdjoint_iff', adjoint_comp, hYsa.adjoint_eq, hZsa.adjoint_eq] at hsa
          exact hsa.symm
        exact ⟨congrArg toLinearMap hZYZ, congrArg toLinearMap hYZY,
          hsa.isSymmetric, hYZsa.isSymmetric⟩
    rw [hmp_iff, hZY_block, isSelfAdjoint_blockOp_iff]
    simp only [isSelfAdjoint_starProjection, true_and]
    have hadj0_r : (0 : H₁ →L[𝕜] H₀)† = 0 := map_zero _
    have hadj0_l : (0 : H₀ →L[𝕜] H₁)† = 0 := map_zero _
    have hsp_ker : IsSelfAdjoint (LinearMap.ker (genSchurComp11 X).toLinearMap).starProjection :=
      isSelfAdjoint_starProjection _
    constructor
    · intro h u hu
      have hker0 : (LinearMap.ker (genSchurComp11 X).toLinearMap).starProjection ∘L A† = 0 := by
        simpa [hadj0_r] using h
      have h0 : A ∘L (LinearMap.ker (genSchurComp11 X).toLinearMap).starProjection = 0 := by
        rw [← adjoint_adjoint A, ← hsp_ker.adjoint_eq, ← adjoint_comp, hker0, map_zero]
      have hu0 := DFunLike.congr_fun h0 u
      simp only [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr hu,
        zero_apply] at hu0
      exact hu0
    · intro h
      have h0 : A ∘L (LinearMap.ker (genSchurComp11 X).toLinearMap).starProjection = 0 := by
        ext u
        simp only [ContinuousLinearMap.comp_apply, zero_apply]
        exact h (Submodule.starProjection_apply_mem _ u)
      have hker0 : (LinearMap.ker (genSchurComp11 X).toLinearMap).starProjection ∘L A† = 0 := by
        rw [← hsp_ker.adjoint_eq, ← adjoint_comp, h0, map_zero]
      rw [hker0]
      exact hadj0_l.symm
  constructor
  · intro hXY
    have hker1 : LinearMap.ker X.blockEntry22.toLinearMap ≤
        LinearMap.ker X.blockEntry12.toLinearMap := by
      intro e he
      have he_pinv : pinv X.blockEntry22 e = 0 := by
        change e ∈ LinearMap.ker (pinv X.blockEntry22).toLinearMap
        rw [ker_pinv_eq_ker_of_isSelfAdjoint h22]
        exact he
      have hYe : Y (WithLp.toLp 2 (0, e)) = 0 := by
        rw [hY_eq, opSchurInv22_def, blockOp_apply]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_zero, zero_add, add_apply, neg_apply,
          ContinuousLinearMap.comp_apply]
        rw [he_pinv, map_zero, map_zero, map_zero, map_zero, neg_zero, add_zero]
        rfl
      have hXe : X (WithLp.toLp 2 (0, e)) = 0 := by
        change WithLp.toLp 2 (0, e) ∈ LinearMap.ker X.toLinearMap
        rw [← ker_pinv_eq_ker_of_isSelfAdjoint hXsa]
        change pinv X (WithLp.toLp 2 (0, e)) = 0
        rw [hXY]
        exact hYe
      change X.blockEntry12 e = 0
      have h01e : X.blockEntry12 e = (X (WithLp.toLp 2 (0, e))).fst := rfl
      rw [h01e, hXe, WithLp.zero_fst]
    have hXZ : X = Z := (eq_aitken_udl_pinv_iff hXsa).mpr hker1
    have hYZ : Y = pinv Z := by rw [← hXY, ← hXZ]
    have hkerA : LinearMap.ker (genSchurComp11 X).toLinearMap ≤ LinearMap.ker A.toLinearMap :=
      hZ_pinv_iff.mp hYZ
    refine ⟨hker1, ?_⟩
    have hrange :=
      (ker_blockEntry22_le_ker_blockEntry12_iff_range_le_of_isSelfAdjoint hXsa).mp hker1
    rwa [← ker_comp_pinv_comp_eq_ker hrange]
  · rintro ⟨hker1, hker2⟩
    have hXZ : X = Z := (eq_aitken_udl_pinv_iff hXsa).mpr hker1
    have hrange :=
      (ker_blockEntry22_le_ker_blockEntry12_iff_range_le_of_isSelfAdjoint hXsa).mp hker1
    have hkerA : LinearMap.ker (genSchurComp11 X).toLinearMap ≤ LinearMap.ker A.toLinearMap := by
      rwa [ker_comp_pinv_comp_eq_ker hrange]
    have hYZ : Y = pinv Z := hZ_pinv_iff.mpr hkerA
    rw [hXZ, ← hYZ]

/-- Under the hypotheses of the generalized Banachiewicz inverse formula,
`(pinv X)₀₀ = pinv (X / X₁₁)` and `X / X₁₁ = pinv ((pinv X)₀₀)`. -/
theorem blockEntry11_pinv_eq_genSchurComp11_pinv [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)} (hXsa : IsSelfAdjoint X)
    (hker1 : LinearMap.ker X.blockEntry22.toLinearMap ≤ LinearMap.ker X.blockEntry12.toLinearMap)
    (hker2 : LinearMap.ker (genSchurComp11 X).toLinearMap ≤
      LinearMap.ker X.blockEntry21.toLinearMap) :
    (pinv X).blockEntry11 = pinv (genSchurComp11 X) ∧
      genSchurComp11 X = pinv (pinv X).blockEntry11 := by
  have hinv := (pinv_eq_genBanachiewicz_iff hXsa).mpr ⟨hker1, hker2⟩
  have h11 : (pinv X).blockEntry11 = pinv (genSchurComp11 X) := by
    rw [hinv, opSchurInv22_def, blockEntry11_blockOp]
  exact ⟨h11, by rw [h11, pinv_pinv]⟩

end GeneralizedBanachiewicz

/-! #### Sharpness Counterexamples -/

section GeneralizedBanachiewiczSharpness

/-- Counterexample showing `ker X₁₁ ≤ ker X₀₁` cannot be dropped in `pinv_eq_genBanachiewicz_iff`:
on `WithLp 2 (𝕜 × 𝕜)`, `X = [[1, 1], [1, 0]]` is self-adjoint and invertible, satisfies
`ker (X / X₁₁) ≤ ker X₁₀`, fails `ker X₁₁ ≤ ker X₀₁`, and violates both the generalized
Banachiewicz block formula and `X / X₁₁ = pinv ((pinv X)₀₀)`. -/
theorem exists_genBanachiewicz_counterexample_ker_blockEntry22 (𝕜 : Type*) [RCLike 𝕜] :
    ∃ X : WithLp 2 (𝕜 × 𝕜) →L[𝕜] WithLp 2 (𝕜 × 𝕜),
      IsSelfAdjoint X ∧ IsUnit X ∧
      ¬ (LinearMap.ker X.blockEntry22.toLinearMap ≤ LinearMap.ker X.blockEntry12.toLinearMap) ∧
      LinearMap.ker (genSchurComp11 X).toLinearMap ≤ LinearMap.ker X.blockEntry21.toLinearMap ∧
      pinv X ≠ opSchurInv22 X.blockEntry12 X.blockEntry21
        (pinv X.blockEntry22) (pinv (genSchurComp11 X)) ∧
      genSchurComp11 X ≠ pinv (pinv X).blockEntry11 := by
  let I := ContinuousLinearMap.id 𝕜 𝕜
  let X : WithLp 2 (𝕜 × 𝕜) →L[𝕜] WithLp 2 (𝕜 × 𝕜) := blockOp I I I 0
  let Y : WithLp 2 (𝕜 × 𝕜) →L[𝕜] WithLp 2 (𝕜 × 𝕜) := blockOp 0 I I (-I)
  have hIdsa : IsSelfAdjoint I := isSelfAdjoint_iff'.mpr ContinuousLinearMap.adjoint_id
  have hXsa : IsSelfAdjoint X :=
    isSelfAdjoint_blockOp_iff.mpr ⟨hIdsa, IsSelfAdjoint.zero _, ContinuousLinearMap.adjoint_id.symm⟩
  have hXY : X ∘L Y = 1 := by
    ext p; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [X, Y, I]) (by simp [X, Y, I])
  have hYX : Y ∘L X = 1 := by
    ext p; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [X, Y, I]) (by simp [X, Y, I])
  have hXu : IsUnit X := isUnit_iff_exists.mpr ⟨Y, hXY, hYX⟩
  have hXinv : pinv X = Y := by
    rw [← ringInverse_eq_pinv_of_isUnit hXu]
    have hXYm : X * Y = 1 := hXY
    have h1 : Ring.inverse X = Ring.inverse X * (X * Y) := by
      rw [hXYm, mul_one]
    rwa [← mul_assoc, Ring.inverse_mul_cancel X hXu, one_mul] at h1
  have hS : genSchurComp11 X = I := by
    ext
    simp [X, genSchurComp11_def, I]
  have hnot1 : ¬ (LinearMap.ker X.blockEntry22.toLinearMap ≤
      LinearMap.ker X.blockEntry12.toLinearMap) := by
    intro hle
    have hmem : (1 : 𝕜) ∈ LinearMap.ker X.blockEntry22.toLinearMap := by
      simp [X]
    have h0 := hle hmem
    simp [X, I] at h0
  have hker2 : LinearMap.ker (genSchurComp11 X).toLinearMap ≤
      LinearMap.ker X.blockEntry21.toLinearMap := by
    intro x hx
    rw [hS, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply] at hx
    simp [hx]
  have hne1 : pinv X ≠ opSchurInv22 X.blockEntry12 X.blockEntry21
      (pinv X.blockEntry22) (pinv (genSchurComp11 X)) := by
    intro h
    exact hnot1 ((pinv_eq_genBanachiewicz_iff hXsa).mp h).1
  have hne2 : genSchurComp11 X ≠ pinv (pinv X).blockEntry11 := by
    rw [hXinv]
    intro h
    have h1 := DFunLike.congr_fun h (1 : 𝕜)
    simp [Y, hS, I] at h1
  exact ⟨X, hXsa, hXu, hnot1, hker2, hne1, hne2⟩

/-- Counterexample showing `ker (X / X₁₁) ≤ ker X₁₀` cannot be dropped in
`pinv_eq_genBanachiewicz_iff`: on `WithLp 2 (𝕜 × 𝕜)`, `X = [[1, 1], [1, 1]]` satisfies `0 ≤ X`
(hence `ker X₁₁ ≤ ker X₀₁`), fails `ker (X / X₁₁) ≤ ker X₁₀`, and violates both the generalized
Banachiewicz block formula and `X / X₁₁ = pinv ((pinv X)₀₀)`. -/
theorem exists_genBanachiewicz_counterexample_ker_genSchurComp11 (𝕜 : Type*) [RCLike 𝕜] :
    ∃ X : WithLp 2 (𝕜 × 𝕜) →L[𝕜] WithLp 2 (𝕜 × 𝕜),
      0 ≤ X ∧
      LinearMap.ker X.blockEntry22.toLinearMap ≤ LinearMap.ker X.blockEntry12.toLinearMap ∧
      ¬ (LinearMap.ker (genSchurComp11 X).toLinearMap ≤ LinearMap.ker X.blockEntry21.toLinearMap) ∧
      pinv X ≠ opSchurInv22 X.blockEntry12 X.blockEntry21
        (pinv X.blockEntry22) (pinv (genSchurComp11 X)) ∧
      genSchurComp11 X ≠ pinv (pinv X).blockEntry11 := by
  let I := ContinuousLinearMap.id 𝕜 𝕜
  let X : WithLp 2 (𝕜 × 𝕜) →L[𝕜] WithLp 2 (𝕜 × 𝕜) := blockOp I I I I
  let Y : WithLp 2 (𝕜 × 𝕜) →L[𝕜] WithLp 2 (𝕜 × 𝕜) := blockOp ((4 : 𝕜)⁻¹ • I) ((4 : 𝕜)⁻¹ • I)
    ((4 : 𝕜)⁻¹ • I) ((4 : 𝕜)⁻¹ • I)
  have hX0 : 0 ≤ X := by
    have hgram := blockOp_adjoint_comp_nonneg I I
    simpa [X, I, ContinuousLinearMap.adjoint_id] using hgram
  have hXsa : IsSelfAdjoint X := (nonneg_iff_isPositive.mp hX0).isSelfAdjoint
  have hXY : X ∘L Y =
      blockOp ((2 : 𝕜)⁻¹ • I) ((2 : 𝕜)⁻¹ • I) ((2 : 𝕜)⁻¹ • I) ((2 : 𝕜)⁻¹ • I) := by
    ext p
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · simp only [X, Y, I, ContinuousLinearMap.comp_apply, blockOp_apply,
        ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul,
        WithLp.toLp_fst, WithLp.toLp_snd]
      ring
    · simp only [X, Y, I, ContinuousLinearMap.comp_apply, blockOp_apply,
        ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul,
        WithLp.toLp_fst, WithLp.toLp_snd]
      ring
  have hYX : Y ∘L X = X ∘L Y := by
    ext p
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · simp only [X, Y, I, ContinuousLinearMap.comp_apply, blockOp_apply,
        ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul,
        WithLp.toLp_fst, WithLp.toLp_snd]
      ring
    · simp only [X, Y, I, ContinuousLinearMap.comp_apply, blockOp_apply,
        ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul,
        WithLp.toLp_fst, WithLp.toLp_snd]
      ring
  have hmp : LinearMap.IsMoorePenroseInverse (X : WithLp 2 (𝕜 × 𝕜) →ₗ[𝕜] WithLp 2 (𝕜 × 𝕜))
      (Y : WithLp 2 (𝕜 × 𝕜) →ₗ[𝕜] WithLp 2 (𝕜 × 𝕜)) := by
    have h1 : X ∘L Y ∘L X = X := by
      rw [← comp_assoc, hXY]
      ext p; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
      · simp only [X, I, ContinuousLinearMap.comp_apply, blockOp_apply,
          ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul,
          WithLp.toLp_fst, WithLp.toLp_snd]; ring
      · simp only [X, I, ContinuousLinearMap.comp_apply, blockOp_apply,
          ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul,
          WithLp.toLp_fst, WithLp.toLp_snd]; ring
    have h2 : Y ∘L X ∘L Y = Y := by
      rw [← comp_assoc, hYX, comp_assoc, ← comp_assoc X Y Y, hXY]
      ext p; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
      · simp only [Y, I, ContinuousLinearMap.comp_apply, blockOp_apply,
          ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul,
          WithLp.toLp_fst, WithLp.toLp_snd]; ring
      · simp only [Y, I, ContinuousLinearMap.comp_apply, blockOp_apply,
          ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul,
          WithLp.toLp_fst, WithLp.toLp_snd]; ring
    have hXYsa : IsSelfAdjoint (X ∘L Y) := by
      rw [hXY, isSelfAdjoint_blockOp_iff]
      have hhalf : IsSelfAdjoint ((2 : 𝕜)⁻¹ • I) := by
        rw [isSelfAdjoint_iff', map_smulₛₗ, starRingEnd_apply, star_inv₀, star_ofNat,
          show I† = I from ContinuousLinearMap.adjoint_id]
      exact ⟨hhalf, hhalf, hhalf.adjoint_eq.symm⟩
    refine ⟨congrArg toLinearMap h1, congrArg toLinearMap h2,
      hXYsa.isSymmetric, (hYX ▸ hXYsa).isSymmetric⟩
  have hXpinv : pinv X = Y := ((eq_pinv_iff_isMoorePenroseInverse X Y).mp hmp).symm
  have hS : genSchurComp11 X = 0 := by
    rw [genSchurComp11_def]
    simp only [X, blockEntry11_blockOp, blockEntry12_blockOp,
      blockEntry21_blockOp, blockEntry22_blockOp]
    have hI1 : I = 1 := rfl
    rw [hI1, pinv_one]
    ext
    simp
  have hker1 : LinearMap.ker X.blockEntry22.toLinearMap ≤
      LinearMap.ker X.blockEntry12.toLinearMap :=
    ker_blockEntry22_le_ker_blockEntry12_of_nonneg hX0
  have hnot2 : ¬ (LinearMap.ker (genSchurComp11 X).toLinearMap ≤
      LinearMap.ker X.blockEntry21.toLinearMap) := by
    intro hle
    have hmem : (1 : 𝕜) ∈ LinearMap.ker (genSchurComp11 X).toLinearMap := by
      rw [hS, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, zero_apply]
    have h0 := hle hmem
    simp [X, I] at h0
  have hne1 : pinv X ≠ opSchurInv22 X.blockEntry12 X.blockEntry21
      (pinv X.blockEntry22) (pinv (genSchurComp11 X)) := by
    intro h
    exact hnot2 ((pinv_eq_genBanachiewicz_iff hXsa).mp h).2
  have hne2 : genSchurComp11 X ≠ pinv (pinv X).blockEntry11 := by
    rw [hXpinv, hS]
    intro h
    have h4 : Y.blockEntry11 = ((4 : 𝕜)⁻¹ • I) := by simp [Y]
    have h1 := DFunLike.congr_fun h (1 : 𝕜)
    rw [h4, zero_apply] at h1
    have h4u : IsUnit ((4 : 𝕜)⁻¹ • I) := isUnit_iff_exists.mpr ⟨(4 : 𝕜) • I, by
      ext; simp [I], by ext; simp [I]⟩
    have hpinv_val : pinv ((4 : 𝕜)⁻¹ • I) = (4 : 𝕜) • I := by
      rw [← ringInverse_eq_pinv_of_isUnit h4u]
      have hmul : ((4 : 𝕜)⁻¹ • I) * ((4 : 𝕜) • I) = 1 := by ext; simp [I]
      have h := Ring.inverse_mul_cancel ((4 : 𝕜)⁻¹ • I) h4u
      calc Ring.inverse ((4 : 𝕜)⁻¹ • I)
          = Ring.inverse ((4 : 𝕜)⁻¹ • I) * (((4 : 𝕜)⁻¹ • I) * ((4 : 𝕜) • I)) := by
              rw [hmul, mul_one]
        _ = (Ring.inverse ((4 : 𝕜)⁻¹ • I) * ((4 : 𝕜)⁻¹ • I)) * ((4 : 𝕜) • I) :=
              (mul_assoc _ _ _).symm
        _ = (4 : 𝕜) • I := by rw [h, one_mul]
    rw [hpinv_val, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at h1
    norm_num at h1
  exact ⟨X, hX0, hker1, hnot2, hne1, hne2⟩

end GeneralizedBanachiewiczSharpness

/-! #### Pseudoinverse & Loewner Order -/

/-- Counterexample on `EuclideanSpace 𝕜 (Fin 2)` showing that for nonzero self-adjoint operators
satisfying `0 ≤ X ≤ Y`, the inclusion `ker X ≤ ker Y` can fail. -/
theorem exists_nonneg_le_not_ker_le_ker (𝕜 : Type*) [RCLike 𝕜] :
    ∃ X Y : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ 0 ≤ X ∧ X ≤ Y ∧ X ≠ 0 ∧
      ¬ (LinearMap.ker X.toLinearMap ≤ LinearMap.ker Y.toLinearMap) := by
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : 𝕜) else 0
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 1 then (1 : 𝕜) else 0
  let K : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := Submodule.span 𝕜 {e₀}
  let X : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := K.starProjection
  let Y : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := 1
  have hproj_pos (S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2))) : S.starProjection.IsPositive := by
    refine isPositive_def'.mpr ⟨isSelfAdjoint_starProjection S, fun v ↦ ?_⟩
    rw [reApplyInnerSelf]
    have hv : v = S.starProjection v + (v - S.starProjection v) := (add_sub_cancel _ _).symm
    have horth : ⟪S.starProjection v, v - S.starProjection v⟫_𝕜 = 0 :=
      Submodule.inner_right_of_mem_orthogonal (S.starProjection_apply_mem v)
        (S.sub_starProjection_mem_orthogonal v)
    have hinner : ⟪S.starProjection v, v⟫_𝕜 = ⟪S.starProjection v, S.starProjection v⟫_𝕜 := by
      calc ⟪S.starProjection v, v⟫_𝕜
          = ⟪S.starProjection v, S.starProjection v + (v - S.starProjection v)⟫_𝕜 := by rw [← hv]
        _ = ⟪S.starProjection v, S.starProjection v⟫_𝕜 := by rw [inner_add_right, horth, add_zero]
    rw [hinner, inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hXsa : IsSelfAdjoint X := isSelfAdjoint_starProjection K
  have hYsa : IsSelfAdjoint Y := IsSelfAdjoint.one _
  have hX0 : 0 ≤ X := nonneg_iff_isPositive.mpr (hproj_pos K)
  have hXY : X ≤ Y := by
    rw [ContinuousLinearMap.le_def]
    have hsub : Y - X = Kᗮ.starProjection := (Submodule.starProjection_orthogonal' (U := K)).symm
    rw [hsub]
    exact hproj_pos Kᗮ
  have hXne : X ≠ 0 := by
    intro h0
    have he₀ : X e₀ = e₀ :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self e₀)
    rw [h0, zero_apply] at he₀
    have hval := congrFun (congrArg WithLp.ofLp he₀.symm) 0
    simp [e₀] at hval
  have he₁_orth : e₁ ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [inner_smul_left]
    have h01 : ⟪e₀, e₁⟫_𝕜 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₀, e₁]
    rw [h01, mul_zero]
  have hnot_ker : ¬ (LinearMap.ker X.toLinearMap ≤ LinearMap.ker Y.toLinearMap) := by
    intro hle
    have he₁_ker : e₁ ∈ LinearMap.ker X.toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      have horth_eq : Kᗮ.starProjection e₁ = e₁ :=
        Submodule.starProjection_eq_self_iff.mpr he₁_orth
      rw [Submodule.starProjection_orthogonal', sub_apply, one_apply_eq_self] at horth_eq
      exact sub_eq_self.mp horth_eq
    have he₁_Y : e₁ ∈ LinearMap.ker Y.toLinearMap := hle he₁_ker
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, one_apply_eq_self] at he₁_Y
    have hval := congrFun (congrArg WithLp.ofLp he₁_Y) 1
    simp [e₁] at hval
  exact ⟨X, Y, hXsa, hYsa, hX0, hXY, hXne, hnot_ker⟩

section LemThomPrelim
variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H] [CompleteSpace H]

/-- For self-adjoint `X`, `pinv X` and `X` restrict to mutual inverses on `range X`. -/
theorem pinv_restrict_range_eq {X : H →L[𝕜] H} (hX : IsSelfAdjoint X) :
    (∀ y ∈ LinearMap.range X.toLinearMap, pinv X y ∈ LinearMap.range X.toLinearMap) ∧
      (∀ y ∈ LinearMap.range X.toLinearMap, X (pinv X y) = y) ∧
      (∀ y ∈ LinearMap.range X.toLinearMap, pinv X (X y) = y) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro y ⟨z, rfl⟩
    have hmem : pinv X (X z) ∈ LinearMap.range (pinv X).toLinearMap := ⟨X z, rfl⟩
    rwa [range_pinv, X.orthogonal_ker, Submodule.topologicalClosure_eq_self, hX.adjoint_eq] at hmem
  · intro y hy
    have hcomp := DFunLike.congr_fun (comp_pinv_eq_starProjection_range X) y
    simpa only [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr hy] using
      hcomp
  · intro y hy
    have hcomp := DFunLike.congr_fun (pinv_comp_eq_starProjection_range_adjoint X) y
    simpa only [ContinuousLinearMap.comp_apply, hX.adjoint_eq,
      Submodule.starProjection_eq_self_iff.mpr hy] using hcomp

/-- If `0 ≤ X` on a finite-dimensional Hilbert space, then `0 ≤ pinv X`. -/
theorem pinv_nonneg_of_nonneg {X : H →L[𝕜] H} (hX : 0 ≤ X) : 0 ≤ pinv X := by
  have hXpos := nonneg_iff_isPositive.mp hX
  refine nonneg_iff_isPositive.mpr
    (isPositive_def'.mpr ⟨isSelfAdjoint_pinv_of_isSelfAdjoint hXpos.isSelfAdjoint, fun y ↦ ?_⟩)
  rw [reApplyInnerSelf, inner_re_symm]
  have hy : y = X (pinv X y) + (y - X (pinv X y)) := by abel
  have hpinv_range : pinv X y ∈ LinearMap.range X.toLinearMap := by
    have hmem : pinv X y ∈ LinearMap.range (pinv X).toLinearMap := ⟨y, rfl⟩
    rwa [range_pinv, X.orthogonal_ker, Submodule.topologicalClosure_eq_self,
      hXpos.isSelfAdjoint.adjoint_eq] at hmem
  have horth : ⟪pinv X y, y - X (pinv X y)⟫_𝕜 = 0 := by
    have hsub : y - X (pinv X y) ∈ (LinearMap.range X.toLinearMap)ᗮ := by
      have hsub' : y - (LinearMap.range X.toLinearMap).starProjection y ∈
          (LinearMap.range X.toLinearMap)ᗮ :=
        (LinearMap.range X.toLinearMap).sub_starProjection_mem_orthogonal y
      simpa only [← comp_pinv_eq_starProjection_range, ContinuousLinearMap.comp_apply] using hsub'
    exact Submodule.inner_right_of_mem_orthogonal hpinv_range hsub
  have hleft : ⟪pinv X y, y⟫_𝕜 = ⟪X (pinv X y), pinv X y⟫_𝕜 := by
    calc ⟪pinv X y, y⟫_𝕜
        = ⟪pinv X y, X (pinv X y) + (y - X (pinv X y))⟫_𝕜 := by rw [← hy]
      _ = ⟪pinv X y, X (pinv X y)⟫_𝕜 + ⟪pinv X y, y - X (pinv X y)⟫_𝕜 := inner_add_right _ _ _
      _ = ⟪X (pinv X y), pinv X y⟫_𝕜 := by
          rw [horth, add_zero]; exact (hXpos.isSelfAdjoint.isSymmetric _ _).symm
  rw [inner_re_symm, hleft]
  exact hXpos.re_inner_nonneg_left _

/-- Loewner-order pseudoinverse monotonicity characterization: for finite-dimensional
`0 ≤ X ≤ Y`, `pinv Y ≤ pinv X ↔ ker Y = ker X`. -/
theorem pinv_le_pinv_iff_ker_eq_of_nonneg_of_le {X Y : H →L[𝕜] H}
    (hX : 0 ≤ X) (hXY : X ≤ Y) :
    pinv Y ≤ pinv X ↔ LinearMap.ker Y.toLinearMap = LinearMap.ker X.toLinearMap := by
  have hY0 : 0 ≤ Y := hX.trans hXY
  have hXsa := (nonneg_iff_isPositive.mp hX).isSelfAdjoint
  have hYsa := (nonneg_iff_isPositive.mp hY0).isSelfAdjoint
  constructor
  · intro hpinv
    have hkerXY : LinearMap.ker Y.toLinearMap ≤ LinearMap.ker X.toLinearMap :=
      ker_le_ker_of_nonneg_of_le hX hXY
    have hkerYX : LinearMap.ker (pinv X).toLinearMap ≤ LinearMap.ker (pinv Y).toLinearMap :=
      ker_le_ker_of_nonneg_of_le (pinv_nonneg_of_nonneg hY0) hpinv
    rw [ker_pinv_eq_ker_of_isSelfAdjoint hXsa, ker_pinv_eq_ker_of_isSelfAdjoint hYsa] at hkerYX
    exact le_antisymm hkerXY hkerYX
  · intro hker
    have hrange : LinearMap.range X.toLinearMap = LinearMap.range Y.toLinearMap := by
      have horth : (LinearMap.ker Y.toLinearMap)ᗮ = (LinearMap.ker X.toLinearMap)ᗮ :=
        congrArg (fun S : Submodule 𝕜 H ↦ Sᗮ) hker
      simpa only [X.orthogonal_ker, Y.orthogonal_ker, Submodule.topologicalClosure_eq_self,
        hXsa.adjoint_eq, hYsa.adjoint_eq] using horth.symm
    let R := LinearMap.range X.toLinearMap
    let XR : ↥R →L[𝕜] ↥R := R.orthogonalProjectionOnto ∘L X ∘L R.subtypeL
    let YR : ↥R →L[𝕜] ↥R := R.orthogonalProjectionOnto ∘L Y ∘L R.subtypeL
    have hXR0 : 0 ≤ XR :=
      nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp hX).orthogonalProjectionOnto_comp R)
    have hXRYR : XR ≤ YR := by
      have hpos : (R.orthogonalProjectionOnto ∘L (Y - X) ∘L R.subtypeL).IsPositive :=
        (ContinuousLinearMap.le_def.mp hXY).orthogonalProjectionOnto_comp R
      have hsub : R.orthogonalProjectionOnto ∘L (Y - X) ∘L R.subtypeL = YR - XR := by
        ext z; simp [XR, YR]
      rw [hsub] at hpos
      exact ContinuousLinearMap.le_def.mpr hpos
    have hXR_inj : Function.Injective XR := by
      intro ⟨x, hx⟩ ⟨x', hx'⟩ hxx'
      apply Subtype.ext
      have h0 : R.orthogonalProjectionOnto (X (x - x')) = 0 := by
        have := congrArg (fun z : R ↦ z) hxx'
        simpa [XR, map_sub, sub_eq_zero] using this
      have hxX : X (x - x') ∈ R := ⟨x - x', rfl⟩
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff] at h0
      have hzero : X (x - x') = 0 :=
        (Submodule.inf_orthogonal_eq_bot R).le ⟨hxX, h0⟩
      have hsub : x - x' ∈ LinearMap.ker X.toLinearMap ⊓ R := ⟨hzero, R.sub_mem hx hx'⟩
      have hdisj : LinearMap.ker X.toLinearMap ⊓ R = ⊥ := by
        rw [show R = (LinearMap.ker X.toLinearMap)ᗮ by
          rw [X.orthogonal_ker, Submodule.topologicalClosure_eq_self, hXsa.adjoint_eq]]
        exact Submodule.inf_orthogonal_eq_bot _
      rw [hdisj, Submodule.mem_bot, sub_eq_zero] at hsub
      exact hsub
    have hXRu : IsUnit XR := by
      rw [isUnit_iff_bijective]
      exact ⟨hXR_inj, LinearMap.injective_iff_surjective.mp hXR_inj⟩
    obtain ⟨hYRu, hinv_le⟩ := isUnit_and_ringInverse_le_of_nonneg_of_le hXR0 hXRYR hXRu
    have hXR_apply (z : R) : (XR z : H) = X (z : H) := by
      simp only [XR, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_eq_self_iff.mpr ⟨z, rfl⟩
    have hYR_apply (z : R) : (YR z : H) = Y (z : H) := by
      simp only [YR, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        Submodule.coe_orthogonalProjectionOnto_apply]
      have hmem : Y (z : H) ∈ R := by
        change Y (z : H) ∈ LinearMap.range X.toLinearMap; rw [hrange]; exact ⟨z, rfl⟩
      exact Submodule.starProjection_eq_self_iff.mpr hmem
    have hX_ext : pinv X = R.subtypeL ∘L Ring.inverse XR ∘L R.orthogonalProjectionOnto := by
      ext y
      have hy : y = (R.starProjection y) + (y - R.starProjection y) := (add_sub_cancel _ _).symm
      have hsub : y - R.starProjection y ∈ Rᗮ := R.sub_starProjection_mem_orthogonal y
      have hker_pinv : pinv X (y - R.starProjection y) = 0 := by
        change y - R.starProjection y ∈ LinearMap.ker (pinv X).toLinearMap
        rw [ker_pinv]
        exact hsub
      have hr1 : R.starProjection y ∈ R := R.starProjection_apply_mem y
      have hcomp_l : pinv X (R.starProjection y) =
          (Ring.inverse XR (R.orthogonalProjectionOnto y) : H) := by
        have hXR_eq : XR (R.orthogonalProjectionOnto (pinv X (R.starProjection y))) =
            R.orthogonalProjectionOnto y := by
          apply Subtype.ext
          rw [hXR_apply]
          have hmem_pinv : pinv X (R.starProjection y) ∈ R :=
            (pinv_restrict_range_eq hXsa).1 _ hr1
          rw [Submodule.coe_orthogonalProjectionOnto_apply,
            Submodule.starProjection_eq_self_iff.mpr hmem_pinv,
            (pinv_restrict_range_eq hXsa).2.1 _ hr1, Submodule.coe_orthogonalProjectionOnto_apply]
        have hinv := congrArg (fun z : R ↦ Ring.inverse XR z) hXR_eq
        rw [ringInverse_apply_apply hXRu] at hinv
        have hmem_pinv : pinv X (R.starProjection y) ∈ R :=
          (pinv_restrict_range_eq hXsa).1 _ hr1
        calc pinv X (R.starProjection y)
            = (R.orthogonalProjectionOnto (pinv X (R.starProjection y)) : H) := by
              rw [Submodule.coe_orthogonalProjectionOnto_apply,
                Submodule.starProjection_eq_self_iff.mpr hmem_pinv]
          _ = (Ring.inverse XR (R.orthogonalProjectionOnto y) : H) := congrArg Subtype.val hinv
      calc pinv X y
          = pinv X (R.starProjection y) + pinv X (y - R.starProjection y) := by
            conv_lhs => rw [hy, map_add]
        _ = (Ring.inverse XR (R.orthogonalProjectionOnto y) : H) := by
            rw [hcomp_l, hker_pinv, add_zero]
        _ = (R.subtypeL ∘L Ring.inverse XR ∘L R.orthogonalProjectionOnto) y := rfl
    have hY_ext : pinv Y = R.subtypeL ∘L Ring.inverse YR ∘L R.orthogonalProjectionOnto := by
      ext y
      have hy : y = (R.starProjection y) + (y - R.starProjection y) := (add_sub_cancel _ _).symm
      have hsub : y - R.starProjection y ∈ Rᗮ := R.sub_starProjection_mem_orthogonal y
      have hker_pinv : pinv Y (y - R.starProjection y) = 0 := by
        change y - R.starProjection y ∈ LinearMap.ker (pinv Y).toLinearMap
        rw [ker_pinv, show LinearMap.range Y.toLinearMap = R from hrange.symm]
        exact hsub
      have hr1 : R.starProjection y ∈ LinearMap.range Y.toLinearMap := by
        rw [← hrange]; exact R.starProjection_apply_mem y
      have hmem_pinv : pinv Y (R.starProjection y) ∈ R := by
        change pinv Y (R.starProjection y) ∈ LinearMap.range X.toLinearMap
        rw [hrange]; exact (pinv_restrict_range_eq hYsa).1 _ hr1
      have hcomp_l : pinv Y (R.starProjection y) =
          (Ring.inverse YR (R.orthogonalProjectionOnto y) : H) := by
        have hYR_eq : YR (R.orthogonalProjectionOnto (pinv Y (R.starProjection y))) =
            R.orthogonalProjectionOnto y := by
          apply Subtype.ext
          rw [hYR_apply, Submodule.coe_orthogonalProjectionOnto_apply,
            Submodule.starProjection_eq_self_iff.mpr hmem_pinv,
            (pinv_restrict_range_eq hYsa).2.1 _ hr1, Submodule.coe_orthogonalProjectionOnto_apply]
        have hinv := congrArg (fun z : R ↦ Ring.inverse YR z) hYR_eq
        rw [ringInverse_apply_apply hYRu] at hinv
        calc pinv Y (R.starProjection y)
            = (R.orthogonalProjectionOnto (pinv Y (R.starProjection y)) : H) := by
              rw [Submodule.coe_orthogonalProjectionOnto_apply,
                Submodule.starProjection_eq_self_iff.mpr hmem_pinv]
          _ = (Ring.inverse YR (R.orthogonalProjectionOnto y) : H) := congrArg Subtype.val hinv
      calc pinv Y y
          = pinv Y (R.starProjection y) + pinv Y (y - R.starProjection y) := by
            conv_lhs => rw [hy, map_add]
        _ = (Ring.inverse YR (R.orthogonalProjectionOnto y) : H) := by
            rw [hcomp_l, hker_pinv, add_zero]
        _ = (R.subtypeL ∘L Ring.inverse YR ∘L R.orthogonalProjectionOnto) y := rfl
    rw [hX_ext, hY_ext, ← R.adjoint_orthogonalProjectionOnto]
    exact conj_le_conj_of_le hinv_le R.orthogonalProjectionOnto

end LemThomPrelim

/-! ### Section 5: Abstract Hodge Decompositions -/

section AbstractHodgeDecomposition
variable {𝕜 A B C : Type*} [RCLike 𝕜]
  [NormedAddCommGroup A] [InnerProductSpace 𝕜 A] [FiniteDimensional 𝕜 A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace 𝕜 B] [FiniteDimensional 𝕜 B] [CompleteSpace B]
  [NormedAddCommGroup C] [InnerProductSpace 𝕜 C] [FiniteDimensional 𝕜 C] [CompleteSpace C]

omit [FiniteDimensional 𝕜 A] [FiniteDimensional 𝕜 B] in
/-- Orthogonality of adjoint kernel and range: `ker U† ⟂ range U`. -/
theorem isOrtho_ker_adjoint_range (U : A →L[𝕜] B) :
    (LinearMap.ker (U†).toLinearMap).IsOrtho (LinearMap.range U.toLinearMap) := by
  rw [← U.orthogonal_range]
  exact isOrtho_orthogonal_left _

omit [FiniteDimensional 𝕜 B] in
/-- Orthogonal span of adjoint kernel and range: `ker U† ⊔ range U = ⊤`. -/
theorem sup_ker_adjoint_range_eq_top (U : A →L[𝕜] B) :
    LinearMap.ker (U†).toLinearMap ⊔ LinearMap.range U.toLinearMap = ⊤ := by
  rw [← U.orthogonal_range, sup_comm]
  exact sup_orthogonal_of_hasOrthogonalProjection

omit [FiniteDimensional 𝕜 B] in
/-- Orthogonality of adjoint range and kernel: `range T† ⟂ ker T`. -/
theorem isOrtho_range_adjoint_ker (T : B →L[𝕜] C) :
    (LinearMap.range (T†).toLinearMap).IsOrtho (LinearMap.ker T.toLinearMap) := by
  have hker : (LinearMap.ker T.toLinearMap)ᗮ = LinearMap.range (T†).toLinearMap := by
    rw [T.orthogonal_ker]
    exact (LinearMap.range (T†).toLinearMap).topologicalClosure_eq_self
  rw [← hker]
  exact isOrtho_orthogonal_left (LinearMap.ker T.toLinearMap)

omit [FiniteDimensional 𝕜 B] in
/-- Orthogonal span of adjoint range and kernel: `range T† ⊔ ker T = ⊤`. -/
theorem sup_range_adjoint_ker_eq_top (T : B →L[𝕜] C) :
    LinearMap.range (T†).toLinearMap ⊔ LinearMap.ker T.toLinearMap = ⊤ := by
  have hker : (LinearMap.ker T.toLinearMap)ᗮ = LinearMap.range (T†).toLinearMap := by
    rw [T.orthogonal_ker]
    exact (LinearMap.range (T†).toLinearMap).topologicalClosure_eq_self
  rw [← hker, sup_comm]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := LinearMap.ker T.toLinearMap)

omit [FiniteDimensional 𝕜 A] [FiniteDimensional 𝕜 B] [FiniteDimensional 𝕜 C] in
/-- Chain complex equivalence: `T ∘L U = 0 ↔ U† ∘L T† = 0`. -/
theorem comp_eq_zero_iff_adjoint_comp_eq_zero (U : A →L[𝕜] B) (T : B →L[𝕜] C) :
    T ∘L U = 0 ↔ U† ∘L T† = 0 := by
  constructor
  · intro h
    rw [← adjoint_comp, h, map_zero]
  · intro h
    have h' := congrArg adjoint h
    simpa [adjoint_comp, adjoint_adjoint] using h'

omit [FiniteDimensional 𝕜 A] [FiniteDimensional 𝕜 B] [FiniteDimensional 𝕜 C] in
/-- Kernel of the abstract Hodge Laplacian: `ker (T† ∘L T + U ∘L U†) = ker T ⊓ ker U†`. -/
theorem ker_hodgeLaplacian (U : A →L[𝕜] B) (T : B →L[𝕜] C) :
    LinearMap.ker (T† ∘L T + U ∘L U†).toLinearMap =
      LinearMap.ker T.toLinearMap ⊓ LinearMap.ker (U†).toLinearMap := by
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    add_apply, ContinuousLinearMap.comp_apply]
  constructor
  · intro hx
    have h0 : RCLike.re ⟪x, (T†) (T x) + U ((U†) x)⟫_𝕜 = 0 := by
      rw [hx, inner_zero_right, map_zero]
    rw [inner_add_right, map_add, adjoint_inner_right,
      show RCLike.re ⟪x, U ((U†) x)⟫_𝕜 = RCLike.re ⟪(U†) x, (U†) x⟫_𝕜 by
        rw [← adjoint_inner_left],
      inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h0
    have hT0 : ‖T x‖ = 0 := by nlinarith [sq_nonneg ‖T x‖, sq_nonneg ‖(U†) x‖]
    have hU0 : ‖(U†) x‖ = 0 := by nlinarith [sq_nonneg ‖T x‖, sq_nonneg ‖(U†) x‖]
    exact ⟨norm_eq_zero.mp hT0, norm_eq_zero.mp hU0⟩
  · rintro ⟨hTx, hUx⟩
    rw [hTx, hUx, map_zero, map_zero, add_zero]

omit [FiniteDimensional 𝕜 B] [FiniteDimensional 𝕜 C] in
/-- Under `T ∘L U = 0`, `ker (T† ∘L T + U ∘L U†) ⟂ range U` and
`ker T = ker (T† ∘L T + U ∘L U†) ⊔ range U`. -/
theorem ker_eq_ker_hodgeLaplacian_sup_range (U : A →L[𝕜] B) (T : B →L[𝕜] C)
    (hTU : T ∘L U = 0) :
    (LinearMap.ker (T† ∘L T + U ∘L U†).toLinearMap).IsOrtho (LinearMap.range U.toLinearMap) ∧
      LinearMap.ker T.toLinearMap =
        LinearMap.ker (T† ∘L T + U ∘L U†).toLinearMap ⊔ LinearMap.range U.toLinearMap := by
  rw [ker_hodgeLaplacian]
  refine ⟨(isOrtho_ker_adjoint_range U).mono_left inf_le_right, ?_⟩
  have hran : LinearMap.range U.toLinearMap ≤ LinearMap.ker T.toLinearMap := by
    rintro _ ⟨a, rfl⟩
    change T (U a) = 0
    rw [← ContinuousLinearMap.comp_apply, hTU, zero_apply]
  refine le_antisymm ?_ (sup_le inf_le_left hran)
  intro x hx
  have hmem : x ∈ LinearMap.ker (U†).toLinearMap ⊔ LinearMap.range U.toLinearMap := by
    rw [sup_ker_adjoint_range_eq_top]
    trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hmem
  have ha_ker : a ∈ LinearMap.ker T.toLinearMap := by
    have hsub := Submodule.sub_mem _ hx (hran hb)
    simpa only [add_sub_cancel_right] using hsub
  exact Submodule.add_mem_sup ⟨ha_ker, ha⟩ hb

omit [FiniteDimensional 𝕜 B] in
/-- Abstract Hodge decomposition theorem: under `T ∘L U = 0`, `range T†`,
`ker (T† ∘L T + U ∘L U†)`, and `range U` are pairwise orthogonal and span `B`. -/
theorem hodge_decomposition (U : A →L[𝕜] B) (T : B →L[𝕜] C) (hTU : T ∘L U = 0) :
    (LinearMap.range (T†).toLinearMap).IsOrtho
        (LinearMap.ker (T† ∘L T + U ∘L U†).toLinearMap) ∧
      (LinearMap.range (T†).toLinearMap).IsOrtho (LinearMap.range U.toLinearMap) ∧
      (LinearMap.ker (T† ∘L T + U ∘L U†).toLinearMap).IsOrtho (LinearMap.range U.toLinearMap) ∧
      LinearMap.range (T†).toLinearMap ⊔ LinearMap.ker (T† ∘L T + U ∘L U†).toLinearMap ⊔
        LinearMap.range U.toLinearMap = ⊤ := by
  have hL := ker_eq_ker_hodgeLaplacian_sup_range U T hTU
  have hTker : LinearMap.ker (T† ∘L T + U ∘L U†).toLinearMap ≤ LinearMap.ker T.toLinearMap := by
    rw [ker_hodgeLaplacian]
    exact inf_le_left
  have hUker : LinearMap.range U.toLinearMap ≤ LinearMap.ker T.toLinearMap := by
    rintro _ ⟨a, rfl⟩
    change T (U a) = 0
    rw [← ContinuousLinearMap.comp_apply, hTU, zero_apply]
  refine ⟨(isOrtho_range_adjoint_ker T).mono_right hTker,
    (isOrtho_range_adjoint_ker T).mono_right hUker, hL.1, ?_⟩
  rw [sup_assoc, ← hL.2, sup_range_adjoint_ker_eq_top]

omit [FiniteDimensional 𝕜 A] [FiniteDimensional 𝕜 B] [FiniteDimensional 𝕜 C] in
private lemma isSelfAdjoint_hodgeLaplacian (U : A →L[𝕜] B) (T : B →L[𝕜] C) :
    IsSelfAdjoint (T† ∘L T + U ∘L U†) := by
  rw [isSelfAdjoint_iff', map_add, adjoint_comp, adjoint_comp, adjoint_adjoint, adjoint_adjoint]

/-- Range of the abstract Hodge Laplacian:
`range (T† ∘L T + U ∘L U†) = range T† ⊔ range U`. -/
theorem range_hodgeLaplacian (U : A →L[𝕜] B) (T : B →L[𝕜] C) :
    LinearMap.range (T† ∘L T + U ∘L U†).toLinearMap =
      LinearMap.range (T†).toLinearMap ⊔ LinearMap.range U.toLinearMap := by
  have hLsa := isSelfAdjoint_hodgeLaplacian U T
  have hran : LinearMap.range (T† ∘L T + U ∘L U†).toLinearMap =
       (LinearMap.ker (T† ∘L T + U ∘L U†).toLinearMap)ᗮ := by
    rw [(T† ∘L T + U ∘L U†).orthogonal_ker, Submodule.topologicalClosure_eq_self, hLsa.adjoint_eq]
  have hTorth : (LinearMap.range (T†).toLinearMap)ᗮ = LinearMap.ker T.toLinearMap := by
    rw [← Submodule.orthogonal_orthogonal (K := LinearMap.ker T.toLinearMap)]
    congr 1
    rw [T.orthogonal_ker, Submodule.topologicalClosure_eq_self]
  have hUorth : (LinearMap.range U.toLinearMap)ᗮ = LinearMap.ker (U†).toLinearMap :=
    U.orthogonal_range
  rw [hran, ker_hodgeLaplacian, ← hTorth, ← hUorth, Submodule.inf_orthogonal,
    Submodule.orthogonal_orthogonal]

/-- Orthogonal projection onto `range T†` expressed via the Moore–Penrose pseudoinverse:
`(range T†).starProjection = pinv T ∘L T`. -/
theorem starProjection_range_adjoint_eq_pinv_comp (T : B →L[𝕜] C) :
    (LinearMap.range (T†).toLinearMap).starProjection = pinv T ∘L T :=
  (pinv_comp_eq_starProjection_range_adjoint T).symm

omit [CompleteSpace A] [CompleteSpace B] in
/-- Orthogonal projection onto `range U` expressed via the Moore–Penrose pseudoinverse:
`(range U).starProjection = U ∘L pinv U`. -/
theorem starProjection_range_eq_comp_pinv (U : A →L[𝕜] B) :
    (LinearMap.range U.toLinearMap).starProjection = U ∘L pinv U :=
  (comp_pinv_eq_starProjection_range U).symm

/-- Under `T ∘L U = 0`, the orthogonal projection onto `ker (T† ∘L T + U ∘L U†)` is
`1 - (range T†).starProjection - (range U).starProjection`. -/
theorem starProjection_ker_hodgeLaplacian (U : A →L[𝕜] B) (T : B →L[𝕜] C) (hTU : T ∘L U = 0) :
    (LinearMap.ker (T† ∘L T + U ∘L U†).toLinearMap).starProjection =
      1 - (LinearMap.range (T†).toLinearMap).starProjection -
        (LinearMap.range U.toLinearMap).starProjection := by
  have hLsa := isSelfAdjoint_hodgeLaplacian U T
  have horth_ker : (LinearMap.ker (T† ∘L T + U ∘L U†).toLinearMap)ᗮ =
      LinearMap.range (T†).toLinearMap ⊔ LinearMap.range U.toLinearMap := by
    rw [(T† ∘L T + U ∘L U†).orthogonal_ker, Submodule.topologicalClosure_eq_self, hLsa.adjoint_eq,
      range_hodgeLaplacian U T]
  have hortho := (hodge_decomposition U T hTU).2.1
  have hproj_sub :
      (LinearMap.ker (T† ∘L T + U ∘L U†).toLinearMap).starProjection =
        1 - (LinearMap.ker (T† ∘L T + U ∘L U†).toLinearMap)ᗮ.starProjection := by
    rw [Submodule.starProjection_orthogonal', sub_sub_cancel]
  have hproj_eq :
      (LinearMap.ker (T† ∘L T + U ∘L U†).toLinearMap)ᗮ.starProjection =
        (LinearMap.range (T†).toLinearMap ⊔ LinearMap.range U.toLinearMap).starProjection := by
    congr 1
  rw [hproj_sub, hproj_eq, Submodule.starProjection_sup_of_isOrtho hortho, sub_add_eq_sub_sub]

end AbstractHodgeDecomposition

end Papers.arxiv_2210_05761
