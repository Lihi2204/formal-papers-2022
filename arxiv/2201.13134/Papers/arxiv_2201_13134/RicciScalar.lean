module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Pal, P. Kumar, "Characterization of
   Einstein Poisson warped product space", arXiv:2201.13134v3, https://arxiv.org/abs/2201.13134v3.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_13134.Curvature

/-!
# Contravariant Ricci Tensor, Scalar Curvature, and Constant Scalar Curvature Warped Products

This module completes the formalization of Section 3 and Subsection 3.1 of B. Pal and P. Kumar,
*Characterization of Einstein Poisson warped product space* (`arXiv:2201.13134v3`):

1. **Warped metric trace decomposition**: `warpedCometric_metricTrace`, expressing
   `tr_{g^f_{(x, y)}}(T)` as `tr_{g_{B, x}}(T(·^h, ·^h)) + f(x)^2 tr_{g_{F, y}}(T(·^v, ·^v))`.
2. **Contravariant Ricci tensor on `B ×_f F` (Proposition 3.3 `(a)`–`(c)` & Corollary 3.4)**:
   `warped_ricciTensor_a`, `warped_ricciTensor_b`, `warped_ricciTensor_c`, and
   `warped_ricciTensor_casimir_a`, `warped_ricciTensor_casimir_b`, `warped_ricciTensor_casimir_c`.
3. **Scalar curvature and constant scalar curvature warping functions (Subsection 3.1,
   Proposition 3.5, Corollary 3.6, and Theorem 3.7 `(a)`–`(c)`)**:
   `warped_scalarCurvature`, `warped_scalarCurvature_casimir`,
   `constantScalarCurvature_warped_eq`, `constantScalarCurvature_warped_a`,
   `constantScalarCurvature_warped_b`, and `constantScalarCurvature_warped_c`.

## Main declarations

- `Papers.arxiv_2201_13134.warpedCometric_metricTrace`.
- `Papers.arxiv_2201_13134.warped_ricciTensor_a`,
  `Papers.arxiv_2201_13134.warped_ricciTensor_b`,
  `Papers.arxiv_2201_13134.warped_ricciTensor_c`,
  `Papers.arxiv_2201_13134.warped_ricciTensor_casimir_a`,
  `Papers.arxiv_2201_13134.warped_ricciTensor_casimir_b`,
  `Papers.arxiv_2201_13134.warped_ricciTensor_casimir_c`.
- `Papers.arxiv_2201_13134.warped_scalarCurvature`,
  `Papers.arxiv_2201_13134.warped_scalarCurvature_casimir`,
  `Papers.arxiv_2201_13134.constantScalarCurvature_warped_eq`,
  `Papers.arxiv_2201_13134.constantScalarCurvature_warped_a`,
  `Papers.arxiv_2201_13134.constantScalarCurvature_warped_b`,
  `Papers.arxiv_2201_13134.constantScalarCurvature_warped_c`.

## Source correspondence

- `main.tex` (`arXiv:2201.13134v3`, Section 3 & Subsection 3.1):
  - Proposition 3.3 `(a)`–`(c)`: `warped_ricciTensor_a` through `warped_ricciTensor_c`.
  - Corollary 3.4 `(a)`–`(c)`: `warped_ricciTensor_casimir_a` through
    `warped_ricciTensor_casimir_c`.
  - Proposition 3.5 (Equation `(3.10)`): `warped_scalarCurvature`.
  - Corollary 3.6 (Equation `(3.11)`): `warped_scalarCurvature_casimir`.
  - Theorem 3.7 `(a)`–`(c)`: `constantScalarCurvature_warped_a` through
    `constantScalarCurvature_warped_c`.
-/

public section

noncomputable section

open Bundle Filter Manifold VectorField TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2201_13134

section WarpedRicciScalar

private lemma degreeOneEquiv_add_apply {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (α β : SmoothForm I M ℝ 1) (x : M) :
    SmoothForm.degreeOneEquiv (α + β) x =
      SmoothForm.degreeOneEquiv α x + SmoothForm.degreeOneEquiv β x := by
  rw [map_add, ContMDiffSection.coe_add, Pi.add_apply]

private lemma degreeOneEquiv_sub_apply {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (α β : SmoothForm I M ℝ 1) (x : M) :
    SmoothForm.degreeOneEquiv (α - β) x =
      SmoothForm.degreeOneEquiv α x - SmoothForm.degreeOneEquiv β x := by
  rw [sub_eq_add_neg, degreeOneEquiv_add_apply, map_neg, ContMDiffSection.coe_neg,
    Pi.neg_apply, ← sub_eq_add_neg]

private lemma degreeOneEquiv_real_smul_apply {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (r : ℝ) (α : SmoothForm I M ℝ 1) (x : M) :
    SmoothForm.degreeOneEquiv (r • α) x = r • SmoothForm.degreeOneEquiv α x := by
  rw [map_smul, ContMDiffSection.coe_smul, Pi.smul_apply]

private lemma degreeOneEquiv_neg_apply {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (α : SmoothForm I M ℝ 1) (x : M) :
    SmoothForm.degreeOneEquiv (-α) x = -SmoothForm.degreeOneEquiv α x := by
  rw [map_neg, ContMDiffSection.coe_neg, Pi.neg_apply]

private lemma degreeOneEquiv_cinfty_smul_apply {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ 1) (x : M) :
    SmoothForm.degreeOneEquiv (g • α) x = g x • SmoothForm.degreeOneEquiv α x := by
  rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply]

private lemma covDeriv_extendOneForm_add_apply {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    {hB : B.IsPoissonBracket} (conn : ContravariantConnection hB)
    (x : M) (a b : TangentSpace I x →L[ℝ] ℝ) (β : SmoothForm I M ℝ 1) :
    SmoothForm.degreeOneEquiv (covDeriv conn (extendOneForm x (a + b)) β) x =
      SmoothForm.degreeOneEquiv (covDeriv conn (extendOneForm x a) β) x +
        SmoothForm.degreeOneEquiv (covDeriv conn (extendOneForm x b) β) x := by
  let L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 :=
    { toFun := fun ξ ↦ covDeriv conn ξ β
      map_add' := fun u v ↦ covDeriv_add_left conn u v β
      map_smul' := fun r u ↦ covDeriv_smul_left conn r u β }
  have hz := smoothOneForm_cinftyLinear_apply_eq_zero_of_apply_eq_zero L
    (α := extendOneForm x (a + b) - (extendOneForm x a + extendOneForm x b))
    (x₀ := x)
    (by simp only [degreeOneEquiv_sub_apply, degreeOneEquiv_add_apply,
          extendOneForm_apply_self, sub_self])
  rw [L.map_sub, degreeOneEquiv_sub_apply, sub_eq_zero] at hz
  change SmoothForm.degreeOneEquiv (L (extendOneForm x (a + b))) x = _
  rw [hz]
  change SmoothForm.degreeOneEquiv (covDeriv conn (extendOneForm x a + extendOneForm x b) β) x = _
  rw [covDeriv_add_left, degreeOneEquiv_add_apply]

private lemma covDeriv_extendOneForm_smul_apply {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    {hB : B.IsPoissonBracket} (conn : ContravariantConnection hB)
    (x : M) (r : ℝ) (a : TangentSpace I x →L[ℝ] ℝ) (β : SmoothForm I M ℝ 1) :
    SmoothForm.degreeOneEquiv (covDeriv conn (extendOneForm x (r • a)) β) x =
      r • SmoothForm.degreeOneEquiv (covDeriv conn (extendOneForm x a) β) x := by
  let L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 :=
    { toFun := fun ξ ↦ covDeriv conn ξ β
      map_add' := fun u v ↦ covDeriv_add_left conn u v β
      map_smul' := fun s u ↦ covDeriv_smul_left conn s u β }
  have hz := smoothOneForm_cinftyLinear_apply_eq_zero_of_apply_eq_zero L
    (α := extendOneForm x (r • a) - r • extendOneForm x a)
    (x₀ := x)
    (by simp only [degreeOneEquiv_sub_apply, degreeOneEquiv_real_smul_apply,
          extendOneForm_apply_self, sub_self])
  rw [L.map_sub, degreeOneEquiv_sub_apply, sub_eq_zero] at hz
  change SmoothForm.degreeOneEquiv (L (extendOneForm x (r • a))) x = _
  rw [hz]
  change SmoothForm.degreeOneEquiv (covDeriv conn (r • extendOneForm x a) β) x = _
  rw [covDeriv_real_smul_left, degreeOneEquiv_real_smul_apply]

private def covDerivBilin {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    {hB : B.IsPoissonBracket} (g : CotangentNondegenerateMetric I M)
    (conn : ContravariantConnection hB) (β : SmoothForm I M ℝ 1) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ g x (SmoothForm.degreeOneEquiv (covDeriv conn (extendOneForm x u) β) x) v)
    (fun a b c ↦ by
      rw [covDeriv_extendOneForm_add_apply, map_add, add_apply])
    (fun r a c ↦ by
      rw [covDeriv_extendOneForm_smul_apply, map_smul, smul_apply, smul_eq_mul])
    (fun _ _ _ ↦ map_add _ _ _)
    (fun _ _ _ ↦ map_smul _ _ _)

private theorem covDerivBilin_apply {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    {hB : B.IsPoissonBracket} (g : CotangentNondegenerateMetric I M)
    (conn : ContravariantConnection hB) (β : SmoothForm I M ℝ 1) (x : M)
    (u v : TangentSpace I x →L[ℝ] ℝ) :
    covDerivBilin g conn β x u v =
      g x (SmoothForm.degreeOneEquiv (covDeriv conn (extendOneForm x u) β) x) v := rfl

private lemma anchorDeriv_inv {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0) (x : M) :
    anchorDeriv hB α (smoothInv f hf₀) x = -(f x ^ 2)⁻¹ * anchorDeriv hB α f x := by
  have h1 : anchorDeriv hB α (f * smoothInv f hf₀) x = 0 := by
    have hone : f * smoothInv f hf₀ = 1 := ContMDiffMap.ext fun y ↦ mul_inv_cancel₀ (hf₀ y)
    rw [hone]
    have hmul1 := anchorDeriv_mul_right hB α (1 : C^∞⟮I, M; ℝ⟯) 1
    simp only [one_mul] at hmul1
    have hmul1x := congrArg (· x) hmul1
    simp only [ContMDiffMap.coe_add, Pi.add_apply] at hmul1x
    linarith
  rw [anchorDeriv_mul_right, ContMDiffMap.coe_add, Pi.add_apply,
    ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply] at h1
  simp only [smoothInv_apply] at h1
  have hfx : f x ≠ 0 := hf₀ x
  have hmul : f x * anchorDeriv hB α (smoothInv f hf₀) x =
      -(f x)⁻¹ * anchorDeriv hB α f x := by
    linear_combination h1
  have hcancel : anchorDeriv hB α (smoothInv f hf₀) x =
      (f x)⁻¹ * (f x * anchorDeriv hB α (smoothInv f hf₀) x) := by
    field_simp [hfx]
  rw [hcancel, hmul]
  field_simp [hfx]

variable {EB HB B EF HF F : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [T2Space B] [BoundarylessManifold IB B]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [T2Space F] [BoundarylessManifold IF F]

/-- Horizontal injection `T^*_{p.1} B →ₗ[ℝ] T^*_p(B × F)` at `p = (x, y)`. -/
def cotangentInl (p : B × F) :
    (TangentSpace IB p.1 →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace (IB.prod IF) p →L[ℝ] ℝ) where
  toFun α₁ := (cotangentSpaceProdEquiv p).symm (α₁, 0)
  map_add' a b := by
    rw [← add_zero (0 : TangentSpace IF p.2 →L[ℝ] ℝ), ← Prod.mk_add_mk, map_add]
    simp only [add_zero]
  map_smul' c a := by
    rw [← smul_zero c, ← Prod.smul_mk, map_smul]
    simp only [smul_zero]
    rfl

/-- Vertical injection `T^*_{p.2} F →ₗ[ℝ] T^*_p(B × F)` at `p = (x, y)`. -/
def cotangentInr (p : B × F) :
    (TangentSpace IF p.2 →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace (IB.prod IF) p →L[ℝ] ℝ) where
  toFun α₂ := (cotangentSpaceProdEquiv p).symm (0, α₂)
  map_add' a b := by
    rw [← add_zero (0 : TangentSpace IB p.1 →L[ℝ] ℝ), ← Prod.mk_add_mk, map_add]
    simp only [add_zero]
  map_smul' c a := by
    rw [← smul_zero c, ← Prod.smul_mk, map_smul]
    simp only [smul_zero]
    rfl

omit [BoundarylessManifold IB B] [FiniteDimensional ℝ EF] [T2Space F]
  [BoundarylessManifold IF F] in
@[simp]
theorem cotangentInl_extendOneForm (p : B × F) (v₁ : TangentSpace IB p.1 →L[ℝ] ℝ) :
    SmoothForm.degreeOneEquiv (liftFormB (IF := IF) (extendOneForm p.1 v₁)) p =
      cotangentInl p v₁ := by
  apply (cotangentSpaceProdEquiv p).injective
  rw [cotangentSpaceProdEquiv_liftFormB, extendOneForm_apply_self]
  change (v₁, 0) = (cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (v₁, 0))
  rw [ContinuousLinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [BoundarylessManifold IF F] in
@[simp]
theorem cotangentInr_extendOneForm (p : B × F) (v₂ : TangentSpace IF p.2 →L[ℝ] ℝ) :
    SmoothForm.degreeOneEquiv (liftFormF (IB := IB) (extendOneForm p.2 v₂)) p =
      cotangentInr p v₂ := by
  apply (cotangentSpaceProdEquiv p).injective
  rw [cotangentSpaceProdEquiv_liftFormF, extendOneForm_apply_self]
  change (0, v₂) = (cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (0, v₂))
  rw [ContinuousLinearEquiv.apply_symm_apply]

omit [T2Space B] [BoundarylessManifold IB B] [T2Space F] [BoundarylessManifold IF F] in
/-- **Basis-free warped metric trace decomposition**:
`tr_{g^f_{(x, y)}}(T) = tr_{g_{B, x}}(T(·^h, ·^h)) + f(x)^2 tr_{g_{F, y}}(T(·^v, ·^v))`. -/
theorem warpedCometric_metricTrace
    (gB : CotangentNondegenerateMetric IB B) (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0)
    (gF : CotangentNondegenerateMetric IF F) (p : B × F)
    (T : LinearMap.BilinForm ℝ (TangentSpace (IB.prod IF) p →L[ℝ] ℝ)) :
    (warpedCometric gB f hf₀ gF).metricTrace p T =
      gB.metricTrace p.1 (T.comp (cotangentInl p) (cotangentInl p)) +
        (f p.1 ^ 2) * gF.metricTrace p.2 (T.comp (cotangentInr p) (cotangentInr p)) := by
  let gW := warpedCometric gB f hf₀ gF
  let b₁ := Module.finBasis ℝ (TangentSpace IB p.1 →L[ℝ] ℝ)
  let b₂ := Module.finBasis ℝ (TangentSpace IF p.2 →L[ℝ] ℝ)
  let b := (b₁.prod b₂).map (cotangentSpaceProdEquiv (I₁ := IB) (I₂ := IF) p).symm.toLinearEquiv
  let d₁ := (gB p.1).toBilinForm.dualBasis (gB.nondegenerate p.1) b₁
  let d₂ := (gF p.2).toBilinForm.dualBasis (gF.nondegenerate p.2) b₂
  let d : Fin (Module.finrank ℝ (TangentSpace IB p.1 →L[ℝ] ℝ)) ⊕
      Fin (Module.finrank ℝ (TangentSpace IF p.2 →L[ℝ] ℝ)) →
      TangentSpace (IB.prod IF) p →L[ℝ] ℝ :=
    Sum.elim (fun i ↦ cotangentInl p (d₁ i)) (fun j ↦ (f p.1 ^ 2) • cotangentInr p (d₂ j))
  have hb_inl (i) : b (Sum.inl i) = cotangentInl p (b₁ i) := by
    simp [b, Module.Basis.prod_apply, cotangentInl]
  have hb_inr (j) : b (Sum.inr j) = cotangentInr p (b₂ j) := by
    simp [b, Module.Basis.prod_apply, cotangentInr]
  have hgW_ll (u₁ v₁) : gW p (cotangentInl p u₁) (cotangentInl p v₁) = gB p.1 u₁ v₁ := by
    dsimp only [gW]
    rw [warpedCometric_apply]
    change gB p.1 ((cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (u₁, 0))).1
        ((cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (v₁, 0))).1 +
      (f p.1 ^ 2)⁻¹ *
        gF p.2 ((cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (u₁, 0))).2
          ((cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (v₁, 0))).2 = _
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      map_zero, mul_zero, add_zero]
  have hgW_lr (u₁ v₂) : gW p (cotangentInl p u₁) (cotangentInr p v₂) = 0 := by
    dsimp only [gW]
    rw [warpedCometric_apply]
    change gB p.1 ((cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (u₁, 0))).1
        ((cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (0, v₂))).1 +
      (f p.1 ^ 2)⁻¹ *
        gF p.2 ((cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (u₁, 0))).2
          ((cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (0, v₂))).2 = 0
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      map_zero, map_zero, zero_apply, mul_zero, add_zero]
  have hgW_rl (u₂ v₁) : gW p (cotangentInr p u₂) (cotangentInl p v₁) = 0 := by
    dsimp only [gW]
    rw [warpedCometric_apply]
    change gB p.1 ((cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (0, u₂))).1
        ((cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (v₁, 0))).1 +
      (f p.1 ^ 2)⁻¹ *
        gF p.2 ((cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (0, u₂))).2
          ((cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (v₁, 0))).2 = 0
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      map_zero, zero_apply, map_zero, mul_zero, add_zero]
  have hgW_rr (u₂ v₂) :
      gW p (cotangentInr p u₂) (cotangentInr p v₂) = (f p.1 ^ 2)⁻¹ * gF p.2 u₂ v₂ := by
    dsimp only [gW]
    rw [warpedCometric_apply]
    change gB p.1 ((cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (0, u₂))).1
        ((cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (0, v₂))).1 +
      (f p.1 ^ 2)⁻¹ *
        gF p.2 ((cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (0, u₂))).2
          ((cotangentSpaceProdEquiv p) ((cotangentSpaceProdEquiv p).symm (0, v₂))).2 = _
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      map_zero, zero_add]
  have hd_eq : (gW p).toBilinForm.dualBasis (gW.nondegenerate p) b = d := by
    refine (LinearMap.BilinForm.dualBasis_eq_iff (gW.nondegenerate p) b d).2 fun x y ↦ ?_
    cases x with
    | inl i =>
      cases y with
      | inl i' =>
        have h1 := LinearMap.BilinForm.apply_dualBasis_left (gB.nondegenerate p.1) b₁ i i'
        rw [ContinuousLinearMap.toBilinForm_apply] at h1 ⊢
        rw [hb_inl, show d (Sum.inl i) = cotangentInl p (d₁ i) from rfl, hgW_ll]
        simpa using h1
      | inr j' =>
        rw [ContinuousLinearMap.toBilinForm_apply, hb_inr,
          show d (Sum.inl i) = cotangentInl p (d₁ i) from rfl, hgW_lr]
        simp
    | inr j =>
      cases y with
      | inl i' =>
        rw [ContinuousLinearMap.toBilinForm_apply, hb_inl,
          show d (Sum.inr j) = (f p.1 ^ 2) • cotangentInr p (d₂ j) from rfl,
          map_smul, smul_apply, hgW_rl, smul_zero]
        simp
      | inr j' =>
        have h2 := LinearMap.BilinForm.apply_dualBasis_left (gF.nondegenerate p.2) b₂ j j'
        have hfx : f p.1 ≠ 0 := hf₀ p.1
        rw [ContinuousLinearMap.toBilinForm_apply] at h2 ⊢
        rw [hb_inr, show d (Sum.inr j) = (f p.1 ^ 2) • cotangentInr p (d₂ j) from rfl,
          map_smul, smul_apply, hgW_rr, smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hfx), one_mul]
        simpa using h2
  change gW.metricTrace p T =
    gB.metricTrace p.1 (T.comp (cotangentInl p) (cotangentInl p)) +
      (f p.1 ^ 2) * gF.metricTrace p.2 (T.comp (cotangentInr p) (cotangentInr p))
  rw [gW.metricTrace_eq_sum_dualBasis p T b, hd_eq, Fintype.sum_sum_type,
    gB.metricTrace_eq_sum_dualBasis p.1 _ b₁,
    gF.metricTrace_eq_sum_dualBasis p.2 _ b₂, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hb_inl, show d (Sum.inl i) = cotangentInl p (d₁ i) from rfl,
      LinearMap.BilinForm.comp_apply]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hb_inr, show d (Sum.inr j) = (f p.1 ^ 2) • cotangentInr p (d₂ j) from rfl,
      map_smul, LinearMap.smul_apply, smul_eq_mul, LinearMap.BilinForm.comp_apply]

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] [IsManifold IF ∞ F] in
private lemma contMDiffMap_mul_apply {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    (f * g) x = f x * g x := rfl

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] [IsManifold IF ∞ F] in
private lemma contMDiffMap_smul_apply {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    (c : ℝ) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    (c • f) x = c * f x := rfl

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] [IsManifold IF ∞ F] in
private lemma contMDiffMap_pow_apply {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    (f : C^∞⟮I, M; ℝ⟯) (k : ℕ) (x : M) :
    (f ^ k) x = f x ^ k := rfl

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
private lemma liftFormB_add (α β : SmoothForm IB B ℝ 1) :
    liftFormB (IF := IF) (F := F) (α + β) =
      liftFormB (IF := IF) (F := F) α + liftFormB (IF := IF) (F := F) β := by
  refine SmoothForm.degreeOneEquiv.injective (ContMDiffSection.ext fun p ↦ ?_)
  apply (cotangentSpaceProdEquiv p).injective
  rw [map_add, ContMDiffSection.coe_add, Pi.add_apply, map_add,
    cotangentSpaceProdEquiv_liftFormB, cotangentSpaceProdEquiv_liftFormB,
    cotangentSpaceProdEquiv_liftFormB, degreeOneEquiv_add_apply, Prod.mk_add_mk, add_zero]

private lemma alg_a (t1 t2 t3 t4 fx : ℝ) :
    -(t4 * ((fx ^ 3)⁻¹ * t1 + 2 * (fx ^ 4)⁻¹ * t2 * t3)) =
      (-(fx ^ 3)⁻¹ * t1 - 2 * (fx ^ 4)⁻¹ * t2 * t3) * t4 := by
  ring

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
private lemma warpedCometric_eval_neg_smul_liftFormB
    (gB : CotangentNondegenerateMetric IB B) (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0)
    (gF : CotangentNondegenerateMetric IF F)
    (c : C^∞⟮IF, F; ℝ⟯) (s₁ s₂ : C^∞⟮IB, B; ℝ⟯)
    (γ₁ γ₂ β₁ : SmoothForm IB B ℝ 1) (p : B × F) :
    (warpedCometric gB f hf₀ gF).eval
        (-(liftFunF (IB := IB) (B := B) c •
          (liftFunB (IF := IF) (F := F) s₁ • liftFormB (IF := IF) γ₁ +
           liftFunB (IF := IF) (F := F) s₂ • liftFormB (IF := IF) γ₂)))
        (liftFormB (IF := IF) β₁) p =
      -(c p.2 * (s₁ p.1 * gB.eval γ₁ β₁ p.1 + s₂ p.1 * gB.eval γ₂ β₁ p.1)) := by
  rw [CotangentNondegenerateMetric.eval_apply, map_neg, ContMDiffSection.coe_neg,
    Pi.neg_apply, SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
    map_add, ContMDiffSection.coe_add, Pi.add_apply,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,
    map_neg, map_smul, map_add, map_smul, map_smul,
    neg_apply, smul_apply, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    liftFunF_apply, liftFunB_apply, liftFunB_apply]
  simp [warpedCometric_apply, cotangentSpaceProdEquiv_liftFormB,
    CotangentNondegenerateMetric.eval_apply]

private theorem warped_ricciTensor_a_vert_term
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (α₁ β₁ : SmoothForm IB B ℝ 1) (p : B × F)
    (u₂ v₂ : TangentSpace IF p.2 →L[ℝ] ℝ) :
    ((warpedCometric gB f hf₀ gF).toContMDiffSection p)
        (curvatureAt (isPoissonBracket_prodPoissonBracket hBB hBF) conn p
          (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) α₁) p)
          (cotangentInr p u₂) (cotangentInr p v₂))
        (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) β₁) p) =
      (-(f p.1 ^ 3)⁻¹ *
          gB.eval (covDeriv connB α₁
            (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)))) β₁ p.1 -
        2 * (f p.1 ^ 4)⁻¹ *
          gB.eval
            (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) α₁ p.1 *
          gB.eval
            (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) β₁ p.1) *
        ((gF.toContMDiffSection p.2) u₂) v₂ := by
  have hc_eq := warped_curvature_c hlcB hlcF hlc α₁ (extendOneForm p.2 u₂) (extendOneForm p.2 v₂)
  rw [← cotangentInr_extendOneForm p u₂, ← cotangentInr_extendOneForm p v₂,
    ← curvature_apply_eq_curvatureAt (isPoissonBracket_prodPoissonBracket hBB hBF) conn, hc_eq,
    ← CotangentNondegenerateMetric.eval_apply, liftFormB_add, liftFormB_smul, liftFormB_smul,
    neg_smul, warpedCometric_eval_neg_smul_liftFormB]
  simp only [contMDiffMap_mul_apply,
    smoothInv_apply, contMDiffMap_pow_apply,
    CotangentNondegenerateMetric.eval_apply, extendOneForm_apply_self]
  exact alg_a _ _ _ _ _

/-- **Proposition 3.3 (a)**: horizontal-horizontal contravariant Ricci curvature on `B ×_f F`. -/
theorem warped_ricciTensor_a
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (α₁ β₁ : SmoothForm IB B ℝ 1) (p : B × F) :
    ricciTensor (isPoissonBracket_prodPoissonBracket hBB hBF)
        (warpedCometric gB f hf₀ gF) conn p
        (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) α₁) p)
        (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) β₁) p) =
      ricciTensor hBB gB connB p.1
          (SmoothForm.degreeOneEquiv α₁ p.1) (SmoothForm.degreeOneEquiv β₁ p.1) -
        (Module.finrank ℝ EF : ℝ) / (f p.1 ^ 2) *
          ((2 : ℝ) * gB.eval
              (fieldEndomorphismForm hBB gB
                (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) α₁ p.1 *
            gB.eval
              (fieldEndomorphismForm hBB gB
                (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) β₁ p.1 +
          f p.1 * gB.eval
            (covDeriv connB α₁
              (fieldEndomorphismForm hBB gB
                (mextDerivₗ IB 0 (SmoothForm.ofFunction f)))) β₁ p.1) := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let gW := warpedCometric gB f hf₀ gF
  let JBdf := fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))
  rw [ricciTensor_apply, warpedCometric_metricTrace gB f hf₀ gF p]
  have hB_bilin :
      (ricciIntegrand hProd gW conn p
          (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) α₁) p)
          (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) β₁) p)).comp
        (cotangentInl p) (cotangentInl p) =
      ricciIntegrand hBB gB connB p.1
        (SmoothForm.degreeOneEquiv α₁ p.1) (SmoothForm.degreeOneEquiv β₁ p.1) := by
    ext u₁ v₁
    simp only [LinearMap.BilinForm.comp_apply, ricciIntegrand_apply,
      ← cotangentInl_extendOneForm, ← curvature_apply_eq_curvatureAt]
    have ha := warped_curvature_a hlcB hlc α₁ (extendOneForm p.1 u₁) (extendOneForm p.1 v₁) 0
    simp only [liftFormF_zero, add_zero, smul_zero] at ha
    rw [ha]
    simp [gW, warpedCometric_apply, cotangentSpaceProdEquiv_liftFormB,
      curvature_apply_eq_curvatureAt]
  have hF_bilin :
      (ricciIntegrand hProd gW conn p
          (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) α₁) p)
          (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) β₁) p)).comp
        (cotangentInr p) (cotangentInr p) =
      (-(f p.1 ^ 3)⁻¹ * gB.eval (covDeriv connB α₁ JBdf) β₁ p.1 -
        2 * (f p.1 ^ 4)⁻¹ * gB.eval JBdf α₁ p.1 * gB.eval JBdf β₁ p.1) •
        (gF p.2).toBilinForm := by
    ext u₂ v₂
    simp only [LinearMap.BilinForm.comp_apply, ricciIntegrand_apply,
      LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
    exact warped_ricciTensor_a_vert_term hlcB hlcF hlc α₁ β₁ p u₂ v₂
  rw [hB_bilin, hF_bilin, gF.metricTrace_smul, gF.metricTrace_self, ← ricciTensor_apply]
  have hfx : f p.1 ≠ 0 := hf₀ p.1
  field_simp [hfx]
  ring

/-- **Proposition 3.3 (b)**: mixed horizontal-vertical contravariant Ricci curvature vanishes:
`Ric(α₁^h, β₂^v) = 0`. -/
theorem warped_ricciTensor_b
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (α₁ : SmoothForm IB B ℝ 1) (β₂ : SmoothForm IF F ℝ 1) (p : B × F) :
    ricciTensor (isPoissonBracket_prodPoissonBracket hBB hBF) (warpedCometric gB f hf₀ gF) conn p
        (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) α₁) p)
        (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) p) = 0 := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let gW := warpedCometric gB f hf₀ gF
  rw [ricciTensor_apply, warpedCometric_metricTrace gB f hf₀ gF p]
  have hB0 :
      (ricciIntegrand hProd gW conn p
          (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) α₁) p)
          (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) p)).comp
        (cotangentInl p) (cotangentInl p) = 0 := by
    ext u₁ v₁
    simp only [LinearMap.BilinForm.comp_apply, ricciIntegrand_apply,
      ← cotangentInl_extendOneForm, ← curvature_apply_eq_curvatureAt, LinearMap.zero_apply]
    have ha := warped_curvature_a hlcB hlc α₁ (extendOneForm p.1 u₁) (extendOneForm p.1 v₁) 0
    simp only [liftFormF_zero, add_zero, smul_zero] at ha
    rw [ha]
    simp [gW, warpedCometric_apply, cotangentSpaceProdEquiv_liftFormB,
      cotangentSpaceProdEquiv_liftFormF]
  have hF0 :
      (ricciIntegrand hProd gW conn p
          (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) α₁) p)
          (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) p)).comp
        (cotangentInr p) (cotangentInr p) = 0 := by
    ext u₂ v₂
    simp only [LinearMap.BilinForm.comp_apply, ricciIntegrand_apply,
      ← cotangentInr_extendOneForm, ← curvature_apply_eq_curvatureAt, LinearMap.zero_apply]
    rw [warped_curvature_c hlcB hlcF hlc α₁ (extendOneForm p.2 u₂) (extendOneForm p.2 v₂)]
    simp [gW, warpedCometric_apply, cotangentSpaceProdEquiv_liftFormB,
      cotangentSpaceProdEquiv_liftFormF]
  rw [hB0, hF0, gB.metricTrace_zero, gF.metricTrace_zero, mul_zero, add_zero]

/-- **Proposition 3.3 (b) (symmetric)**: mixed vertical-horizontal contravariant Ricci curvature
vanishes: `Ric(α₂^v, β₁^h) = 0`. -/
theorem warped_ricciTensor_b_symm
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (α₂ : SmoothForm IF F ℝ 1) (β₁ : SmoothForm IB B ℝ 1) (p : B × F) :
    ricciTensor (isPoissonBracket_prodPoissonBracket hBB hBF) (warpedCometric gB f hf₀ gF) conn p
        (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p)
        (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) β₁) p) = 0 := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let gW := warpedCometric gB f hf₀ gF
  rw [ricciTensor_apply, warpedCometric_metricTrace gB f hf₀ gF p]
  have hgW_FB (γ₂ : SmoothForm IF F ℝ 1) :
      gW p (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) γ₂) p)
        (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) β₁) p) = 0 := by
    simp [gW, warpedCometric_apply, cotangentSpaceProdEquiv_liftFormF,
      cotangentSpaceProdEquiv_liftFormB]
  have hgW_smul_FB (c : C^∞⟮IB.prod IF, B × F; ℝ⟯) (γ₂ : SmoothForm IF F ℝ 1) :
      gW p (SmoothForm.degreeOneEquiv (c • liftFormF (IB := IB) γ₂) p)
        (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) β₁) p) = 0 := by
    rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
      map_smul, smul_apply, hgW_FB, smul_zero]
  have hB0 :
      (ricciIntegrand hProd gW conn p
          (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p)
          (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) β₁) p)).comp
        (cotangentInl p) (cotangentInl p) = 0 := by
    ext u₁ v₁
    simp only [LinearMap.BilinForm.comp_apply, ricciIntegrand_apply,
      ← cotangentInl_extendOneForm, ← curvature_apply_eq_curvatureAt, LinearMap.zero_apply]
    rw [curvature_swap,
      warped_curvature_b hlcB hlc (extendOneForm p.1 u₁) (extendOneForm p.1 v₁) α₂,
      map_neg, ContMDiffSection.coe_neg, Pi.neg_apply, map_neg, neg_apply,
      hgW_smul_FB, neg_zero]
  have hF0 :
      (ricciIntegrand hProd gW conn p
          (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p)
          (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) β₁) p)).comp
        (cotangentInr p) (cotangentInr p) = 0 := by
    ext u₂ v₂
    simp only [LinearMap.BilinForm.comp_apply, ricciIntegrand_apply,
      ← cotangentInr_extendOneForm, ← curvature_apply_eq_curvatureAt, LinearMap.zero_apply]
    rw [warped_curvature_e hlcF hlc, map_add, ContMDiffSection.coe_add, Pi.add_apply, map_add,
      add_apply, hgW_FB, hgW_smul_FB, add_zero]
  rw [hB0, hF0, gB.metricTrace_zero, gF.metricTrace_zero, mul_zero, add_zero]

private theorem covDerivBilin_smul_inv_JBdf
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {hBB : BB.IsPoissonBracket} (gB : CotangentNondegenerateMetric IB B)
    (connB : ContravariantConnection hBB) (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0) (x : B) :
    covDerivBilin gB connB
        (smoothInv f hf₀ •
          fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) x =
      (f x)⁻¹ •
        covDerivBilin gB connB
          (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) x +
      (f x ^ 2)⁻¹ •
        ((gB.flat x
            (SmoothForm.degreeOneEquiv
              (fieldEndomorphismForm hBB gB
                (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) x)).smulRight
          (gB.flat x
            (SmoothForm.degreeOneEquiv
              (fieldEndomorphismForm hBB gB
                (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) x))) := by
  let JBdf := fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))
  ext u₁ v₁
  have hcov : SmoothForm.degreeOneEquiv
      (covDeriv connB (extendOneForm x u₁) (smoothInv f hf₀ • JBdf)) x =
      (f x)⁻¹ • SmoothForm.degreeOneEquiv
        (covDeriv connB (extendOneForm x u₁) JBdf) x +
      anchorDeriv hBB (extendOneForm x u₁) (smoothInv f hf₀) x •
        SmoothForm.degreeOneEquiv JBdf x := by
    rw [covDeriv_smul_right, map_add, ContMDiffSection.coe_add, Pi.add_apply,
      SmoothForm.degreeOneEquiv_smul_contMDiffMap,
      SmoothForm.degreeOneEquiv_smul_contMDiffMap,
      ContMDiffSection.smul_apply, ContMDiffSection.smul_apply]
    rfl
  have hanc_eq : anchorDeriv hBB (extendOneForm x u₁) (smoothInv f hf₀) x =
      (f x ^ 2)⁻¹ * gB x (SmoothForm.degreeOneEquiv JBdf x) u₁ := by
    rw [anchorDeriv_inv hBB (extendOneForm x u₁) f hf₀ x]
    have hJB := congrArg (· x)
      (eval_fieldEndomorphismForm_mextDeriv hBB gB f (extendOneForm x u₁))
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply, CotangentNondegenerateMetric.eval_apply,
      extendOneForm_apply_self] at hJB
    dsimp only [JBdf]
    rw [hJB]
    ring
  simp only [covDerivBilin_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, CotangentNondegenerateMetric.flat_apply_apply, smul_eq_mul]
  rw [hcov, map_add, map_smul, map_smul, hanc_eq]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem warped_ricciTensor_c_horiz
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (α₂ β₂ : SmoothForm IF F ℝ 1) (p : B × F) :
    gB.metricTrace p.1
        ((ricciIntegrand (isPoissonBracket_prodPoissonBracket hBB hBF)
            (warpedCometric gB f hf₀ gF) conn p
            (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p)
            (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) p)).comp
          (cotangentInl p) (cotangentInl p)) =
      (-(f p.1 ^ 2)⁻¹ * gF.eval α₂ β₂ p.2) *
        ((2 : ℝ) * (f p.1 ^ 2)⁻¹ *
            gB.normSq
              (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) p.1 +
          (f p.1)⁻¹ * contravariantLaplacian hBB gB connB f p.1) := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let gW := warpedCometric gB f hf₀ gF
  let JBdf := fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))
  have hpt (u₁ v₁ : TangentSpace IB p.1 →L[ℝ] ℝ) :
      (ricciIntegrand hProd gW conn p
          (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p)
          (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) p)).comp
        (cotangentInl p) (cotangentInl p) u₁ v₁ =
      (-(f p.1 ^ 2)⁻¹ * gF.eval α₂ β₂ p.2) *
        ((f p.1 ^ 2)⁻¹ * gB p.1 (SmoothForm.degreeOneEquiv JBdf p.1) u₁ *
          gB p.1 (SmoothForm.degreeOneEquiv JBdf p.1) v₁ +
        gB p.1
          (SmoothForm.degreeOneEquiv
            (covDeriv connB (extendOneForm p.1 u₁) (smoothInv f hf₀ • JBdf)) p.1) v₁) := by
    have hc1 : cotangentInl p u₁ =
        SmoothForm.degreeOneEquiv (liftFormB (IF := IF) (extendOneForm p.1 u₁)) p :=
      (cotangentInl_extendOneForm p u₁).symm
    have hc2 : cotangentInl p v₁ =
        SmoothForm.degreeOneEquiv (liftFormB (IF := IF) (extendOneForm p.1 v₁)) p :=
      (cotangentInl_extendOneForm p v₁).symm
    rw [LinearMap.BilinForm.comp_apply, ricciIntegrand_apply,
      hc1, hc2, curvatureAt_swap hProd conn p, map_neg]
    have hcurv : curvatureAt hProd conn p
        (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) (extendOneForm p.1 u₁)) p)
        (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p)
        (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) (extendOneForm p.1 v₁)) p) =
        SmoothForm.degreeOneEquiv
          (curvature hProd conn (liftFormB (IF := IF) (extendOneForm p.1 u₁))
            (liftFormF (IB := IB) α₂) (liftFormB (IF := IF) (extendOneForm p.1 v₁))) p :=
      (curvature_apply_eq_curvatureAt hProd conn _ _ _ p).symm
    rw [hcurv]
    have hb := warped_curvature_b hlcB hlc (extendOneForm p.1 u₁) (extendOneForm p.1 v₁) α₂
    rw [hb, SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
      neg_apply, map_smul, smul_apply]
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
      liftFunB_apply, liftFunBPowInv_apply, CotangentNondegenerateMetric.eval_apply,
      extendOneForm_apply_self, smul_eq_mul, gW, warpedCometric_apply,
      cotangentSpaceProdEquiv_liftFormF, map_zero, zero_add]
    ring
  have hB_bilin :
      (ricciIntegrand hProd gW conn p
          (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p)
          (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) p)).comp
        (cotangentInl p) (cotangentInl p) =
      (-(f p.1 ^ 2)⁻¹ * gF.eval α₂ β₂ p.2) •
        ((f p.1 ^ 2)⁻¹ •
          ((gB.flat p.1 (SmoothForm.degreeOneEquiv JBdf p.1)).smulRight
            (gB.flat p.1 (SmoothForm.degreeOneEquiv JBdf p.1))) +
         covDerivBilin gB connB (smoothInv f hf₀ • JBdf) p.1) := by
    ext u₁ v₁
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
      CotangentNondegenerateMetric.flat_apply_apply, covDerivBilin_apply, smul_eq_mul]
    rw [hpt]
    ring
  have hB_lap :
      gB.metricTrace p.1 (covDerivBilin gB connB JBdf p.1) =
      contravariantLaplacian hBB gB connB f p.1 :=
    (contravariantLaplacian_eq_metricTrace hBB gB connB f p.1 _ (fun _ _ ↦ rfl)).symm
  rw [hB_bilin, gB.metricTrace_smul, gB.metricTrace_add, gB.metricTrace_smul,
    covDerivBilin_smul_inv_JBdf gB connB f hf₀ p.1,
    gB.metricTrace_add, gB.metricTrace_smul, gB.metricTrace_smul,
    gB.metricTrace_smulRight, CotangentNondegenerateMetric.normSq_apply, hB_lap]
  dsimp only [JBdf]
  ring

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
private theorem liftFormF_sub_smul_apply
    (a b : C^∞⟮IF, F; ℝ⟯) (α₂ β₂ : SmoothForm IF F ℝ 1) (p : B × F) :
    SmoothForm.degreeOneEquiv (liftFormF (IB := IB) (a • α₂ - b • β₂)) p =
      a p.2 • SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p -
        b p.2 • SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) p := by
  apply (cotangentSpaceProdEquiv p).injective
  rw [map_sub, map_smul, map_smul, cotangentSpaceProdEquiv_liftFormF,
    cotangentSpaceProdEquiv_liftFormF, cotangentSpaceProdEquiv_liftFormF,
    degreeOneEquiv_sub_apply, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    ContMDiffSection.smul_apply, ContMDiffSection.smul_apply]
  simp only [Prod.smul_mk, Prod.mk_sub_mk, smul_zero, sub_self]

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
private lemma warpedCometric_liftFormF_apply
    (gB : CotangentNondegenerateMetric IB B) (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0)
    (gF : CotangentNondegenerateMetric IF F) (α₂ β₂ : SmoothForm IF F ℝ 1) (p : B × F) :
    ((warpedCometric gB f hf₀ gF).toContMDiffSection p)
        (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p)
        (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) p) =
      (f p.1 ^ 2)⁻¹ *
        (gF.toContMDiffSection p.2)
          (SmoothForm.degreeOneEquiv α₂ p.2) (SmoothForm.degreeOneEquiv β₂ p.2) := by
  change warpedCometric gB f hf₀ gF p _ _ = (f p.1 ^ 2)⁻¹ * gF p.2 _ _
  rw [warpedCometric_apply, cotangentSpaceProdEquiv_liftFormF, cotangentSpaceProdEquiv_liftFormF,
    map_zero, zero_add]

private lemma alg_c (s1 s2 s3 s4 s5 s6 fx : ℝ) :
    (fx ^ 2)⁻¹ * s1 + (fx ^ 2)⁻¹ * ((fx ^ 4)⁻¹ * s2) * (s3 * s4 - s5 * s6) =
      (fx ^ 2)⁻¹ * s1 + ((fx ^ 6)⁻¹ * s2) * (s3 * s4 + (-s5) * s6) := by
  ring

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
private lemma warpedCometric_eval_add_smul_liftFormF
    (gB : CotangentNondegenerateMetric IB B) (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0)
    (gF : CotangentNondegenerateMetric IF F)
    (c : C^∞⟮IB.prod IF, B × F; ℝ⟯) (d₁ d₂ : C^∞⟮IF, F; ℝ⟯)
    (γ₀ γ₁ γ₂ β₂ : SmoothForm IF F ℝ 1) (p : B × F) :
    (warpedCometric gB f hf₀ gF).eval
        (liftFormF (IB := IB) γ₀ +
          c • liftFormF (IB := IB) (d₁ • γ₁ - d₂ • γ₂))
        (liftFormF (IB := IB) β₂) p =
      (f p.1 ^ 2)⁻¹ * gF.eval γ₀ β₂ p.2 +
        (f p.1 ^ 2)⁻¹ * c p *
          (d₁ p.2 * gF.eval γ₁ β₂ p.2 - d₂ p.2 * gF.eval γ₂ β₂ p.2) := by
  rw [CotangentNondegenerateMetric.eval_apply, map_add, ContMDiffSection.coe_add,
    Pi.add_apply, SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
    liftFormF_sub_smul_apply, map_add, map_smul, map_sub, map_smul, map_smul,
    add_apply, smul_apply, sub_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    warpedCometric_liftFormF_apply, warpedCometric_liftFormF_apply,
    warpedCometric_liftFormF_apply]
  simp only [CotangentNondegenerateMetric.eval_apply]
  ring

private theorem warped_ricciTensor_c_vert_term
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (α₂ β₂ : SmoothForm IF F ℝ 1) (p : B × F)
    (u₂ v₂ : TangentSpace IF p.2 →L[ℝ] ℝ) :
    ((warpedCometric gB f hf₀ gF).toContMDiffSection p)
        (curvatureAt (isPoissonBracket_prodPoissonBracket hBB hBF) conn p
          (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p)
          (cotangentInr p u₂) (cotangentInr p v₂))
        (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) p) =
      (f p.1 ^ 2)⁻¹ *
        ((gF.toContMDiffSection p.2)
          (curvatureAt hBF connF p.2
            (SmoothForm.degreeOneEquiv α₂ p.2) u₂ v₂))
          (SmoothForm.degreeOneEquiv β₂ p.2) +
      ((f p.1 ^ 6)⁻¹ *
          gB.normSq
            (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) p.1) *
        (((gF.toContMDiffSection p.2) (SmoothForm.degreeOneEquiv α₂ p.2)) v₂ *
            ((gF.toContMDiffSection p.2) (SmoothForm.degreeOneEquiv β₂ p.2)) u₂ +
          (-((gF.toContMDiffSection p.2) (SmoothForm.degreeOneEquiv α₂ p.2))
              (SmoothForm.degreeOneEquiv β₂ p.2)) *
            ((gF.toContMDiffSection p.2) u₂) v₂) := by
  have he_eq := warped_curvature_e hlcF hlc α₂ (extendOneForm p.2 u₂) (extendOneForm p.2 v₂)
  rw [← cotangentInr_extendOneForm p u₂, ← cotangentInr_extendOneForm p v₂,
    ← curvature_apply_eq_curvatureAt (isPoissonBracket_prodPoissonBracket hBB hBF) conn, he_eq,
    ← CotangentNondegenerateMetric.eval_apply, warpedCometric_eval_add_smul_liftFormF]
  simp only [contMDiffMap_mul_apply, liftFunBPowInv_apply, liftFunB_apply,
    CotangentNondegenerateMetric.eval_apply, curvature_apply_eq_curvatureAt hBF connF,
    extendOneForm_apply_self]
  have hcomm : ((gF.toContMDiffSection p.2) u₂) (SmoothForm.degreeOneEquiv β₂ p.2) =
      ((gF.toContMDiffSection p.2) (SmoothForm.degreeOneEquiv β₂ p.2)) u₂ :=
    gF.apply_comm p.2 u₂ (SmoothForm.degreeOneEquiv β₂ p.2)
  rw [hcomm, mul_comm (((gF.toContMDiffSection p.2) u₂) v₂)]
  exact alg_c _ _ _ _ _ _ _

private theorem warped_ricciTensor_c_vert
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (α₂ β₂ : SmoothForm IF F ℝ 1) (p : B × F) :
    gF.metricTrace p.2
        ((ricciIntegrand (isPoissonBracket_prodPoissonBracket hBB hBF)
            (warpedCometric gB f hf₀ gF) conn p
            (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p)
            (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) p)).comp
          (cotangentInr p) (cotangentInr p)) =
      (f p.1 ^ 2)⁻¹ *
        ricciTensor hBF gF connF p.2
          (SmoothForm.degreeOneEquiv α₂ p.2) (SmoothForm.degreeOneEquiv β₂ p.2) +
      (f p.1 ^ 6)⁻¹ *
        gB.normSq
          (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) p.1 *
        (gF.eval α₂ β₂ p.2 - gF.eval α₂ β₂ p.2 * (Module.finrank ℝ EF : ℝ)) := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let gW := warpedCometric gB f hf₀ gF
  let JBdf := fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))
  have hF_bilin :
      (ricciIntegrand hProd gW conn p
          (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p)
          (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) p)).comp
        (cotangentInr p) (cotangentInr p) =
      (f p.1 ^ 2)⁻¹ • ricciIntegrand hBF gF connF p.2
          (SmoothForm.degreeOneEquiv α₂ p.2) (SmoothForm.degreeOneEquiv β₂ p.2) +
      ((f p.1 ^ 6)⁻¹ * gB.normSq JBdf p.1) •
        ((gF.flat p.2 (SmoothForm.degreeOneEquiv β₂ p.2)).smulRight
          (gF.flat p.2 (SmoothForm.degreeOneEquiv α₂ p.2)) +
         (-gF.eval α₂ β₂ p.2) • (gF p.2).toBilinForm) := by
    ext u₂ v₂
    simp only [LinearMap.BilinForm.comp_apply, ricciIntegrand_apply,
      LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, CotangentNondegenerateMetric.flat_apply_apply,
      ContinuousLinearMap.toBilinForm_apply, CotangentNondegenerateMetric.eval_apply,
      smul_eq_mul]
    rw [warped_ricciTensor_c_vert_term hlcF hlc α₂ β₂ p u₂ v₂]
    ring
  rw [hF_bilin, gF.metricTrace_add, gF.metricTrace_smul, gF.metricTrace_smul,
    gF.metricTrace_add, gF.metricTrace_smul, gF.metricTrace_smulRight,
    CotangentNondegenerateMetric.eval_apply, gF.metricTrace_self,
    gF.apply_comm p.2 (SmoothForm.degreeOneEquiv β₂ p.2) (SmoothForm.degreeOneEquiv α₂ p.2),
    ← ricciTensor_apply]
  dsimp only [JBdf]
  ring

/-- **Proposition 3.3 (c)**: vertical-vertical contravariant Ricci curvature on `B ×_f F`. -/
theorem warped_ricciTensor_c
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (α₂ β₂ : SmoothForm IF F ℝ 1) (p : B × F) :
    ricciTensor (isPoissonBracket_prodPoissonBracket hBB hBF) (warpedCometric gB f hf₀ gF) conn p
        (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p)
        (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) p) =
      ricciTensor hBF gF connF p.2
          (SmoothForm.degreeOneEquiv α₂ p.2) (SmoothForm.degreeOneEquiv β₂ p.2) -
        (((Module.finrank ℝ EF : ℝ) + 1) *
            gB.normSq
              (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) p.1 /
            (f p.1 ^ 4) +
          contravariantLaplacian hBB gB connB f p.1 / (f p.1 ^ 3)) *
          gF.eval α₂ β₂ p.2 := by
  rw [ricciTensor_apply, warpedCometric_metricTrace gB f hf₀ gF p,
    warped_ricciTensor_c_horiz hlcB hlc α₂ β₂ p, warped_ricciTensor_c_vert hlcF hlc α₂ β₂ p]
  have hfx : f p.1 ≠ 0 := hf₀ p.1
  field_simp [hfx]
  ring

/-- **Corollary 3.4 (a)**: horizontal-horizontal Ricci curvature when `f` is Casimir. -/
theorem warped_ricciTensor_casimir_a
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (hcas : IsCasimir hBB f) (α₁ β₁ : SmoothForm IB B ℝ 1) (p : B × F) :
    ricciTensor (isPoissonBracket_prodPoissonBracket hBB hBF) (warpedCometric gB f hf₀ gF) conn p
        (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) α₁) p)
        (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) β₁) p) =
      ricciTensor hBB gB connB p.1
        (SmoothForm.degreeOneEquiv α₁ p.1) (SmoothForm.degreeOneEquiv β₁ p.1) := by
  have hJ0 : fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)) = 0 :=
    (isCasimir_iff_fieldEndomorphismForm_mextDeriv_eq_zero hBB gB f).mp hcas
  rw [warped_ricciTensor_a hlcB hlcF hlc α₁ β₁ p, hJ0]
  simp [covDeriv_zero_right]

/-- **Corollary 3.4 (b)**: mixed horizontal-vertical Ricci curvature when `f` is Casimir. -/
theorem warped_ricciTensor_casimir_b
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (α₁ : SmoothForm IB B ℝ 1) (β₂ : SmoothForm IF F ℝ 1) (p : B × F) :
    ricciTensor (isPoissonBracket_prodPoissonBracket hBB hBF) (warpedCometric gB f hf₀ gF) conn p
        (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) α₁) p)
        (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) p) = 0 :=
  warped_ricciTensor_b hlcB hlcF hlc α₁ β₂ p

/-- **Corollary 3.4 (c)**: vertical-vertical Ricci curvature when `f` is Casimir. -/
theorem warped_ricciTensor_casimir_c
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (hcas : IsCasimir hBB f) (α₂ β₂ : SmoothForm IF F ℝ 1) (p : B × F) :
    ricciTensor (isPoissonBracket_prodPoissonBracket hBB hBF) (warpedCometric gB f hf₀ gF) conn p
        (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p)
        (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) p) =
      ricciTensor hBF gF connF p.2
        (SmoothForm.degreeOneEquiv α₂ p.2) (SmoothForm.degreeOneEquiv β₂ p.2) := by
  have hJ0 : fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)) = 0 :=
    (isCasimir_iff_fieldEndomorphismForm_mextDeriv_eq_zero hBB gB f).mp hcas
  have hlap : contravariantLaplacian hBB gB connB f p.1 = 0 :=
    hcas.contravariantLaplacian_eq_zero gB connB p.1
  rw [warped_ricciTensor_c hlcB hlcF hlc α₂ β₂ p, hJ0, hlap]
  simp

private theorem warped_scalarCurvature_horiz
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn) (p : B × F) :
    gB.metricTrace p.1
        ((ricciTensor (isPoissonBracket_prodPoissonBracket hBB hBF)
            (warpedCometric gB f hf₀ gF) conn p).comp
          (cotangentInl p) (cotangentInl p)) =
      scalarCurvature hBB gB connB p.1 -
        (Module.finrank ℝ EF : ℝ) / (f p.1 ^ 2) *
          ((2 : ℝ) *
              gB.normSq
                (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) p.1 +
            f p.1 * contravariantLaplacian hBB gB connB f p.1) := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let gW := warpedCometric gB f hf₀ gF
  let JBdf := fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))
  have hptB (u₁ v₁ : TangentSpace IB p.1 →L[ℝ] ℝ) :
      (ricciTensor hProd gW conn p).comp (cotangentInl p) (cotangentInl p) u₁ v₁ =
      ricciTensor hBB gB connB p.1 u₁ v₁ -
      ((Module.finrank ℝ EF : ℝ) / (f p.1 ^ 2)) *
        ((2 : ℝ) * (gB p.1 (SmoothForm.degreeOneEquiv JBdf p.1) u₁ *
            gB p.1 (SmoothForm.degreeOneEquiv JBdf p.1) v₁) +
         f p.1 * gB p.1
           (SmoothForm.degreeOneEquiv
             (covDeriv connB (extendOneForm p.1 u₁) JBdf) p.1) v₁) := by
    have hc1 : cotangentInl p u₁ =
        SmoothForm.degreeOneEquiv (liftFormB (IF := IF) (extendOneForm p.1 u₁)) p :=
      (cotangentInl_extendOneForm p u₁).symm
    have hc2 : cotangentInl p v₁ =
        SmoothForm.degreeOneEquiv (liftFormB (IF := IF) (extendOneForm p.1 v₁)) p :=
      (cotangentInl_extendOneForm p v₁).symm
    have ha := warped_ricciTensor_a hlcB hlcF hlc (extendOneForm p.1 u₁) (extendOneForm p.1 v₁) p
    dsimp only [hProd, gW, JBdf]
    rw [LinearMap.BilinForm.comp_apply, hc1, hc2, ha,
      CotangentNondegenerateMetric.eval_apply, CotangentNondegenerateMetric.eval_apply,
      CotangentNondegenerateMetric.eval_apply, extendOneForm_apply_self, extendOneForm_apply_self]
    ring
  have hB_bilin :
      (ricciTensor hProd gW conn p).comp (cotangentInl p) (cotangentInl p) =
      ricciTensor hBB gB connB p.1 -
      ((Module.finrank ℝ EF : ℝ) / (f p.1 ^ 2)) •
        ((2 : ℝ) •
          ((gB.flat p.1 (SmoothForm.degreeOneEquiv JBdf p.1)).smulRight
            (gB.flat p.1 (SmoothForm.degreeOneEquiv JBdf p.1))) +
         f p.1 • covDerivBilin gB connB JBdf p.1) := by
    ext u₁ v₁
    simpa [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, CotangentNondegenerateMetric.flat_apply_apply,
      covDerivBilin_apply, smul_eq_mul, mul_add] using hptB u₁ v₁
  have hB_lap :
      gB.metricTrace p.1 (covDerivBilin gB connB JBdf p.1) =
      contravariantLaplacian hBB gB connB f p.1 :=
    (contravariantLaplacian_eq_metricTrace hBB gB connB f p.1 _ (fun _ _ ↦ rfl)).symm
  rw [hB_bilin, sub_eq_add_neg, ← neg_one_smul ℝ, gB.metricTrace_add, gB.metricTrace_smul,
    gB.metricTrace_smul, gB.metricTrace_add, gB.metricTrace_smul, gB.metricTrace_smul,
    gB.metricTrace_smulRight, CotangentNondegenerateMetric.normSq_apply, hB_lap,
    ← scalarCurvature_apply]
  dsimp only [JBdf]
  ring

private theorem warped_scalarCurvature_vert
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn) (p : B × F) :
    gF.metricTrace p.2
        ((ricciTensor (isPoissonBracket_prodPoissonBracket hBB hBF)
            (warpedCometric gB f hf₀ gF) conn p).comp
          (cotangentInr p) (cotangentInr p)) =
      scalarCurvature hBF gF connF p.2 -
        (((Module.finrank ℝ EF : ℝ) + 1) *
            gB.normSq
              (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) p.1 /
            (f p.1 ^ 4) +
          contravariantLaplacian hBB gB connB f p.1 / (f p.1 ^ 3)) *
          (Module.finrank ℝ EF : ℝ) := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let gW := warpedCometric gB f hf₀ gF
  let JBdf := fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))
  have hptF (u₂ v₂ : TangentSpace IF p.2 →L[ℝ] ℝ) :
      (ricciTensor hProd gW conn p).comp (cotangentInr p) (cotangentInr p) u₂ v₂ =
      ricciTensor hBF gF connF p.2 u₂ v₂ -
      (((Module.finrank ℝ EF : ℝ) + 1) * gB.normSq JBdf p.1 / (f p.1 ^ 4) +
        contravariantLaplacian hBB gB connB f p.1 / (f p.1 ^ 3)) *
        gF p.2 u₂ v₂ := by
    have hc1 : cotangentInr p u₂ =
        SmoothForm.degreeOneEquiv (liftFormF (IB := IB) (extendOneForm p.2 u₂)) p :=
      (cotangentInr_extendOneForm p u₂).symm
    have hc2 : cotangentInr p v₂ =
        SmoothForm.degreeOneEquiv (liftFormF (IB := IB) (extendOneForm p.2 v₂)) p :=
      (cotangentInr_extendOneForm p v₂).symm
    have hev : gF.eval (extendOneForm p.2 u₂) (extendOneForm p.2 v₂) p.2 = gF p.2 u₂ v₂ := by
      rw [CotangentNondegenerateMetric.eval_apply, extendOneForm_apply_self,
        extendOneForm_apply_self]
    have hc := warped_ricciTensor_c hlcB hlcF hlc (extendOneForm p.2 u₂) (extendOneForm p.2 v₂) p
    dsimp only [hProd, gW, JBdf]
    rw [LinearMap.BilinForm.comp_apply, hc1, hc2, hc, hev,
      extendOneForm_apply_self, extendOneForm_apply_self]
  have hF_bilin :
      (ricciTensor hProd gW conn p).comp (cotangentInr p) (cotangentInr p) =
      ricciTensor hBF gF connF p.2 -
      (((Module.finrank ℝ EF : ℝ) + 1) * gB.normSq JBdf p.1 / (f p.1 ^ 4) +
        contravariantLaplacian hBB gB connB f p.1 / (f p.1 ^ 3)) •
        (gF p.2).toBilinForm := by
    ext u₂ v₂
    simpa [LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
      smul_eq_mul] using hptF u₂ v₂
  rw [hF_bilin, sub_eq_add_neg, ← neg_one_smul ℝ, gF.metricTrace_add, gF.metricTrace_smul,
    gF.metricTrace_smul, gF.metricTrace_self, ← scalarCurvature_apply]
  dsimp only [JBdf]
  ring

/-- **Proposition 3.5** (Equation `(3.10)`): scalar curvature `S` of the contravariant warped
product space `(B ×_f F, g^f, Π)`. -/
theorem warped_scalarCurvature
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn) (p : B × F) :
    scalarCurvature (isPoissonBracket_prodPoissonBracket hBB hBF) (warpedCometric gB f hf₀ gF)
        conn p =
      scalarCurvature hBB gB connB p.1 + f p.1 ^ 2 * scalarCurvature hBF gF connF p.2 -
        (Module.finrank ℝ EF : ℝ) *
          (((Module.finrank ℝ EF : ℝ) + 3) / (f p.1 ^ 2) *
              gB.normSq
                (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) p.1 +
            2 / f p.1 * contravariantLaplacian hBB gB connB f p.1) := by
  rw [scalarCurvature_apply, warpedCometric_metricTrace gB f hf₀ gF p,
    warped_scalarCurvature_horiz hlcB hlcF hlc p, warped_scalarCurvature_vert hlcB hlcF hlc p]
  have hfx : f p.1 ≠ 0 := hf₀ p.1
  field_simp [hfx]
  ring

/-- **Corollary 3.6** (Equation `(3.11)`): when `f` is a Casimir function on `B`, the scalar
curvature of `(B ×_f F, g^f, Π)` simplifies to `S(x, y) = S_B(x) + f(x)^2 S_F(y)`. -/
theorem warped_scalarCurvature_casimir
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (hcas : IsCasimir hBB f) (p : B × F) :
    scalarCurvature (isPoissonBracket_prodPoissonBracket hBB hBF) (warpedCometric gB f hf₀ gF)
        conn p =
      scalarCurvature hBB gB connB p.1 + f p.1 ^ 2 * scalarCurvature hBF gF connF p.2 := by
  have hJ0 : fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)) = 0 :=
    (isCasimir_iff_fieldEndomorphismForm_mextDeriv_eq_zero hBB gB f).mp hcas
  have hlap : contravariantLaplacian hBB gB connB f p.1 = 0 :=
    hcas.contravariantLaplacian_eq_zero gB connB p.1
  rw [warped_scalarCurvature hlcB hlcF hlc p, hJ0, hlap]
  simp

/-- Scalar curvature balance `S_B(x) - μ₁ + f(x)^2 μ = 0` for a constant scalar curvature
warped product with Casimir warping function `f` (Equation `(3.12)`). -/
theorem constantScalarCurvature_warped_eq
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (hcas : IsCasimir hBB f) [Nonempty F]
    {μ μ₁ : ℝ} (hSF : ∀ y : F, scalarCurvature hBF gF connF y = μ)
    (hS : ∀ p : B × F, scalarCurvature (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn p = μ₁)
    (x : B) :
    scalarCurvature hBB gB connB x - μ₁ + f x ^ 2 * μ = 0 := by
  obtain ⟨y₀⟩ := ‹Nonempty F›
  have hp := hS (x, y₀)
  rw [warped_scalarCurvature_casimir hlcB hlcF hlc hcas (x, y₀), hSF y₀] at hp
  linarith

/-- **Theorem 3.7 (a)**: if `f > 0` is Casimir, `S_F ≡ μ > 0`, and `S ≡ μ₁`, then
`S_B(x) < μ₁` and `f(x) = √((μ₁ - S_B(x)) / μ)`. -/
theorem constantScalarCurvature_warped_a
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} (hf_pos : ∀ x, 0 < f x)
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f (fun x ↦ (hf_pos x).ne') gF) conn)
    (hcas : IsCasimir hBB f) [Nonempty F]
    {μ μ₁ : ℝ} (hSF : ∀ y : F, scalarCurvature hBF gF connF y = μ)
    (hS : ∀ p : B × F, scalarCurvature (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f (fun x ↦ (hf_pos x).ne') gF) conn p = μ₁)
    (x : B) (hμ : 0 < μ) :
    scalarCurvature hBB gB connB x < μ₁ ∧
      f x = Real.sqrt ((μ₁ - scalarCurvature hBB gB connB x) / μ) := by
  have heq := constantScalarCurvature_warped_eq hlcB hlcF hlc hcas hSF hS x
  have hpos : 0 < f x ^ 2 * μ := mul_pos (sq_pos_of_pos (hf_pos x)) hμ
  refine ⟨by linarith, ?_⟩
  have hsq : (μ₁ - scalarCurvature hBB gB connB x) / μ = f x ^ 2 := by
    rw [div_eq_iff hμ.ne']
    linarith
  rw [hsq, Real.sqrt_sq (hf_pos x).le]

/-- **Theorem 3.7 (b)**: if `f > 0` is Casimir, `S_F ≡ μ < 0`, and `S ≡ μ₁`, then
`μ₁ < S_B(x)` and `f(x) = √((μ₁ - S_B(x)) / μ)`. -/
theorem constantScalarCurvature_warped_b
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} (hf_pos : ∀ x, 0 < f x)
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f (fun x ↦ (hf_pos x).ne') gF) conn)
    (hcas : IsCasimir hBB f) [Nonempty F]
    {μ μ₁ : ℝ} (hSF : ∀ y : F, scalarCurvature hBF gF connF y = μ)
    (hS : ∀ p : B × F, scalarCurvature (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f (fun x ↦ (hf_pos x).ne') gF) conn p = μ₁)
    (x : B) (hμ : μ < 0) :
    μ₁ < scalarCurvature hBB gB connB x ∧
      f x = Real.sqrt ((μ₁ - scalarCurvature hBB gB connB x) / μ) := by
  have heq := constantScalarCurvature_warped_eq hlcB hlcF hlc hcas hSF hS x
  have hneg : f x ^ 2 * μ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos (hf_pos x)) hμ
  refine ⟨by linarith, ?_⟩
  have hsq : (μ₁ - scalarCurvature hBB gB connB x) / μ = f x ^ 2 := by
    rw [div_eq_iff hμ.ne]
    linarith
  rw [hsq, Real.sqrt_sq (hf_pos x).le]

/-- **Theorem 3.7 (a)–(b) converse**: if `f` is Casimir, `S_F ≡ μ ≠ 0`, and
`f(x) = √((μ₁ - S_B(x)) / μ)` with `(μ₁ - S_B(x)) / μ > 0`, then `S(x, y) = μ₁`. -/
theorem constantScalarCurvature_warped_of_eq_sqrt
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (hcas : IsCasimir hBB f)
    {μ μ₁ : ℝ} (hμ : μ ≠ 0) (hSF : ∀ y : F, scalarCurvature hBF gF connF y = μ)
    (p : B × F)
    (hpos : 0 ≤ (μ₁ - scalarCurvature hBB gB connB p.1) / μ)
    (hf_eq : f p.1 = Real.sqrt ((μ₁ - scalarCurvature hBB gB connB p.1) / μ)) :
    scalarCurvature (isPoissonBracket_prodPoissonBracket hBB hBF) (warpedCometric gB f hf₀ gF)
      conn p = μ₁ := by
  rw [warped_scalarCurvature_casimir hlcB hlcF hlc hcas p, hSF p.2, hf_eq, Real.sq_sqrt hpos,
    div_mul_cancel₀ _ hμ]
  ring

/-- **Theorem 3.7 (c)**: if `S_F ≡ μ ≠ 0` and `μ₁ = S_B(x)` at some point `x ∈ B`, no
nowhere-vanishing Casimir warping function `f` yields constant scalar curvature `S ≡ μ₁`. -/
theorem constantScalarCurvature_warped_c
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (hcas : IsCasimir hBB f) [Nonempty F]
    {μ μ₁ : ℝ} (hμ : μ ≠ 0) (hSF : ∀ y : F, scalarCurvature hBF gF connF y = μ)
    (hS : ∀ p : B × F, scalarCurvature (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn p = μ₁)
    (x : B) (hμ₁ : μ₁ = scalarCurvature hBB gB connB x) :
    False := by
  have heq := constantScalarCurvature_warped_eq hlcB hlcF hlc hcas hSF hS x
  rw [hμ₁, sub_self, zero_add] at heq
  rcases mul_eq_zero.mp heq with hf2 | hμ0
  · exact hf₀ x (sq_eq_zero_iff.mp hf2)
  · exact hμ hμ0

end WarpedRicciScalar

end Papers.arxiv_2201_13134

end
