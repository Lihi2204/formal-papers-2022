module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Pal, P. Kumar, "Characterization of
   Einstein Poisson warped product space", arXiv:2201.13134v2, https://arxiv.org/abs/2201.13134v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_13134.WarpedProduct

/-!
# Contravariant Curvature Tensor on Warped Products

This module formalizes Proposition 3.2 `(a)`–`(e)` from Section 3 of B. Pal and P. Kumar,
*Characterization of Einstein Poisson warped product space* (`arXiv:2201.13134v2`), computing all
horizontal and vertical components of the contravariant curvature tensor `R` on a contravariant
warped product `(B ×_f F, g^f, Π)`:
`warped_curvature_a`, `warped_curvature_b`, `warped_curvature_c`, `warped_curvature_d`,
and `warped_curvature_e`.

## Main declarations

- `Papers.arxiv_2201_13134.warped_curvature_a`,
  `Papers.arxiv_2201_13134.warped_curvature_b`,
  `Papers.arxiv_2201_13134.warped_curvature_c`,
  `Papers.arxiv_2201_13134.warped_curvature_d`,
  `Papers.arxiv_2201_13134.warped_curvature_e`.

## Source correspondence

- `main.tex` (`arXiv:2201.13134v2`, Section 3):
  - Proposition 3.2 `(a)`–`(e)`: `warped_curvature_a` through `warped_curvature_e`.
  - In Proposition 3.2 `(e)` (`main.tex` line 212), the source prints `\mathcal{R}_B(\alpha_2,
    \beta_2)\gamma_2^h` for the leading fiber curvature term; the proof (`main.tex` lines 313–321)
    derives `(\mathcal{D}^F_{\alpha_2}\mathcal{D}^F_{\beta_2}\gamma_2 - \mathcal{D}^F_{\beta_2}
    \mathcal{D}^F_{\alpha_2}\gamma_2 - \mathcal{D}^F_{[\alpha_2, \beta_2]_{\Pi_F}}\gamma_2)^v =
    [\mathcal{R}_F(\alpha_2, \beta_2)\gamma_2]^v`, which `warped_curvature_e` formalizes.
-/

public section

noncomputable section

open Bundle Filter Manifold VectorField TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2201_13134

section WarpedCurvature

variable {EB HB B EF HF F : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [T2Space B] [BoundarylessManifold IB B]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [T2Space F] [BoundarylessManifold IF F]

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

private lemma anchorDeriv_inv_cube {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0) (x : M) :
    anchorDeriv hB α (smoothInv (f ^ 3) (fun y ↦ pow_ne_zero 3 (hf₀ y))) x =
      -3 * (f x ^ 4)⁻¹ * anchorDeriv hB α f x := by
  have h1 : anchorDeriv hB α
      ((f ^ 3) * smoothInv (f ^ 3) (fun y ↦ pow_ne_zero 3 (hf₀ y))) x = 0 := by
    have hone : (f ^ 3) * smoothInv (f ^ 3) (fun y ↦ pow_ne_zero 3 (hf₀ y)) = 1 :=
      ContMDiffMap.ext fun y ↦ mul_inv_cancel₀ (pow_ne_zero 3 (hf₀ y))
    rw [hone]
    have hmul1 := anchorDeriv_mul_right hB α (1 : C^∞⟮I, M; ℝ⟯) 1
    simp only [one_mul] at hmul1
    have hmul1x := congrArg (· x) hmul1
    simp only [ContMDiffMap.coe_add, Pi.add_apply] at hmul1x
    linarith
  rw [anchorDeriv_mul_right, ContMDiffMap.coe_add, Pi.add_apply,
    ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply] at h1
  have hcube : anchorDeriv hB α (f ^ 3) x = 3 * f x ^ 2 * anchorDeriv hB α f x := by
    have h3 : f ^ 3 = f * (f ^ 2) := by ring
    have h2 : f ^ 2 = f * f := sq f
    rw [h3, anchorDeriv_mul_right, h2, anchorDeriv_mul_right]
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply]
    ring
  rw [hcube] at h1
  simp only [smoothInv_apply, ContMDiffMap.coe_pow, Pi.pow_apply] at h1
  have hfx : f x ≠ 0 := hf₀ x
  have hmul : (f x ^ 3) *
      anchorDeriv hB α (smoothInv (f ^ 3) (fun y ↦ pow_ne_zero 3 (hf₀ y))) x =
      -3 * f x ^ 2 * (f x ^ 3)⁻¹ * anchorDeriv hB α f x := by
    linear_combination h1
  have hcancel : anchorDeriv hB α (smoothInv (f ^ 3) (fun y ↦ pow_ne_zero 3 (hf₀ y))) x =
      (f x ^ 3)⁻¹ * ((f x ^ 3) *
        anchorDeriv hB α (smoothInv (f ^ 3) (fun y ↦ pow_ne_zero 3 (hf₀ y))) x) := by
    field_simp [hfx]
  rw [hcancel, hmul]
  field_simp [hfx]

/-- **Proposition 3.2 (a)**: horizontal-horizontal curvature on `B ×_f F`. -/
theorem warped_curvature_a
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
    (α₁ β₁ γ₁ : SmoothForm IB B ℝ 1) (γ₂ : SmoothForm IF F ℝ 1) :
    curvature (isPoissonBracket_prodPoissonBracket hBB hBF) conn
        (liftFormB (IF := IF) α₁) (liftFormB (IF := IF) β₁)
        (liftFormB (IF := IF) γ₁ + liftFormF (IB := IB) γ₂) =
      liftFormB (curvature hBB connB α₁ β₁ γ₁) +
        (liftFunBInv (IF := IF) (F := F) f hf₀ *
          liftFunB (IF := IF) (F := F) (gB.eval (covDeriv connB α₁
            (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)))) β₁ -
            gB.eval (covDeriv connB β₁
              (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)))) α₁) +
         liftFunBPowInv (IF := IF) (F := F) f hf₀ 2 *
          liftFunB (IF := IF) (F := F) (anchorDeriv hBB β₁ f *
            gB.eval (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) α₁ -
            anchorDeriv hBB α₁ f *
            gB.eval
              (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) β₁)) •
          liftFormF γ₂ := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let JBdf := fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))
  rw [curvature_add_section (hB := hProd)]
  have h1 : curvature hProd conn (liftFormB α₁) (liftFormB β₁) (liftFormB γ₁) =
      liftFormB (curvature hBB connB α₁ β₁ γ₁) := by
    have hα : liftFormB (IF := IF) (F := F) α₁ =
        liftFormB (IF := IF) (F := F) α₁ + liftFormF (IB := IB) (B := B) 0 := by
      rw [liftFormF_zero, add_zero]
    have hβ : liftFormB (IF := IF) (F := F) β₁ =
        liftFormB (IF := IF) (F := F) β₁ + liftFormF (IB := IB) (B := B) 0 := by
      rw [liftFormF_zero, add_zero]
    rw [curvature_def]
    rw [warped_covDeriv_liftFormB_liftFormB hlcB hlc β₁ γ₁,
      warped_covDeriv_liftFormB_liftFormB hlcB hlc α₁ (covDeriv connB β₁ γ₁),
      warped_covDeriv_liftFormB_liftFormB hlcB hlc α₁ γ₁,
      warped_covDeriv_liftFormB_liftFormB hlcB hlc β₁ (covDeriv connB α₁ γ₁),
      hα, hβ, prodPoissonBracket_oneFormKoszulBracket,
      hBF.oneFormKoszulBracket_self, liftFormF_zero, add_zero,
      warped_covDeriv_liftFormB_liftFormB hlcB hlc (hBB.oneFormKoszulBracket α₁ β₁) γ₁]
    rw [curvature_def]
    apply SmoothForm.degreeOneEquiv.injective
    ext p v
    simp only [liftFormB_apply, map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply]
  have h2 : curvature hProd conn (liftFormB α₁) (liftFormB β₁) (liftFormF γ₂) =
      (liftFunBInv (IF := IF) (F := F) f hf₀ *
        liftFunB (IF := IF) (F := F)
          (gB.eval (covDeriv connB α₁ JBdf) β₁ - gB.eval (covDeriv connB β₁ JBdf) α₁) +
       liftFunBPowInv (IF := IF) (F := F) f hf₀ 2 *
        liftFunB (IF := IF) (F := F) (anchorDeriv hBB β₁ f * gB.eval JBdf α₁ -
          anchorDeriv hBB α₁ f * gB.eval JBdf β₁)) • liftFormF γ₂ := by
    have hα : liftFormB (IF := IF) (F := F) α₁ =
        liftFormB (IF := IF) (F := F) α₁ + liftFormF (IB := IB) (B := B) 0 := by
      rw [liftFormF_zero, add_zero]
    have hβ : liftFormB (IF := IF) (F := F) β₁ =
        liftFormB (IF := IF) (F := F) β₁ + liftFormF (IB := IB) (B := B) 0 := by
      rw [liftFormF_zero, add_zero]
    have hstep (u₁ v₁ : SmoothForm IB B ℝ 1) :
        covDeriv conn (liftFormB u₁) (covDeriv conn (liftFormB v₁) (liftFormF γ₂)) =
          (anchorDeriv hProd (liftFormB u₁)
              (liftFunBInv f hf₀ * liftFunB (gB.eval JBdf v₁)) +
            (liftFunBInv f hf₀ * liftFunB (gB.eval JBdf v₁)) *
              (liftFunBInv f hf₀ * liftFunB (gB.eval JBdf u₁))) •
            liftFormF γ₂ := by
      rw [warped_covDeriv_liftFormB_liftFormF hlc v₁ γ₂, covDeriv_smul_right,
        warped_covDeriv_liftFormB_liftFormF hlc u₁ γ₂, smul_smul, ← add_smul]
      congr 1
      ring
    have hk0 : hProd.oneFormKoszulBracket (liftFormB α₁) (liftFormB β₁) =
        liftFormB (hBB.oneFormKoszulBracket α₁ β₁) := by
      rw [hα, hβ, prodPoissonBracket_oneFormKoszulBracket,
        hBF.oneFormKoszulBracket_self, liftFormF_zero, add_zero]
    rw [curvature_def]
    rw [hstep α₁ β₁, hstep β₁ α₁, hk0,
      warped_covDeriv_liftFormB_liftFormF hlc (hBB.oneFormKoszulBracket α₁ β₁) γ₂,
      ← sub_smul, ← sub_smul]
    congr 1
    ext p
    have hu (u₁ v₁ : SmoothForm IB B ℝ 1) :
        anchorDeriv hProd (liftFormB u₁)
            (liftFunBInv f hf₀ * liftFunB (gB.eval JBdf v₁)) p =
        -(f p.1 ^ 2)⁻¹ * anchorDeriv hBB u₁ f p.1 * gB.eval JBdf v₁ p.1 +
          (f p.1)⁻¹ * (gB.eval (covDeriv connB u₁ JBdf) v₁ p.1 +
            gB.eval JBdf (covDeriv connB u₁ v₁) p.1) := by
      rw [anchorDeriv_mul_right, ContMDiffMap.coe_add, Pi.add_apply,
        ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply]
      have hu1 : liftFormB (IF := IF) (F := F) u₁ =
          liftFormB (IF := IF) (F := F) u₁ + liftFormF (IB := IB) (B := B) 0 := by
        rw [liftFormF_zero, add_zero]
      rw [liftFunBInv_def, hu1, prodPoissonBracket_anchorDeriv_liftFunB,
        prodPoissonBracket_anchorDeriv_liftFunB,
        liftFunB_apply, liftFunB_apply, liftFunB_apply, liftFunB_apply,
        anchorDeriv_inv hBB u₁ f hf₀ p.1]
      have hm := congrArg (· p.1) (hlcB.2 u₁ JBdf v₁)
      simp only [ContMDiffMap.coe_add, Pi.add_apply] at hm
      rw [hm]
      simp only [smoothInv_apply]
      ring
    have htors : hBB.oneFormKoszulBracket α₁ β₁ = covDeriv connB α₁ β₁ - covDeriv connB β₁ α₁ :=
      (hlcB.1.sub_eq_koszul α₁ β₁).symm
    have hglin : gB.eval JBdf (covDeriv connB α₁ β₁ - covDeriv connB β₁ α₁) =
        gB.eval JBdf (covDeriv connB α₁ β₁) - gB.eval JBdf (covDeriv connB β₁ α₁) := by
      ext x; simp [CotangentNondegenerateMetric.eval_apply, map_sub]
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
      liftFunBInv_apply, liftFunBPowInv_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
      liftFunB_apply]
    rw [hu α₁ β₁, hu β₁ α₁, htors, hglin]
    simp only [ContMDiffMap.coe_sub, Pi.sub_apply]
    ring
  rw [h1, h2]

/-- **Proposition 3.2 (b)**: mixed curvature `R(α₁^h, β₂^v) γ₁^h` on `B ×_f F`. -/
theorem warped_curvature_b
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
    (α₁ γ₁ : SmoothForm IB B ℝ 1) (β₂ : SmoothForm IF F ℝ 1) :
    curvature (isPoissonBracket_prodPoissonBracket hBB hBF) conn
        (liftFormB (IF := IF) α₁) (liftFormF (IB := IB) β₂) (liftFormB (IF := IF) γ₁) =
      (liftFunBPowInv (IF := IF) (F := F) f hf₀ 2 *
        liftFunB (IF := IF) (F := F)
          (gB.eval (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)))
              α₁ *
            gB.eval (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)))
              γ₁) +
       liftFunB (IF := IF) (F := F) (gB.eval (covDeriv connB α₁
         (smoothInv f hf₀ •
           fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))))
         γ₁)) • liftFormF β₂ := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let JBdf := fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))
  have hα : liftFormB (IF := IF) (F := F) α₁ =
      liftFormB (IF := IF) (F := F) α₁ + liftFormF (IB := IB) (B := B) 0 := by
    rw [liftFormF_zero, add_zero]
  have hβ : liftFormF (IB := IB) (B := B) β₂ =
      liftFormB (IF := IF) (F := F) 0 + liftFormF β₂ := by rw [liftFormB_zero, zero_add]
  have hk0 : hProd.oneFormKoszulBracket (liftFormB α₁) (liftFormF β₂) = 0 := by
    rw [hα, hβ, prodPoissonBracket_oneFormKoszulBracket]
    simp [liftFormB_zero, liftFormF_zero]
  rw [curvature_def]
  have hcov0 : covDeriv conn 0 (liftFormB (IF := IF) γ₁) = 0 := by
    simpa using covDeriv_real_smul_left conn 0 (liftFormB (IF := IF) γ₁) (liftFormB (IF := IF) γ₁)
  rw [hk0, hcov0, sub_zero, warped_covDeriv_liftFormF_liftFormB hlc γ₁ β₂, covDeriv_smul_right,
    warped_covDeriv_liftFormB_liftFormF hlc α₁ β₂,
    warped_covDeriv_liftFormB_liftFormB hlcB hlc α₁ γ₁,
    warped_covDeriv_liftFormF_liftFormB hlc (covDeriv connB α₁ γ₁) β₂,
    smul_smul, ← add_smul, ← sub_smul]
  congr 1
  ext p
  have hanc : anchorDeriv hProd (liftFormB α₁)
      (liftFunBInv f hf₀ * liftFunB (gB.eval JBdf γ₁)) p =
      anchorDeriv hBB α₁ (smoothInv f hf₀ * gB.eval JBdf γ₁) p.1 := by
    have hprod_fun : liftFunBInv (IF := IF) (F := F) f hf₀ *
        liftFunB (IF := IF) (F := F) (gB.eval JBdf γ₁) =
        liftFunB (IF := IF) (F := F) (smoothInv f hf₀ * gB.eval JBdf γ₁) :=
      ContMDiffMap.ext fun _ ↦ rfl
    rw [hprod_fun, hα, prodPoissonBracket_anchorDeriv_liftFunB, liftFunB_apply]
  have hm := congrArg (· p.1) (hlcB.2 α₁ (smoothInv f hf₀ • JBdf) γ₁)
  have hev_smul : gB.eval (smoothInv f hf₀ • JBdf) γ₁ = smoothInv f hf₀ * gB.eval JBdf γ₁ := by
    ext x; simp [CotangentNondegenerateMetric.eval_apply, map_smul]
  have hev_smul2 : gB.eval (smoothInv f hf₀ • JBdf) (covDeriv connB α₁ γ₁) =
      smoothInv f hf₀ * gB.eval JBdf (covDeriv connB α₁ γ₁) := by
    ext x; simp [CotangentNondegenerateMetric.eval_apply, map_smul]
  rw [hev_smul, hev_smul2] at hm
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    smoothInv_apply, liftFunBInv_apply, liftFunBPowInv_apply,
    Pi.sub_apply, Pi.add_apply, Pi.mul_apply, liftFunB_apply] at hm ⊢
  rw [hanc, hm]
  ring

/-- **Proposition 3.2 (c)**: mixed curvature `R(α₁^h, β₂^v) γ₂^v` on `B ×_f F`. -/
theorem warped_curvature_c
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
    (α₁ : SmoothForm IB B ℝ 1) (β₂ γ₂ : SmoothForm IF F ℝ 1) :
    curvature (isPoissonBracket_prodPoissonBracket hBB hBF) conn
        (liftFormB (IF := IF) α₁) (liftFormF (IB := IB) β₂) (liftFormF (IB := IB) γ₂) =
      -liftFunF (IB := IB) (B := B) (gF.eval β₂ γ₂) •
        liftFormB (smoothInv (f ^ 3) (fun x ↦ pow_ne_zero 3 (hf₀ x)) • covDeriv connB α₁
          (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) +
          ((2 : ℝ) • smoothInv (f ^ 4) (fun x ↦ pow_ne_zero 4 (hf₀ x)) *
            gB.eval
              (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) α₁) •
            fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let JBdf := fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))
  have hα : liftFormB (IF := IF) (F := F) α₁ =
      liftFormB (IF := IF) (F := F) α₁ + liftFormF (IB := IB) (B := B) 0 := by
    rw [liftFormF_zero, add_zero]
  have hβ : liftFormF (IB := IB) (B := B) β₂ =
      liftFormB (IF := IF) (F := F) 0 + liftFormF β₂ := by rw [liftFormB_zero, zero_add]
  have hk0 : hProd.oneFormKoszulBracket (liftFormB α₁) (liftFormF β₂) = 0 := by
    rw [hα, hβ, prodPoissonBracket_oneFormKoszulBracket]
    simp [liftFormB_zero, liftFormF_zero]
  have hcov0 : covDeriv conn 0 (liftFormF (IB := IB) γ₂) = 0 := by
    simpa using covDeriv_real_smul_left conn 0
      (liftFormF (IB := IB) γ₂) (liftFormF (IB := IB) γ₂)
  rw [curvature_def]
  rw [hk0, hcov0, sub_zero, warped_covDeriv_liftFormF_liftFormF hlcF hlc β₂ γ₂,
    warped_covDeriv_liftFormB_liftFormF hlc α₁ γ₂, covDeriv_smul_right]
  have hsub_cov : covDeriv conn (liftFormB α₁)
      (liftFormF (covDeriv connF β₂ γ₂) -
        (liftFunBPowInv f hf₀ 3 * liftFunF (gF.eval β₂ γ₂)) • liftFormB JBdf) =
      covDeriv conn (liftFormB α₁) (liftFormF (covDeriv connF β₂ γ₂)) -
      covDeriv conn (liftFormB α₁)
        ((liftFunBPowInv f hf₀ 3 * liftFunF (gF.eval β₂ γ₂)) • liftFormB JBdf) := by
    rw [sub_eq_add_neg, covDeriv_add_right]
    have hneg : covDeriv conn (liftFormB α₁)
        (-((liftFunBPowInv f hf₀ 3 * liftFunF (gF.eval β₂ γ₂)) • liftFormB JBdf)) =
        -covDeriv conn (liftFormB α₁)
          ((liftFunBPowInv f hf₀ 3 * liftFunF (gF.eval β₂ γ₂)) • liftFormB JBdf) := by
      simpa using covDeriv_real_smul_right conn (-1) (liftFormB α₁)
        ((liftFunBPowInv f hf₀ 3 * liftFunF (gF.eval β₂ γ₂)) • liftFormB JBdf)
    rw [hneg, sub_eq_add_neg]
  rw [hsub_cov, warped_covDeriv_liftFormB_liftFormF hlc α₁ (covDeriv connF β₂ γ₂),
    covDeriv_smul_right, warped_covDeriv_liftFormB_liftFormB hlcB hlc α₁ JBdf,
    warped_covDeriv_liftFormF_liftFormF hlcF hlc β₂ γ₂]
  have hanc1 : anchorDeriv hProd (liftFormB α₁)
      (liftFunBPowInv f hf₀ 3 * liftFunF (gF.eval β₂ γ₂)) =
      ((3 : ℝ) • liftFunBPowInv f hf₀ 4 * liftFunB (gB.eval JBdf α₁)) *
        liftFunF (gF.eval β₂ γ₂) := by
    ext p
    rw [anchorDeriv_mul_right, ContMDiffMap.coe_add, Pi.add_apply,
      ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply]
    have h1 : anchorDeriv hProd (liftFormB α₁) (liftFunBPowInv f hf₀ 3) p =
        -3 * (f p.1 ^ 4)⁻¹ * anchorDeriv hBB α₁ f p.1 := by
      rw [liftFunBPowInv_def, hα, prodPoissonBracket_anchorDeriv_liftFunB, liftFunB_apply,
        anchorDeriv_inv_cube hBB α₁ f hf₀ p.1]
    have h2 : anchorDeriv hProd (liftFormB α₁) (liftFunF (gF.eval β₂ γ₂)) p = 0 := by
      rw [hα, prodPoissonBracket_anchorDeriv_liftFunF, liftFunF_apply,
        anchorDeriv_eq_oneFormPairing]
      simp
    have hJBp := congrArg (· p.1) (eval_fieldEndomorphismForm_mextDeriv hBB gB f α₁)
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at hJBp
    rw [h1, h2]
    simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_smul, liftFunBPowInv_apply,
      Pi.mul_apply, Pi.smul_apply, liftFunB_apply, liftFunF_apply, smul_eq_mul]
    rw [hJBp]
    ring
  have hanc2 : anchorDeriv hProd (liftFormF β₂)
      (liftFunBInv f hf₀ * liftFunB (gB.eval JBdf α₁)) = 0 := by
    ext p
    have hprod_fun : liftFunBInv (IF := IF) (F := F) f hf₀ *
        liftFunB (IF := IF) (F := F) (gB.eval JBdf α₁) =
        liftFunB (IF := IF) (F := F) (smoothInv f hf₀ * gB.eval JBdf α₁) :=
      ContMDiffMap.ext fun _ ↦ rfl
    rw [hprod_fun, hβ, prodPoissonBracket_anchorDeriv_liftFunB, liftFunB_apply,
      anchorDeriv_eq_oneFormPairing]
    simp
  rw [hanc1, hanc2]
  apply SmoothForm.degreeOneEquiv.injective
  ext p v
  simp only [liftFormB_apply, map_sub, map_add, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    ContMDiffSection.coe_sub, ContMDiffSection.coe_add, ContMDiffSection.smul_apply,
    Pi.sub_apply, Pi.add_apply,
    sub_apply, add_apply, smul_apply,
    ContMDiffMap.coe_zero, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul,
    ContMDiffMap.coe_smul, ContMDiffMap.coe_pow,
    Pi.zero_apply, Pi.neg_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply,
    smoothInv_apply, liftFunBInv_apply, liftFunBPowInv_apply,
    liftFunB_apply, liftFunF_apply, smul_eq_mul]
  ring

/-- **Proposition 3.2 (d)**: vertical-vertical curvature on a horizontal one-form vanishes:
`R(α₂^v, β₂^v) γ₁^h = 0`. -/
theorem warped_curvature_d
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
    (α₂ β₂ : SmoothForm IF F ℝ 1) (γ₁ : SmoothForm IB B ℝ 1) :
    curvature (isPoissonBracket_prodPoissonBracket hBB hBF) conn
        (liftFormF (IB := IB) α₂) (liftFormF (IB := IB) β₂) (liftFormB (IF := IF) γ₁) = 0 := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let JBdf := fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))
  have hα : liftFormF (IB := IB) (B := B) α₂ =
      liftFormB (IF := IF) (F := F) 0 + liftFormF α₂ := by rw [liftFormB_zero, zero_add]
  have hβ : liftFormF (IB := IB) (B := B) β₂ =
      liftFormB (IF := IF) (F := F) 0 + liftFormF β₂ := by rw [liftFormB_zero, zero_add]
  have hk0 : hProd.oneFormKoszulBracket (liftFormF α₂) (liftFormF β₂) =
      liftFormF (hBF.oneFormKoszulBracket α₂ β₂) := by
    rw [hα, hβ, prodPoissonBracket_oneFormKoszulBracket]
    simp [liftFormB_zero]
  have hstep (u₂ v₂ : SmoothForm IF F ℝ 1) :
      covDeriv conn (liftFormF u₂) (covDeriv conn (liftFormF v₂) (liftFormB γ₁)) =
        (liftFunBInv (IF := IF) (F := F) f hf₀ *
          liftFunB (IF := IF) (F := F) (gB.eval JBdf γ₁)) •
          (liftFormF (covDeriv connF u₂ v₂) -
            (liftFunBPowInv f hf₀ 3 * liftFunF (gF.eval u₂ v₂)) • liftFormB JBdf) := by
    rw [warped_covDeriv_liftFormF_liftFormB hlc γ₁ v₂, covDeriv_smul_right,
      warped_covDeriv_liftFormF_liftFormF hlcF hlc u₂ v₂]
    have hanc : anchorDeriv hProd (liftFormF u₂)
        (liftFunBInv f hf₀ * liftFunB (gB.eval JBdf γ₁)) = 0 := by
      ext p
      have hprod_fun : liftFunBInv (IF := IF) (F := F) f hf₀ *
          liftFunB (IF := IF) (F := F) (gB.eval JBdf γ₁) =
          liftFunB (IF := IF) (F := F) (smoothInv f hf₀ * gB.eval JBdf γ₁) :=
        ContMDiffMap.ext fun _ ↦ rfl
      have hu : liftFormF (IB := IB) (B := B) u₂ =
          liftFormB (IF := IF) (F := F) 0 + liftFormF u₂ := by rw [liftFormB_zero, zero_add]
      rw [hprod_fun, hu, prodPoissonBracket_anchorDeriv_liftFunB, liftFunB_apply,
        anchorDeriv_eq_oneFormPairing]
      simp
    rw [hanc, zero_smul, add_zero]
  rw [curvature_def]
  rw [hstep α₂ β₂, hstep β₂ α₂, hk0,
    warped_covDeriv_liftFormF_liftFormB hlc γ₁ (hBF.oneFormKoszulBracket α₂ β₂)]
  have hsym : gF.eval α₂ β₂ = gF.eval β₂ α₂ := gF.eval_comm α₂ β₂
  have htors : hBF.oneFormKoszulBracket α₂ β₂ = covDeriv connF α₂ β₂ - covDeriv connF β₂ α₂ :=
    (hlcF.1.sub_eq_koszul α₂ β₂).symm
  rw [hsym, htors]
  apply SmoothForm.degreeOneEquiv.injective
  ext p v
  simp only [liftFormF_apply, map_sub, map_zero, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    ContMDiffSection.coe_sub, ContMDiffSection.smul_apply,
    ContMDiffSection.coe_zero, Pi.sub_apply, Pi.zero_apply,
    sub_apply, smul_apply, zero_apply, smul_eq_mul]
  ring

/-- **Proposition 3.2 (e)**: vertical-vertical curvature on a vertical one-form on `B ×_f F`. -/
theorem warped_curvature_e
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
    (α₂ β₂ γ₂ : SmoothForm IF F ℝ 1) :
    curvature (isPoissonBracket_prodPoissonBracket hBB hBF) conn
        (liftFormF (IB := IB) α₂) (liftFormF (IB := IB) β₂) (liftFormF (IB := IB) γ₂) =
      liftFormF (curvature hBF connF α₂ β₂ γ₂) +
        (liftFunBPowInv (IF := IF) (F := F) f hf₀ 4 *
          liftFunB (IF := IF) (F := F) (gB.normSq
            (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))))) •
          liftFormF (gF.eval α₂ γ₂ • β₂ - gF.eval β₂ γ₂ • α₂) := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let JBdf := fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))
  have hα : liftFormF (IB := IB) (B := B) α₂ =
      liftFormB (IF := IF) (F := F) 0 + liftFormF α₂ := by rw [liftFormB_zero, zero_add]
  have hβ : liftFormF (IB := IB) (B := B) β₂ =
      liftFormB (IF := IF) (F := F) 0 + liftFormF β₂ := by rw [liftFormB_zero, zero_add]
  have hk0 : hProd.oneFormKoszulBracket (liftFormF α₂) (liftFormF β₂) =
      liftFormF (hBF.oneFormKoszulBracket α₂ β₂) := by
    rw [hα, hβ, prodPoissonBracket_oneFormKoszulBracket]
    simp [liftFormB_zero]
  have hstep (u₂ v₂ : SmoothForm IF F ℝ 1) :
      covDeriv conn (liftFormF u₂) (covDeriv conn (liftFormF v₂) (liftFormF γ₂)) =
        liftFormF (covDeriv connF u₂ (covDeriv connF v₂ γ₂)) -
        (liftFunBPowInv f hf₀ 3 *
          liftFunF (gF.eval u₂ (covDeriv connF v₂ γ₂) +
            anchorDeriv hBF u₂ (gF.eval v₂ γ₂))) • liftFormB JBdf -
        (liftFunBPowInv f hf₀ 4 * liftFunB (gB.normSq JBdf) *
          liftFunF (gF.eval v₂ γ₂)) • liftFormF u₂ := by
    rw [warped_covDeriv_liftFormF_liftFormF hlcF hlc v₂ γ₂]
    have hsub_cov : covDeriv conn (liftFormF u₂)
        (liftFormF (covDeriv connF v₂ γ₂) -
          (liftFunBPowInv f hf₀ 3 * liftFunF (gF.eval v₂ γ₂)) • liftFormB JBdf) =
        covDeriv conn (liftFormF u₂) (liftFormF (covDeriv connF v₂ γ₂)) -
        covDeriv conn (liftFormF u₂)
          ((liftFunBPowInv f hf₀ 3 * liftFunF (gF.eval v₂ γ₂)) • liftFormB JBdf) := by
      rw [sub_eq_add_neg, covDeriv_add_right]
      have hneg : covDeriv conn (liftFormF u₂)
          (-((liftFunBPowInv f hf₀ 3 * liftFunF (gF.eval v₂ γ₂)) • liftFormB JBdf)) =
          -covDeriv conn (liftFormF u₂)
            ((liftFunBPowInv f hf₀ 3 * liftFunF (gF.eval v₂ γ₂)) • liftFormB JBdf) := by
        simpa using covDeriv_real_smul_right conn (-1) (liftFormF u₂)
          ((liftFunBPowInv f hf₀ 3 * liftFunF (gF.eval v₂ γ₂)) • liftFormB JBdf)
      rw [hneg, sub_eq_add_neg]
    rw [hsub_cov, warped_covDeriv_liftFormF_liftFormF hlcF hlc u₂ (covDeriv connF v₂ γ₂),
      covDeriv_smul_right, warped_covDeriv_liftFormF_liftFormB hlc JBdf u₂]
    have hanc : anchorDeriv hProd (liftFormF u₂)
        (liftFunBPowInv f hf₀ 3 * liftFunF (gF.eval v₂ γ₂)) =
        liftFunBPowInv f hf₀ 3 * liftFunF (anchorDeriv hBF u₂ (gF.eval v₂ γ₂)) := by
      ext p
      rw [anchorDeriv_mul_right, ContMDiffMap.coe_add, Pi.add_apply,
        ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply]
      have hu : liftFormF (IB := IB) (B := B) u₂ =
          liftFormB (IF := IF) (F := F) 0 + liftFormF u₂ := by rw [liftFormB_zero, zero_add]
      have h1 : anchorDeriv hProd (liftFormF u₂) (liftFunBPowInv f hf₀ 3) p = 0 := by
        rw [liftFunBPowInv_def, hu, prodPoissonBracket_anchorDeriv_liftFunB, liftFunB_apply,
          anchorDeriv_eq_oneFormPairing]
        simp
      rw [h1, hu, prodPoissonBracket_anchorDeriv_liftFunF, liftFunF_apply]
      simp [mul_comm]
    rw [hanc]
    apply SmoothForm.degreeOneEquiv.injective
    ext p v
    simp only [map_sub, map_add, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
      ContMDiffSection.coe_sub, ContMDiffSection.coe_add,
      ContMDiffSection.smul_apply, Pi.sub_apply, Pi.add_apply,
      sub_apply, add_apply, smul_apply,
      ContMDiffMap.coe_mul, ContMDiffMap.coe_add, liftFunBInv_apply, liftFunBPowInv_apply,
      Pi.mul_apply, liftFunB_apply, liftFunF_apply,
      CotangentNondegenerateMetric.normSq_apply, CotangentNondegenerateMetric.eval_apply,
      smul_eq_mul]
    rw [show (f p.1 ^ 4)⁻¹ = (f p.1 ^ 3)⁻¹ * (f p.1)⁻¹ by field_simp [hf₀ p.1]]
    ring
  rw [curvature_def]
  rw [hstep α₂ β₂, hstep β₂ α₂, hk0,
    warped_covDeriv_liftFormF_liftFormF hlcF hlc (hBF.oneFormKoszulBracket α₂ β₂) γ₂]
  have htors : hBF.oneFormKoszulBracket α₂ β₂ = covDeriv connF α₂ β₂ - covDeriv connF β₂ α₂ :=
    (hlcF.1.sub_eq_koszul α₂ β₂).symm
  have hm1 := hlcF.2 α₂ β₂ γ₂
  have hm2 := hlcF.2 β₂ α₂ γ₂
  apply SmoothForm.degreeOneEquiv.injective
  ext p v
  have hm1p := congrArg (· p.2) hm1
  have hm2p := congrArg (· p.2) hm2
  simp only [ContMDiffMap.coe_add, Pi.add_apply] at hm1p hm2p
  have hev_tors : gF.eval (hBF.oneFormKoszulBracket α₂ β₂) γ₂ p.2 =
      gF.eval (covDeriv connF α₂ β₂) γ₂ p.2 - gF.eval (covDeriv connF β₂ α₂) γ₂ p.2 := by
    rw [htors]; simp [CotangentNondegenerateMetric.eval_apply, map_sub]
  simp only [curvature_def, liftFormF_apply, map_sub, map_add,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    ContMDiffSection.coe_sub, ContMDiffSection.coe_add, ContMDiffSection.smul_apply,
    Pi.sub_apply, Pi.add_apply,
    sub_apply, add_apply, smul_apply,
    ContMDiffMap.coe_mul, ContMDiffMap.coe_add,
    liftFunBPowInv_apply, Pi.mul_apply, liftFunB_apply, liftFunF_apply, smul_eq_mul]
  rw [hev_tors, hm1p, hm2p]
  ring

end WarpedCurvature

end Papers.arxiv_2201_13134

end
